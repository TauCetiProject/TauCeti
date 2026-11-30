/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.Prod
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.QuadraticForm.Basic
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Restrict
import TauCeti.LinearAlgebra.QuadraticForm.Radical

/-!
# Stabilizers and stabilizer embeddings in special orthogonal groups

Let `Q` be a quadratic form on a finite free module `M`. Extending an element of `SO(Q)` by the
identity on a rank-one summand embeds it into `SO(Q.prod QuadraticMap.sq)`. If two acts regularly on
the base ring, its image is exactly the stabilizer of the last basis vector `(0, 1)`.

The inverse map restricts a stabilizer element to the first summand. Orthogonality and fixation of
`(0, 1)` force that summand to be preserved: polarizing the image of `(m, 0)` against `(0, 1)`
shows that twice its last coordinate vanishes. The determinant-one condition then descends because
the original map is the product of its restriction with the identity of the last summand.

This calculation is useful for inductive comparisons of orthogonal and Spin groups: after applying
a Spin action, it turns fixation of the last vector into a lower-rank special orthogonal
transformation.

For an isometry `f : Q_W →qᵢ Q_V` out of a finite-dimensional nondegenerate quadratic space over a
field of characteristic not two, this file also defines the general stabilizer embedding
`QuadraticMap.Isometry.stabilizerHom : SO(Q_W) →* SO(Q_V)` extending by the identity on
`(range f)^⊥`, characterizes its image, and establishes intertwining under isometric equivalences.

## Main definitions

* `specialOrthogonalGroupProdLastInclusionToStabilizer`: extend a special orthogonal
  transformation by the identity on the square line, codrestricted to the last-vector stabilizer.
* `specialOrthogonalGroupProdLastStabilizer`: the subgroup fixing `(0, 1)`.
* `specialOrthogonalGroupEquivProdLastStabilizer`: the extension-restriction equivalence between
  `SO(Q)` and that stabilizer.
* `QuadraticMap.Isometry.stabilizerHom`: the stabilizer embedding `SO(Q_W) →* SO(Q_V)` extending
  by the identity on `(range f)^⊥`.

## Main results

* `QuadraticMap.Isometry.ext_specialOrthogonalGroup`,
  `QuadraticMap.Isometry.stabilizerHom_injective`,
  `QuadraticMap.Isometry.mem_range_stabilizerHom_iff`,
  `QuadraticMap.Isometry.specialOrthogonalGroupCongr_stabilizerHom`,
  `QuadraticMap.Isometry.stabilizerHom_inl`: extensionality, injectivity, pointwise-fixer image,
  intertwining, and first-summand product formula for `Isometry.stabilizerHom`.
-/

public section

open QuadraticMap

universe u v

namespace QuadraticMap

open TauCeti.QuadraticMap

noncomputable section

variable {R : Type u} [CommRing R]
  {M : Type v} [AddCommGroup M] [Module R M]

/-- The stabilizer of the last basis vector `(0, 1)` in the special orthogonal group of
`Q.prod QuadraticMap.sq`. -/
def specialOrthogonalGroupProdLastStabilizer (Q : QuadraticForm R M) :
    Subgroup (specialOrthogonalGroup
      (Q.prod (QuadraticMap.sq (R := R) (A := R)))) :=
  MulAction.stabilizer
    (specialOrthogonalGroup (Q.prod (QuadraticMap.sq (R := R) (A := R))))
    ((0 : M), (1 : R))

/-- Membership in the last-vector stabilizer means exactly that the underlying linear
transformation fixes `(0, 1)`. -/
@[simp]
theorem mem_specialOrthogonalGroupProdLastStabilizer_iff
    (Q : QuadraticForm R M)
    {g : specialOrthogonalGroup (Q.prod (QuadraticMap.sq (R := R) (A := R)))} :
    g ∈ specialOrthogonalGroupProdLastStabilizer Q ↔
      (g : (M × R) ≃ₗ[R] (M × R)) ((0 : M), (1 : R)) = (0, 1) :=
  MulAction.mem_stabilizer_iff

/-- An orthogonal transformation fixing the last basis vector maps the first summand back into the
first summand. -/
theorem orthogonalGroupProdLast_apply_snd_of_fixed
    (Q : QuadraticForm R M) (h2 : IsRegular (2 : R))
    (g : orthogonalGroup (Q.prod (QuadraticMap.sq (R := R) (A := R))))
    (hfix : (g : (M × R) ≃ₗ[R] (M × R)) ((0 : M), (1 : R)) = (0, 1))
    (m : M) : (g.val (m, 0)).2 = 0 := by
  have hpolar := polar_apply_of_mem_orthogonalGroup g.property (m, 0) (0, 1)
  rw [hfix, QuadraticMap.polar_prod, QuadraticMap.polar_prod] at hpolar
  simp only [map_zero, add_zero, zero_add, QuadraticMap.sq_apply, QuadraticMap.polar,
    mul_one, sub_zero] at hpolar
  ring_nf at hpolar
  have htwo : (2 : R) * (g.val (m, 0)).2 = 0 := by
    linear_combination hpolar
  exact (isRegular_iff_eq_zero_of_mul.mp h2).1 _ htwo

/-- A last-vector stabilizer element maps the first summand back into the first summand. -/
@[simp]
theorem specialOrthogonalGroupProdLastStabilizer_apply_snd
    (Q : QuadraticForm R M) (h2 : IsRegular (2 : R))
    (g : specialOrthogonalGroupProdLastStabilizer Q) (m : M) :
    (g.val.val (m, 0)).2 = 0 :=
  orthogonalGroupProdLast_apply_snd_of_fixed Q h2
    ⟨g.val.val, specialOrthogonalGroup_le_orthogonalGroup _ g.val.property⟩
    (mem_specialOrthogonalGroupProdLastStabilizer_iff Q |>.mp g.property) m

/-- Extend a special orthogonal transformation by the identity, as an element of the last-vector
stabilizer. -/
def specialOrthogonalGroupProdLastInclusionToStabilizer
    (Q : QuadraticForm R M) [Module.Free R M] [Module.Finite R M] :
    specialOrthogonalGroup Q →* specialOrthogonalGroupProdLastStabilizer Q :=
  (specialOrthogonalGroupProdInl Q (QuadraticMap.sq (R := R) (A := R))).codRestrict _
    (fun f => by simp)

/-- The stabilizer-valued identity extension acts componentwise. -/
@[simp]
theorem specialOrthogonalGroupProdLastInclusionToStabilizer_apply
    (Q : QuadraticForm R M) [Module.Free R M] [Module.Finite R M]
    (f : specialOrthogonalGroup Q) (x : M × R) :
    (specialOrthogonalGroupProdLastInclusionToStabilizer Q f).val.val x =
      ((f : M ≃ₗ[R] M) x.1, x.2) :=
  specialOrthogonalGroupProdInl_apply Q (QuadraticMap.sq (R := R) (A := R)) f x

/-- Extension by the identity identifies `SO(Q)` with the last-vector stabilizer in
`SO(Q.prod QuadraticMap.sq)`.

The inverse sends a stabilizer element `g` to its restriction `m ↦ (g (m, 0)).1`. Regularity of
`2` ensures that fixation of `(0, 1)` forces `g` to preserve the first summand. -/
def specialOrthogonalGroupEquivProdLastStabilizer
    (Q : QuadraticForm R M) (h2 : IsRegular (2 : R))
    [Module.Free R M] [Module.Finite R M] :
    specialOrthogonalGroup Q ≃* specialOrthogonalGroupProdLastStabilizer Q :=
  MulEquiv.ofBijective (specialOrthogonalGroupProdLastInclusionToStabilizer Q)
    ⟨fun f₁ f₂ h => specialOrthogonalGroupProdInl_injective Q
        (QuadraticMap.sq (R := R) (A := R)) (congrArg Subtype.val h),
      fun g => by
        have hinvariant := specialOrthogonalGroupProdLastStabilizer_apply_snd Q h2 g
        have hfix : ∀ r : R, (g.val : (M × R) ≃ₗ[R] M × R) (0, r) = (0, r) := fun r => by
          have h1 : (g.val : (M × R) ≃ₗ[R] M × R) ((0 : M), (1 : R)) = (0, 1) :=
            (mem_specialOrthogonalGroupProdLastStabilizer_iff Q).mp g.property
          simpa [h1] using (g.val : (M × R) ≃ₗ[R] M × R).map_smul r ((0 : M), (1 : R))
        obtain ⟨f, hf⟩ := exists_specialOrthogonalGroupProd_one_of_preserves_inl_of_fixes_inr Q _
          g.val hinvariant hfix
        refine ⟨f, Subtype.ext <| Subtype.ext <| LinearEquiv.ext fun x ↦ ?_⟩
        simpa [specialOrthogonalGroupProdLastInclusionToStabilizer_apply] using
          congrArg (fun k : specialOrthogonalGroup (Q.prod QuadraticMap.sq) ↦
            (k : (M × R) ≃ₗ[R] (M × R)) x) hf⟩

/-- The stabilizer equivalence sends `f` to its extension by the identity. -/
@[simp]
theorem coe_specialOrthogonalGroupEquivProdLastStabilizer_apply
    (Q : QuadraticForm R M) (h2 : IsRegular (2 : R))
    [Module.Free R M] [Module.Finite R M] (f : specialOrthogonalGroup Q) (x : M × R) :
    ((specialOrthogonalGroupEquivProdLastStabilizer Q h2 f).val.val x) =
      ((f : M ≃ₗ[R] M) x.1, x.2) :=
  specialOrthogonalGroupProdLastInclusionToStabilizer_apply Q f x

/-- The inverse stabilizer equivalence restricts to the first summand. -/
@[simp]
theorem coe_specialOrthogonalGroupEquivProdLastStabilizer_symm_apply
    (Q : QuadraticForm R M) (h2 : IsRegular (2 : R))
    [Module.Free R M] [Module.Finite R M]
    (g : specialOrthogonalGroupProdLastStabilizer Q) (m : M) :
    ((specialOrthogonalGroupEquivProdLastStabilizer Q h2).symm g : M ≃ₗ[R] M) m =
      (g.val.val (m, 0)).1 := by
  have h := congrArg (fun k : specialOrthogonalGroupProdLastStabilizer Q => (k.val.val (m, 0)).1)
    ((specialOrthogonalGroupEquivProdLastStabilizer Q h2).apply_symm_apply g)
  rw [coe_specialOrthogonalGroupEquivProdLastStabilizer_apply] at h
  exact h

end

section StabilizerHom

variable {K W V : Type*} [Field K] [Invertible (2 : K)]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {Q_W : QuadraticForm K W} {Q_V : QuadraticForm K V}

/-- The stabilizer embedding `SO(Q_W) →* SO(Q_V)` associated to an isometry `f : Q_W →qᵢ Q_V` out
of a finite-dimensional nondegenerate quadratic space, extending by the identity on
`(range f)^⊥`. -/
noncomputable def Isometry.stabilizerHom (f : Q_W →qᵢ Q_V) (hW : Q_W.Nondegenerate) :
    specialOrthogonalGroup Q_W →* specialOrthogonalGroup Q_V :=
  ((f.prodOrthogonalEquiv hW).specialOrthogonalGroupCongr :
      specialOrthogonalGroup (Q_W.prod (Q_V.restrict
        (LinearMap.BilinForm.orthogonal Q_V.polarBilin (LinearMap.range f.toLinearMap)))) →*
        specialOrthogonalGroup Q_V).comp
    (specialOrthogonalGroupProdInl Q_W (Q_V.restrict
      (LinearMap.BilinForm.orthogonal Q_V.polarBilin (LinearMap.range f.toLinearMap))))

/-- On the embedded subspace `range f`, `f.stabilizerHom hW g` acts via `g`. -/
@[simp]
theorem Isometry.stabilizerHom_apply_apply (f : Q_W →qᵢ Q_V) (hW : Q_W.Nondegenerate)
    (g : specialOrthogonalGroup Q_W) (w : W) :
    (f.stabilizerHom hW g : V ≃ₗ[K] V) (f w) = f ((g : W ≃ₗ[K] W) w) := by
  simp [Isometry.stabilizerHom, IsometryEquiv.coe_specialOrthogonalGroupCongr_apply]

/-- On the orthogonal complement `(range f)^⊥`, `f.stabilizerHom hW g` acts as the identity. -/
@[simp]
theorem Isometry.stabilizerHom_apply_of_mem_orthogonal (f : Q_W →qᵢ Q_V) (hW : Q_W.Nondegenerate)
    (g : specialOrthogonalGroup Q_W) {v : V}
    (hv : v ∈ LinearMap.BilinForm.orthogonal Q_V.polarBilin (LinearMap.range f.toLinearMap)) :
    (f.stabilizerHom hW g : V ≃ₗ[K] V) v = v := by
  have hu : (f.prodOrthogonalEquiv hW).symm v = (0, ⟨v, hv⟩) :=
    f.prodOrthogonalEquiv_symm_apply_orthogonal hW ⟨v, hv⟩
  simp [Isometry.stabilizerHom, IsometryEquiv.coe_specialOrthogonalGroupCongr_apply, hu]

omit [FiniteDimensional K V] in
/-- Two elements of `SO(Q_V)` agree when they agree on `range f` and on `(range f)^⊥`. -/
theorem Isometry.ext_specialOrthogonalGroup
    (f : Q_W →qᵢ Q_V) (hW : Q_W.Nondegenerate) {g₁ g₂ : specialOrthogonalGroup Q_V}
    (h1 : ∀ w : W, (g₁ : V ≃ₗ[K] V) (f w) = (g₂ : V ≃ₗ[K] V) (f w))
    (h2 : ∀ v ∈ LinearMap.BilinForm.orthogonal Q_V.polarBilin (LinearMap.range f.toLinearMap),
      (g₁ : V ≃ₗ[K] V) v = (g₂ : V ≃ₗ[K] V) v) :
    g₁ = g₂ :=
  Subtype.ext <| LinearEquiv.toLinearMap_injective <|
    f.linearMap_ext_of_eqOn_range_of_eqOn_orthogonal hW h1 h2

/-- The stabilizer embedding `SO(Q_W) →* SO(Q_V)` is injective. -/
theorem Isometry.stabilizerHom_injective (f : Q_W →qᵢ Q_V) (hW : Q_W.Nondegenerate) :
    Function.Injective (f.stabilizerHom hW) :=
  (f.prodOrthogonalEquiv hW).specialOrthogonalGroupCongr.injective.comp
    (specialOrthogonalGroupProdInl_injective Q_W _)

/-- **Image of the stabilizer embedding.** When `Q_V` is nondegenerate, an element of `SO(Q_V)`
lies in the image of `f.stabilizerHom hW` if and only if it fixes `(range f)^⊥` pointwise. -/
theorem Isometry.mem_range_stabilizerHom_iff (f : Q_W →qᵢ Q_V) (hW : Q_W.Nondegenerate)
    (hV : Q_V.Nondegenerate) {h : specialOrthogonalGroup Q_V} :
    h ∈ (f.stabilizerHom hW).range ↔
      ∀ v ∈ LinearMap.BilinForm.orthogonal Q_V.polarBilin (LinearMap.range f.toLinearMap),
        (h : V ≃ₗ[K] V) v = v := by
  constructor
  · rintro ⟨g, rfl⟩ v hv
    exact f.stabilizerHom_apply_of_mem_orthogonal hW g hv
  · intro hfix
    set O := LinearMap.BilinForm.orthogonal Q_V.polarBilin (LinearMap.range f.toLinearMap)
    set e := f.prodOrthogonalEquiv hW
    set h' : specialOrthogonalGroup (Q_W.prod (Q_V.restrict O)) :=
      e.specialOrthogonalGroupCongr.symm h
    have hBnd : Q_V.polarBilin.Nondegenerate := nondegenerate_polar_iff.mpr hV
    have hOO : LinearMap.BilinForm.orthogonal Q_V.polarBilin O =
        LinearMap.range f.toLinearMap :=
      LinearMap.BilinForm.orthogonal_orthogonal_of_isCompl Q_V.polarBilin
        Q_V.isSymm_polarBilin.isRefl hBnd.2 _ (f.isCompl_orthogonal_range hW)
    have hrange : (LinearMap.range f.toLinearMap).map (h : V ≃ₗ[K] V).toLinearMap =
        LinearMap.range f.toLinearMap :=
      TauCeti.QuadraticMap.map_eq_of_eqOn_orthogonal_polarBilin
        (specialOrthogonalGroup_le_orthogonalGroup Q_V h.property) hOO hfix
    have hinvariant : ∀ w : W, ((h' : (W × O) ≃ₗ[K] W × O) (w, 0)).2 = 0 := by
      intro w
      have hw : (h : V ≃ₗ[K] V) (f w) ∈ LinearMap.range f.toLinearMap := by
        rw [← hrange]
        exact Submodule.mem_map_of_mem (LinearMap.mem_range_self _ w)
      obtain ⟨w', hw'⟩ := hw
      rw [Isometry.coe_toLinearMap] at hw'
      have h'' : (h' : (W × O) ≃ₗ[K] W × O) (w, 0) = (w', 0) := by
        simp [h', e, O, ← hw']
      rw [h'']
    have hfix' : ∀ u : O, (h' : (W × O) ≃ₗ[K] W × O) (0, u) = (0, u) := by
      intro u
      simp [h', e, O, hfix u u.property]
    obtain ⟨g₁, hmain⟩ :=
      exists_specialOrthogonalGroupProd_one_of_preserves_inl_of_fixes_inr Q_W _ h' hinvariant hfix'
    refine ⟨g₁, ?_⟩
    have hcongr := congrArg e.specialOrthogonalGroupCongr hmain
    have hinl : specialOrthogonalGroupProdInl Q_W (Q_V.restrict O) g₁ =
        specialOrthogonalGroupProd Q_W (Q_V.restrict O) (g₁, 1) := by
      ext x <;> simp
    rw [Isometry.stabilizerHom, MonoidHom.comp_apply, hinl]
    simpa [h'] using hcongr

/-- **Intertwining of stabilizer embeddings.** Any pair of isometric equivalences `(e_W, e_V)`
intertwining two isometric embeddings `f` and `f'` intertwines their stabilizer embeddings
`SO(Q_W) →* SO(Q_V)` and `SO(Q_W') →* SO(Q_V')`. -/
theorem Isometry.specialOrthogonalGroupCongr_stabilizerHom
    {W' V' : Type*} [AddCommGroup W'] [Module K W'] [FiniteDimensional K W']
    [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']
    {Q_W' : QuadraticForm K W'} {Q_V' : QuadraticForm K V'}
    (f : Q_W →qᵢ Q_V) (hW : Q_W.Nondegenerate)
    (f' : Q_W' →qᵢ Q_V') (hW' : Q_W'.Nondegenerate)
    (e_W : Q_W.IsometryEquiv Q_W') (e_V : Q_V.IsometryEquiv Q_V')
    (hcomm : e_V.toIsometry.comp f = f'.comp e_W.toIsometry)
    (g : specialOrthogonalGroup Q_W) :
    e_V.specialOrthogonalGroupCongr (f.stabilizerHom hW g) =
      f'.stabilizerHom hW' (e_W.specialOrthogonalGroupCongr g) := by
  have himg (w : W) : e_V (f w) = f' (e_W w) := DFunLike.congr_fun hcomm w
  have horth_eq :
      (LinearMap.BilinForm.orthogonal Q_V.polarBilin (LinearMap.range f.toLinearMap)).map
          e_V.toLinearMap =
        LinearMap.BilinForm.orthogonal Q_V'.polarBilin (LinearMap.range f'.toLinearMap) := by
    have hcomp : e_V.toIsometry.comp (f.comp e_W.symm.toIsometry) = f' := by
      ext w'
      simp [himg]
    exact (f.map_orthogonal_comp_isometryEquiv e_W e_V).trans (by rw [hcomp])
  have horth {v' : V'}
      (hv' : v' ∈ LinearMap.BilinForm.orthogonal Q_V'.polarBilin (LinearMap.range f'.toLinearMap)) :
      e_V.symm v' ∈
        LinearMap.BilinForm.orthogonal Q_V.polarBilin (LinearMap.range f.toLinearMap) := by
    rwa [← horth_eq, Submodule.mem_map_equiv] at hv'
  refine f'.ext_specialOrthogonalGroup hW' ?_ ?_
  · intro w'
    have hsymm : e_V.symm (f' w') = f (e_W.symm w') :=
      e_V.symm_apply_eq.mpr (by simpa using (himg (e_W.symm w')).symm)
    simp [hsymm, himg, IsometryEquiv.coe_specialOrthogonalGroupCongr_apply]
  · intro v' hv'
    simp [hv', f.stabilizerHom_apply_of_mem_orthogonal hW g (horth hv'),
      IsometryEquiv.coe_specialOrthogonalGroupCongr_apply]

/-- For the first-summand embedding `Isometry.inl Q₁ Q₂`, `stabilizerHom` equals the product
inclusion `(g, 1)`. -/
@[simp]
theorem Isometry.stabilizerHom_inl
    (Q₁ : QuadraticForm K W) (Q₂ : QuadraticForm K V)
    (h₁ : Q₁.Nondegenerate) (g : specialOrthogonalGroup Q₁) :
    (Isometry.inl Q₁ Q₂).stabilizerHom h₁ g = specialOrthogonalGroupProd Q₁ Q₂ (g, 1) := by
  refine (Isometry.inl Q₁ Q₂).ext_specialOrthogonalGroup h₁ ?_ ?_
  · intro w
    rw [(Isometry.inl Q₁ Q₂).stabilizerHom_apply_apply h₁ g w]
    simp
  · intro v hv
    rw [(Isometry.inl Q₁ Q₂).stabilizerHom_apply_of_mem_orthogonal h₁ g hv]
    have hv' : v ∈ LinearMap.range (Isometry.inr Q₁ Q₂).toLinearMap :=
      (orthogonal_polarBilin_range_inl Q₁ Q₂ (nondegenerate_polar_iff.mpr h₁)) ▸ hv
    obtain ⟨m₂, rfl⟩ := hv'
    simp

end StabilizerHom

end QuadraticMap
