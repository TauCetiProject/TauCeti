/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.StableHamiltonian
public import TauCeti.Geometry.Contact.Symplectization.Cylindrical
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Symplectic.Transport

/-!
# The product end `ℝ × Σ` of cylindrical Heegaard Floer homology

In Lipshitz's cylindrical reformulation of Heegaard Floer homology the holomorphic curves live in
`(ℝ_s × ℝ_t) × Σ`, for almost complex structures `J` with `J ∂ₛ = ∂ₜ` that are tamed by
`ds ∧ dt + τ`, where `τ` is an area form on the surface `Σ`
(`TauCeti.SmoothAlmostComplexStructure.IsCylindrical`). The compactness theorem of
Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder is stated instead for the cylinder `ℝ_a × V` over a
manifold `V` with a stable Hamiltonian structure `(λ, ω)`, for almost complex structures with
`J ∂_a = R`, the characteristic vector field, that preserve `ker λ` and are compatible with `ω`
there (`Module.Dual.IsCylindricalComplexStructure`). This file sets up the dictionary between the
two conventions:

`V = ℝ_s × Σ`, `λ = ds`, `ω = τ`, `R = ∂ₛ`, `a = -t`.

**The stable Hamiltonian structure.** On `ℝ × M`, with real coordinate `s`, the pair `(ds, τ)`
of the coordinate one-form and a closed two-form `τ` on `M`, both pulled back along the
projections, is a stable Hamiltonian structure exactly when `τ` is nondegenerate at every point
(`TauCeti.SmoothForm.isStableHamiltonian_mpullback_fst_realLineCoordForm_iff`). This is the
closed-`λ` (Levi-flat) case: `ds` is closed, so the stability condition is empty. Its
characteristic vector field is `∂ₛ`
(`TauCeti.SmoothForm.characteristicVectorField_mpullback_fst_realLineCoordForm`).

**The linear dictionary.** Pointwise, the tangent space of `ℝ × Σ` is `ℝ × F` for the tangent
plane `F` of `Σ`, the covector `ds` is the first projection, and `ω` is `τ` read on the second
components (`Module.Dual.isContact_fst_compl₁₂_snd_iff`,
`Module.Dual.reebVector_fst_compl₁₂_snd`). The coordinate change
`(a, (s, w)) ↦ ((s, -a), w)` (`TauCeti.heegaardEndEquiv`) identifies `ℝ_a × (ℝ_s × F)` with
`(ℝ_s × ℝ_t) × F`, and:

* it carries the symplectization form `da ∧ ds + τ` of `(ds, τ)` to the split form
  `ds ∧ dt + τ` of Lipshitz (`TauCeti.symplectizationForm_heegaardEndEquiv_symm_apply`);
* a complex structure `J` on `(ℝ × ℝ) × F` corresponds to a cylindrical one for `(ds, τ)` exactly
  when `J ∂ₛ = ∂ₜ`, `J` preserves `{0} × F`, and its restriction to `F` is compatible with `τ`
  (`TauCeti.isCylindricalComplexStructure_transport_heegaardEndEquiv_symm_iff`); such a `J` is
  then tamed by `ds ∧ dt + τ`
  (`TauCeti.mul_sub_mul_add_apply_pos_of_isCylindricalComplexStructure_transport`).

The sign of `a = -t` is forced: under the orientation-reversing identification `a = t`, no
structure with `J ∂ₛ = ∂ₜ` is cylindrical, since it sends `∂_a = ∂ₜ` to `-∂ₛ = -R`
(`TauCeti.not_isCylindricalComplexStructure_transport_symm_of_apply_eq`).

The vertical preservation in the dictionary is Lipshitz's condition that the projection to
`ℝ_s × ℝ_t` is holomorphic
(`TauCeti.SmoothAlmostComplexStructure.isPseudoholomorphicAt_fst_iff_of_apply_stripTangent`). The
cylinder `ℝ_s × Σ` here has no boundary; the strip `[0, 1]_s × Σ` of Heegaard Floer homology, with
its Lagrangian boundary conditions, needs a separate boundary adapter.

## Main declarations

* `TauCeti.heegaardEndEquiv`: the coordinate change `(a, (s, w)) ↦ ((s, -a), w)`.
* `TauCeti.isCylindricalComplexStructure_transport_heegaardEndEquiv_symm_iff`: the dictionary
  between cylindrical complex structures in the two conventions.
* `TauCeti.SmoothForm.isStableHamiltonian_mpullback_fst_realLineCoordForm_iff`: `(ds, τ)` is a
  stable Hamiltonian structure on `ℝ × M` exactly when `τ` is nondegenerate.
* `TauCeti.SmoothForm.characteristicVectorField_mpullback_fst_realLineCoordForm`: its
  characteristic vector field is `∂ₛ`.

## References

* R. Lipshitz, *A cylindrical reformulation of Heegaard Floer homology*, Geom. Topol. 10 (2006),
  955–1097, arXiv:math/0502404, Section 1 (the almost complex structures on `Σ × [0, 1] × ℝ`).
* F. Bourgeois, Y. Eliashberg, H. Hofer, K. Wysocki, E. Zehnder, *Compactness results in
  symplectic field theory*, Geom. Topol. 7 (2003), 799–888, arXiv:math/0308183, §2.1 and §2.2
  (stable Hamiltonian structures and the almost complex structures on their cylinders).
-/

public section

noncomputable section

open Module
open scoped Manifold ContDiff

/-! ### The linear stable Hamiltonian datum of `ℝ × F` -/

namespace Module.Dual

variable {F : Type*} [AddCommGroup F] [Module ℝ F] {τ : LinearMap.BilinForm ℝ F}

/-- On `ℝ × F`, the first projection is contact for the pullback of a bilinear form `τ` along the
second projection exactly when `τ` is nondegenerate: the kernel of the first projection is
`{0} × F`, on which the pulled-back form is `τ`. -/
theorem isContact_fst_compl₁₂_snd_iff :
    Module.Dual.IsContact (LinearMap.fst ℝ ℝ F)
        (τ.compl₁₂ (LinearMap.snd ℝ ℝ F) (LinearMap.snd ℝ ℝ F)) ↔
      τ.Nondegenerate := by
  -- The kernel `{0} × F` of the first projection is a copy of `F`.
  let e : F ≃ₗ[ℝ] LinearMap.ker (LinearMap.fst ℝ ℝ F) :=
    { toFun := fun w ↦ ⟨(0, w), rfl⟩
      invFun := fun v ↦ (v : ℝ × F).2
      map_add' := fun _ _ ↦ Subtype.ext (by simp)
      map_smul' := fun _ _ ↦ Subtype.ext (by simp)
      left_inv := fun _ ↦ rfl
      right_inv := fun v ↦ Subtype.ext (Prod.ext (LinearMap.mem_ker.1 v.property).symm rfl) }
  have hrestrict : LinearMap.BilinForm.restrict
      (τ.compl₁₂ (LinearMap.snd ℝ ℝ F) (LinearMap.snd ℝ ℝ F))
      (LinearMap.ker (LinearMap.fst ℝ ℝ F)) = LinearMap.BilinForm.congr e τ := by
    ext v w
    -- Both sides are `τ` on the `F`-components, which is how `e.symm` is defined.
    rfl
  have hne : LinearMap.fst ℝ ℝ F ≠ 0 := fun h ↦ by
    simpa using LinearMap.congr_fun h (1, 0)
  rw [isContact_def, hrestrict, LinearMap.BilinForm.nondegenerate_congr_iff]
  exact and_iff_right hne

/-- On `ℝ × F`, the Reeb vector of the first projection for the pullback of a bilinear form `τ`
along the second projection is `(1, 0)`, as soon as `τ` is left-separating. -/
theorem reebVector_fst_compl₁₂_snd (hτ : LinearMap.SeparatingLeft τ) :
    Module.Dual.reebVector (LinearMap.fst ℝ ℝ F)
        (τ.compl₁₂ (LinearMap.snd ℝ ℝ F) (LinearMap.snd ℝ ℝ F)) = (1, 0) := by
  obtain ⟨h1, h2⟩ := reebVector_spec_of_exists
    (a := LinearMap.fst ℝ ℝ F) (B := τ.compl₁₂ (LinearMap.snd ℝ ℝ F) (LinearMap.snd ℝ ℝ F))
    ⟨(1, 0), rfl, fun w _ ↦ by simp⟩
  refine Prod.ext h1 (hτ _ fun w ↦ ?_)
  simpa using h2 (0, w) rfl

end Module.Dual

namespace TauCeti

/-! ### The coordinate change `a = -t` -/

variable {F : Type*} [AddCommGroup F] [Module ℝ F]

variable (F) in
/-- The **coordinate change of the Heegaard Floer end**: the linear equivalence
`(a, (s, w)) ↦ ((s, -a), w)` from `ℝ_a × (ℝ_s × F)` to `(ℝ_s × ℝ_t) × F`. It reads the
symplectization coordinate `a` of a cylinder `ℝ_a × V` over `V = ℝ_s × Σ` as `-t`, where `t` is
the translation coordinate of Lipshitz's cylindrical reformulation. -/
def heegaardEndEquiv : (ℝ × (ℝ × F)) ≃ₗ[ℝ] ((ℝ × ℝ) × F) where
  toFun x := ((x.2.1, -x.1), x.2.2)
  invFun y := (-y.1.2, (y.1.1, y.2))
  map_add' _ _ := by simp only [Prod.fst_add, Prod.snd_add, neg_add, Prod.mk_add_mk]
  map_smul' _ _ := by simp
  left_inv _ := by simp
  right_inv _ := by simp

@[simp]
theorem heegaardEndEquiv_apply (x : ℝ × (ℝ × F)) :
    heegaardEndEquiv F x = ((x.2.1, -x.1), x.2.2) :=
  (rfl)

@[simp]
theorem heegaardEndEquiv_symm_apply (y : (ℝ × ℝ) × F) :
    (heegaardEndEquiv F).symm y = (-y.1.2, (y.1.1, y.2)) :=
  (rfl)

variable {τ : LinearMap.BilinForm ℝ F}

/-- **The symplectization form is the split form of Lipshitz.** Read through the coordinate change
`a = -t`, the symplectization form `da ∧ ds + τ` of the first projection of `ℝ_s × F` and of `τ`
on the second components is `ds ∧ dt + τ`, the form taming Lipshitz's almost complex structures. -/
theorem symplectizationForm_heegaardEndEquiv_symm_apply (x y : (ℝ × ℝ) × F) :
    Module.Dual.symplectizationForm (LinearMap.fst ℝ ℝ F)
        (τ.compl₁₂ (LinearMap.snd ℝ ℝ F) (LinearMap.snd ℝ ℝ F))
        ((heegaardEndEquiv F).symm x) ((heegaardEndEquiv F).symm y) =
      x.1.1 * y.1.2 - x.1.2 * y.1.1 + τ x.2 y.2 := by
  simp only [Module.Dual.symplectizationForm_apply, heegaardEndEquiv_symm_apply,
    LinearMap.fst_apply, LinearMap.compl₁₂_apply, LinearMap.snd_apply]
  ring

/-! ### Cylindrical complex structures in the two conventions -/

/-- If `J ∂ₛ = ∂ₜ`, then `J ∂ₜ = -∂ₛ`. -/
private theorem apply_zero_one_eq_of_apply_one_zero {J : AlmostComplexStructure ((ℝ × ℝ) × F)}
    (hJ : J ((1, 0), 0) = ((0, 1), 0)) : J ((0, 1), 0) = ((-1, 0), 0) := by
  have h := congrArg J hJ
  rw [J.apply_apply] at h
  rw [← h]
  ext <;> simp

/-- **The dictionary between cylindrical complex structures.** Let `τ` be a left-separating
bilinear form on `F`, and `J` a complex structure on `(ℝ_s × ℝ_t) × F`. Read through the
coordinate change `a = -t`, `J` is cylindrical for the first projection of `ℝ_s × F` and for `τ`
on the second components, that is `J ∂_a = ∂ₛ`, `J` preserves `{0} × F` and is compatible with `τ`
there, exactly when

* `J ∂ₛ = ∂ₜ`, as for Lipshitz's almost complex structures;
* `J` preserves the vertical subspace `{0} × F`;
* `τ (w, J w) > 0` for every nonzero vertical `w`, and `τ` is invariant under `J` on vertical
  vectors. -/
theorem isCylindricalComplexStructure_transport_heegaardEndEquiv_symm_iff
    (hτ : LinearMap.SeparatingLeft τ) (J : AlmostComplexStructure ((ℝ × ℝ) × F)) :
    Module.Dual.IsCylindricalComplexStructure (LinearMap.fst ℝ ℝ F)
        (τ.compl₁₂ (LinearMap.snd ℝ ℝ F) (LinearMap.snd ℝ ℝ F))
        (J.transport (heegaardEndEquiv F).symm) ↔
      J ((1, 0), 0) = ((0, 1), 0) ∧ (∀ w, (J ((0, 0), w)).1 = 0) ∧
        (∀ w, w ≠ 0 → 0 < τ w (J ((0, 0), w)).2) ∧
        ∀ v w, τ (J ((0, 0), v)).2 (J ((0, 0), w)).2 = τ v w := by
  have hR := Module.Dual.reebVector_fst_compl₁₂_snd hτ
  -- `J ∂ₜ = -∂ₛ` is equivalent to `J ∂ₛ = ∂ₜ`.
  have hst : J ((0, -1), 0) = ((1, 0), 0) ↔ J ((1, 0), 0) = ((0, 1), 0) := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h' := congrArg J h
      rw [J.apply_apply] at h'
      rw [← h', neg_eq_iff_eq_neg]
      ext <;> simp
    · rw [show (((0 : ℝ), (-1 : ℝ)), (0 : F)) = -(((0 : ℝ), (1 : ℝ)), (0 : F)) by ext <;> simp,
        J.toLinearMap.map_neg, apply_zero_one_eq_of_apply_one_zero h]
      ext <;> simp
  -- The vertical vectors of `ℝ_s × F` are those of `ker ds`.
  have hker : ∀ v : ℝ × F, LinearMap.fst ℝ ℝ F v = 0 ↔ v = (0, v.2) := fun v ↦
    ⟨fun h ↦ Prod.ext h rfl, fun h ↦ by rw [h, LinearMap.fst_apply]⟩
  constructor
  · intro hJ
    refine ⟨hst.1 ?_, fun w ↦ ?_, fun w hw ↦ ?_, fun v w ↦ ?_⟩
    · have h := hJ.apply_one_zero
      rw [hR, AlmostComplexStructure.transport_apply, LinearEquiv.symm_symm,
        heegaardEndEquiv_apply] at h
      have h' := congrArg (heegaardEndEquiv F) h
      simpa using h'
    · have h₁ := hJ.fst_apply_zero (0, w) rfl
      have h₂ := hJ.apply_snd_apply_zero (0, w) rfl
      simp only [AlmostComplexStructure.transport_apply, LinearEquiv.symm_symm,
        heegaardEndEquiv_apply, heegaardEndEquiv_symm_apply, LinearMap.fst_apply, neg_eq_zero,
        neg_zero] at h₁ h₂
      exact Prod.ext h₂ h₁
    · have h := hJ.pos (0, w) rfl (by simpa using hw)
      simpa using h
    · have h := hJ.invariant (0, v) (0, w) rfl rfl
      simpa using h
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    have hvert : ∀ w, J.transport (heegaardEndEquiv F).symm (0, (0, w)) =
        (0, (0, (J ((0, 0), w)).2)) := fun w ↦ by
      have h := h₂ w
      simp only [AlmostComplexStructure.transport_apply, LinearEquiv.symm_symm,
        heegaardEndEquiv_apply, heegaardEndEquiv_symm_apply, neg_zero]
      rw [h]
      simp
    refine ⟨?_, fun v hv ↦ ?_, fun v hv ↦ ?_, fun v hv hv0 ↦ ?_, fun v w hv hw ↦ ?_⟩
    · rw [hR, AlmostComplexStructure.transport_apply, LinearEquiv.symm_symm,
        heegaardEndEquiv_apply]
      simp only [Prod.fst_zero, Prod.snd_zero]
      rw [hst.2 h₁]
      simp
    · rw [(hker v).1 hv, hvert]
    · rw [(hker v).1 hv, hvert, LinearMap.fst_apply]
    · rw [(hker v).1 hv, hvert]
      refine h₃ v.2 fun h ↦ hv0 ?_
      rw [(hker v).1 hv, h, Prod.mk_zero_zero]
    · rw [(hker v).1 hv, (hker w).1 hw, hvert, hvert]
      exact h₄ v.2 w.2

/-- **The sign of `a = -t` is forced.** Under an identification of `ℝ_a × (ℝ_s × F)` with
`(ℝ_s × ℝ_t) × F` reading `a` as `t`, that is `(a, (s, w)) ↦ ((s, a), w)`, no complex structure `J`
on `(ℝ_s × ℝ_t) × F` with `J ∂ₛ = ∂ₜ` is cylindrical for the first projection of `ℝ_s × F` and a
left-separating form `τ` on the second components: it sends `∂_a = ∂ₜ` to `-∂ₛ`, the negative of
the Reeb vector. -/
theorem not_isCylindricalComplexStructure_transport_symm_of_apply_eq
    (hτ : LinearMap.SeparatingLeft τ) {e : (ℝ × (ℝ × F)) ≃ₗ[ℝ] ((ℝ × ℝ) × F)}
    (he : ∀ x, e x = ((x.2.1, x.1), x.2.2)) {J : AlmostComplexStructure ((ℝ × ℝ) × F)}
    (hJ : J ((1, 0), 0) = ((0, 1), 0)) :
    ¬Module.Dual.IsCylindricalComplexStructure (LinearMap.fst ℝ ℝ F)
        (τ.compl₁₂ (LinearMap.snd ℝ ℝ F) (LinearMap.snd ℝ ℝ F)) (J.transport e.symm) := by
  intro h
  have h₁ := h.apply_one_zero
  have ht := apply_zero_one_eq_of_apply_one_zero hJ
  have hs : e.symm ((-1, 0), 0) = (0, (-1, 0)) := by
    rw [LinearEquiv.symm_apply_eq, he]
  rw [Module.Dual.reebVector_fst_compl₁₂_snd hτ, AlmostComplexStructure.transport_apply,
    LinearEquiv.symm_symm, he] at h₁
  simp only [Prod.fst_zero, Prod.snd_zero, ht, hs] at h₁
  have h₂ := congrArg (fun x : ℝ × (ℝ × F) ↦ x.2.1) h₁
  norm_num at h₂

variable [FiniteDimensional ℝ F]

/-- **The dictionary produces tame structures.** If `J` on `(ℝ_s × ℝ_t) × F` is cylindrical for
the first projection of `ℝ_s × F` and for an alternating nondegenerate form `τ` on the second
components, read through the coordinate change `a = -t`, then `J` is tamed by the split form
`ds ∧ dt + τ`. This is the tameness condition of Lipshitz's cylindrical almost complex
structures. -/
theorem mul_sub_mul_add_apply_pos_of_isCylindricalComplexStructure_transport
    (hτ : τ.IsAlt) (hτ' : τ.Nondegenerate) {J : AlmostComplexStructure ((ℝ × ℝ) × F)}
    (hJ : Module.Dual.IsCylindricalComplexStructure (LinearMap.fst ℝ ℝ F)
        (τ.compl₁₂ (LinearMap.snd ℝ ℝ F) (LinearMap.snd ℝ ℝ F))
        (J.transport (heegaardEndEquiv F).symm)) (x : (ℝ × ℝ) × F) (hx : x ≠ 0) :
    0 < x.1.1 * (J x).1.2 - x.1.2 * (J x).1.1 + τ x.2 (J x).2 := by
  have hB : LinearMap.BilinForm.IsAlt (τ.compl₁₂ (LinearMap.snd ℝ ℝ F) (LinearMap.snd ℝ ℝ F)) :=
    fun v ↦ hτ v.2
  have hc := hJ.compatible hB (Module.Dual.isContact_fst_compl₁₂_snd_iff.2 hτ')
  have h : 0 < (Module.Dual.symplectizationSymplecticForm _ _ hB
      (Module.Dual.isContact_fst_compl₁₂_snd_iff.2 hτ')).toBilinForm ((heegaardEndEquiv F).symm x)
      ((J.transport (heegaardEndEquiv F).symm) ((heegaardEndEquiv F).symm x)) :=
    hc.tames _ ((LinearEquiv.map_ne_zero_iff _).2 hx)
  simp only [Module.Dual.symplectizationSymplecticForm_toBilinForm] at h
  rwa [AlmostComplexStructure.transport_apply, LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply,
    symplectizationForm_heegaardEndEquiv_symm_apply] at h

/-! ### The stable Hamiltonian structure `(ds, τ)` on `ℝ × M` -/

namespace SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The coordinate one-form `ds` of `ℝ × M` reads the `ℝ`-component of a tangent vector. -/
private theorem mpullback_fst_realLineCoordForm_apply (p : ℝ × M)
    (v : TangentSpace (𝓘(ℝ).prod I) p) :
    (mpullback Prod.fst contMDiff_fst realLineCoordForm :
      SmoothForm (𝓘(ℝ).prod I) (ℝ × M) ℝ 1).val p ![v] =
      NormedSpace.fromTangentSpace p.1 (Manifold.tangentSpaceProdEquiv p v).1 := by
  rw [mpullback_fst_apply, realLineCoordForm_apply]
  -- Both sides are the `ℝ`-component of `v`.
  rfl

/-- **The product end is contact at a point exactly where `τ` is nondegenerate.** At a point
`(s, x)` of `ℝ × M`, the coordinate one-form `ds` is contact for the pullback of a two-form `τ`
along the projection to `M` exactly when `τ` is nondegenerate at `x`. -/
theorem isContact_mpullback_fst_realLineCoordForm_iff (τ : SmoothForm I M ℝ 2) (p : ℝ × M) :
    Module.Dual.IsContact
        (degreeOneEquiv (mpullback Prod.fst contMDiff_fst realLineCoordForm :
          SmoothForm (𝓘(ℝ).prod I) (ℝ × M) ℝ 1) p :
          TangentSpace (𝓘(ℝ).prod I) p →ₗ[ℝ] ℝ)
        ((mpullback Prod.snd contMDiff_snd τ).bilinFormAt p) ↔
      (τ.bilinFormAt p.2).Nondegenerate := by
  set e := Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := I) p
  have ha : ∀ v, (degreeOneEquiv (mpullback Prod.fst contMDiff_fst realLineCoordForm :
      SmoothForm (𝓘(ℝ).prod I) (ℝ × M) ℝ 1) p :
      TangentSpace (𝓘(ℝ).prod I) p →ₗ[ℝ] ℝ) v = NormedSpace.fromTangentSpace p.1 (e v).1 :=
    fun v ↦ by rw [degreeOneEquiv_coe_apply, mpullback_fst_realLineCoordForm_apply]
  have hB : ∀ v w, (mpullback Prod.snd contMDiff_snd τ).bilinFormAt p v w =
      τ.bilinFormAt p.2 (e v).2 (e w).2 := fun v w ↦ by
    rw [bilinFormAt_apply, bilinFormAt_apply, eval₂_mpullback_snd]
  rw [Module.Dual.isContact_iff_of_isRefl (isAlt_bilinFormAt _ p).isRefl]
  refine Iff.trans ?_ (isAlt_bilinFormAt τ p.2).isRefl.nondegenerate_iff_separatingLeft.symm
  simp only [ha, hB]
  constructor
  · rintro ⟨-, h⟩ u hu
    have h0 := h (e.symm (0, u)) (by rw [e.apply_symm_apply, map_zero])
      fun w _ ↦ by rw [e.apply_symm_apply]; exact hu (e w).2
    have h1 := congrArg (fun v ↦ (e v).2) h0
    simpa only [e.apply_symm_apply, map_zero, Prod.snd_zero] using h1
  · intro h
    refine ⟨fun h0 ↦ ?_, fun v hv hvw ↦ ?_⟩
    · have h1 := LinearMap.congr_fun h0 (e.symm ((NormedSpace.fromTangentSpace p.1).symm 1, 0))
      rw [LinearMap.zero_apply, ha, e.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
        at h1
      exact one_ne_zero h1
    · have h2 : (e v).2 = 0 := h _ fun u ↦ by
        have h3 := hvw (e.symm (0, u)) (by rw [e.apply_symm_apply, map_zero])
        rwa [e.apply_symm_apply] at h3
      refine e.injective (Prod.ext ?_ (by rw [h2, map_zero, Prod.snd_zero]))
      rw [map_zero, Prod.fst_zero]
      exact (NormedSpace.fromTangentSpace p.1).map_eq_zero_iff.1 hv

/-- **The product end is a stable Hamiltonian structure.** For a closed two-form `τ` on `M`, the
coordinate one-form `ds` of `ℝ × M` and the pullback of `τ` along the projection to `M` form a
stable Hamiltonian structure exactly when `τ` is nondegenerate at every point. Since `ds` is
closed, this is the closed-`λ` (Levi-flat) case, in which the stability condition is empty. -/
theorem isStableHamiltonian_mpullback_fst_realLineCoordForm_iff {τ : SmoothForm I M ℝ 2}
    (hτ : τ.IsClosed) :
    (mpullback Prod.fst contMDiff_fst realLineCoordForm :
        SmoothForm (𝓘(ℝ).prod I) (ℝ × M) ℝ 1).IsStableHamiltonian
        (mpullback Prod.snd contMDiff_snd τ) ↔
      ∀ x, (τ.bilinFormAt x).Nondegenerate := by
  refine ⟨fun h x ↦ (isContact_mpullback_fst_realLineCoordForm_iff τ (0, x)).1 (h.isContact _),
    fun h ↦ ?_⟩
  exact isStableHamiltonian_of_isClosed (isClosed_realLineCoordForm.mpullback _ _)
    (hτ.mpullback _ _) fun p ↦ (isContact_mpullback_fst_realLineCoordForm_iff τ p).2 (h p.2)

/-- **The characteristic vector field of the product end is `∂ₛ`.** At a point `(s, x)` of
`ℝ × M` where `τ` is nondegenerate, the characteristic vector field of the coordinate one-form
`ds` and of the pullback of `τ` along the projection to `M` is the unit vector `∂ₛ` of the `ℝ`
factor. -/
theorem characteristicVectorField_mpullback_fst_realLineCoordForm [FiniteDimensional ℝ E]
    {τ : SmoothForm I M ℝ 2} {p : ℝ × M} (hτ : (τ.bilinFormAt p.2).Nondegenerate) :
    (mpullback Prod.fst contMDiff_fst realLineCoordForm :
        SmoothForm (𝓘(ℝ).prod I) (ℝ × M) ℝ 1).characteristicVectorField
        (mpullback Prod.snd contMDiff_snd τ) p =
      (Manifold.tangentSpaceProdEquiv p).symm ((NormedSpace.fromTangentSpace p.1).symm 1, 0) := by
  refine ((eq_characteristicVectorField_iff
    ((isContact_mpullback_fst_realLineCoordForm_iff τ p).2 hτ)).2 ⟨?_, fun w ↦ ?_⟩).symm
  · rw [mpullback_fst_realLineCoordForm_apply, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply]
  · rw [mpullback_snd_apply]
    -- The first argument of `τ` is the `M`-component of `∂ₛ`, which is zero.
    exact (τ.val p.2).map_coord_zero 0
      (by simp only [Matrix.cons_val_zero, ContinuousLinearEquiv.apply_symm_apply])

end SmoothForm

end TauCeti
