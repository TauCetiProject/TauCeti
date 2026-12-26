/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.BesselDatum
import TauCeti.LinearAlgebra.QuadraticForm.Isometry

/-!
# Frames of orthogonal relevant pairs

Let `Q_W` and `Q` be quadratic forms on `W` and `V` over a ring in which `2` is invertible, and
write `B = QuadraticMap.associated Q`. An injective isometry `i : W → V` makes `(W, V)` an
*orthogonal relevant pair of codimension `2ℓ + 1`* when the orthogonal complement of `i W` is
isometric to `H^ℓ ⊥ ⟨a⟩`, the orthogonal sum of `ℓ` hyperbolic planes and an anisotropic line.
This is the configuration of the restriction problem for `SO(W) ⊂ SO(V)` of Gan, Gross and Prasad,
and of the Bessel coefficients of automorphic forms on `SO(V)` that Jiang and Zhang attach to `W`.

A *frame* of such a pair chooses the complement explicitly: vectors `e₁, …, e_ℓ`, `e₋₁, …, e₋ℓ`
with `B eᵢ eₖ = B e₋ᵢ e₋ₖ = 0` and `B eᵢ e₋ₖ = δᵢₖ`, and a vector `w` with `Q w` a unit, all
orthogonal to each other and to `i W`, which together with `i W` span `V`. Equivalently, it is an
orthogonal Bessel datum of index `ℓ` (`TauCeti.OrthogonalBesselDatum`) with `Q w` a unit whose
Bessel space `V_ℓ ∩ w^⊥` is the image of `i`; this is how a frame is defined here. The isotropic
flag, the Bessel unipotent subgroup and the Bessel character of the datum are then those of the
framed pair, and its Bessel subgroup is `SO(W)`, embedded in `SO(V)` by extension by the identity
of `(i W)^⊥` (`TauCeti.OrthogonalRelevantFrame.specialOrthogonalEmbedding`).

## Main definitions

* `TauCeti.OrthogonalRelevantFrame i ℓ`: a frame of the relevant pair given by the isometry `i`,
  of codimension `2ℓ + 1`.
* `TauCeti.OrthogonalRelevantFrame.isometryEquivBesselSpace`: `i` identifies `W` with the Bessel
  space of the frame.
* `TauCeti.OrthogonalRelevantFrame.map`: transport of frames along isometric equivalences
  intertwining the embeddings.
* `TauCeti.OrthogonalRelevantFrame.baseChange`: extension of scalars.
* `TauCeti.OrthogonalRelevantFrame.specialOrthogonalEmbedding`: over a field, in finite
  dimension, the embedding `SO(W) → SO(V)` extending each element by the identity of `(i W)^⊥`.

## Main statements

* `TauCeti.OrthogonalRelevantFrame.orthogonal_range_eq_span`: when `Q_W` is regular, the
  orthogonal complement of `i W` is the span of the frame vectors `e±ᵢ` and `w`.
* `TauCeti.OrthogonalRelevantFrame.formClass_restrict_orthogonal_range`: over a field, in a regular
  space, the orthogonal complement of `i W` has the isometry class `ℓ ℍ ⊥ ⟨Q w⟩`, so a frame
  forgets to a relevant pair.
* `TauCeti.OrthogonalRelevantFrame.finrank_eq`: `dim V = dim W + 2ℓ + 1`.
* `TauCeti.OrthogonalRelevantFrame.nondegenerate`: `Q_W` is regular when `Q` is.
* `TauCeti.OrthogonalRelevantFrame.range_specialOrthogonalEmbedding`: the image of `SO(W)` is the
  Bessel subgroup of the frame.
* `TauCeti.OrthogonalRelevantFrame.specialOrthogonalEmbedding_map`: an isometry of framed pairs
  intertwines their embeddings `SO(W) → SO(V)`.

## References

* D. Jiang, L. Zhang, *Arthur parameters and cuspidal automorphic modules of classical groups*,
  Ann. of Math. 191 (2020), §2.1 and §2.4 (relevant pairs and Proposition 2.5).
* W. T. Gan, B. H. Gross and D. Prasad, *Symplectic local root numbers, central critical
  L-values, and restriction problems in the representation theory of classical groups*,
  Astérisque 346 (2012), 1–109, §2 and §12.
-/

public section

open Module QuadraticMap

open scoped TensorProduct

namespace TauCeti

open QuadraticMap (specialOrthogonalGroup)

universe u

/-- A *frame of an orthogonal relevant pair* of codimension `2ℓ + 1`, for an isometry
`i : Q_W →qᵢ Q`. It is an orthogonal Bessel datum `e±₁, …, e±ℓ`, `w` of index `ℓ` for `Q` with
`Q w` a unit whose Bessel space `V_ℓ ∩ w^⊥` (the orthogonal complement of the `e±ᵢ` and `w`) is
the image of `i`, and `i` is injective. Thus `V` is the direct sum of `i W` and the span of the
`e±ᵢ` and `w`, which is `H^ℓ ⊥ ⟨Q w⟩`. -/
@[ext]
structure OrthogonalRelevantFrame {R : Type u} {W M : Type*} [CommRing R] [Invertible (2 : R)]
    [AddCommGroup W] [Module R W] [AddCommGroup M] [Module R M] {QW : QuadraticForm R W}
    {Q : QuadraticForm R M} (i : QW →qᵢ Q) (ℓ : ℕ) extends OrthogonalBesselDatum Q ℓ where
  /-- The embedding of the smaller space is injective. -/
  injective : Function.Injective i
  /-- The value `Q w` of the anisotropic vector is a unit. -/
  isUnit_apply_w : IsUnit (Q w)
  /-- The image of the smaller space is the Bessel space of the datum. -/
  range_eq_besselSpace : LinearMap.range i.toLinearMap = toOrthogonalBesselDatum.besselSpace

namespace OrthogonalRelevantFrame

section CommRing

variable {R : Type u} {W M W' M' W'' M'' : Type*} [CommRing R] [Invertible (2 : R)]
  [AddCommGroup W] [Module R W] [AddCommGroup M] [Module R M]
  [AddCommGroup W'] [Module R W'] [AddCommGroup M'] [Module R M']
  [AddCommGroup W''] [Module R W''] [AddCommGroup M''] [Module R M'']
  {QW : QuadraticForm R W} {Q : QuadraticForm R M} {QW' : QuadraticForm R W'}
  {Q' : QuadraticForm R M'} {QW'' : QuadraticForm R W''} {Q'' : QuadraticForm R M''}
  {i : QW →qᵢ Q} {i' : QW' →qᵢ Q'} {i'' : QW'' →qᵢ Q''} {ℓ : ℕ}
  (f : OrthogonalRelevantFrame i ℓ)

/-- The image of the smaller space lies in the Bessel space of a frame. -/
theorem apply_mem_besselSpace (u : W) : i u ∈ f.besselSpace :=
  f.range_eq_besselSpace ▸ LinearMap.mem_range_self i.toLinearMap u

@[simp]
theorem associated_e_apply (k : Fin ℓ) (u : W) : associated Q (f.e k) (i u) = 0 :=
  ((f.mem_middleSpace_iff.mp (f.mem_besselSpace_iff.mp (f.apply_mem_besselSpace u)).1).1) k

@[simp]
theorem associated_f_apply (k : Fin ℓ) (u : W) : associated Q (f.f k) (i u) = 0 :=
  ((f.mem_middleSpace_iff.mp (f.mem_besselSpace_iff.mp (f.apply_mem_besselSpace u)).1).2) k

@[simp]
theorem associated_w_apply (u : W) : associated Q f.w (i u) = 0 :=
  (f.mem_besselSpace_iff.mp (f.apply_mem_besselSpace u)).2

@[simp]
theorem associated_apply_e (u : W) (k : Fin ℓ) : associated Q (i u) (f.e k) = 0 := by
  rw [associated_isSymm, f.associated_e_apply]

@[simp]
theorem associated_apply_f (u : W) (k : Fin ℓ) : associated Q (i u) (f.f k) = 0 := by
  rw [associated_isSymm, f.associated_f_apply]

@[simp]
theorem associated_apply_w (u : W) : associated Q (i u) f.w = 0 := by
  rw [associated_isSymm, f.associated_w_apply]

/-- The span of the frame vectors `e±ᵢ` and `w` is orthogonal to the image of `i`. -/
theorem span_le_orthogonal_range :
    Submodule.span R (Set.range f.e ∪ Set.range f.f ∪ {f.w}) ≤
      LinearMap.BilinForm.orthogonal (associated Q) (LinearMap.range i.toLinearMap) := by
  rw [Submodule.span_le]
  rintro _ ((⟨k, rfl⟩ | ⟨k, rfl⟩) | rfl) <;>
    exact LinearMap.BilinForm.mem_orthogonal_iff.mpr (by
      rintro _ ⟨u, rfl⟩
      simp)

/-- `V` is the direct sum of the span of the frame vectors `e±ᵢ`, `w` and the image of `i`. -/
theorem isCompl_span_range :
    IsCompl (Submodule.span R (Set.range f.e ∪ Set.range f.f ∪ {f.w}))
      (LinearMap.range i.toLinearMap) :=
  f.range_eq_besselSpace ▸ f.isCompl_span_besselSpace f.isUnit_apply_w

/-- The isometry `i` identifies the smaller space with the Bessel space of a frame. -/
noncomputable def isometryEquivBesselSpace : QW.IsometryEquiv (Q.restrict f.besselSpace) where
  toLinearEquiv := (LinearEquiv.ofInjective i.toLinearMap f.injective).trans
    (LinearEquiv.ofEq _ _ f.range_eq_besselSpace)
  map_app' := i.map_app

@[simp]
theorem coe_isometryEquivBesselSpace_apply (u : W) :
    (f.isometryEquivBesselSpace u : M) = i u :=
  (rfl)

include f in
/-- The smaller space of a frame in a regular space is regular. -/
theorem nondegenerate (hQ : Q.Nondegenerate) : QW.Nondegenerate :=
  (IsometryEquiv.nondegenerate_iff f.isometryEquivBesselSpace).mpr
    (f.nondegenerate_restrict_besselSpace hQ f.isUnit_apply_w.isRegular)

include f in
/-- The image of the smaller space of a frame in a regular space is regular. -/
theorem nondegenerate_restrict_range (hQ : Q.Nondegenerate) :
    (Q.restrict (LinearMap.range i.toLinearMap)).Nondegenerate :=
  f.range_eq_besselSpace ▸ f.nondegenerate_restrict_besselSpace hQ f.isUnit_apply_w.isRegular

/-- **The complement of a frame.** When the smaller space is regular, the orthogonal complement
of its image is the span of the frame vectors `e±ᵢ` and `w`. -/
theorem orthogonal_range_eq_span (hW : QW.Nondegenerate) :
    LinearMap.BilinForm.orthogonal (associated Q) (LinearMap.range i.toLinearMap) =
      Submodule.span R (Set.range f.e ∪ Set.range f.f ∪ {f.w}) := by
  refine le_antisymm (fun x hx ↦ ?_) ?_
  · -- Write `x = s + i u`; pairing with `i W` shows that `u` lies in the radical of `Q_W`.
    obtain ⟨s, hs, _, ⟨u, rfl⟩, rfl⟩ :=
      Submodule.mem_sup.mp (f.isCompl_span_range.sup_eq_top ▸ Submodule.mem_top (x := x))
    simp only [Isometry.coe_toLinearMap] at hx ⊢
    have hu : u ∈ QW.radical := by
      rw [radical_eq_ker_associated, LinearMap.mem_ker]
      ext u'
      -- `i u'` is orthogonal to `x = s + i u` and to `s`, hence to `i u`.
      have hx' := LinearMap.BilinForm.mem_orthogonal_iff.mp hx _ (LinearMap.mem_range_self _ u')
      have hs' := LinearMap.BilinForm.mem_orthogonal_iff.mp (f.span_le_orthogonal_range hs) _
        (LinearMap.mem_range_self _ u')
      simp only [Isometry.coe_toLinearMap] at hs' hx'
      rw [map_add, hs', zero_add, i.associated_apply] at hx'
      rw [LinearMap.zero_apply, associated_isSymm]
      exact hx'
    rw [hW.radical_eq_bot, Submodule.mem_bot] at hu
    simpa [hu] using hs
  · exact f.span_le_orthogonal_range

include f in
/-- **Dimension of a relevant pair.** Over an integral domain, a frame of codimension `2ℓ + 1`
has `dim V = dim W + 2ℓ + 1` when `V` has finite rank. -/
theorem finrank_eq [IsDomain R] (hM : Module.rank R M < Cardinal.aleph0) :
    finrank R M = finrank R W + 2 * ℓ + 1 := by
  rw [f.isometryEquivBesselSpace.toLinearEquiv.finrank_eq, ← f.finrank_besselSpace hM]
  ring

/-! ### Transport along isometries -/

/-- **Transport of frames.** Isometric equivalences `φ : W ≅ W'` and `ψ : V ≅ V'` with
`ψ ∘ i = i' ∘ φ` carry a frame of `i` to the frame of `i'` with vectors `ψ e±ᵢ` and `ψ w`. -/
def map (φ : QW.IsometryEquiv QW') (ψ : Q.IsometryEquiv Q') (hi : ∀ u, ψ (i u) = i' (φ u)) :
    OrthogonalRelevantFrame i' ℓ where
  toOrthogonalBesselDatum := f.toOrthogonalBesselDatum.map ψ.toIsometry
  injective := by
    have h : ⇑i' = ψ ∘ i ∘ φ.symm := funext fun u ↦ by simp [hi]
    rw [h]
    exact ψ.injective.comp (f.injective.comp φ.symm.injective)
  isUnit_apply_w := by simpa using f.isUnit_apply_w
  range_eq_besselSpace := by
    have h : i'.toLinearMap = (ψ.toLinearEquiv.toLinearMap ∘ₗ i.toLinearMap) ∘ₗ
        φ.symm.toLinearEquiv.toLinearMap := LinearMap.ext fun u ↦ by simp [hi]
    rw [OrthogonalBesselDatum.besselSpace_map_isometryEquiv, ← f.range_eq_besselSpace, h,
      LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _), LinearMap.range_comp]

@[simp]
theorem toOrthogonalBesselDatum_map (φ : QW.IsometryEquiv QW') (ψ : Q.IsometryEquiv Q')
    (hi : ∀ u, ψ (i u) = i' (φ u)) :
    (f.map φ ψ hi).toOrthogonalBesselDatum = f.toOrthogonalBesselDatum.map ψ.toIsometry :=
  (rfl)

/-- Transport along the identity isometries is the identity. -/
@[simp]
theorem map_refl :
    f.map (IsometryEquiv.refl QW) (IsometryEquiv.refl Q)
      (fun u ↦ by rw [IsometryEquiv.refl_apply, IsometryEquiv.refl_apply]) = f := by
  ext <;> simp

/-- Transport along a composite is the composite of the transports. -/
theorem map_map (φ : QW.IsometryEquiv QW') (ψ : Q.IsometryEquiv Q')
    (hi : ∀ u, ψ (i u) = i' (φ u)) (φ' : QW'.IsometryEquiv QW'') (ψ' : Q'.IsometryEquiv Q'')
    (hi' : ∀ u, ψ' (i' u) = i'' (φ' u)) :
    (f.map φ ψ hi).map φ' ψ' hi' =
      f.map (φ.trans φ') (ψ.trans ψ') fun u ↦ by simp [IsometryEquiv.trans_apply, hi, hi'] := by
  ext <;> simp [IsometryEquiv.trans_apply]

/-! ### Extension of scalars -/

section BaseChange

variable (A : Type*) [CommRing A] [Algebra R A] [Invertible (2 : A)] [FaithfulSMul R A]

/-- **Extension of scalars.** Extending scalars along a faithful algebra carries a frame of `i` to
a frame of the base change of `i`, with vectors `1 ⊗ₜ e±ᵢ` and `1 ⊗ₜ w`. -/
noncomputable def baseChange : OrthogonalRelevantFrame (i.baseChange A) ℓ where
  toOrthogonalBesselDatum := f.toOrthogonalBesselDatum.baseChange A
  injective := by
    -- `i` has a left inverse, the projection onto `i W` along the frame vectors followed by
    -- `i⁻¹`, and so has its base change.
    let p := LinearMap.linearProjOfIsCompl _ i.toLinearMap f.injective f.isCompl_span_range.symm
    have hp : p ∘ₗ i.toLinearMap = LinearMap.id :=
      LinearMap.ext (LinearMap.linearProjOfIsCompl_apply_left _ _ f.injective _)
    refine Function.LeftInverse.injective (g := p.baseChange A) fun x ↦ ?_
    have h := LinearMap.congr_fun (congrArg (LinearMap.baseChange A) hp) x
    rwa [LinearMap.baseChange_comp, LinearMap.baseChange_id, LinearMap.comp_apply,
      LinearMap.id_apply, ← Isometry.baseChange_toLinearMap, Isometry.coe_toLinearMap] at h
  isUnit_apply_w := by
    rw [OrthogonalBesselDatum.baseChange_w, QuadraticForm.baseChange_one_tmul]
    exact f.isUnit_apply_w.map (algebraMap R A)
  range_eq_besselSpace := by
    rw [Isometry.baseChange_toLinearMap, LinearMap.range_baseChange, f.range_eq_besselSpace,
      OrthogonalBesselDatum.besselSpace_baseChange _ _ f.isUnit_apply_w]

@[simp]
theorem toOrthogonalBesselDatum_baseChange :
    (f.baseChange A).toOrthogonalBesselDatum = f.toOrthogonalBesselDatum.baseChange A :=
  (rfl)

end BaseChange

end CommRing

/-! ### The complement and the embedding of special orthogonal groups -/

section Field

open RegularFormClass

variable {K : Type u} {W V W' V' : Type*} [Field K] [Invertible (2 : K)]
  [AddCommGroup W] [Module K W] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W'] [Module K W'] [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']
  {QW : QuadraticForm K W} {Q : QuadraticForm K V} {QW' : QuadraticForm K W'}
  {Q' : QuadraticForm K V'} {i : QW →qᵢ Q} {i' : QW' →qᵢ Q'} {ℓ : ℕ}
  (f : OrthogonalRelevantFrame i ℓ)

/-- **A frame forgets to a relevant pair.** In a regular space, the orthogonal complement of the
image of the smaller space is isometric to `ℓ ℍ ⊥ ⟨Q w⟩`, the orthogonal sum of `ℓ` hyperbolic
planes and the line of value `Q w`. -/
theorem formClass_restrict_orthogonal_range (hQ : Q.Nondegenerate) :
    formClass (Q.restrict (LinearMap.BilinForm.orthogonal Q.polarBilin
        (LinearMap.range i.toLinearMap)))
      (hQ.nondegenerate_restrict_orthogonal (f.nondegenerate_restrict_range hQ)) =
      ℓ • hyperbolicClass K +
        Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ Units.mk0 (Q f.w) f.apply_w_ne_zero⟩ := by
  -- The classes of `i W` and of the Bessel space agree, and both split off the class of `V`.
  have hB : formClass (Q.restrict (LinearMap.range i.toLinearMap))
      (f.nondegenerate_restrict_range hQ) = formClass (Q.restrict f.besselSpace)
        (f.nondegenerate_restrict_besselSpace hQ f.isUnit_apply_w.isRegular) :=
    (formClass_eq_iff _ _ _ _).mpr
      ⟨{ toLinearEquiv := LinearEquiv.ofEq _ _ f.range_eq_besselSpace, map_app' := fun _ ↦ rfl }⟩
  have h := Q.formClass_restrict_add_formClass_restrict_orthogonal hQ
    (f.nondegenerate_restrict_range hQ)
  rw [f.formClass_eq_nsmul_hyperbolicClass_add_formClass_restrict_middleSpace hQ,
    f.formClass_restrict_middleSpace hQ, hB, ← add_assoc, add_comm] at h
  exact add_right_cancel h

/-- **The stabilizer embedding of a framed pair.** The embedding `SO(W) → SO(V)` of a frame:
an element `g` acts as `i ∘ g ∘ i⁻¹` on `i W` and as the identity on `(i W)^⊥`, the span of the
frame vectors. It is injective (`specialOrthogonalEmbedding_injective`) with image the Bessel
subgroup of the frame (`range_specialOrthogonalEmbedding`). -/
noncomputable def specialOrthogonalEmbedding :
    specialOrthogonalGroup QW →* specialOrthogonalGroup Q :=
  f.besselSubgroup.subtype.comp
    (f.isometryEquivBesselSpace.specialOrthogonalGroupCongr.trans f.besselSubgroupEquiv).toMonoidHom

/-- The embedding extends `g` along `i`. -/
@[simp]
theorem specialOrthogonalEmbedding_apply_apply (g : specialOrthogonalGroup QW) (u : W) :
    (f.specialOrthogonalEmbedding g : V ≃ₗ[K] V) (i u) = i ((g : W ≃ₗ[K] W) u) := by
  have h := f.besselSubgroupEquiv_apply_coe
    (f.isometryEquivBesselSpace.specialOrthogonalGroupCongr g) (f.isometryEquivBesselSpace u)
  simpa [specialOrthogonalEmbedding] using h

/-- The image of the embedding lies in the Bessel subgroup: it fixes every `e±ᵢ` and `w`. -/
theorem specialOrthogonalEmbedding_mem_besselSubgroup (g : specialOrthogonalGroup QW) :
    f.specialOrthogonalEmbedding g ∈ f.besselSubgroup :=
  (f.besselSubgroupEquiv (f.isometryEquivBesselSpace.specialOrthogonalGroupCongr g)).property

/-- The embedding `SO(W) → SO(V)` of a frame is injective. -/
theorem specialOrthogonalEmbedding_injective : Function.Injective f.specialOrthogonalEmbedding :=
  Subtype.val_injective.comp (MulEquiv.injective _)

/-- **The Bessel subgroup of a framed pair is `SO(W)`.** The image of the embedding is the
Bessel subgroup of the frame, the special orthogonal transformations fixing every `e±ᵢ` and `w`. -/
theorem range_specialOrthogonalEmbedding :
    f.specialOrthogonalEmbedding.range = f.besselSubgroup := by
  rw [specialOrthogonalEmbedding, MonoidHom.range_comp, MonoidHom.range_eq_top.mpr
    (MulEquiv.surjective _), Subgroup.map_top, Subgroup.range_subtype]

/-- An element of `SO(V)` is the image of `h ∈ SO(W)` under the embedding exactly when it extends
`h` along `i` and lies in the Bessel subgroup. -/
theorem eq_specialOrthogonalEmbedding_iff {g : specialOrthogonalGroup Q}
    {h : specialOrthogonalGroup QW} :
    g = f.specialOrthogonalEmbedding h ↔
      (∀ u, (g : V ≃ₗ[K] V) (i u) = i ((h : W ≃ₗ[K] W) u)) ∧ g ∈ f.besselSubgroup := by
  refine ⟨?_, fun ⟨hi, hg⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨f.specialOrthogonalEmbedding_apply_apply h,
      f.specialOrthogonalEmbedding_mem_besselSubgroup h⟩
  -- Both sides agree on `i W` and fix the span of the frame vectors, which together span `V`.
  refine Subtype.ext (LinearEquiv.toLinearMap_injective ?_)
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨s, hs, _, ⟨u, rfl⟩, rfl⟩ :=
    Submodule.mem_sup.mp (f.isCompl_span_range.sup_eq_top ▸ Submodule.mem_top (x := x))
  simp only [LinearEquiv.coe_toLinearMap, map_add, Isometry.coe_toLinearMap,
    f.apply_eq_self_of_mem_besselSubgroup hg hs, f.apply_eq_self_of_mem_besselSubgroup
      (f.specialOrthogonalEmbedding_mem_besselSubgroup h) hs, hi,
    f.specialOrthogonalEmbedding_apply_apply]

/-- **Transport of the stabilizer embedding.** Isometries `φ : W ≅ W'` and `ψ : V ≅ V'`
intertwining the embeddings intertwine the embeddings `SO(W) → SO(V)` and `SO(W') → SO(V')` of a
frame and of its transport. -/
theorem specialOrthogonalEmbedding_map (φ : QW.IsometryEquiv QW') (ψ : Q.IsometryEquiv Q')
    (hi : ∀ u, ψ (i u) = i' (φ u)) (g : specialOrthogonalGroup QW) :
    (f.map φ ψ hi).specialOrthogonalEmbedding (φ.specialOrthogonalGroupCongr g) =
      ψ.specialOrthogonalGroupCongr (f.specialOrthogonalEmbedding g) := by
  have hi' (u : W') : i' u = ψ (i (φ.symm u)) := by rw [hi, IsometryEquiv.apply_symm_apply]
  refine ((f.map φ ψ hi).eq_specialOrthogonalEmbedding_iff.mpr ⟨fun u ↦ ?_, ?_⟩).symm
  · simp [hi']
  · rw [toOrthogonalBesselDatum_map,
      OrthogonalBesselDatum.besselSubgroup_map_isometryEquiv]
    exact Subgroup.mem_map_of_mem _ (f.specialOrthogonalEmbedding_mem_besselSubgroup g)

end Field

end OrthogonalRelevantFrame

end TauCeti
