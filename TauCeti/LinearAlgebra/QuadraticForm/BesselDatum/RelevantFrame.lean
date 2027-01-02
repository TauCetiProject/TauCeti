/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.BesselDatum
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.QuadraticForm.Isometry
import TauCeti.LinearAlgebra.TensorProduct.Range

/-!
# Frames of orthogonal relevant pairs

Let `Q_W` and `Q` be quadratic forms on `W` and `V` over a ring in which `2` is invertible, and
write `B = QuadraticMap.associated Q`. An injective isometry `i : W → V` makes `(W, V)` an
*orthogonal relevant pair of codimension `2ℓ + 1`* when the orthogonal complement of `i W` is
isometric to `H^ℓ ⊥ ⟨a⟩`, the orthogonal sum of `ℓ` hyperbolic planes and an anisotropic line.
This is the configuration of the restriction problem for `SO(W) ⊂ SO(V)` of Gan, Gross and Prasad,
and of the Bessel coefficients of automorphic forms on `SO(V)` that Jiang and Zhang attach to `W`.

A *frame* of such a pair chooses the complement explicitly: vectors `e₁, …, e_ℓ`, `e₋₁, …, e₋ℓ`
with `B eᵢ eₖ = B e₋ᵢ e₋ₖ = 0` and `B eᵢ e₋ₖ = δᵢₖ`, and a vector `w` orthogonal to every `e±ᵢ`
with `Q w` a unit, such that all these vectors are orthogonal to `i W` and together with `i W`
span `V`. Equivalently, it is an orthogonal Bessel datum of index `ℓ`
(`TauCeti.OrthogonalBesselDatum`) with `Q w` a unit whose Bessel space `V_ℓ ∩ w^⊥` is the image of
`i`; this is how a frame is defined here. The isotropic flag, the Bessel unipotent subgroup and the
Bessel character of the datum are then those of the framed pair, and its Bessel subgroup is
`SO(W)`, embedded in `SO(V)` by extension by the identity of the span of the frame vectors
(`TauCeti.OrthogonalRelevantFrame.specialOrthogonalEmbedding`). This span is `(i W)^⊥` when `Q_W`
is regular (`TauCeti.OrthogonalRelevantFrame.orthogonal_range_eq_span`).

This is the orthogonal counterpart of `TauCeti.SignedHermitianSpace.RelevantFrame`
(`TauCeti/LinearAlgebra/SesquilinearForm/SignedHermitianSpace/RelevantPair/Basic.lean`), whose
design and transport API it follows.

## Main definitions

* `TauCeti.OrthogonalRelevantFrame i ℓ`: a frame of the relevant pair given by the isometry `i`,
  of codimension `2ℓ + 1`.
* `TauCeti.OrthogonalRelevantFrame.ofBesselDatum`: the frame given by a Bessel datum with `Q w` a
  unit and an injective isometry onto a complement of its vectors inside the Bessel space;
  `TauCeti.OrthogonalBesselDatum.toRelevantFrame` is the frame of the inclusion of the Bessel
  space.
* `TauCeti.OrthogonalRelevantFrame.isometryEquivBesselSpace`: `i` identifies `W` with the Bessel
  space of the frame.
* `TauCeti.OrthogonalRelevantFrame.map`: transport of frames along isometric equivalences
  intertwining the embeddings.
* `TauCeti.OrthogonalRelevantFrame.baseChange`: extension of scalars.
* `TauCeti.OrthogonalRelevantFrame.extend`: the isometry `V → V'` extending an isometry
  `j : W → V'` along `i` that carries the frame vectors to the vectors of a Bessel datum on `V'`
  with the same value of `Q w` whose Bessel space contains `j W`.
* `TauCeti.OrthogonalRelevantFrame.specialOrthogonalEmbedding`: when `W` is free of finite rank,
  the embedding `SO(W) → SO(V)` extending each element by the identity of the span of the frame
  vectors.

## Main statements

* `TauCeti.OrthogonalRelevantFrame.orthogonal_range_eq_span`: when `Q_W` is regular, the
  orthogonal complement of `i W` is the span of the frame vectors `e±ᵢ` and `w`.
* `TauCeti.OrthogonalRelevantFrame.formClass_restrict_orthogonal_range`: over a field, in a regular
  space, the orthogonal complement of `i W` has the isometry class `ℓ ℍ ⊥ ⟨Q w⟩`, so a frame
  forgets to a relevant pair.
* `TauCeti.OrthogonalRelevantFrame.finrank_eq`: `dim V = dim W + 2ℓ + 1`.
* `TauCeti.OrthogonalRelevantFrame.nondegenerate`: `Q_W` is regular when `Q` is.
* `TauCeti.OrthogonalRelevantFrame.linearMap_ext`: linear maps out of `V` agreeing on `i W` and
  on the frame vectors agree.
* `TauCeti.OrthogonalRelevantFrame.range_extend`,
  `TauCeti.OrthogonalRelevantFrame.extend_injective`: the image of the extension is spanned by
  the vectors of the datum and `j W`, and the extension is injective when `j` is.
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

/-- The Bessel space of a frame is free when the smaller space is. -/
instance [Module.Free R W] : Module.Free R f.besselSpace :=
  Module.Free.of_equiv f.isometryEquivBesselSpace.toLinearEquiv

/-- The Bessel space of a frame is finite when the smaller space is. -/
instance [Module.Finite R W] : Module.Finite R f.besselSpace :=
  Module.Finite.equiv f.isometryEquivBesselSpace.toLinearEquiv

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
  -- `i W` is regular, so it meets its orthogonal complement trivially.
  have h : (Q.restrict (LinearMap.range i.toLinearMap)).Nondegenerate :=
    f.range_eq_besselSpace ▸ (IsometryEquiv.nondegenerate_iff f.isometryEquivBesselSpace).mp hW
  rw [← nondegenerate_associated_iff] at h
  -- `associated (Q.restrict U)` is definitionally `(associated Q).restrict U`.
  have hd := (LinearMap.BilinForm.restrict_nondegenerate_iff_disjoint_orthogonal
    (QuadraticForm.associated_isSymm R Q).isRefl).mp h
  refine (eq_of_le_of_inf_le_of_le_sup (z := LinearMap.range i.toLinearMap)
    f.span_le_orthogonal_range (hd.symm.le_bot.trans bot_le) ?_).symm
  rw [f.isCompl_span_range.sup_eq_top]
  exact le_top

include f in
/-- **Dimension of a relevant pair.** Over an integral domain, a frame of codimension `2ℓ + 1`
has `dim V = dim W + 2ℓ + 1` when `V` has finite rank. -/
theorem finrank_eq [IsDomain R] (hM : Module.rank R M < Cardinal.aleph0) :
    finrank R M = finrank R W + 2 * ℓ + 1 := by
  rw [f.isometryEquivBesselSpace.toLinearEquiv.finrank_eq, ← f.finrank_besselSpace hM]
  ring

/-! ### Constructing frames -/

/-- **Frames from Bessel data.** A Bessel datum `D` of index `ℓ` with `Q w` a unit is a frame of
an injective isometry `i` whose image lies in the Bessel space of `D` (that is, is orthogonal to
the `e±ᵢ` and `w`) and together with the `e±ᵢ` and `w` spans `V`. -/
def ofBesselDatum (D : OrthogonalBesselDatum Q ℓ) (hw : IsUnit (Q D.w))
    (hi : Function.Injective i) (hle : LinearMap.range i.toLinearMap ≤ D.besselSpace)
    (hsup : Submodule.span R (Set.range D.e ∪ Set.range D.f ∪ {D.w}) ⊔
      LinearMap.range i.toLinearMap = ⊤) :
    OrthogonalRelevantFrame i ℓ where
  toOrthogonalBesselDatum := D
  injective := hi
  isUnit_apply_w := hw
  -- The Bessel space is a complement of the span of the `e±ᵢ` and `w` containing `i W`.
  range_eq_besselSpace := by
    have hc := D.isCompl_span_besselSpace hw
    refine eq_of_le_of_inf_le_of_sup_le
      (z := Submodule.span R (Set.range D.e ∪ Set.range D.f ∪ {D.w})) hle ?_ ?_
    · rw [hc.symm.inf_eq_bot]
      exact bot_le
    · rw [hc.symm.sup_eq_top, sup_comm, hsup]

@[simp]
theorem toOrthogonalBesselDatum_ofBesselDatum (D : OrthogonalBesselDatum Q ℓ)
    (hw : IsUnit (Q D.w)) (hi : Function.Injective i)
    (hle : LinearMap.range i.toLinearMap ≤ D.besselSpace)
    (hsup : Submodule.span R (Set.range D.e ∪ Set.range D.f ∪ {D.w}) ⊔
      LinearMap.range i.toLinearMap = ⊤) :
    (ofBesselDatum D hw hi hle hsup).toOrthogonalBesselDatum = D :=
  (rfl)

/-- **The frame of a Bessel datum.** A Bessel datum `D` with `Q w` a unit is a frame of the
inclusion of its Bessel space `V_ℓ ∩ w^⊥`. -/
def _root_.TauCeti.OrthogonalBesselDatum.toRelevantFrame (D : OrthogonalBesselDatum Q ℓ)
    (hw : IsUnit (Q D.w)) : OrthogonalRelevantFrame (Q.subtypeIsometry D.besselSpace) ℓ where
  toOrthogonalBesselDatum := D
  injective := Q.subtypeIsometry_injective D.besselSpace
  isUnit_apply_w := hw
  range_eq_besselSpace := by rw [subtypeIsometry_toLinearMap, Submodule.range_subtype]

@[simp]
theorem _root_.TauCeti.OrthogonalBesselDatum.toOrthogonalBesselDatum_toRelevantFrame
    (D : OrthogonalBesselDatum Q ℓ) (hw : IsUnit (Q D.w)) :
    (D.toRelevantFrame hw).toOrthogonalBesselDatum = D :=
  (rfl)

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

/-! ### Extending isometries along frames -/

section Extend

/-- Linear maps out of the larger space of a frame agree as soon as they agree on the image of the
smaller space and on the frame vectors `e±ᵢ` and `w`, since these span `V`. -/
theorem linearMap_ext {N : Type*} [AddCommGroup N] [Module R N] {g g' : M →ₗ[R] N}
    (he : ∀ k, g (f.e k) = g' (f.e k)) (hf : ∀ k, g (f.f k) = g' (f.f k)) (hw : g f.w = g' f.w)
    (hi : ∀ u, g (i u) = g' (i u)) : g = g' := by
  refine LinearMap.ext_on (s := Set.range f.e ∪ Set.range f.f ∪ {f.w} ∪ Set.range i) ?_ ?_
  · refine top_unique (f.isCompl_span_range.sup_eq_top ▸
      sup_le (Submodule.span_mono Set.subset_union_left) ?_)
    rintro _ ⟨u, rfl⟩
    exact Submodule.subset_span (Or.inr ⟨u, rfl⟩)
  · rintro _ (((⟨k, rfl⟩ | ⟨k, rfl⟩) | rfl) | ⟨u, rfl⟩)
    exacts [he k, hf k, hw, hi u]

variable (D : OrthogonalBesselDatum Q' ℓ) (j : QW →qᵢ Q')

/-- The linear map underlying `OrthogonalRelevantFrame.extend`: the coordinates of `x` along the
frame vectors, `B(e₋ₖ, x)`, `B(eₖ, x)` and `B(w, x) / Q w`, become the coefficients of the vectors
of `D`, and the component of `x` in `i W` is carried along `j ∘ i⁻¹`. -/
private noncomputable def extendAux : M →ₗ[R] M' :=
  ∑ k, (associated Q (f.f k)).smulRight (D.e k) + ∑ k, (associated Q (f.e k)).smulRight (D.f k) +
    ((↑f.isUnit_apply_w.unit⁻¹ : R) • associated Q f.w).smulRight D.w +
    j.toLinearMap ∘ₗ LinearMap.linearProjOfIsCompl _ i.toLinearMap f.injective
      f.isCompl_span_range.symm

private theorem extendAux_apply_of_mem_span {x : M}
    (hx : x ∈ Submodule.span R (Set.range f.e ∪ Set.range f.f ∪ {f.w})) :
    f.extendAux D j x = ∑ k, associated Q (f.f k) x • D.e k +
      ∑ k, associated Q (f.e k) x • D.f k +
        ((↑f.isUnit_apply_w.unit⁻¹ : R) * associated Q f.w x) • D.w := by
  have h0 : LinearMap.linearProjOfIsCompl _ i.toLinearMap f.injective
      f.isCompl_span_range.symm x = 0 :=
    LinearMap.linearProjOfIsCompl_apply_right' _ _ _ _ _ hx
  rw [extendAux]
  simp only [LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply, h0, map_zero, add_zero]
  simp

private theorem extendAux_apply_e (k : Fin ℓ) : f.extendAux D j (f.e k) = D.e k := by
  rw [f.extendAux_apply_of_mem_span D j
    (Submodule.subset_span (Or.inl (Or.inl (Set.mem_range_self k))))]
  simp [Finset.sum_ite_eq']

private theorem extendAux_apply_f (k : Fin ℓ) : f.extendAux D j (f.f k) = D.f k := by
  rw [f.extendAux_apply_of_mem_span D j
    (Submodule.subset_span (Or.inl (Or.inr (Set.mem_range_self k))))]
  simp

private theorem extendAux_apply_w : f.extendAux D j f.w = D.w := by
  rw [f.extendAux_apply_of_mem_span D j (Submodule.subset_span (Or.inr (Set.mem_singleton _)))]
  simp [associated_eq_self_apply]

private theorem extendAux_apply_apply (u : W) : f.extendAux D j (i u) = j u := by
  have hp := LinearMap.linearProjOfIsCompl_apply_left _ i.toLinearMap f.injective
    f.isCompl_span_range.symm u
  rw [Isometry.coe_toLinearMap] at hp
  rw [extendAux]
  simp only [LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply, hp]
  simp

variable {D j}

/-- **Extending an isometry along a frame.** Let `D` be a Bessel datum of index `ℓ` for `Q'` with
`Q' w = Q w`, and `j : W → V'` an isometry whose image lies in the Bessel space of `D`. Then the
linear map sending `i u` to `j u` and the frame vectors `e±ₖ`, `w` to the vectors `e±ₖ`, `w` of
`D` is an isometry `V → V'`. -/
noncomputable def extend (hj : LinearMap.range j.toLinearMap ≤ D.besselSpace)
    (hw : Q' D.w = Q f.w) : Q →qᵢ Q' where
  toLinearMap := f.extendAux D j
  map_app' := by
    -- The two bilinear forms agree on the spanning family of frame vectors and `i W`.
    have hj' (u : W) : j u ∈ D.besselSpace := hj (LinearMap.mem_range_self _ u)
    have hje (k : Fin ℓ) (u : W) : associated Q' (D.e k) (j u) = 0 :=
      (D.mem_middleSpace_iff.mp (D.mem_besselSpace_iff.mp (hj' u)).1).1 k
    have hjf (k : Fin ℓ) (u : W) : associated Q' (D.f k) (j u) = 0 :=
      (D.mem_middleSpace_iff.mp (D.mem_besselSpace_iff.mp (hj' u)).1).2 k
    have hjw (u : W) : associated Q' D.w (j u) = 0 := (D.mem_besselSpace_iff.mp (hj' u)).2
    have hej (u : W) (k : Fin ℓ) : associated Q' (j u) (D.e k) = 0 := by
      rw [QuadraticMap.associated_isSymm, hje]
    have hfj (u : W) (k : Fin ℓ) : associated Q' (j u) (D.f k) = 0 := by
      rw [QuadraticMap.associated_isSymm, hjf]
    have hwj (u : W) : associated Q' (j u) D.w = 0 := by
      rw [QuadraticMap.associated_isSymm, hjw]
    have hB : (associated Q').compl₁₂ (f.extendAux D j) (f.extendAux D j) = associated Q := by
      refine f.linearMap_ext ?_ ?_ ?_ ?_ <;> (try intro) <;>
        refine f.linearMap_ext ?_ ?_ ?_ ?_ <;> (try intro) <;>
        simp [extendAux_apply_e, extendAux_apply_f, extendAux_apply_w, extendAux_apply_apply,
          associated_eq_self_apply, hw, hje, hjf, hjw, hej, hfj, hwj]
    intro x
    have hx := LinearMap.congr_fun₂ hB x x
    rw [LinearMap.compl₁₂_apply, associated_eq_self_apply, associated_eq_self_apply] at hx
    exact hx

variable (hj : LinearMap.range j.toLinearMap ≤ D.besselSpace) (hw : Q' D.w = Q f.w)

/-- The extension carries `i` to `j`. -/
@[simp]
theorem extend_apply_apply (u : W) : f.extend hj hw (i u) = j u :=
  f.extendAux_apply_apply D j u

@[simp]
theorem extend_apply_e (k : Fin ℓ) : f.extend hj hw (f.e k) = D.e k :=
  f.extendAux_apply_e D j k

@[simp]
theorem extend_apply_f (k : Fin ℓ) : f.extend hj hw (f.f k) = D.f k :=
  f.extendAux_apply_f D j k

@[simp]
theorem extend_apply_w : f.extend hj hw f.w = D.w :=
  f.extendAux_apply_w D j

/-- The extension is the only linear map sending `i u` to `j u` and the frame vectors to the
vectors of `D`. -/
theorem toLinearMap_extend_eq {g : M →ₗ[R] M'} (he : ∀ k, g (f.e k) = D.e k)
    (hf : ∀ k, g (f.f k) = D.f k) (hw' : g f.w = D.w) (hi : ∀ u, g (i u) = j u) :
    (f.extend hj hw).toLinearMap = g :=
  f.linearMap_ext (by simp [he]) (by simp [hf]) (by simp [hw']) (by simp [hi])

/-- The image of the extension is spanned by the vectors of `D` and the image of `j`. -/
theorem range_extend : LinearMap.range (f.extend hj hw).toLinearMap =
    Submodule.span R (Set.range D.e ∪ Set.range D.f ∪ {D.w}) ⊔ LinearMap.range j.toLinearMap := by
  have hS : f.extend hj hw '' (Set.range f.e ∪ Set.range f.f ∪ {f.w}) =
      Set.range D.e ∪ Set.range D.f ∪ {D.w} := by
    simp [Set.image_union, ← Set.range_comp, Function.comp_def]
  have hi : (f.extend hj hw).toLinearMap ∘ₗ i.toLinearMap = j.toLinearMap :=
    LinearMap.ext fun u ↦ by simp
  rw [LinearMap.range_eq_map, ← f.isCompl_span_range.sup_eq_top, Submodule.map_sup,
    Submodule.map_span, ← LinearMap.range_comp, hi, Isometry.coe_toLinearMap, hS]

/-- The extension is injective when `j` is. -/
theorem extend_injective (hj' : Function.Injective j) : Function.Injective (f.extend hj hw) := by
  refine (injective_iff_map_eq_zero (f.extend hj hw).toLinearMap).mpr fun x hx ↦ ?_
  -- The coordinates of `x` along the frame vectors are those of `0` along the vectors of `D`, so
  -- `x` lies in the Bessel space `i W`.
  have hpair (y : M) : associated Q y x = 0 := by
    rw [← (f.extend hj hw).associated_apply, ← Isometry.coe_toLinearMap, hx, map_zero]
  have hx' : x ∈ f.besselSpace :=
    f.mem_besselSpace_iff.mpr ⟨f.mem_middleSpace_iff.mpr ⟨fun _ ↦ hpair _, fun _ ↦ hpair _⟩,
      hpair _⟩
  obtain ⟨u, rfl⟩ := f.range_eq_besselSpace ▸ hx'
  simp only [Isometry.coe_toLinearMap, extend_apply_apply] at hx
  rw [hj' (hx.trans (map_zero j).symm), map_zero]

end Extend

/-! ### Extension of scalars -/

section BaseChange

variable (A : Type*) [CommRing A] [Algebra R A] [Invertible (2 : A)] [Nontrivial A]

/-- **Extension of scalars.** Extending scalars to a nontrivial algebra, for instance to a residue
field, carries a frame of `i` to a frame of the base change of `i`, with vectors `1 ⊗ₜ e±ᵢ` and
`1 ⊗ₜ w`. -/
noncomputable def baseChange : OrthogonalRelevantFrame (i.baseChange A) ℓ where
  toOrthogonalBesselDatum := f.toOrthogonalBesselDatum.baseChange A
    (f.isUnit_apply_w.map (algebraMap R A)).ne_zero
  injective := by
    -- The range of `i` has a complement, the span of the frame vectors.
    rw [← Isometry.coe_toLinearMap, Isometry.baseChange_toLinearMap]
    exact i.toLinearMap.baseChange_injective_of_isComplemented f.injective
      ⟨_, f.isCompl_span_range.symm⟩
  isUnit_apply_w := by
    rw [OrthogonalBesselDatum.baseChange_w, QuadraticForm.baseChange_one_tmul]
    exact f.isUnit_apply_w.map (algebraMap R A)
  range_eq_besselSpace := by
    rw [Isometry.baseChange_toLinearMap, LinearMap.range_baseChange, f.range_eq_besselSpace,
      OrthogonalBesselDatum.besselSpace_baseChange _ _ _ f.isUnit_apply_w]

@[simp]
theorem toOrthogonalBesselDatum_baseChange :
    (f.baseChange A).toOrthogonalBesselDatum = f.toOrthogonalBesselDatum.baseChange A
      (f.isUnit_apply_w.map (algebraMap R A)).ne_zero :=
  (rfl)

end BaseChange

/-! ### The embedding of special orthogonal groups -/

section Embedding

variable [Module.Free R W] [Module.Finite R W] [Module.Free R W'] [Module.Finite R W']

/-- **The stabilizer embedding of a framed pair.** The embedding `SO(W) → SO(V)` of a frame, for
`W` free of finite rank: an element `g` acts as `i ∘ g ∘ i⁻¹` on `i W` and as the identity on the
span of the frame vectors `e±ᵢ` and `w`, which is `(i W)^⊥` when `Q_W` is regular
(`specialOrthogonalEmbedding_apply_of_mem_orthogonal`). It is injective
(`specialOrthogonalEmbedding_injective`) with image the Bessel subgroup of the frame
(`range_specialOrthogonalEmbedding`). -/
noncomputable def specialOrthogonalEmbedding :
    specialOrthogonalGroup QW →* specialOrthogonalGroup Q :=
  f.besselSubgroup.subtype.comp
    (f.isometryEquivBesselSpace.specialOrthogonalGroupCongr.trans
      (f.besselSubgroupEquiv f.isUnit_apply_w)).toMonoidHom

/-- The embedding extends `g` along `i`. -/
@[simp]
theorem specialOrthogonalEmbedding_apply_apply (g : specialOrthogonalGroup QW) (u : W) :
    (f.specialOrthogonalEmbedding g : M ≃ₗ[R] M) (i u) = i ((g : W ≃ₗ[R] W) u) := by
  have h := f.besselSubgroupEquiv_apply_coe f.isUnit_apply_w
    (f.isometryEquivBesselSpace.specialOrthogonalGroupCongr g) (f.isometryEquivBesselSpace u)
  simpa [specialOrthogonalEmbedding] using h

/-- The image of the embedding lies in the Bessel subgroup: it fixes every `e±ᵢ` and `w`. -/
theorem specialOrthogonalEmbedding_mem_besselSubgroup (g : specialOrthogonalGroup QW) :
    f.specialOrthogonalEmbedding g ∈ f.besselSubgroup :=
  (f.besselSubgroupEquiv f.isUnit_apply_w
    (f.isometryEquivBesselSpace.specialOrthogonalGroupCongr g)).property

/-- The embedding is the identity on the span of the frame vectors `e±ᵢ` and `w`. -/
theorem specialOrthogonalEmbedding_apply_of_mem_span (g : specialOrthogonalGroup QW) {x : M}
    (hx : x ∈ Submodule.span R (Set.range f.e ∪ Set.range f.f ∪ {f.w})) :
    (f.specialOrthogonalEmbedding g : M ≃ₗ[R] M) x = x :=
  f.apply_eq_self_of_mem_besselSubgroup (f.specialOrthogonalEmbedding_mem_besselSubgroup g) hx

@[simp]
theorem specialOrthogonalEmbedding_apply_e (g : specialOrthogonalGroup QW) (k : Fin ℓ) :
    (f.specialOrthogonalEmbedding g : M ≃ₗ[R] M) (f.e k) = f.e k :=
  f.specialOrthogonalEmbedding_apply_of_mem_span g
    (Submodule.subset_span (Or.inl (Or.inl (Set.mem_range_self k))))

@[simp]
theorem specialOrthogonalEmbedding_apply_f (g : specialOrthogonalGroup QW) (k : Fin ℓ) :
    (f.specialOrthogonalEmbedding g : M ≃ₗ[R] M) (f.f k) = f.f k :=
  f.specialOrthogonalEmbedding_apply_of_mem_span g
    (Submodule.subset_span (Or.inl (Or.inr (Set.mem_range_self k))))

@[simp]
theorem specialOrthogonalEmbedding_apply_w (g : specialOrthogonalGroup QW) :
    (f.specialOrthogonalEmbedding g : M ≃ₗ[R] M) f.w = f.w :=
  f.specialOrthogonalEmbedding_apply_of_mem_span g
    (Submodule.subset_span (Or.inr (Set.mem_singleton _)))

/-- When the smaller space is regular, the embedding is the identity on the orthogonal complement
`(i W)^⊥` of its image. -/
theorem specialOrthogonalEmbedding_apply_of_mem_orthogonal (hW : QW.Nondegenerate)
    (g : specialOrthogonalGroup QW) {x : M}
    (hx : x ∈ LinearMap.BilinForm.orthogonal (associated Q) (LinearMap.range i.toLinearMap)) :
    (f.specialOrthogonalEmbedding g : M ≃ₗ[R] M) x = x :=
  f.specialOrthogonalEmbedding_apply_of_mem_span g (f.orthogonal_range_eq_span hW ▸ hx)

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
      (∀ u, (g : M ≃ₗ[R] M) (i u) = i ((h : W ≃ₗ[R] W) u)) ∧ g ∈ f.besselSubgroup := by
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
    f.apply_eq_self_of_mem_besselSubgroup hg hs,
    f.specialOrthogonalEmbedding_apply_of_mem_span h hs, hi,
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

end Embedding

end CommRing

/-! ### The complement over a field -/

section Field

open RegularFormClass

variable {K : Type u} {W V : Type*} [Field K] [Invertible (2 : K)]
  [AddCommGroup W] [Module K W] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {QW : QuadraticForm K W} {Q : QuadraticForm K V} {i : QW →qᵢ Q} {ℓ : ℕ}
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

end Field

end OrthogonalRelevantFrame

end TauCeti
