/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.SubspaceMean
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ThetaFunctional

/-!
# Constant terms along the coordinates of positive degree

Let `V = (J, x)` be a hermitian space over a CM field `E` with an adelic frame of signs `s` on
`ι`, and `deg : ι → ℤ` a degree with `J r r' = 0` when `deg r + deg r' > 0`, as when `J` pairs a
coordinate of degree `n` only with coordinates of degree `-n`. Then the subspace `Z₊` of vectors
supported on the coordinates of positive degree is isotropic. For a bounded form `θ` on `𝒮(V)`
invariant under the rational vectors `x⁻¹ E^ι` and a finite measure `ν` on `Z₊(𝔸) / Z₊(E)`, the
*constant term* of `f` at an adelic vector `w` (in frame coordinates) is the mean, for `ν`, over
classes `v` in `Z₊(𝔸) / Z₊(E)` (via representatives) of `θ (ϱ (x⁻¹ v) ϱ (x⁻¹ w) f)`.

## Main definitions

* `TauCeti.posDegreeSubspace`: the vectors of `E^ι` vanishing on the coordinates of degree `≤ 0`.
* `TauCeti.FramedHermitianSpace.constTerm`: the constant term of `f` at `w`.

## Main results

* `TauCeti.FramedHermitianSpace.gramForm_eq_zero_of_mem_posDegreeSubspace`: `Z₊` is isotropic.
* `TauCeti.FramedHermitianSpace.adelicHeisenbergDatum_posDegree_rationalVectors_eq_one`: the
  adelic datum pairs `Z₊(𝔸)` trivially with the rational vectors of degree `≥ 0`.
* `TauCeti.FramedHermitianSpace.constTerm_eq_integral`: the constant term as a mean.
* `TauCeti.FramedHermitianSpace.constTerm_algebraMap_comp_congr`: at rational vectors `w`, `w'`
  agreeing on the coordinates of negative degree, the constant terms agree.
* `TauCeti.FramedHermitianSpace.constTerm_eq_adelicHeisenbergDatum_mul`: if `w`, `w'` agree in
  degree `≤ 0`, the constant term at `w'` is `β_s (x⁻¹ w, x⁻¹ w')` times that at `w`.

## References

Adapted from `New.Grading.constTerm`, `New.Grading.constTerm_congr_rat` and
`New.Grading.constTerm_eq_homBicharacter_mul` in `grh/src/Lib/Weil/Periods/ConstantTerm.lean` of
grh-lean (https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/Periods/ConstantTerm.lean,
Apache 2.0, Copyright 2026 Anthropic, PBC). There the space is a space of homomorphisms of graded
spaces and `θ` is evaluation at `0`; here the space, the degree and the invariant form `θ` are
arbitrary, subject to the degree condition on `J`.
-/

public section
noncomputable section

open Matrix MeasureTheory NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] {ι : Type*} {deg : ι → ℤ}

variable (E) in
/-- The subspace `Z₊` of `E^ι` of the vectors vanishing on the coordinates of degree `≤ 0`. -/
def posDegreeSubspace (deg : ι → ℤ) : Submodule E (ι → E) :=
  Submodule.pi {r | deg r ≤ 0} fun _ ↦ ⊥

omit [NumberField E] in
/-- A vector lies in `Z₊` iff it vanishes on the coordinates of degree `≤ 0`. -/
@[simp] theorem mem_posDegreeSubspace {γ : ι → E} :
    γ ∈ posDegreeSubspace E deg ↔ ∀ r, deg r ≤ 0 → γ r = 0 := by
  simp [posDegreeSubspace, Submodule.mem_pi]

/-- An adelic vector lies in `Z₊(𝔸)` iff it vanishes on the coordinates of degree `≤ 0`. -/
theorem mem_adelicPoints_posDegreeSubspace [Finite ι] {a : ι → 𝔸[E]} :
    a ∈ (posDegreeSubspace E deg).adelicPoints ↔ ∀ r, deg r ≤ 0 → a r = 0 :=
  Submodule.mem_adelicPoints_pi_bot_iff

namespace FramedHermitianSpace
variable [IsCMField E] [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

/-- If `J r r' = 0` whenever `deg r + deg r' > 0`, then `Z₊` is isotropic for `J`. -/
theorem gramForm_eq_zero_of_mem_posDegreeSubspace
    (hdeg : ∀ r r', 0 < deg r + deg r' → V.gram r r' = 0) {γ η : ι → E}
    (hγ : γ ∈ posDegreeSubspace E deg) (hη : η ∈ posDegreeSubspace E deg) :
    V.gramForm γ η = 0 := by
  simp only [gramForm_apply, dotProduct, mulVec, Pi.star_apply]
  refine Finset.sum_eq_zero fun r _ ↦ (le_or_gt (deg r) 0).elim
    (fun hr ↦ by simp [mem_posDegreeSubspace.1 hγ r hr]) fun hr ↦ mul_eq_zero_of_right _ ?_
  refine Finset.sum_eq_zero fun r' _ ↦ (le_or_gt (deg r') 0).elim
    (fun hr' ↦ by simp [mem_posDegreeSubspace.1 hη r' hr']) fun hr' ↦ by simp [hdeg r r' (by omega)]

/-- If `J r r' = 0` whenever `deg r + deg r' > 0`, the adelic datum pairs an adelic point `a`
of `Z₊` trivially with a rational vector `δ` vanishing on the coordinates of negative degree. -/
theorem adelicHeisenbergDatum_posDegree_rationalVectors_eq_one
    (hdeg : ∀ r r', 0 < deg r + deg r' → V.gram r r' = 0) (t : E) (ht : t ∈ skewAdjoint E)
    {a : ι → 𝔸[E]} (ha : a ∈ (posDegreeSubspace E deg).adelicPoints) {δ : ι → E}
    (hδ : ∀ r, deg r < 0 → δ r = 0) :
    adelicHeisenbergDatum ι t ht s (V.frameCoords.symm a) (V.rationalVectors δ) = 1 := by
  rw [adelicHeisenbergDatum_rationalVectors, ContinuousAddEquiv.apply_symm_apply,
    Finset.sum_eq_zero, AddChar.map_zero_eq_one, Circle.coe_one]
  refine fun i _ ↦ (le_or_gt (deg i) 0).elim
    (fun hi ↦ by simp [mem_adelicPoints_posDegreeSubspace.1 ha i hi]) fun hi ↦ ?_
  have h : (star δ ᵥ* V.gram) i = 0 := Finset.sum_eq_zero fun k _ ↦ (lt_or_ge (deg k) 0).elim
    (fun hk ↦ by simp [hδ k hk]) fun hk ↦ by simp [hdeg k i (by omega)]
  simp [h]

variable {Φ : CMType E} (W : WeilData Φ) (hdeg : ∀ r r', 0 < deg r + deg r' → V.gram r r' = 0)
  {θ : W.spaceOfData s →L[ℂ] ℂ}
  (hθ : ∀ γ f, θ (W.dataHeisenbergRep s (V.rationalVectors γ) f) = θ f)
  [MeasurableSpace ((posDegreeSubspace E deg).adelicPoints ⧸
    (posDegreeSubspace E deg).rationalPoints)]
  [OpensMeasurableSpace ((posDegreeSubspace E deg).adelicPoints ⧸
    (posDegreeSubspace E deg).rationalPoints)]
  (ν : Measure ((posDegreeSubspace E deg).adelicPoints ⧸
    (posDegreeSubspace E deg).rationalPoints)) [IsFiniteMeasure ν]

/-- The **constant term** of `f ∈ 𝒮(V)` at an adelic vector `w`, given in frame coordinates,
along the coordinates of positive degree: the `ν`-mean of `θ (ϱ (x⁻¹ v) ϱ (x⁻¹ w) f)` over `v`. -/
def constTerm (f : W.spaceOfData s) (w : ι → 𝔸[E]) : ℂ :=
  V.subspaceMean W (fun _ hγ _ hη ↦ V.gramForm_eq_zero_of_mem_posDegreeSubspace hdeg hγ hη)
    (fun γ _ ↦ hθ γ) ν (W.dataHeisenbergRep s (V.frameCoords.symm w) f)

/-- The constant term at `w` is the subspace mean of `ϱ (x⁻¹ w) f`. -/
theorem constTerm_eq_subspaceMean (f : W.spaceOfData s) (w : ι → 𝔸[E]) :
    V.constTerm W hdeg hθ ν f w = V.subspaceMean W
      (fun _ hγ _ hη ↦ V.gramForm_eq_zero_of_mem_posDegreeSubspace hdeg hγ hη) (fun γ _ ↦ hθ γ)
      ν (W.dataHeisenbergRep s (V.frameCoords.symm w) f) := by
  rw [constTerm]

/-- The constant term is the `ν`-integral of `θ (ϱ (x⁻¹ v) ϱ (x⁻¹ w) f)`, `v` a representative. -/
theorem constTerm_eq_integral (f : W.spaceOfData s) (w : ι → 𝔸[E]) :
    V.constTerm W hdeg hθ ν f w =
      ∫ q, θ (W.dataHeisenbergRep s
        (V.frameCoords.symm (Quotient.out q : (posDegreeSubspace E deg).adelicPoints))
        (W.dataHeisenbergRep s (V.frameCoords.symm w) f)) ∂ν :=
  subspaceMean_apply ..

/-- **The constant term at a rational vector depends only on its entries of negative degree**:
the constant terms at `γ` and `γ'` agree if `γ` and `γ'` agree in negative degree. -/
theorem constTerm_algebraMap_comp_congr {γ γ' : ι → E} (h : ∀ r, deg r < 0 → γ r = γ' r)
    (f : W.spaceOfData s) :
    V.constTerm W hdeg hθ ν f (algebraMap E 𝔸[E] ∘ γ) =
      V.constTerm W hdeg hθ ν f (algebraMap E 𝔸[E] ∘ γ') := by
  simp only [constTerm_eq_integral, ← rationalVectors_eq_frameCoords_symm]
  congr 1 with q
  set β := adelicHeisenbergDatum ι (W.j / 2) W.half_j_mem_skewAdjoint s
  set ϱ := W.dataHeisenbergRep s
  set a : ι → 𝔸[E] := ((Quotient.out q : (posDegreeSubspace E deg).adelicPoints) : ι → 𝔸[E])
  -- `ϱ (x⁻¹ (γ - γ'))` commutes with `ϱ (x⁻¹ a)`, and `θ` absorbs it.
  have h₁ : β (V.frameCoords.symm a) (V.rationalVectors (γ - γ')) = 1 :=
    V.adelicHeisenbergDatum_posDegree_rationalVectors_eq_one hdeg _ _ (Quotient.out q).property
      fun r hr ↦ sub_eq_zero.2 (h r hr)
  have h₂ := β.apply_mul_apply_swap (V.frameCoords.symm a) (V.rationalVectors (γ - γ'))
  rw [h₁, one_mul] at h₂
  rw [← sub_add_cancel γ γ', map_add,
    ϱ.apply_add_of_apply_eq_one ((W.isSelfDualLattice_rationalVectors V).apply_eq_one _ _),
    ← ϱ.apply_add_of_apply_eq_one h₁, add_comm, ϱ.apply_add_of_apply_eq_one h₂, hθ]

/-- **The constant term under a change of degree `≥ 1`**: if `w` and `w'` agree in degree `≤ 0`,
the constant term at `w'` is `β_s (x⁻¹ w, x⁻¹ w')` times that at `w`, for `ν` right-invariant. -/
theorem constTerm_eq_adelicHeisenbergDatum_mul
    [MeasurableAdd ((posDegreeSubspace E deg).adelicPoints ⧸
      (posDegreeSubspace E deg).rationalPoints)] [ν.IsAddRightInvariant]
    {w w' : ι → 𝔸[E]} (h : ∀ r, deg r ≤ 0 → w r = w' r) (f : W.spaceOfData s) :
    V.constTerm W hdeg hθ ν f w' =
      adelicHeisenbergDatum ι (W.j / 2) W.half_j_mem_skewAdjoint s (V.frameCoords.symm w)
        (V.frameCoords.symm w') * V.constTerm W hdeg hθ ν f w := by
  have ha : w - w' ∈ (posDegreeSubspace E deg).adelicPoints :=
    mem_adelicPoints_posDegreeSubspace.2 fun r hr ↦ sub_eq_zero.2 (h r hr)
  -- The mean absorbs the shift by `w - w'`, and the phase `β (w - w', w')` is `β (w, w')`.
  have hβ : adelicHeisenbergDatum ι (W.j / 2) W.half_j_mem_skewAdjoint s
      (V.frameCoords.symm (w - w')) (V.frameCoords.symm w') = adelicHeisenbergDatum ι (W.j / 2)
        W.half_j_mem_skewAdjoint s (V.frameCoords.symm w) (V.frameCoords.symm w') := by
    rw [map_sub, HeisenbergDatum.map_sub_left, HeisenbergDatum.apply_self, mul_one]
  rw [constTerm_eq_subspaceMean, constTerm_eq_subspaceMean, ← V.subspaceMean_apply_dataHeisenbergRep
    W _ _ ν ha, (W.dataHeisenbergRep s).apply_apply, hβ, ← map_add, sub_add_cancel, map_smul,
    smul_eq_mul]

end FramedHermitianSpace

end TauCeti
