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
`ι`, and `deg : ι → ℤ` a degree with `J r r' = 0` unless `deg r = -deg r'` (on `Hom(S, T)` for
graded spaces, the degree of the entry `(b, a)` is `d b - grade a`). Then the subspace `Z₊` of
vectors supported on the coordinates of positive degree is isotropic. For a bounded form `θ` on
`𝒮(V)` invariant under the rational vectors `x⁻¹ E^ι` and a finite measure `ν` on
`Z₊(𝔸) / Z₊(E)`, the *constant term* of `f` at an adelic vector `w` (in frame coordinates) is the
mean over `v` of the theta function `θ (ϱ (x⁻¹ v) ϱ (x⁻¹ w) f)` of `ϱ (x⁻¹ w) f` at the
truncation `v` of an adelic vector to the coordinates of positive degree.

## Main definitions

* `TauCeti.FramedHermitianSpace.posDegreeSubspace`: the subspace `Z₊` of `E^ι` of vectors
  vanishing on the coordinates of degree `≤ 0`.
* `TauCeti.FramedHermitianSpace.constTerm`: the constant term of `f` at `w`.

## Main results

* `TauCeti.FramedHermitianSpace.mem_adelicPoints_posDegreeSubspace_iff`: the adelic points of
  `Z₊` are the adelic vectors vanishing on the coordinates of degree `≤ 0`.
* `TauCeti.FramedHermitianSpace.gramForm_eq_zero_of_mem_posDegreeSubspace`: `Z₊` is isotropic.
* `TauCeti.FramedHermitianSpace.constTerm_eq_integral`: the constant term as a mean.
* `TauCeti.FramedHermitianSpace.constTerm_congr_rat`: at rational vectors `w`, `w'` agreeing on
  the coordinates of negative degree, the constant terms agree.
* `TauCeti.FramedHermitianSpace.constTerm_eq_adelicHeisenbergDatum_mul`: if `w`, `w'` agree on
  the coordinates of degree `≤ 0`, the constant term at `w'` is `β_s (x⁻¹ w, x⁻¹ w')` times that
  at `w`.

## References

Adapted from `New.Grading.constTerm`, `New.Grading.constTerm_congr_rat` and
`New.Grading.constTerm_eq_homBicharacter_mul` in `grh/src/Lib/Weil/Periods/ConstantTerm.lean` of
grh-lean
(https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/Periods/ConstantTerm.lean,
Apache 2.0, Copyright 2026 Anthropic, PBC). There the space is `Hom(V, V')` with the degree
`d b - grade a` of gradings, and `θ` is evaluation at `0`; here the space and the degree are
arbitrary, subject to the pairing condition on `J`, and `θ` is any invariant form.
-/

public section
noncomputable section

open Matrix MeasureTheory NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} {deg : ι → ℤ}

variable (E) in
/-- The subspace `Z₊` of `E^ι` of the vectors vanishing on the coordinates of degree `≤ 0`, that
is, spanned by the coordinate vectors of positive degree. -/
def posDegreeSubspace (deg : ι → ℤ) : Submodule E (ι → E) :=
  Submodule.pi {r | deg r ≤ 0} fun _ ↦ ⊥

omit [IsCMField E] in
/-- The adelic points of `Z₊` are the adelic vectors vanishing on the coordinates of degree
`≤ 0`. -/
theorem mem_adelicPoints_posDegreeSubspace_iff [Finite ι] {a : ι → 𝔸[E]} :
    a ∈ (posDegreeSubspace E deg).adelicPoints ↔ ∀ r, deg r ≤ 0 → a r = 0 := by
  classical
  cases nonempty_fintype ι
  refine ⟨fun ha ↦ ?_, fun h ↦ ?_⟩
  · have hle := Submodule.adelicPoints_le_iff (Z := posDegreeSubspace E deg)
      (N := Submodule.pi {r | deg r ≤ 0} fun _ ↦ (⊥ : Submodule 𝔸[E] 𝔸[E])).2 fun z hz ↦
        (Submodule.mem_pi ..).2 fun i hi ↦ by
          simp [(Submodule.mem_bot E).1 ((Submodule.mem_pi ..).1 hz i hi)]
    simpa [Submodule.mem_pi] using hle ha
  · have ha : a = ∑ r, a r • fun i ↦ algebraMap E 𝔸[E] ((Pi.single r 1 : ι → E) i) := by
      funext i
      simp [Finset.sum_apply, Pi.single_apply]
    rw [ha]
    refine Submodule.sum_mem _ fun r _ ↦ ?_
    by_cases hr : deg r ≤ 0
    · simp [h r hr]
    · refine Submodule.smul_mem _ _ (Submodule.algebraMap_comp_mem_adelicPoints ?_)
      simp only [posDegreeSubspace, Submodule.mem_pi, Set.mem_ofPred_eq, Submodule.mem_bot]
      exact fun i hi ↦ Pi.single_eq_of_ne (by rintro rfl; exact hr hi) _

variable [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

/-- If `J` pairs only coordinates of opposite degrees, then `Z₊` is isotropic for `J`. -/
theorem gramForm_eq_zero_of_mem_posDegreeSubspace
    (hdeg : ∀ r r', deg r ≠ -deg r' → V.gram r r' = 0) {γ η : ι → E}
    (hγ : γ ∈ posDegreeSubspace E deg) (hη : η ∈ posDegreeSubspace E deg) :
    V.gramForm γ η = 0 := by
  simp only [posDegreeSubspace, Submodule.mem_pi, Set.mem_ofPred_eq, Submodule.mem_bot] at hγ hη
  simp only [gramForm_apply, dotProduct, mulVec, Pi.star_apply]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rcases le_or_gt (deg r) 0 with hr | hr
  · simp [hγ r hr]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun r' _ ↦ ?_)
  rcases le_or_gt (deg r') 0 with hr' | hr'
  · simp [hη r' hr']
  · simp [hdeg r r' (by omega)]

/-- The adelic datum pairs an adelic vector of degree `≥ 1` trivially with a rational vector of
degree `≥ 0`. -/
private theorem adelicHeisenbergDatum_rationalVectors_eq_one
    (hdeg : ∀ r r', deg r ≠ -deg r' → V.gram r r' = 0) (t : E) (ht : t ∈ skewAdjoint E)
    {a : ι → 𝔸[E]} (ha : ∀ r, deg r ≤ 0 → a r = 0) {δ : ι → E} (hδ : ∀ r, deg r < 0 → δ r = 0) :
    adelicHeisenbergDatum ι t ht s (V.frameCoords.symm a) (V.rationalVectors δ) = 1 := by
  rw [adelicHeisenbergDatum_rationalVectors, ContinuousAddEquiv.apply_symm_apply,
    Finset.sum_eq_zero, AddChar.map_zero_eq_one, Circle.coe_one]
  intro i _
  rcases le_or_gt (deg i) 0 with hi | hi
  · simp [ha i hi]
  have h : (star δ ᵥ* V.gram) i = 0 := by
    simp only [vecMul, dotProduct, Pi.star_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rcases lt_or_ge (deg k) 0 with hk | hk
    · simp [hδ k hk]
    · simp [hdeg k i (by omega)]
  simp [h]

variable {Φ : CMType E} (W : WeilData Φ) (hdeg : ∀ r r', deg r ≠ -deg r' → V.gram r r' = 0)
  {θ : W.spaceOfData s →L[ℂ] ℂ}
  (hθ : ∀ γ f, θ (W.dataHeisenbergRep s (V.rationalVectors γ) f) = θ f)
  [MeasurableSpace ((posDegreeSubspace E deg).adelicPoints ⧸
    (posDegreeSubspace E deg).rationalPoints)]
  [OpensMeasurableSpace ((posDegreeSubspace E deg).adelicPoints ⧸
    (posDegreeSubspace E deg).rationalPoints)]
  (ν : Measure ((posDegreeSubspace E deg).adelicPoints ⧸
    (posDegreeSubspace E deg).rationalPoints)) [IsFiniteMeasure ν]

/-- The **constant term** of `f ∈ 𝒮(V)` at an adelic vector `w`, given in frame coordinates,
along the coordinates of positive degree: the mean, for the measure `ν` on `Z₊(𝔸) / Z₊(E)`, of
`θ (ϱ (x⁻¹ v) ϱ (x⁻¹ w) f)` over `v`, for `θ` invariant under the rational vectors. -/
def constTerm (f : W.spaceOfData s) (w : ι → 𝔸[E]) : ℂ :=
  V.subspaceMean W (fun _ hγ _ hη ↦ V.gramForm_eq_zero_of_mem_posDegreeSubspace hdeg hγ hη)
    (fun γ _ ↦ hθ γ) ν (W.dataHeisenbergRep s (V.frameCoords.symm w) f)

/-- The constant term of `f` at `w` is the integral of `θ (ϱ (x⁻¹ v) ϱ (x⁻¹ w) f)` over
`Z₊(𝔸) / Z₊(E)`, `v` a representative of each class. -/
theorem constTerm_eq_integral (f : W.spaceOfData s) (w : ι → 𝔸[E]) :
    V.constTerm W hdeg hθ ν f w =
      ∫ q, θ (W.dataHeisenbergRep s
        (V.frameCoords.symm (Quotient.out q : (posDegreeSubspace E deg).adelicPoints))
        (W.dataHeisenbergRep s (V.frameCoords.symm w) f)) ∂ν :=
  subspaceMean_apply ..

/-- **The constant term at a rational vector depends only on its entries of negative degree**:
if `γ` and `γ'` agree on the coordinates of negative degree, the constant terms at `γ` and `γ'`
agree. -/
theorem constTerm_congr_rat {γ γ' : ι → E} (h : ∀ r, deg r < 0 → γ r = γ' r)
    (f : W.spaceOfData s) :
    V.constTerm W hdeg hθ ν f (algebraMap E 𝔸[E] ∘ γ) =
      V.constTerm W hdeg hθ ν f (algebraMap E 𝔸[E] ∘ γ') := by
  simp only [constTerm_eq_integral, ← rationalVectors_eq_frameCoords_symm]
  congr 1
  funext q
  set β := adelicHeisenbergDatum ι (W.j / 2) W.half_j_mem_skewAdjoint s
  set ϱ := W.dataHeisenbergRep s
  set a : ι → 𝔸[E] := ((Quotient.out q : (posDegreeSubspace E deg).adelicPoints) : ι → 𝔸[E])
  have ha := mem_adelicPoints_posDegreeSubspace_iff.1 (Quotient.out q).property
  -- `ϱ (x⁻¹ (γ - γ'))` commutes with `ϱ (x⁻¹ a)`, and `θ` absorbs it.
  have h₁ : β (V.frameCoords.symm a) (V.rationalVectors (γ - γ')) = 1 :=
    V.adelicHeisenbergDatum_rationalVectors_eq_one hdeg _ _ ha
      fun r hr ↦ sub_eq_zero.2 (h r hr)
  have h₂ : β (V.rationalVectors (γ - γ')) (V.frameCoords.symm a) = 1 := by
    have := β.apply_mul_apply_swap (V.frameCoords.symm a) (V.rationalVectors (γ - γ'))
    rwa [h₁, one_mul] at this
  rw [← sub_add_cancel γ γ', map_add,
    ϱ.apply_add_of_apply_eq_one ((W.isSelfDualLattice_rationalVectors V).apply_eq_one _ _),
    ← ϱ.apply_add_of_apply_eq_one h₁, add_comm, ϱ.apply_add_of_apply_eq_one h₂, hθ]

/-- **The constant term under a change of degree `≥ 1`**: if `w` and `w'` agree on the
coordinates of degree `≤ 0`, then the constant term at `w'` is `β_s (x⁻¹ w, x⁻¹ w')` times that
at `w`, for addition measurable on `Z₊(𝔸) / Z₊(E)` and `ν` right-invariant. -/
theorem constTerm_eq_adelicHeisenbergDatum_mul
    [MeasurableAdd ((posDegreeSubspace E deg).adelicPoints ⧸
      (posDegreeSubspace E deg).rationalPoints)] [ν.IsAddRightInvariant]
    {w w' : ι → 𝔸[E]} (h : ∀ r, deg r ≤ 0 → w r = w' r) (f : W.spaceOfData s) :
    V.constTerm W hdeg hθ ν f w' =
      adelicHeisenbergDatum ι (W.j / 2) W.half_j_mem_skewAdjoint s (V.frameCoords.symm w)
        (V.frameCoords.symm w') * V.constTerm W hdeg hθ ν f w := by
  have ha : w - w' ∈ (posDegreeSubspace E deg).adelicPoints :=
    mem_adelicPoints_posDegreeSubspace_iff.2 fun r hr ↦ sub_eq_zero.2 (h r hr)
  unfold constTerm
  rw [← V.subspaceMean_apply_dataHeisenbergRep W _ _ ν ha, (W.dataHeisenbergRep s).apply_apply,
    map_sub, sub_add_cancel, map_smul, smul_eq_mul, HeisenbergDatum.map_sub_left,
    HeisenbergDatum.apply_self, mul_one]

end TauCeti.FramedHermitianSpace
