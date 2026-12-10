/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.GraphStep.Basic
public import TauCeti.MeasureTheory.Function.Lp.PointReflection
public import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.MeasureTheory.Group.Measure

/-!
# Point reflections of first-order weak-derivative graph spaces

Let `μ` be an additive Haar measure on a finite-dimensional real normed space `E`, which is
invariant under negation, and let the point reflection `r(x) = c - x` map an open set `Ω'` onto an
open set `Ω`, that is, `c - x ∈ Ω ↔ x ∈ Ω'`. For a continuous linear map `ι : D →L[ℝ] F`, the graph
space `TauCeti.WeakDerivStep μ Ω p (ι.compLpL p (μ.restrict Ω))` consists of the paths `u` in
`Lᵖ(Ω, D)` such that `ι ∘ u` has a weak derivative in `Lᵖ(Ω, E →L[ℝ] F)`; for `ι = id` it is
`W^{1,p}(Ω, F)`, and for an embedding `ι` of a common domain `D` into `F` it is
`Lᵖ(Ω, D) ∩ W^{1,p}(Ω, F)`, the domain of a trajectory operator `∂ₛ + A(s)` with unbounded
coefficients.

The point reflection carries this space over `Ω` to the one over `Ω'`: it sends `u` to
`x ↦ u (c - x)` and the weak derivative `Du` of `ι ∘ u` to `x ↦ -Du (c - x)`, the weak chain rule
for the affine map `r`, whose derivative is `-1`
(`TauCeti.HasWeakFDerivOn.comp_continuousLinearEquiv_add`). Both components are reflected by the
isometric point reflection `MeasureTheory.Measure.reflectLp` of `Lᵖ`, so this is a linear isometric
equivalence of graph spaces (`TauCeti.WeakDerivStep.reflectLIE`), whose inverse is the point
reflection from `Ω'` back to `Ω`. For `Ω' = Ω` it is an involution.

On the line, `r(s) = c - s` reverses the direction of the variable, which exchanges the two ends of
the domain of a trajectory operator; this is how operators `∂ₛ + A(s)` and `∂ₛ - A(c - s)` are
compared. With two different sets it also compares an operator on a half-line `(a, ∞)` with one on
the reflected half-line `(-∞, c - a)`, so that a negative end is read in the reversed coordinate.

## Main declarations

* `TauCeti.WeakDerivStep.reflectLIE`: the point reflection `u ↦ u (c - ·)` from the graph space over
  `Ω` to the graph space over `Ω'`, as a linear isometric equivalence.
* `TauCeti.WeakDerivStep.prev_reflectLIE`, `TauCeti.WeakDerivStep.weakFDeriv_reflectLIE`: it
  reflects the path in `Lᵖ`, and reflects and negates its weak derivative.
* `TauCeti.WeakDerivStep.reflectLIE_symm`, `TauCeti.WeakDerivStep.reflectLIE_reflectLIE`: its
  inverse is the point reflection from `Ω'` back to `Ω`.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §5.3 (changes of variables of Sobolev
  functions).
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace
open scoped ENNReal

namespace TauCeti.WeakDerivStep

variable {E D F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {mu : Measure E} [mu.IsAddHaarMeasure] {Omega Omega' : Opens E}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {ι : D →L[ℝ] F} {c : E}

/-- The weak derivative of the reflected path: if `Du` is the weak derivative of `ι ∘ u` on `Ω`,
then `x ↦ -Du (c - x)` is the weak derivative of `ι ∘ u (c - ·)` on `Ω'`, as classes in `Lᵖ`. -/
private theorem hasWeakFDerivOn_reflectLp (hΩ : ∀ x, c - x ∈ Omega ↔ x ∈ Omega')
    (u : WeakDerivStep mu Omega p (ι.compLpL p (mu.restrict Omega))) :
    HasWeakFDerivOn mu Omega' (ι.compLpL p (mu.restrict Omega') (mu.reflectLp p c hΩ (prev _ u)))
      ⇑(-mu.reflectLp p c hΩ (weakFDeriv _ u) : Lp (E →L[ℝ] F) p (mu.restrict Omega')) := by
  have hmp := mu.measurePreserving_sub_left_restrict c hΩ
  have h := (hasWeakFDerivOn_base_prev _ u).comp_continuousLinearEquiv_add
    (ContinuousLinearEquiv.neg ℝ) c fun x hx ↦ by simpa [neg_add_eq_sub] using (hΩ x).2 hx
  simp only [ContinuousLinearEquiv.neg_apply, neg_add_eq_sub] at h
  refine (h.congr_ae ?_).congr_ae_deriv ?_
  · filter_upwards [hmp.quasiMeasurePreserving.ae_eq_comp (ι.coeFn_compLpL (prev _ u)),
      ι.coeFn_compLpL (mu.reflectLp p c hΩ (prev _ u)),
      Measure.coeFn_reflectLp hΩ (prev _ u)] with x h₁ h₂ h₃
    rw [h₂, h₃]
    simpa using h₁
  · filter_upwards [Lp.coeFn_neg (mu.reflectLp p c hΩ (weakFDeriv _ u)),
      Measure.coeFn_reflectLp hΩ (weakFDeriv _ u)] with x h₁ h₂
    rw [h₁, Pi.neg_apply, h₂]
    ext v
    simp

/-- The point reflection of graph spaces as a bounded linear map; it is packaged as the linear
isometric equivalence `TauCeti.WeakDerivStep.reflectLIE`. -/
private def reflectL (hΩ : ∀ x, c - x ∈ Omega ↔ x ∈ Omega') :
    WeakDerivStep mu Omega p (ι.compLpL p (mu.restrict Omega)) →L[ℝ]
      WeakDerivStep mu Omega' p (ι.compLpL p (mu.restrict Omega')) :=
  ContinuousLinearMap.codRestrict
    ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
      (((mu.reflectLp (F := D) p c hΩ).toContinuousLinearEquiv.toContinuousLinearMap.comp
          (prevL (ι.compLpL p (mu.restrict Omega)))).prod
        (-((mu.reflectLp (F := E →L[ℝ] F) p c hΩ).toContinuousLinearEquiv.toContinuousLinearMap.comp
          (weakFDerivL (ι.compLpL p (mu.restrict Omega)))))))
    _ fun u ↦ (mem_weakDerivStepSubmodule_iff_hasWeakFDerivOn _ _).mpr (by
      simpa using hasWeakFDerivOn_reflectLp hΩ u)

private theorem prev_reflectL (hΩ : ∀ x, c - x ∈ Omega ↔ x ∈ Omega')
    (u : WeakDerivStep mu Omega p (ι.compLpL p (mu.restrict Omega))) :
    prev _ (reflectL hΩ u) = mu.reflectLp p c hΩ (prev _ u) := by
  simp [prev_coe, reflectL]

private theorem weakFDeriv_reflectL (hΩ : ∀ x, c - x ∈ Omega ↔ x ∈ Omega')
    (u : WeakDerivStep mu Omega p (ι.compLpL p (mu.restrict Omega))) :
    weakFDeriv _ (reflectL hΩ u) = -mu.reflectLp p c hΩ (weakFDeriv _ u) := by
  simp [weakFDeriv_coe, reflectL]

private theorem reflectL_reflectL (hΩ : ∀ x, c - x ∈ Omega ↔ x ∈ Omega')
    (hΩ' : ∀ x, c - x ∈ Omega' ↔ x ∈ Omega)
    (u : WeakDerivStep mu Omega p (ι.compLpL p (mu.restrict Omega))) :
    reflectL hΩ' (reflectL hΩ u) = u :=
  ext (by rw [prev_reflectL, prev_reflectL, Measure.reflectLp_reflectLp])

private theorem norm_reflectL (hΩ : ∀ x, c - x ∈ Omega ↔ x ∈ Omega')
    (u : WeakDerivStep mu Omega p (ι.compLpL p (mu.restrict Omega))) :
    ‖reflectL hΩ u‖ = ‖u‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
  rw [norm_sq_eq_norm_prev_sq_add_norm_weakFDeriv_sq,
    norm_sq_eq_norm_prev_sq_add_norm_weakFDeriv_sq, prev_reflectL, weakFDeriv_reflectL, norm_neg,
    LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]

variable (c) in
/-- **The point reflection of weak-derivative graph spaces.** For a point reflection
`r(x) = c - x` mapping `Ω'` onto `Ω`, this sends a path `u` in `Lᵖ(Ω, D)`, with `Du` the weak
derivative of `ι ∘ u`, to the path `x ↦ u (c - x)` in `Lᵖ(Ω', D)`, with weak derivative
`x ↦ -Du (c - x)`. It is a linear isometric equivalence, whose inverse is the point reflection from
`Ω'` back to `Ω` (`TauCeti.WeakDerivStep.reflectLIE_symm`). -/
def reflectLIE (hΩ : ∀ x, c - x ∈ Omega ↔ x ∈ Omega') :
    WeakDerivStep mu Omega p (ι.compLpL p (mu.restrict Omega)) ≃ₗᵢ[ℝ]
      WeakDerivStep mu Omega' p (ι.compLpL p (mu.restrict Omega')) :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := (reflectL hΩ).toLinearMap
      norm_map' := norm_reflectL hΩ }
    fun u ↦ ⟨reflectL (fun x ↦ by rw [← hΩ, sub_sub_cancel]) u, reflectL_reflectL _ hΩ u⟩

/-- The reflection reflects the path in `Lᵖ`. -/
@[simp]
theorem prev_reflectLIE (hΩ : ∀ x, c - x ∈ Omega ↔ x ∈ Omega')
    (u : WeakDerivStep mu Omega p (ι.compLpL p (mu.restrict Omega))) :
    prev _ (reflectLIE c hΩ u) = mu.reflectLp p c hΩ (prev _ u) :=
  prev_reflectL hΩ u

/-- The reflection reflects and negates the weak derivative in `Lᵖ`. -/
@[simp]
theorem weakFDeriv_reflectLIE (hΩ : ∀ x, c - x ∈ Omega ↔ x ∈ Omega')
    (u : WeakDerivStep mu Omega p (ι.compLpL p (mu.restrict Omega))) :
    weakFDeriv _ (reflectLIE c hΩ u) = -mu.reflectLp p c hΩ (weakFDeriv _ u) :=
  weakFDeriv_reflectL hΩ u

/-- The reflected path is represented almost everywhere by `x ↦ u (c - x)`. -/
theorem prev_reflectLIE_ae (hΩ : ∀ x, c - x ∈ Omega ↔ x ∈ Omega')
    (u : WeakDerivStep mu Omega p (ι.compLpL p (mu.restrict Omega))) :
    ⇑(prev _ (reflectLIE c hΩ u)) =ᵐ[mu.restrict Omega'] fun x ↦ prev _ u (c - x) := by
  rw [prev_reflectLIE]
  exact Measure.coeFn_reflectLp hΩ _

/-- The weak derivative of the reflected path is represented almost everywhere by
`x ↦ -Du (c - x)`. -/
theorem weakFDeriv_reflectLIE_ae (hΩ : ∀ x, c - x ∈ Omega ↔ x ∈ Omega')
    (u : WeakDerivStep mu Omega p (ι.compLpL p (mu.restrict Omega))) :
    ⇑(weakFDeriv _ (reflectLIE c hΩ u)) =ᵐ[mu.restrict Omega']
      fun x ↦ -weakFDeriv _ u (c - x) := by
  rw [weakFDeriv_reflectLIE]
  filter_upwards [Lp.coeFn_neg (mu.reflectLp p c hΩ (weakFDeriv _ u)),
    Measure.coeFn_reflectLp hΩ (weakFDeriv _ u)] with x h₁ h₂
  rw [h₁, Pi.neg_apply, h₂]

/-- Reflecting a path from `Ω` to `Ω'` and back gives the path back. -/
@[simp]
theorem reflectLIE_reflectLIE (hΩ : ∀ x, c - x ∈ Omega ↔ x ∈ Omega')
    (hΩ' : ∀ x, c - x ∈ Omega' ↔ x ∈ Omega)
    (u : WeakDerivStep mu Omega p (ι.compLpL p (mu.restrict Omega))) :
    reflectLIE c hΩ' (reflectLIE c hΩ u) = u :=
  reflectL_reflectL hΩ hΩ' u

/-- The inverse of the point reflection from `Ω` to `Ω'` is the point reflection from `Ω'` back to
`Ω`. -/
theorem reflectLIE_symm (hΩ : ∀ x, c - x ∈ Omega ↔ x ∈ Omega')
    (hΩ' : ∀ x, c - x ∈ Omega' ↔ x ∈ Omega) :
    (reflectLIE (mu := mu) (p := p) (ι := ι) c hΩ).symm = reflectLIE c hΩ' :=
  LinearIsometryEquiv.ext fun u ↦
    (reflectLIE (mu := mu) (p := p) (ι := ι) c hΩ).symm_apply_eq.2
      (reflectLIE_reflectLIE hΩ' hΩ u).symm

end TauCeti.WeakDerivStep
