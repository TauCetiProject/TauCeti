/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.TrajectoryOperator.CommonDomain
public import TauCeti.Analysis.Sobolev.GraphStep.Reflection
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
import TauCeti.MeasureTheory.Group.Measure

/-!
# Reflection of the trajectory operator over a common domain

Let `ι : D →L[ℝ] H` embed a Banach space `D` into a Banach space `H`, and let `A` be an
essentially bounded family of operators `D →L[ℝ] H` on an open set `Ω ⊆ ℝ`. The operator
`D_A u = (ι ∘ u)' + A(s) u(s)` from `Lᵖ(Ω, D) ∩ W^{1,p}(Ω, H)` to `Lᵖ(Ω, H)` is
`TauCeti.WeakDerivStep.familyDomainTrajectoryOperator ι A`.

Let the point reflection `r(s) = c - s` map an open set `Ω'` onto `Ω`, that is,
`c - s ∈ Ω ↔ s ∈ Ω'`, and write `R` for precomposition with `r`, from the graph space over `Ω` to
the one over `Ω'` (`TauCeti.WeakDerivStep.reflectLIE`) and from `Lᵖ(Ω, H)` to `Lᵖ(Ω', H)`
(`MeasureTheory.Measure.reflectLp`). Since `(ι ∘ u ∘ r)' = -(ι ∘ u)' ∘ r`, reversing the direction
of the variable turns `∂ₛ + A(s)` on `Ω` into minus the operator `∂ₛ - A(c - s)` on `Ω'`:

`D_B (R u) = -R (D_A u)` for `B(s) = -A(c - s)`, `s ∈ Ω'`

(`TauCeti.WeakDerivStep.familyDomainTrajectoryOperator_reflectLIE`). As `R` is an isometric
isomorphism, `D_B = (-R) ∘ D_A ∘ R⁻¹`
(`TauCeti.WeakDerivStep.familyDomainTrajectoryOperator_eq_comp_reflectLIE_symm`), so `D_B` is
Fredholm, invertible or onto exactly when `D_A` is, and the two have the same index.

For `Ω = Ω' = ℝ` and `c = 0` this compares the operator `∂ₛ + A(s)` with the operator
`∂ₛ - A(-s)` of the reflected family. If `A(s)` has limits `A±` as `s → ±∞`, then `-A(-s)` has the
limits `-A∓`: the reflection exchanges the two ends and negates the asymptotic operators. This is
how an operator `∂ₛ + A` in one sign convention for the asymptotic operators is compared with the
operator `∂ₛ - A` of the opposite convention, with the ends exchanged.

For the half-lines `Ω = (-∞, b)` and `Ω' = (c - b, ∞)` the reflection reads an operator on a
negative end in the reversed coordinate, as an operator on a positive end, with the same Fredholm
property and index; this is how an analysis carried out on positive ends applies to negative ones.

## Main results

* `TauCeti.WeakDerivStep.familyDomainTrajectoryOperator_reflectLIE`: `D_B ∘ R = -R ∘ D_A`.
* `TauCeti.WeakDerivStep.familyDomainTrajectoryOperator_eq_comp_reflectLIE_symm`:
  `D_B = (-R) ∘ D_A ∘ R⁻¹`.
* `TauCeti.WeakDerivStep.isFredholm_familyDomainTrajectoryOperator_iff_of_reflect`,
  `TauCeti.WeakDerivStep.index_familyDomainTrajectoryOperator_eq_of_reflect`,
  `TauCeti.WeakDerivStep.isInvertible_familyDomainTrajectoryOperator_iff_of_reflect`,
  `TauCeti.WeakDerivStep.surjective_familyDomainTrajectoryOperator_iff_of_reflect`: the Fredholm
  property, the index, invertibility and surjectivity agree for `D_A` and `D_B`.

## References

* J. Robbin and D. Salamon, *The spectral flow and the Maslov index*, Bull. London Math. Soc.
  **27** (1995), 1--33, §4.
* D. Salamon, *Lectures on Floer homology*, IAS/Park City Math. Ser. **7** (1999), Lecture 2.
-/

public section

noncomputable section

namespace TauCeti.WeakDerivStep

open MeasureTheory TopologicalSpace
open scoped ENNReal

variable {D H : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup H]
  [NormedSpace ℝ H] [CompleteSpace H] {mu : Measure ℝ} [mu.IsAddHaarMeasure]
  {Omega Omega' : Opens ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {ι : D →L[ℝ] H} {c : ℝ}
  (hΩ : ∀ s, c - s ∈ Omega ↔ s ∈ Omega')
  {A : Lp (D →L[ℝ] H) ∞ (mu.restrict Omega)} {B : Lp (D →L[ℝ] H) ∞ (mu.restrict Omega')}

include hΩ

/-- **The trajectory operator intertwines the reflections.** For a point reflection
`r(s) = c - s` mapping `Ω'` onto `Ω` and `B(s) = -A(c - s)` for almost every `s ∈ Ω'`, the
operator `∂ₛ + B(s)` on `Ω'` applied to `u ∘ r` is minus the reflection of `∂ₛ + A(s)` on `Ω`
applied to `u`. -/
theorem familyDomainTrajectoryOperator_reflectLIE
    (hB : ∀ᵐ s ∂(mu.restrict Omega'), B s = -A (c - s))
    (u : WeakDerivStep mu Omega p (ι.compLpL p (mu.restrict Omega))) :
    familyDomainTrajectoryOperator ι B (reflectLIE c hΩ u) =
      -mu.reflectLp p c hΩ (familyDomainTrajectoryOperator ι A u) := by
  have hmp := mu.measurePreserving_sub_left_restrict c hΩ
  refine Lp.ext ?_
  filter_upwards [familyDomainTrajectoryOperator_apply_ae ι B (reflectLIE c hΩ u),
    weakFDeriv_reflectLIE_ae hΩ u, prev_reflectLIE_ae hΩ u, hB,
    Lp.coeFn_neg (mu.reflectLp p c hΩ (familyDomainTrajectoryOperator ι A u)),
    Measure.coeFn_reflectLp hΩ (familyDomainTrajectoryOperator ι A u),
    hmp.quasiMeasurePreserving.ae_eq_comp (familyDomainTrajectoryOperator_apply_ae ι A u)]
    with s h₁ h₂ h₃ h₄ h₅ h₆ h₇
  rw [h₁, h₂, h₃, h₄, h₅, Pi.neg_apply, h₆]
  simp only [Function.comp_apply] at h₇
  rw [h₇, neg_apply, neg_apply, neg_add]

/-- **The reflected trajectory operator is conjugate to the original one.** For a point
reflection `r(s) = c - s` mapping `Ω'` onto `Ω` and `B(s) = -A(c - s)` for almost every `s ∈ Ω'`,
`∂ₛ + B(s) = (-R) ∘ (∂ₛ + A(s)) ∘ R⁻¹`, where `R` is precomposition with `r`, from the graph space
over `Ω` to the one over `Ω'` and from `Lᵖ(Ω, H)` to `Lᵖ(Ω', H)`. -/
theorem familyDomainTrajectoryOperator_eq_comp_reflectLIE_symm
    (hB : ∀ᵐ s ∂(mu.restrict Omega'), B s = -A (c - s)) :
    familyDomainTrajectoryOperator (p := p) ι B =
      (((mu.reflectLp (F := H) p c hΩ).toContinuousLinearEquiv.trans (.neg ℝ) : _ →L[ℝ] _).comp
        ((familyDomainTrajectoryOperator (p := p) ι A).comp
          ((reflectLIE (mu := mu) (p := p) (ι := ι) c hΩ).symm.toContinuousLinearEquiv :
            _ →L[ℝ] _))) := by
  ext1 u
  conv_lhs => rw [← (reflectLIE (mu := mu) (p := p) (ι := ι) c hΩ).apply_symm_apply u]
  rw [familyDomainTrajectoryOperator_reflectLIE hΩ hB]
  simp

/-- **Reflection preserves the Fredholm property.** For a point reflection `r(s) = c - s` mapping
`Ω'` onto `Ω` and `B(s) = -A(c - s)` for almost every `s ∈ Ω'`, the operator `∂ₛ + B(s)` on `Ω'`
is Fredholm exactly when `∂ₛ + A(s)` on `Ω` is. -/
theorem isFredholm_familyDomainTrajectoryOperator_iff_of_reflect
    (hB : ∀ᵐ s ∂(mu.restrict Omega'), B s = -A (c - s)) :
    (familyDomainTrajectoryOperator (p := p) ι B).IsFredholm ↔
      (familyDomainTrajectoryOperator (p := p) ι A).IsFredholm := by
  rw [familyDomainTrajectoryOperator_eq_comp_reflectLIE_symm hΩ hB,
    ContinuousLinearMap.isFredholm_equiv_comp, ContinuousLinearMap.isFredholm_comp_equiv]

/-- **Reflection preserves the index.** For a point reflection `r(s) = c - s` mapping `Ω'` onto
`Ω` and `B(s) = -A(c - s)` for almost every `s ∈ Ω'`, the operators `∂ₛ + B(s)` on `Ω'` and
`∂ₛ + A(s)` on `Ω` have the same index. -/
theorem index_familyDomainTrajectoryOperator_eq_of_reflect
    (hB : ∀ᵐ s ∂(mu.restrict Omega'), B s = -A (c - s)) :
    (familyDomainTrajectoryOperator (p := p) ι B).index =
      (familyDomainTrajectoryOperator (p := p) ι A).index := by
  rw [familyDomainTrajectoryOperator_eq_comp_reflectLIE_symm hΩ hB,
    ContinuousLinearMap.index_equiv_comp, ContinuousLinearMap.index_comp_equiv]

/-- **Reflection preserves invertibility.** For a point reflection `r(s) = c - s` mapping `Ω'`
onto `Ω` and `B(s) = -A(c - s)` for almost every `s ∈ Ω'`, the operator `∂ₛ + B(s)` on `Ω'` is
invertible exactly when `∂ₛ + A(s)` on `Ω` is. -/
theorem isInvertible_familyDomainTrajectoryOperator_iff_of_reflect
    (hB : ∀ᵐ s ∂(mu.restrict Omega'), B s = -A (c - s)) :
    (familyDomainTrajectoryOperator (p := p) ι B).IsInvertible ↔
      (familyDomainTrajectoryOperator (p := p) ι A).IsInvertible := by
  rw [familyDomainTrajectoryOperator_eq_comp_reflectLIE_symm hΩ hB,
    ContinuousLinearMap.isInvertible_equiv_comp, ContinuousLinearMap.isInvertible_comp_equiv]

/-- **Reflection preserves surjectivity.** For a point reflection `r(s) = c - s` mapping `Ω'` onto
`Ω` and `B(s) = -A(c - s)` for almost every `s ∈ Ω'`, the operator `∂ₛ + B(s)` on `Ω'` is onto
exactly when `∂ₛ + A(s)` on `Ω` is. -/
theorem surjective_familyDomainTrajectoryOperator_iff_of_reflect
    (hB : ∀ᵐ s ∂(mu.restrict Omega'), B s = -A (c - s)) :
    Function.Surjective (familyDomainTrajectoryOperator (p := p) ι B) ↔
      Function.Surjective (familyDomainTrajectoryOperator (p := p) ι A) := by
  rw [familyDomainTrajectoryOperator_eq_comp_reflectLIE_symm hΩ hB]
  simp only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe,
    EquivLike.comp_surjective, EquivLike.surjective_comp]

end TauCeti.WeakDerivStep
