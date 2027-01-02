/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Holder
public import TauCeti.MeasureTheory.Function.Lp.Biorthogonal.Projection
import TauCeti.MeasureTheory.Function.Lp.BochnerDual.ElementaryTensor
import TauCeti.MeasureTheory.Function.Lp.BochnerDual.OperatorNorm

/-!
# Transposes of finite coordinate operators

Let `p, q` and `r, s` be two pairs of Hölder conjugate exponents. The coordinate operator
`F ↦ ∑ i, a i ⊗ ∫ conj (b i) F` from `Lᵖ(μ; X)` to `Lʳ(ν; X)`
(`TauCeti.finiteCoordinateOperator`) has a transpose under the integral pairings of Bochner spaces:
the coordinate operator `G ↦ ∑ i, conj (b i) ⊗ ∫ a i G` from `Lˢ(ν; X⋆)` to `L^q(μ; X⋆)`, in which
the conjugated tests and the conjugated coordinates have exchanged their roles
(`TauCeti.bochnerDualMap_finiteCoordinateOperator`). Hence the two operators have the same norm, if
`μ` is semifinite in the case `p = 1` and `ν` is semifinite in the case `r = ∞`
(`TauCeti.norm_finiteCoordinateOperator_eq_of_ae_eq_conj`). The families `a` and `b` are arbitrary;
they need not be biorthogonal.

The coordinates and tests of the transpose are only required to agree almost everywhere with the
conjugates of `b` and `a`. Thus they may be classes at exponents that are equal to `q` and `r`, but
not by definition, such as `p.conjExponent`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 6.3.4 and its proof, pp. 29–33.
-/

public section

open MeasureTheory ContinuousLinearMap
open scoped ENNReal ComplexConjugate

namespace TauCeti

variable {Ω Ω' ι 𝕜 X : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype ι] [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace 𝕜 X] [CompleteSpace X]
  {μ : Measure Ω} {ν : Measure Ω'} {p q r s q' r' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
  [Fact (1 ≤ r)] [Fact (1 ≤ s)] [q.HolderConjugate p] [s.HolderConjugate r]
  [q'.HolderConjugate p] [r'.HolderConjugate s]
  {a : ι → Lp 𝕜 r ν} {b : ι → Lp 𝕜 q' μ} {a' : ι → Lp 𝕜 r' ν} {b' : ι → Lp 𝕜 q μ}

/-- **The transpose of a coordinate operator.** Under the integral pairings of Bochner spaces, the
coordinate operator with coordinates `a` and tests `b` is the transpose of the one with coordinates
`conj b` and tests `conj a`. -/
theorem bochnerDualMap_finiteCoordinateOperator (ha : ∀ i, a' i =ᵐ[ν] fun ω ↦ conj (a i ω))
    (hb : ∀ i, b' i =ᵐ[μ] fun ω ↦ conj (b i ω)) (g : Lp (StrongDual 𝕜 X) s ν) (f : Lp X p μ) :
    bochnerDualMap 𝕜 X μ p q (finiteCoordinateOperator b' a' g) f =
      bochnerDualMap 𝕜 X ν r s g (finiteCoordinateOperator a b f) := by
  rw [← flip_apply, finiteCoordinateOperator_apply, finiteCoordinateOperator_apply, map_sum,
    map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have ha' : ∫ ω, conj (a' i ω) • g ω ∂ν = ∫ ω, a i ω • g ω ∂ν :=
    integral_congr_ae ((ha i).mono fun ω hω ↦ by simp only [hω, RCLike.conj_conj])
  have hb' : ∫ ω, b' i ω • f ω ∂μ = ∫ ω, conj (b i ω) • f ω ∂μ :=
    integral_congr_ae ((hb i).mono fun ω hω ↦ by simp only [hω])
  rw [flip_apply, Lp.bochnerDualMap_toSpanSingleton_compLp_apply,
    Lp.bochnerDualMap_apply_toSpanSingleton_compLp, ha', hb']

/-- **Coordinate operators in duality have equal norms.** The coordinate operator from `Lˢ(ν; X⋆)`
to `L^q(μ; X⋆)` with coordinates `conj b` and tests `conj a` has the norm of the coordinate operator
from `Lᵖ(μ; X)` to `Lʳ(ν; X)` with coordinates `a` and tests `b`. If `p = 1`, the measure `μ` is
assumed semifinite, and if `r = ∞`, the measure `ν` is assumed semifinite: every measurable set of
nonzero measure contains a measurable subset of finite nonzero measure. -/
theorem norm_finiteCoordinateOperator_eq_of_ae_eq_conj
    (hμ : p ≠ 1 ∨ ∀ s, MeasurableSet s → μ s ≠ 0 → ∃ t ⊆ s, MeasurableSet t ∧ μ t ≠ 0 ∧ μ t < ∞)
    (hν : r ≠ ∞ ∨ ∀ s, MeasurableSet s → ν s ≠ 0 → ∃ t ⊆ s, MeasurableSet t ∧ ν t ≠ 0 ∧ ν t < ∞)
    (ha : ∀ i, a' i =ᵐ[ν] fun ω ↦ conj (a i ω))
    (hb : ∀ i, b' i =ᵐ[μ] fun ω ↦ conj (b i ω)) :
    ‖(finiteCoordinateOperator b' a' : Lp (StrongDual 𝕜 X) s ν →L[𝕜] Lp (StrongDual 𝕜 X) q μ)‖ =
      ‖(finiteCoordinateOperator a b : Lp X p μ →L[𝕜] Lp X r ν)‖ :=
  norm_eq_of_bochnerDualMap_apply_eq hμ hν fun g f ↦
    bochnerDualMap_finiteCoordinateOperator ha hb g f

end TauCeti
