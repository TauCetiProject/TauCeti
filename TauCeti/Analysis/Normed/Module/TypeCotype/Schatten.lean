/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Basic
public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Scale
public import TauCeti.Probability.RandomSums.CoefficientLaw
import TauCeti.Analysis.Normed.Module.TypeCotype.Exponent.Two
import TauCeti.Analysis.Normed.Module.TypeCotype.Transport
import TauCeti.Analysis.OperatorIdeal.Family.Schatten.EvenExponent
import TauCeti.MeasureTheory.Integral.OddSymmetric
import TauCeti.Probability.RandomSums.EvenMoment

/-!
# Type constants of Schatten classes at even exponents

Let `p = 2n ≥ 2` be an even integer and let `S_p` be the Schatten class of operators between two
Hilbert spaces over `𝕜 = ℝ` or `ℂ`. For independent coefficients `zᵢ` with a common law invariant
under multiplication by unimodular scalars, such as random signs, uniform phases or Gaussians, and
for `x₁, …, x_m ∈ S_p`,

  `𝔼 ‖∑ᵢ zᵢ xᵢ‖_p^p ≤ 𝔼 |∑ᵢ zᵢ ‖xᵢ‖_p|^p`.

Thus at the random moment `p` every type constant of `S_p` is at most the constant of the scalar
field, with equality unless `S_p = 0`. If `K` compares the `p`-th and second moment norms of scalar
sums, the type two constant of `S_p` at moment `p` is at most `K ‖ν‖₂`, where `‖ν‖₂` is the second
moment norm of a coefficient. This reduces to `K` when `‖ν‖₂ = 1`, as for random signs, uniform
phases and standard Gaussians normalized to have second moment one.

The proof writes `‖x‖_p^p` as the trace of `(x† x)ⁿ` and multiplies out. Each word in the
coefficients has nonnegative expectation, and Hölder's inequality bounds the trace of the matching
word in the operators by the product of their norms, so the resulting sum is at most the same
expansion for the scalar sum `∑ᵢ zᵢ ‖xᵢ‖_p`. No approximation by operators of finite rank is needed.

## Main results

* `TauCeti.SchattenClass.lawNorm_le_lawNorm_norm`: the comparison of moments above.
* `TauCeti.SchattenClass.typeAt_eq_typeAt`, `TauCeti.SchattenClass.tau_eq_tau`: the type constants
  of a nonzero `S_p` at the moment `p` are those of the scalar field.
* `TauCeti.SchattenClass.tau_two_le_of_momentBound` bounds the type two constant at moment `p`
  by `K ‖ν‖₂` for any symmetric coefficient law `ν`.
* `TauCeti.SchattenClass.tau_two_two_le_of_isUnitLaw`: for random signs or phases, the type two
  constant of `S_p` is at most every admissible multiplier in the scalar comparison of the moments
  `p` and `2`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.1, 7.1.11–7.1.12, pp. 62–63.
* N. Tomczak-Jaegermann, *The moduli of smoothness and convexity and the Rademacher averages of
  trace classes `S_p` (`1 ≤ p < ∞`)*, Studia Math. 50 (1974), 163–182.
-/

public section

open MeasureTheory TauCeti.TypeCotype
open scoped ENNReal NNReal InnerProduct

namespace TauCeti.SchattenClass

variable {𝕜 H G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]
  {ν : Measure 𝕜} [IsProbabilityMeasure ν] {n m : ℕ} {p r : ℝ≥0∞} [Fact (1 ≤ p)] {K : ℝ≥0}

/-- **Domination by the scalar sum of the norms.** At an even exponent `p = 2n`, the `p`-th moment
norm of a random sum `∑ᵢ zᵢ xᵢ` in the Schatten class `S_p`, with independent coefficients of a
common symmetric law, is at most that of the scalar sum `∑ᵢ zᵢ ‖xᵢ‖`. Both may be infinite. -/
theorem lawNorm_le_lawNorm_norm (hν : SymmetricLaw 𝕜 id ν) (hp : p = (2 * n : ℕ)) {ι : Type*}
    [Fintype ι] (x : ι → SchattenClass 𝕜 p H G) :
    ν.lawNorm p x ≤ ν.lawNorm p fun i ↦ (‖x i‖ : 𝕜) := by
  have hnorm (y : SchattenClass 𝕜 p H G) :
      ‖y‖ = (schattenGauge p y.toContinuousLinearMap).toReal := by
    rw [OperatorGauge.Carrier.norm_def, schattenOperatorGauge_apply]
  have hfin (i : ι) : schattenGauge p (x i).toContinuousLinearMap ≠ ∞ := by
    simpa only [← enorm_eq_schattenGauge] using eNorm_ne_top
  have hsum (z : ι → 𝕜) : (∑ i, z i • x i).toContinuousLinearMap =
      ∑ i, z i • (x i).toContinuousLinearMap := by
    simp only [← OperatorGauge.Carrier.toContinuousLinearMapL_apply, map_sum, map_smul]
  have key := hν.lawNorm_le_lawNorm_norm_of_forall_eq_sum (n := n) (x := x)
    (t := fun w ↦ (List.ofFn fun k ↦ (x (w k).1).toContinuousLinearMap† ∘L
      (x (w k).2).toContinuousLinearMap).prod.trace)
    (fun z ↦ by
      rw [hnorm, ← ContinuousLinearMap.trace_adjoint_comp_self_pow hp, hsum,
        trace_adjoint_comp_self_sum_smul_pow hp z hfin])
    fun w ↦ by
      rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_norm,
        ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ by positivity]
      simp only [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, enorm_eq_schattenGauge]
      exact (ContinuousLinearMap.enorm_trace_le _).trans
        (nuclearENorm_prod_ofFn_adjoint_comp_le hp _ _)
  rwa [← hp] at key

/-- At an even exponent `p`, the fixed-length type constants of the Schatten class `S_p` at the
random moment `p` are at most those of the scalar field, for every sequence exponent. -/
theorem typeAt_le_typeAt (hν : SymmetricLaw 𝕜 id ν) (hp : p = (2 * n : ℕ)) :
    typeAt (SchattenClass 𝕜 p H G) ν r p m ≤ typeAt 𝕜 ν r p m := by
  refine typeAt_le_iff.2 fun x ↦ (lawNorm_le_lawNorm_norm hν hp x).trans ?_
  have hx : ‖WithLp.toLp r fun i ↦ (‖x i‖ : 𝕜)‖ = ‖WithLp.toLp r x‖ :=
    PiLp.norm_eq_of_forall_norm_eq fun i ↦ by simp
  exact hx ▸ lawNorm_le_typeAt_mul _

/-- At an even exponent `p`, the type constants of the Schatten class `S_p` at the random moment
`p` are at most those of the scalar field, for every sequence exponent. -/
theorem tau_le_tau (hν : SymmetricLaw 𝕜 id ν) (hp : p = (2 * n : ℕ)) :
    tau (SchattenClass 𝕜 p H G) ν r p ≤ tau 𝕜 ν r p := by
  simp only [tau_def]
  exact iSup_mono fun _ ↦ typeAt_le_typeAt hν hp

/-- At an even exponent `p`, a nonzero Schatten class `S_p` has the same fixed-length type constants
at the random moment `p` as the scalar field, for every sequence exponent. -/
theorem typeAt_eq_typeAt [Nontrivial (SchattenClass 𝕜 p H G)] (hν : SymmetricLaw 𝕜 id ν)
    (hp : p = (2 * n : ℕ)) :
    typeAt (SchattenClass 𝕜 p H G) ν r p m = typeAt 𝕜 ν r p m := by
  obtain ⟨⟨v, hv⟩⟩ := NormedSpace.sphere_nonempty_rclike 𝕜 (E := SchattenClass 𝕜 p H G) zero_le_one
  exact (typeAt_le_typeAt hν hp).antisymm
    (LinearIsometry.toSpanSingleton 𝕜 _ (mem_sphere_zero_iff_norm.1 hv)).typeAt_le

/-- **Type constants of Schatten classes at even exponents.** At an even exponent `p`, a nonzero
Schatten class `S_p` has the same type constants at the random moment `p` as the scalar field, for
every sequence exponent. -/
theorem tau_eq_tau [Nontrivial (SchattenClass 𝕜 p H G)] (hν : SymmetricLaw 𝕜 id ν)
    (hp : p = (2 * n : ℕ)) :
    tau (SchattenClass 𝕜 p H G) ν r p = tau 𝕜 ν r p := by
  simp only [tau_def, typeAt_eq_typeAt hν hp]

/-- Let `p` be an even exponent and let `ν` be a symmetric law. If `K`
is an admissible multiplier in the comparison of the `p`-th with the second moments of the scalar
sums `∑ᵢ zᵢ aᵢ`, then the type two constant of the Schatten class `S_p` at the random moment `p` is
at most `K ‖ν‖₂`. -/
theorem tau_two_le_of_momentBound (hν : SymmetricLaw 𝕜 id ν)
    (hp : p = (2 * n : ℕ)) (hK : MomentBound ν 𝕜 p 2 K) :
    tau (SchattenClass 𝕜 p H G) ν 2 p ≤ K * eLpNorm id 2 ν := by
  refine (tau_le_tau hν hp).trans ((tau_le_mul_of_momentBound hK).trans (mul_le_mul' le_rfl ?_))
  rcases eq_or_ne (eLpNorm id 2 ν) ∞ with h | h
  · exact h ▸ le_top
  have := hν.isNegInvariant
  exact tau_two_two_le ((memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 h.lt_top)
    (integral_eq_zero_of_odd (.of_forall fun _ ↦ rfl))

/-- **Type two of Schatten classes at even exponents.** Let `p = 2n ≥ 2` and let `ν` be the law of
a random sign or of a uniform phase. The type two constant of the Schatten class `S_p`, with second
moments of the random sums, is at most every admissible multiplier in the comparison of the `p`-th
with the second moments of the scalar sums `∑ᵢ zᵢ aᵢ`. -/
theorem tau_two_two_le_of_isUnitLaw (hν : ν.IsUnitLaw) (hp : p = (2 * n : ℕ))
    (hK : MomentBound ν 𝕜 p 2 K) : tau (SchattenClass 𝕜 p H G) ν 2 2 ≤ K := by
  have h2 : (2 : ℝ≥0∞) ≤ p := by
    have h1 : 1 ≤ p := Fact.out
    subst hp
    norm_cast at h1 ⊢
    lia
  simpa [hν.eLpNorm_id two_ne_zero] using
    (tau_mono_moment h2).trans (tau_two_le_of_momentBound hν.symmetricLaw hp hK)

end TauCeti.SchattenClass
