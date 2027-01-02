/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.Dense.Basic
public import TauCeti.Analysis.Semigroups.Resolvent.Identity
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.DomainPow
import TauCeti.Analysis.Normed.Operator.LinearPMap.Yosida

/-!
# The iterated generator domains of a strongly continuous semigroup are dense

`StronglyContinuousSemigroup.dense_domain` says that the domain `D(A)` of the infinitesimal
generator is dense. This file proves the same for every iterate: the domain `D(Aⁿ)` of the
`n`-th iterate of the generator is dense as well, and is preserved by every semigroup operator.

The regularising maps are the powers of the resolvent. `R(lambda)ⁿ` lands in `D(Aⁿ)`
(`LinearPMap.resolvent_pow_mem_domainPow`), and `lambdaⁿ R(lambda)ⁿ` converges strongly to the
identity as `lambda → ∞`, so every vector is a limit of vectors of `D(Aⁿ)`. The convergence is
proved here at a general growth exponent: the exponent-zero statement
`TauCeti.Semigroups.tendsto_smul_resolvent_apply_atTop` asks for `‖R(lambda)‖ ≤ M / lambda`,
which a semigroup only satisfies once its growth exponent is at most `0`.

## Main results

* `TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_mem_domainPow`: every `S t`
  preserves `D(Aⁿ)`.
* `TauCeti.Semigroups.StronglyContinuousSemigroup.tendsto_smul_resolventFun_apply`:
  `lambda R(lambda) x → x` as `lambda → ∞`.
* `TauCeti.Semigroups.StronglyContinuousSemigroup.dense_domainPow`: `D(Aⁿ)` is dense.

## References

Engel--Nagel, *One-Parameter Semigroups for Linear Evolution Equations*, Lemma II.1.3 and
Theorem II.1.10; Pazy, *Semigroups of Linear Operators and Applications to Partial Differential
Equations*, Theorem 1.2.7.
-/

public section

noncomputable section

open Filter
open scoped NNReal Topology

namespace TauCeti.Semigroups

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

namespace StronglyContinuousSemigroup

variable (S : StronglyContinuousSemigroup X) {omega M : ℝ}

omit [CompleteSpace X] in
/-- Every semigroup operator preserves each iterated generator domain `D(Aⁿ)`. -/
theorem realOperator_mem_domainPow {t : ℝ} {n : ℕ} {x : X}
    (hx : x ∈ S.generator.domainPow n) :
    S.realOperator t x ∈ S.generator.domainPow n := by
  have hD : ∀ x (_hx : x ∈ S.generator.domain),
      S.realOperator t x ∈ S.generator.domain := by
    intro x hx
    rw [S.generator_domain] at hx ⊢
    exact S.realOperator_mem_domain hx
  exact LinearPMap.map_mem_domainPow_of_intertwines S.generator S.generator
    (S.realOperator t) hD (fun x hx => by
      have hx' : x ∈ S.domain := by rwa [S.generator_domain] at hx
      exact S.realOperator_generator_map ⟨x, hx'⟩) hx


/-! ## Strong convergence of the scaled resolvents -/

/-- Beyond the growth exponent the resolvent of the generator is `S.resolventFun`. -/
private theorem resolvent_generator_eq_resolventFun (hb : S.HasGrowthBound omega M) {lambda : ℝ}
    (hlt : omega < lambda) : S.generator.resolvent lambda = S.resolventFun hb lambda := by
  rw [S.generator_resolvent_eq hb hlt, S.resolventFun_of_lt hb hlt]

omit [CompleteSpace X] in
/-- Beyond `2 |omega| + 1` the scaled resolvent `lambda R(lambda)` is bounded by `2 M`. The
factor `2` absorbs the difference between `lambda` and `lambda - omega`. -/
private theorem norm_smul_resolventFun_le (hb : S.HasGrowthBound omega M) {lambda : ℝ}
    (hlambda : 2 * |omega| + 1 ≤ lambda) :
    ‖lambda • S.resolventFun hb lambda‖ ≤ 2 * M := by
  have hM : (0 : ℝ) ≤ M := zero_le_one.trans hb.one_le
  have habs : omega ≤ |omega| := le_abs_self omega
  have habs0 : (0 : ℝ) ≤ |omega| := abs_nonneg omega
  have hpos : (0 : ℝ) < lambda := by linarith
  have hlt : omega < lambda := by linarith
  have hd : (0 : ℝ) < lambda - omega := by linarith
  have hhalf : lambda ≤ 2 * (lambda - omega) := by linarith
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
  calc lambda * ‖S.resolventFun hb lambda‖
      ≤ lambda * (M / (lambda - omega)) := by
        gcongr
        exact S.resolventFun_norm_le hb hlt
    _ ≤ 2 * M := by
        rw [mul_div_assoc', div_le_iff₀ hd]
        nlinarith [mul_le_mul_of_nonneg_right hhalf hM]

/-- **The scaled resolvents converge strongly to the identity.** For a C₀-semigroup with growth
bound `(omega, M)`, `lambda R(lambda) x → x` as `lambda → ∞`, for every `x`. -/
theorem tendsto_smul_resolventFun_apply (hb : S.HasGrowthBound omega M) (x : X) :
    Tendsto (fun lambda : ℝ => lambda • S.resolventFun hb lambda x) atTop (nhds x) := by
  have heq : ∀ᶠ lambda : ℝ in atTop,
      S.generator.resolvent lambda = S.resolventFun hb lambda := by
    filter_upwards [eventually_gt_atTop omega] with lambda hlt
    exact S.resolvent_generator_eq_resolventFun hb hlt
  have hzero : Tendsto (fun lambda : ℝ => ‖S.generator.resolvent lambda‖) atTop (nhds 0) := by
    have hdiv : Tendsto (fun lambda : ℝ => M / (lambda - omega)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop (-omega) tendsto_id)
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hdiv
    filter_upwards [heq, eventually_gt_atTop omega] with lambda h hlt
    rw [h]
    exact S.resolventFun_norm_le hb hlt
  have hbound : ∀ᶠ lambda : ℝ in atTop, ‖lambda • S.generator.resolvent lambda‖ ≤ 2 * M := by
    filter_upwards [heq, eventually_ge_atTop (2 * |omega| + 1)] with lambda h hlambda
    rw [h]
    exact S.norm_smul_resolventFun_le hb hlambda
  refine (LinearPMap.tendsto_smul_resolvent_apply ?_ hzero hbound S.dense_generator_domain
    x).congr' (heq.mono fun lambda h => by rw [h])
  filter_upwards [eventually_gt_atTop omega] with lambda hlt
  exact S.mem_continuousResolventSet_generator hb hlt

/-- If `f lambda → x`, then applying the scaled resolvent along the way does not change the
limit. This is the induction step behind the convergence of `lambdaⁿ R(lambda)ⁿ`. -/
private theorem tendsto_smul_resolventFun_comp (hb : S.HasGrowthBound omega M) {f : ℝ → X} {x : X}
    (hf : Tendsto f atTop (nhds x)) :
    Tendsto (fun lambda : ℝ => lambda • S.resolventFun hb lambda (f lambda)) atTop (nhds x) := by
  have hbound : ∀ᶠ lambda : ℝ in atTop, ‖lambda • S.resolventFun hb lambda‖ ≤ 2 * M := by
    filter_upwards [eventually_ge_atTop (2 * |omega| + 1)] with lambda hlambda
    exact S.norm_smul_resolventFun_le hb hlambda
  simpa only [smul_apply] using
    (ContinuousLinearMap.tendsto_apply_of_eventually_norm_le hbound
      (S.tendsto_smul_resolventFun_apply hb x) hf)

/-- **The iterated scaled resolvents converge strongly to the identity**:
`lambdaⁿ R(lambda)ⁿ x → x` as `lambda → ∞`. -/
theorem tendsto_pow_smul_resolventFun_pow_apply (hb : S.HasGrowthBound omega M) (n : ℕ) (x : X) :
    Tendsto (fun lambda : ℝ => (lambda ^ n) • ((S.resolventFun hb lambda ^ n) x)) atTop
      (nhds x) := by
  induction n with
  | zero => simp
  | succ n ih =>
      refine (S.tendsto_smul_resolventFun_comp hb ih).congr fun lambda => ?_
      simp only [map_smul, smul_smul, pow_succ', mul_apply_eq_comp]

/-- Density of `D(Aⁿ)` at a prescribed growth bound; the growth bound is only a device for
naming the resolvent, and `StronglyContinuousSemigroup.dense_domainPow` drops it. -/
private theorem dense_domainPow_of (hb : S.HasGrowthBound omega M) (n : ℕ) :
    Dense (S.generator.domainPow n : Set X) := by
  intro x
  refine mem_closure_of_tendsto (S.tendsto_pow_smul_resolventFun_pow_apply hb n x) ?_
  filter_upwards [eventually_gt_atTop omega] with lambda hlt
  refine Submodule.smul_mem _ _ ?_
  rw [← S.resolvent_generator_eq_resolventFun hb hlt]
  exact S.generator.resolvent_pow_mem_domainPow lambda n x

/-- **The iterated generator domains are dense.** For every `n`, the domain `D(Aⁿ)` of the
`n`-th iterate of the infinitesimal generator of a C₀-semigroup is dense in the whole space.

For `n = 1` this is `StronglyContinuousSemigroup.dense_domain`. -/
theorem dense_domainPow (n : ℕ) :
    Dense (S.generator.domainPow n : Set X) := by
  obtain ⟨omega, M, hb⟩ := S.existsGrowthBound
  exact S.dense_domainPow_of hb n

end StronglyContinuousSemigroup

end TauCeti.Semigroups

end

end
