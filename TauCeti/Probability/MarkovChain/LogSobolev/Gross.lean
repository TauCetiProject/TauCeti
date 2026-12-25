/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.HeatSemigroup
public import TauCeti.Probability.MarkovChain.LogSobolev.Hypercontractivity

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.LinearAlgebra.Matrix.MulVec.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.MeasureTheory.Measure.Bool
import TauCeti.Probability.MarkovChain.LogSobolev.TwoPoint

/-!
# Gross's theorem for finite Markov chains

Let `κ` be a Markov kernel on a finite state space, reversible for a probability measure `π`, with
heat semigroup `H_t = exp (t (P - 1))` and logarithmic Sobolev constant
`α = Kernel.logSobolevConstant κ π`. Gross's theorem says that the logarithmic Sobolev inequality
is equivalent to hypercontractivity of the semigroup: if `π` is not a point mass, then a real number
`c` satisfies `c ≤ α` exactly when `‖H_t f‖_q ≤ ‖f‖₂` for all functions `f`, all `t ≥ 0` and all
`q ≥ 2` with `q - 1 ≤ e ^ (4 c t)`
(`ProbabilityTheory.Kernel.IsReversible.forall_lpNorm_heatSemigroup_mulVec_le_iff`).

The implication from `c ≤ α` holds for every `π`, and from every exponent `p ≥ 1`:
`‖H_t f‖_q ≤ ‖f‖_p` when `t ≥ 0` and `q - 1 ≤ (p - 1) e ^ (4 c t)`
(`ProbabilityTheory.Kernel.IsReversible.lpNorm_heatSemigroup_mulVec_le`).

For positive `f` and `q(s) = 1 + (p - 1) e ^ (4 c s)`, the norm `‖H_s f‖_{q(s)}` has a nonpositive
derivative when `c ≤ α`, so it does not increase on `[0, ∞)`. A smaller exponent gives a smaller
norm, and a general `f` is reached from `|H_t f| ≤ H_t (|f| + ε)`. Conversely, if the norms with
`p = 2` are at most their value at `s = 0`, then their derivative there, which is
`‖f‖₂⁻¹ (c Ent_π(f²) - E(f))`, is nonpositive. This is the logarithmic Sobolev inequality with
constant `c` for positive functions, and these determine `α`.

## References

* D. Aldous and J. A. Fill, *Reversible Markov chains and random walks on graphs*, Chapter 8,
  Section 4, Theorem 24 in the form (57), with `u = 1 / (2 c)`, and Lemma 25. The
  statement there is for finite irreducible reversible chains and starts from `p = 2`. Here the
  chain may be reducible, the law need only not be a point mass, and since the same computation of
  the derivative covers every `p ≥ 1`, the bound is proved from `L^p`.
* L. Gross, *Logarithmic Sobolev inequalities*, American Journal of Mathematics 97 (1975),
  1061–1083, to whom the theorem is due in the Euclidean setting.
* P. Diaconis and L. Saloff-Coste, *Logarithmic Sobolev inequalities for finite Markov chains*,
  Annals of Applied Probability 6 (1996), 695–750, to whom it is due for finite chains.
-/

public section

open MeasureTheory
open scoped Matrix

namespace ProbabilityTheory.Kernel

/-- The exponent `q(s) = 1 + (p - 1) e ^ (4 c s)` satisfies `q′ = 4 c (q - 1)`. -/
private theorem hasDerivAt_exponent (c p s : ℝ) :
    HasDerivAt (fun s => 1 + (p - 1) * Real.exp (4 * c * s))
      (4 * c * (1 + (p - 1) * Real.exp (4 * c * s) - 1)) s := by
  refine ((((hasDerivAt_id s).const_mul (4 * c)).exp.const_mul (p - 1)).const_add 1).congr_deriv ?_
  simp only [id]
  ring

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
  {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S} [IsProbabilityMeasure π]

/-- **Hypercontractivity from the logarithmic Sobolev constant.** Let `κ` be a Markov kernel
reversible for a probability measure `π`, and let `c` be a real number at most its logarithmic
Sobolev constant. If `t ≥ 0`, `p ≥ 1` and `q - 1 ≤ (p - 1) e ^ (4 c t)`, then
`‖H_t f‖_q ≤ ‖f‖_p` for every `f`, with both norms taken in `π`. -/
theorem IsReversible.lpNorm_heatSemigroup_mulVec_le (hrev : κ.IsReversible π) {c : ℝ}
    (hc : c ≤ κ.logSobolevConstant π) {t p q : ℝ} (ht : 0 ≤ t) (hp : 1 ≤ p)
    (hq : q - 1 ≤ (p - 1) * Real.exp (4 * c * t)) (f : S → ℝ) :
    lpNorm (κ.heatSemigroup t *ᵥ f) (ENNReal.ofReal q) π ≤ lpNorm f (ENNReal.ofReal p) π := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  -- The function `g = |f| + ε` is positive, and `|H_t f| ≤ H_t g`.
  set g : S → ℝ := |f| + fun _ => ε
  have hg (x : S) : 0 < g x := by
    simpa only [g, Pi.add_apply, Pi.abs_apply] using add_pos_of_nonneg_of_pos (abs_nonneg (f x)) hε
  have hfg (x : S) : ‖(κ.heatSemigroup t *ᵥ f) x‖ ≤ (κ.heatSemigroup t *ᵥ g) x := by
    rw [Real.norm_eq_abs, ← Pi.abs_apply]
    exact (κ.abs_heatSemigroup_mulVec_le ht f).trans (Matrix.mulVec_mono
      (κ.heatSemigroup_apply_nonneg ht) (le_add_of_nonneg_right fun _ => hε.le)) x
  -- With the exponent `r s = 1 + (p - 1) e ^ (4 c s)`, the norm of `H_s g` does not increase.
  set r : ℝ → ℝ := fun s => 1 + (p - 1) * Real.exp (4 * c * s)
  have hderiv (s : ℝ) (hs : 0 ≤ s) := hrev.exists_hasDerivAt_lpNorm_ofReal_nonpos hc
    (hasDerivAt_pi.1 (κ.hasDerivAt_heatSemigroup_mulVec g s)) (hasDerivAt_exponent c p s) rfl
    (fun x => κ.heatSemigroup_mulVec_pos hs (fun y => (hg y).le) (hg x))
    (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 hp) (Real.exp_pos _).le))
  choose! d hd0 hd using hderiv
  have hanti : AntitoneOn (fun s => lpNorm (κ.heatSemigroup s *ᵥ g) (ENNReal.ofReal (r s)) π)
      (Set.Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hd s (interior_subset hs)).hasDerivWithinAt)
      fun s hs => hd0 s (interior_subset hs)
  calc lpNorm (κ.heatSemigroup t *ᵥ f) (ENNReal.ofReal q) π
      ≤ lpNorm (κ.heatSemigroup t *ᵥ f) (ENNReal.ofReal (r t)) π :=
        lpNorm_le_lpNorm_of_exponent_le
          (ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.1 hq)) .of_discrete
    _ ≤ lpNorm (κ.heatSemigroup t *ᵥ g) (ENNReal.ofReal (r t)) π :=
        lpNorm_mono_real .of_discrete hfg
    _ ≤ lpNorm g (ENNReal.ofReal p) π := by
        simpa [r] using hanti Set.self_mem_Ici ht ht
    _ ≤ lpNorm |f| (ENNReal.ofReal p) π + lpNorm (fun _ => ε) (ENNReal.ofReal p) π :=
        lpNorm_add_le .of_discrete (ENNReal.one_le_ofReal.2 hp)
    _ = lpNorm f (ENNReal.ofReal p) π + ε := by
        rw [lpNorm_abs .of_discrete, lpNorm_const
          (ENNReal.ofReal_pos.2 (one_pos.trans_le hp)).ne' (IsProbabilityMeasure.ne_zero π)]
        simp [abs_of_pos hε]

/-- **Gross's theorem.** Let `κ` be a Markov kernel on a finite state space, reversible for a
probability measure `π` that is not a point mass. For every real `c`, the bound
`‖H_t f‖_q ≤ ‖f‖₂` holds for all `t ≥ 0`, all `q ≥ 2` with `q - 1 ≤ e ^ (4 c t)` and all `f` if
and only if `c` is at most the logarithmic Sobolev constant of `κ` and `π`. -/
theorem IsReversible.forall_lpNorm_heatSemigroup_mulVec_le_iff (hrev : κ.IsReversible π)
    (hπ : ∀ x, π.real {x} < 1) (c : ℝ) :
    (∀ t, 0 ≤ t → ∀ q, 2 ≤ q → q - 1 ≤ Real.exp (4 * c * t) → ∀ f : S → ℝ,
      lpNorm (κ.heatSemigroup t *ᵥ f) (ENNReal.ofReal q) π ≤ lpNorm f 2 π) ↔
      c ≤ κ.logSobolevConstant π := by
  refine ⟨fun h => ?_, fun hc t ht q _ hq f => ?_⟩
  swap
  · simpa using hrev.lpNorm_heatSemigroup_mulVec_le hc ht one_le_two (by linarith) f
  rcases le_or_gt c 0 with hc | hc
  · exact hc.trans (κ.logSobolevConstant_nonneg π)
  refine κ.le_logSobolevConstant_of_mul_entropy_sq_le_dirichletForm_of_pos π
    (π.exists_entropy_sq_ne_zero_of_forall_measureReal_singleton_lt_one hπ) fun f hf => ?_
  -- Along `q s = 1 + e ^ (4 c s)` the norm of `H_s f` is largest at `s = 0` among `s ≥ 0`, so its
  -- derivative there is nonpositive.
  have hd := hrev.hasDerivAt_lpNorm_ofReal_of_eq_two
    (hasDerivAt_pi.1 (κ.hasDerivAt_heatSemigroup_mulVec f 0)) (hasDerivAt_exponent c 2 0)
    (by simpa using hf) (by norm_num)
  have hmax : IsLocalMaxOn (fun s => lpNorm (κ.heatSemigroup s *ᵥ f)
      (ENNReal.ofReal (1 + (2 - 1) * Real.exp (4 * c * s))) π) (Set.Ici 0) 0 := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hexp : 1 ≤ Real.exp (4 * c * s) := Real.one_le_exp (mul_nonneg (by positivity) hs)
    simpa [one_add_one_eq_two] using h s hs _ (by linarith) (by linarith) f
  have hle := hmax.hasDerivWithinAt_Ici_nonpos hd.hasDerivWithinAt
  have hnorm : 0 < lpNorm f 2 π := by
    refine lpNorm_nonneg.lt_of_ne' fun h0 => ?_
    obtain ⟨x, hx⟩ := ((lpNorm_eq_zero .of_discrete two_ne_zero).1 h0).exists
    exact (hf x).ne' (by rwa [Pi.zero_apply] at hx)
  rw [heatSemigroup_zero, Matrix.one_mulVec, mul_zero, Real.exp_zero] at hle
  linarith [nonpos_of_mul_nonpos_right hle (inv_pos.2 hnorm)]

/-! ### Examples -/

/-- On at least two states a law that charges every state is not a point mass, so Gross's theorem
applies to it. -/
example [Nontrivial S] (hrev : κ.IsReversible π) (hπ : ∀ x, 0 < π.real {x}) (c : ℝ) :
    (∀ t, 0 ≤ t → ∀ q, 2 ≤ q → q - 1 ≤ Real.exp (4 * c * t) → ∀ f : S → ℝ,
      lpNorm (κ.heatSemigroup t *ᵥ f) (ENNReal.ofReal q) π ≤ lpNorm f 2 π) ↔
      c ≤ κ.logSobolevConstant π := by
  refine hrev.forall_lpNorm_heatSemigroup_mulVec_le_iff (fun x => ?_) c
  obtain ⟨y, hy⟩ := exists_ne x
  simpa using Finset.single_lt_sum (f := fun x => π.real {x}) hy (Finset.mem_univ x)
    (Finset.mem_univ y) (hπ y) fun _ _ _ => measureReal_nonneg

/-- On one state the logarithmic Sobolev constant is `0`, while the bound holds for all `q ≥ 2` and
all `t`, whatever `c` is: the equivalence needs a law that is not a point mass. -/
example [Subsingleton S] :
    κ.logSobolevConstant π = 0 ∧ ∀ t q : ℝ, 2 ≤ q → ∀ f : S → ℝ,
      lpNorm (κ.heatSemigroup t *ᵥ f) (ENNReal.ofReal q) π ≤ lpNorm f 2 π := by
  refine ⟨κ.logSobolevConstant_eq_zero_of_subsingleton π, fun t q hq f => ?_⟩
  obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure π
  have hf : f = fun _ => f x := funext fun y => congrArg f (Subsingleton.elim y x)
  have hq0 : 0 < q := two_pos.trans_le hq
  rw [κ.heatSemigroup_of_subsingleton, Matrix.one_mulVec, hf]
  simp [hq0]

/-- The identity kernel is reversible for every law and has logarithmic Sobolev constant `0`, so
for a law that is not a point mass the bound fails for every `c > 0`. -/
example (hπ : ∀ x, π.real {x} < 1) {c : ℝ} (hc : 0 < c) :
    ¬ ∀ t, 0 ≤ t → ∀ q, 2 ≤ q → q - 1 ≤ Real.exp (4 * c * t) → ∀ f : S → ℝ,
      lpNorm ((Kernel.id : Kernel S S).heatSemigroup t *ᵥ f) (ENNReal.ofReal q) π ≤
        lpNorm f 2 π := by
  rw [(isReversible_id π).forall_lpNorm_heatSemigroup_mulVec_le_iff hπ,
    logSobolevConstant_eq_zero_of_forall_dirichletForm_eq_zero, not_le]
  · exact hc
  · intro f
    simp [(Invariant.id π).dirichletForm_eq_sum_sub_sum_mulVec]

/-- The chain that redraws from the uniform law on two points has logarithmic Sobolev constant
`1/2`, so `‖H_t f‖_q ≤ ‖f‖₂` for `t ≥ 0` and `q - 1 ≤ e ^ (2 t)`. -/
example (ν : Measure Bool) [IsProbabilityMeasure ν] (hν : ν.real {false} = 1 / 2) {t q : ℝ}
    (ht : 0 ≤ t) (hq : q - 1 ≤ Real.exp (2 * t)) (f : Bool → ℝ) :
    lpNorm ((Kernel.const Bool ν).heatSemigroup t *ᵥ f) (ENNReal.ofReal q) ν ≤ lpNorm f 2 ν := by
  have hrev : (Kernel.const Bool ν).IsReversible ν :=
    isReversible_iff_singleton.2 fun x y => by simp only [const_apply, mul_comm]
  have hν' : ν.real {true} = 1 / 2 := by
    rw [probReal_singleton_true_eq_one_sub, hν]
    norm_num
  have hα : (Kernel.const Bool ν).logSobolevConstant ν = 1 / 2 := by
    simp only [logSobolevConstant_bool, const_apply, hν, hν', Real.twoPointConstant_half]
    norm_num
  simpa using hrev.lpNorm_heatSemigroup_mulVec_le hα.ge ht one_le_two (hq.trans_eq (by ring_nf)) f

end ProbabilityTheory.Kernel
