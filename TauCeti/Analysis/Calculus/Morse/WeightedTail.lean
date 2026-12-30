/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.Linearization
public import TauCeti.Analysis.Calculus.Morse.Lojasiewicz.UniformDecay
public import TauCeti.Analysis.ODE.TrajectoryOperator.FreeEndpoint
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds

/-!
# The weighted-tail condition along a negative gradient trajectory

Let `γ` be a negative gradient trajectory of a `C²` function `f` on a real Hilbert space `E`,
`γ' = -∇f(γ)`, running from a critical point `p` at `-∞` to a critical point `q` at `+∞`. Its
linearized equation is `ξ' + Hess f(γ) ξ = 0`. When `p` and `q` lie on critical manifolds `C` and
`D` of a Morse–Bott function, the trajectories near `γ` converge to other points of `C` and `D`,
and the linearized operator is studied on exponentially weighted spaces with free endpoint
variables `v ∈ ker Hess f(p) = T_p C` at `-∞` and `v ∈ ker Hess f(q) = T_q D` at `+∞`, extended
into the line by cutoffs `χ`. Such a variable contributes the end tail
`TauCeti.endTail w χ (.id ℝ E) (Hess f ∘ γ) v = exp w • (χ' • v + χ • Hess f(γ) v)`, the weighted
image of `χ • v` under the linearized operator, and the extended operator is defined only when these
end tails lie in `Lᵖ`: this is the *weighted-tail condition* (`TauCeti.memLp_endTail`).

The estimates at each end apply to a continuous path `γ` that solves the negative gradient
equation only near that end, on `(-∞, T)` or `(T, ∞)`. The cutoff may extend past this ray.
Continuity gives a bound on the remaining compact part of its support.

For a `C²` function `f`, assume in addition that it is
`C³` at the ends and satisfies there the Łojasiewicz gradient inequality with exponent `1 / 2`,
`lam * (f p - f x) ≤ ‖∇f x‖ ^ 2` near the negative end `p` and
`lam * (f x - f q) ≤ ‖∇f x‖ ^ 2` near the positive end `q`, with a positive constant at each
end. The stronger two-sided inequality holds at a nondegenerate critical point
(`TauCeti.IsNondegenerateCriticalPoint.exists_mul_abs_sub_le_norm_gradient_sq`) and, in product
coordinates, at a point of a Morse–Bott critical manifold with finite-dimensional normal directions
(`TauCeti.exists_mul_abs_sub_le_norm_fderiv_sq_of_ker_le`). The path then converges
exponentially to the specified ends
(`IsCompact.exists_pos_forall_norm_sub_le_mul_exp_atBot` and its `atTop` companion). The Hessian
along the path has the same decay rate since it is Lipschitz near the ends
(`ContDiffAt.exists_norm_hessianOperator_sub_le_of_norm_sub_le`):
`‖Hess f(γ s) - Hess f(p)‖ ≤ C exp (κ s)` as `s → -∞`, for some rate `κ > 0`. Since the Hessian
along `γ` is continuous, this bound extends, with a larger constant, to every half-line
`s ≤ b` in the two-sided form `C' exp (-κ |s|)`
(`Continuous.exists_forall_le_mul_exp_neg_mul_abs_of_eventually_atBot`). Take a `C¹` cutoff `χ`
bounded by one with compactly supported derivative and with support in `(-∞, b]`. If a continuous
weight grows at most like `δ |s| + c` there, with `δ < κ`, the Hessian term for each free
variable is dominated by `C'' exp (-(κ - δ) |s|)`. The cutoff derivative term is continuous
with compact support. The same argument at the positive end uses support in `[b, ∞)`.

For these cutoffs and continuous weights of growth rate less than `κ` at the given end, the
end tails of all free variables in the kernel of the limiting Hessian lie in `Lʳ` for every `r ≠ 0`
(`IsIntegralCurveOn.exists_forall_memLp_endTail_hessianOperator_atBot` and
`IsIntegralCurveOn.exists_forall_memLp_endTail_hessianOperator_atTop`). These are the hypotheses
`hmem` of the extended operator `TauCeti.WeakDerivStep.endTailL` along `γ`, used for instance in
the surjectivity theorem `TauCeti.range_coprod_endTailL_sup_metricVariations_eq_top` for the
transversality of trajectories between critical manifolds. For the Fredholm theory the weights are
also chosen below the smallest nonzero eigenvalue of the limiting Hessians; this file imposes no
such condition.

The rate `κ` can be chosen once for a whole family of trajectories. If `K` is a compact set at
a common level, at each point of which `f` is `C³` and satisfies the positive-end inequality,
then one rate `κ > 0` of exponential convergence serves every trajectory ending on `K`
(`IsCompact.exists_pos_forall_norm_sub_le_mul_exp_atTop`). So a single weight slope `δ < κ`
satisfies the weighted-tail condition along all trajectories ending on `K`
(`IsCompact.exists_forall_memLp_endTail_hessianOperator_atTop`). The negative-end inequality
gives the corresponding result for trajectories emanating from `K`
(`IsCompact.exists_forall_memLp_endTail_hessianOperator_atBot`). The theorems for a single
trajectory are the case where `K` is the singleton of its end.

## Main results

* `IsIntegralCurveOn.exists_forall_memLp_endTail_hessianOperator_atBot`,
  `IsIntegralCurveOn.exists_forall_memLp_endTail_hessianOperator_atTop`: the weighted-tail
  condition at either end of a continuous path solving the equation there, for slopes below a rate
  `κ > 0` of exponential convergence.
* `IsCompact.exists_forall_memLp_endTail_hessianOperator_atBot`,
  `IsCompact.exists_forall_memLp_endTail_hessianOperator_atTop`: the same with one rate `κ` for
  all such paths emanating from, or ending on, a compact set at a common level.

## References

* F. Bourgeois, *A Morse–Bott approach to contact homology*, PhD thesis, Stanford, 2002,
  Chapter 4 (exponential convergence to Morse–Bott asymptotics, and the weighted spaces with free
  asymptotic variables).
* M. Schwarz, *Morse Homology*, Birkhäuser, 1993, Chapter 2 (the exponential convergence of
  trajectories that places them in the weighted spaces).
-/

public section

open Filter MeasureTheory Set TauCeti
open scoped ENNReal Gradient Topology

namespace Continuous

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ} {γ : ℝ → E} {p : E}

/-- The common step of the two ends: a two-sided exponential bound for `Hess f(γ) - Hess f(p)` on
the support of the cutoff, at a rate `κ` larger than the slope `δ` of the weight there, gives the
weighted-tail condition for every free variable in the kernel of `Hess f(p)`. -/
private theorem memLp_endTail_hessianOperator_of_forall_le
    (hγ : Continuous γ) (hf : ContDiff ℝ 2 f) {w χ : ℝ → ℝ} {c δ κ C : ℝ}
    (hw : Continuous w) (hχ : ContDiff ℝ 1 χ) (hχ' : HasCompactSupport (deriv χ))
    (hχ₁ : ∀ s, |χ s| ≤ 1) (hwδ : ∀ s ∈ Function.support χ, w s ≤ δ * |s| + c) (hδ : δ < κ)
    (hC : ∀ s ∈ Function.support χ,
      ‖hessianOperator f (γ s) - hessianOperator f p‖ ≤ C * Real.exp (-(κ * |s|)))
    {v : E} (hv : hessianOperator f p v = 0) (r : ℝ≥0∞) (hr : r ≠ 0) :
    MemLp (endTail w χ (.id ℝ E) (fun s ↦ hessianOperator f (γ s)) v) r := by
  have hA : Continuous fun s ↦ hessianOperator f (γ s) :=
    (hf.contDiff_hessianOperator (m := 0) (by norm_num)).continuous.comp hγ
  -- The bound at a point of the support shows `C ≥ 0`; off the support the end tail vanishes.
  rcases (Function.support χ).eq_empty_or_nonempty with hsupp | ⟨s₀, hs₀⟩
  · have hzero : endTail w χ (.id ℝ E) (fun s ↦ hessianOperator f (γ s)) v = 0 := by
      ext s
      simp [endTail_apply, Function.support_eq_empty_iff.1 hsupp]
    rw [hzero]
    exact MemLp.zero
  have hC₀ : 0 ≤ C :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hC s₀ hs₀)) (Real.exp_pos _)
  exact memLp_endTail hr hw hχ hχ' hA hv (sub_pos.2 hδ)
    (exp_mul_abs_mul_norm_sub_le hχ₁ hC₀ hwδ hC)

end Continuous

namespace IsCompact

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ} {K : Set E} {a : ℝ}

/-- **One weight slope for all trajectories from a compact subset of a level set.** Let `K` be a
compact set on which the `C²` function `f` takes the value `a`, and at each point `p` of which `f`
is `C³` and for some `lam > 0` satisfies the bound `lam * (f p - f x) ≤ ‖∇f x‖ ^ 2`. There is a
rate `κ > 0` such that for every continuous path `γ` solving the negative gradient equation
on `(-∞, T)` and converging at `-∞` to `p ∈ K`, every continuous weight `w` growing at most like
`δ |s| + c` with `δ < κ` on the support of a `C¹` cutoff `χ` vanishing on a half-line `(b, ∞)`,
with `|χ| ≤ 1` and compactly supported derivative, and every free variable `v ∈ ker Hess f(p)`,
the end tail of `v` lies in `Lʳ` for every `r ≠ 0`. -/
theorem exists_forall_memLp_endTail_hessianOperator_atBot (hK : IsCompact K)
    (hf : ContDiff ℝ 2 f) (hf₃ : ∀ p ∈ K, ContDiffAt ℝ 3 f p) (hfK : ∀ p ∈ K, f p = a)
    (hloj : ∀ p ∈ K, ∃ lam > 0, ∀ᶠ x in 𝓝 p, lam * (f p - f x) ≤ ‖∇ f x‖ ^ 2) :
    ∃ κ > 0, ∀ {γ : ℝ → E} {p : E} {T : ℝ}, Continuous γ →
      IsIntegralCurveOn γ (fun _ x ↦ -∇ f x) (Iio T) → p ∈ K → Tendsto γ atBot (𝓝 p) →
      ∀ {w χ : ℝ → ℝ} {b c δ : ℝ}, Continuous w → ContDiff ℝ 1 χ →
        HasCompactSupport (deriv χ) → (∀ s, |χ s| ≤ 1) → Function.support χ ⊆ Iic b →
        (∀ s ∈ Function.support χ, w s ≤ δ * |s| + c) → δ < κ →
        ∀ {v : E}, hessianOperator f p v = 0 → ∀ r : ℝ≥0∞, r ≠ 0 →
          MemLp (endTail w χ (.id ℝ E) (fun s ↦ hessianOperator f (γ s)) v) r := by
  obtain ⟨κ, hκ, hrate⟩ := hK.exists_pos_forall_norm_sub_le_mul_exp_atBot hfK
    (.of_forall fun x ↦ hf.differentiable (by norm_num) x) hloj
  refine ⟨κ, hκ, fun {γ p _} hγc hγ hpK hp _ _ b _ _ hw hχ hχ' hχ₁ hsupp hwδ hδ _ hv r hr ↦ ?_⟩
  -- An eventual bound at rate `κ` for `Hess f(γ s) - Hess f(p)`, made global on `(-∞, b]`.
  obtain ⟨C, -, hC⟩ := hrate hγ hpK hp
  obtain ⟨L, -, hdecay⟩ := (hf₃ p hpK).exists_norm_hessianOperator_sub_le_of_norm_sub_le hp hC
  have hA : Continuous fun s ↦ ‖hessianOperator f (γ s) - hessianOperator f p‖ :=
    (((hf.contDiff_hessianOperator (m := 0) (by norm_num)).continuous.comp hγc).sub
      continuous_const).norm
  obtain ⟨C', hC'⟩ := hA.exists_forall_le_mul_exp_neg_mul_abs_of_eventually_atBot (C := L * C)
    hκ.le (by simpa only [mul_assoc] using hdecay) b
  exact hγc.memLp_endTail_hessianOperator_of_forall_le hf hw hχ hχ' hχ₁ hwδ hδ
    (fun s hs ↦ hC' s (hsupp hs)) hv r hr

/-- **One weight slope for trajectories ending on a compact subset of a level set.** Let `K` be a
compact set on which the `C²` function `f` takes the value `a`, and at each point `q` of which `f`
is `C³` and for some `lam > 0` satisfies the bound `lam * (f x - f q) ≤ ‖∇f x‖ ^ 2`. There is a
rate `κ > 0` such that for every continuous path `γ` solving the negative gradient equation
on `(T, ∞)` and converging at `+∞` to `q ∈ K`, every continuous weight `w` growing at most like
`δ |s| + c` with `δ < κ` on the support of a `C¹` cutoff `χ` vanishing on a half-line `(-∞, b)`,
with `|χ| ≤ 1` and compactly supported derivative, and every free variable `v ∈ ker Hess f(q)`,
the end tail of `v` lies in `Lʳ` for every `r ≠ 0`. -/
theorem exists_forall_memLp_endTail_hessianOperator_atTop (hK : IsCompact K)
    (hf : ContDiff ℝ 2 f) (hf₃ : ∀ p ∈ K, ContDiffAt ℝ 3 f p) (hfK : ∀ p ∈ K, f p = a)
    (hloj : ∀ q ∈ K, ∃ lam > 0, ∀ᶠ x in 𝓝 q, lam * (f x - f q) ≤ ‖∇ f x‖ ^ 2) :
    ∃ κ > 0, ∀ {γ : ℝ → E} {q : E} {T : ℝ}, Continuous γ →
      IsIntegralCurveOn γ (fun _ x ↦ -∇ f x) (Ioi T) → q ∈ K → Tendsto γ atTop (𝓝 q) →
      ∀ {w χ : ℝ → ℝ} {b c δ : ℝ}, Continuous w → ContDiff ℝ 1 χ →
        HasCompactSupport (deriv χ) → (∀ s, |χ s| ≤ 1) → Function.support χ ⊆ Ici b →
        (∀ s ∈ Function.support χ, w s ≤ δ * |s| + c) → δ < κ →
        ∀ {v : E}, hessianOperator f q v = 0 → ∀ r : ℝ≥0∞, r ≠ 0 →
          MemLp (endTail w χ (.id ℝ E) (fun s ↦ hessianOperator f (γ s)) v) r := by
  obtain ⟨κ, hκ, hrate⟩ := hK.exists_pos_forall_norm_sub_le_mul_exp_atTop hfK
    (.of_forall fun x ↦ hf.differentiable (by norm_num) x) hloj
  refine ⟨κ, hκ, fun {γ q _} hγc hγ hqK hq _ _ b _ _ hw hχ hχ' hχ₁ hsupp hwδ hδ _ hv r hr ↦ ?_⟩
  -- An eventual bound at rate `κ` for `Hess f(γ s) - Hess f(q)`, made global on `[b, ∞)`.
  obtain ⟨C, -, hC⟩ := hrate hγ hqK hq
  obtain ⟨L, -, hdecay⟩ := (hf₃ q hqK).exists_norm_hessianOperator_sub_le_of_norm_sub_le hq hC
  have hA : Continuous fun s ↦ ‖hessianOperator f (γ s) - hessianOperator f q‖ :=
    (((hf.contDiff_hessianOperator (m := 0) (by norm_num)).continuous.comp hγc).sub
      continuous_const).norm
  obtain ⟨C', hC'⟩ := hA.exists_forall_le_mul_exp_neg_mul_abs_of_eventually_atTop (C := L * C)
    hκ.le (by simpa only [mul_assoc] using hdecay) b
  exact hγc.memLp_endTail_hessianOperator_of_forall_le hf hw hχ hχ' hχ₁ hwδ hδ
    (fun s hs ↦ hC' s (hsupp hs)) hv r hr

end IsCompact

namespace IsIntegralCurveOn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ} {γ : ℝ → E} {p : E}

/-- **The weighted-tail condition at the negative end.** Let `γ` be continuous, solve the
negative gradient equation for a `C²` function `f` on `(-∞, T)`, and converge at `-∞` to a point
`p` at which `f` is `C³` and for some `lam > 0` satisfies the bound
`lam * (f p - f x) ≤ ‖∇f x‖ ^ 2`. There is a rate `κ > 0` such that for every continuous weight
`w` growing at most like `δ |s| + c` with `δ < κ` on the support of a `C¹` cutoff `χ` vanishing on
a half-line `(b, ∞)`, with `|χ| ≤ 1` and compactly supported derivative, the end tail of every
free variable `v ∈ ker Hess f(p)` lies in `Lʳ` for every `r ≠ 0`. -/
theorem exists_forall_memLp_endTail_hessianOperator_atBot {T : ℝ}
    (hγ : IsIntegralCurveOn γ (fun _ x ↦ -∇ f x) (Iio T)) (hγc : Continuous γ)
    (hf : ContDiff ℝ 2 f) (hp : ContDiffAt ℝ 3 f p)
    (hloj : ∃ lam > 0, ∀ᶠ x in 𝓝 p, lam * (f p - f x) ≤ ‖∇ f x‖ ^ 2)
    (hbot : Tendsto γ atBot (𝓝 p)) :
    ∃ κ > 0, ∀ {w χ : ℝ → ℝ} {b c δ : ℝ}, Continuous w → ContDiff ℝ 1 χ →
      HasCompactSupport (deriv χ) → (∀ s, |χ s| ≤ 1) → Function.support χ ⊆ Iic b →
      (∀ s ∈ Function.support χ, w s ≤ δ * |s| + c) → δ < κ →
      ∀ {v : E}, hessianOperator f p v = 0 → ∀ r : ℝ≥0∞, r ≠ 0 →
        MemLp (endTail w χ (.id ℝ E) (fun s ↦ hessianOperator f (γ s)) v) r :=
  (isCompact_singleton.exists_forall_memLp_endTail_hessianOperator_atBot hf (by simpa using hp)
    (fun _ ↦ congrArg f) (by simpa using hloj)).imp fun _ ⟨hκ, h⟩ ↦ ⟨hκ, h hγc hγ rfl hbot⟩

/-- **The weighted-tail condition at the positive end.** Let `γ` be continuous, solve the
negative gradient equation for a `C²` function `f` on `(T, ∞)`, and converge at `+∞` to a point
`q` at which `f` is `C³` and for some `lam > 0` satisfies the bound
`lam * (f x - f q) ≤ ‖∇f x‖ ^ 2`. There is a rate `κ > 0` such that for every continuous weight
`w` growing at most like `δ |s| + c` with `δ < κ` on the support of a `C¹` cutoff `χ` vanishing on
a half-line `(-∞, b)`, with `|χ| ≤ 1` and compactly supported derivative, the end tail of every
free variable `v ∈ ker Hess f(q)` lies in `Lʳ` for every `r ≠ 0`. -/
theorem exists_forall_memLp_endTail_hessianOperator_atTop {T : ℝ}
    (hγ : IsIntegralCurveOn γ (fun _ x ↦ -∇ f x) (Ioi T)) (hγc : Continuous γ)
    (hf : ContDiff ℝ 2 f) {q : E}
    (hq : ContDiffAt ℝ 3 f q)
    (hloj : ∃ lam > 0, ∀ᶠ x in 𝓝 q, lam * (f x - f q) ≤ ‖∇ f x‖ ^ 2)
    (htop : Tendsto γ atTop (𝓝 q)) :
    ∃ κ > 0, ∀ {w χ : ℝ → ℝ} {b c δ : ℝ}, Continuous w → ContDiff ℝ 1 χ →
      HasCompactSupport (deriv χ) → (∀ s, |χ s| ≤ 1) → Function.support χ ⊆ Ici b →
      (∀ s ∈ Function.support χ, w s ≤ δ * |s| + c) → δ < κ →
      ∀ {v : E}, hessianOperator f q v = 0 → ∀ r : ℝ≥0∞, r ≠ 0 →
        MemLp (endTail w χ (.id ℝ E) (fun s ↦ hessianOperator f (γ s)) v) r :=
  (isCompact_singleton.exists_forall_memLp_endTail_hessianOperator_atTop hf (by simpa using hq)
    (fun _ ↦ congrArg f) (by simpa using hloj)).imp fun _ ⟨hκ, h⟩ ↦ ⟨hκ, h hγc hγ rfl htop⟩

end IsIntegralCurveOn
