/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.MinMax
public import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Instances.ENNReal.Lemmas
import TauCeti.Analysis.Normed.Operator.FiniteDimensional

/-!
# Approximation numbers under strong convergence

Let `X : E → F` be a bounded operator from a Hilbert space to an inner product space, and let
operators `T_i : E → F` converge strongly to `X` along a filter. Then every approximation number
of `X` is at most the lower limit of the approximation numbers of the `T_i`
(`TauCeti.singularValue_le_liminf_singularValue_of_tendsto`). For instance the `T_i` can be the
compressions `Q_i X P_i`, where `P_i` and eventually uniformly bounded `Q_i` converge strongly to
the identities (`ContinuousLinearMap.tendsto_comp_apply_of_eventually_norm_le`).

For `r < aₙ(X)` the operator `X` is `s`-coercive, for some `s > r`, on an `(n + 1)`-dimensional
subspace `V` (`TauCeti.HasMinMaxLowerBound.of_completeSpace`). On the finite-dimensional `V` the
strong convergence `T_i → X` holds in operator norm
(`ContinuousLinearMap.tendsto_opNorm_zero_of_forall_tendsto_zero`), so the `T_i` are eventually
`(s + r)/2`-coercive on `V`, and `r < aₙ(T_i)` eventually
(`TauCeti.eventually_lt_singularValue_of_tendsto`).

The case `n = 0` is the lower semicontinuity of the operator norm under strong convergence,
`‖X‖ ≤ liminf ‖T_i‖` (`TauCeti.enorm_le_liminf_enorm_of_tendsto`).
-/

public section

noncomputable section

open Filter
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  {ι : Type*} {l : Filter ι} {T : ι → E →L[𝕜] F} {X : E →L[𝕜] F}

/-- **Approximation numbers under strong convergence.** If `T_i` converges strongly to `X` and
`r < aₙ(X)`, then eventually `r < aₙ(T_i)`. -/
theorem eventually_lt_singularValue_of_tendsto (hT : ∀ x, Tendsto (fun i ↦ T i x) l (𝓝 (X x)))
    (n : ℕ) {r : ℝ} (hr : r < X.singularValue n) :
    ∀ᶠ i in l, r < (T i).singularValue n := by
  rcases lt_or_ge r 0 with hr0 | hr0
  · exact Eventually.of_forall fun i ↦ hr0.trans_le (NNReal.coe_nonneg _)
  obtain ⟨s, hrs, v, hv, hvs⟩ :=
    hasMinMaxLowerBound_iff.mp (HasMinMaxLowerBound.of_completeSpace (𝕜 := 𝕜) (E := E) (F := F))
      X n hr0 hr
  set V := Submodule.span 𝕜 (Set.range v)
  have : FiniteDimensional 𝕜 V := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range v)
  -- The strong convergence holds in operator norm on the finite-dimensional `V`.
  have hV := ContinuousLinearMap.tendsto_opNorm_zero_of_forall_tendsto_zero
    (T := fun i ↦ (T i - X).comp V.subtypeL) fun x ↦ by simpa using (hT x).sub_const (X x)
  filter_upwards [hV.eventually (eventually_le_nhds (half_pos (sub_pos.2 hrs)))] with i hi
  have hc : (s + r) / 2 ≤ (T i).singularValue n := by
    refine ContinuousLinearMap.le_singularValue_of_linearIndependent _ hv fun x hx ↦ ?_
    have h₁ := hvs x hx
    have h₂ : ‖(T i - X) x‖ ≤ (s - r) / 2 * ‖x‖ := by
      simpa using ((T i - X).comp V.subtypeL).le_of_opNorm_le hi ⟨x, hx⟩
    have h₃ : ‖X x‖ ≤ ‖T i x‖ + ‖(T i - X) x‖ :=
      calc ‖X x‖ = ‖T i x - (T i - X) x‖ := by simp
        _ ≤ _ := norm_sub_le _ _
    nlinarith [norm_nonneg x]
  linarith

/-- **Approximation numbers are lower semicontinuous under strong convergence.** If `T_i`
converges strongly to `X`, then `aₙ(X) ≤ liminf_i aₙ(T_i)`. -/
theorem singularValue_le_liminf_singularValue_of_tendsto
    (hT : ∀ x, Tendsto (fun i ↦ T i x) l (𝓝 (X x))) (n : ℕ) :
    (X.singularValue n : ℝ≥0∞) ≤ liminf (fun i ↦ ((T i).singularValue n : ℝ≥0∞)) l := by
  refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ le_liminf_of_le (by isBoundedDefault) ?_
  lift c to ℝ≥0 using hc.ne_top
  have hc' : (c : ℝ) < X.singularValue n := by exact_mod_cast hc
  filter_upwards [eventually_lt_singularValue_of_tendsto hT n hc'] with i hi
  exact_mod_cast hi.le

/-- **The operator norm under strong convergence.** If `T_i` converges strongly to `X`, then
`‖X‖ ≤ liminf_i ‖T_i‖`. This is the case `n = 0` of
`TauCeti.singularValue_le_liminf_singularValue_of_tendsto`, the part of the Schatten compression
bound that survives at `p = ∞`. -/
theorem enorm_le_liminf_enorm_of_tendsto (hT : ∀ x, Tendsto (fun i ↦ T i x) l (𝓝 (X x))) :
    ‖X‖ₑ ≤ liminf (fun i ↦ ‖T i‖ₑ) l := by
  simpa only [ContinuousLinearMap.singularValue_zero, eNorm_eq_nnNorm] using
    singularValue_le_liminf_singularValue_of_tendsto hT 0

end TauCeti
