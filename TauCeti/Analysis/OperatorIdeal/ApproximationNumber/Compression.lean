/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.MinMax
public import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Instances.ENNReal.Lemmas
import TauCeti.Analysis.LocallyConvex.StrongOperatorTopology.Basic
import TauCeti.Analysis.Normed.Operator.FiniteDimensional

/-!
# Approximation numbers of strongly convergent compressions

Let `X : E → F` be a bounded operator from a Hilbert space to an inner product space, and let
`P_i` on `E` converge strongly to the identity and eventually uniformly bounded `Q_i` on `F`
converge strongly to the identity along a filter, for instance finite-rank orthogonal projections
increasing to the identities. Then every approximation number of `X` is at most the lower limit
of the approximation numbers of the compressions `Q_i X P_i`
(`TauCeti.singularValue_le_liminf_singularValue_comp_comp`).

For `r < aₙ(X)` the operator `X` is `s`-coercive, for some `s > r`, on an `(n + 1)`-dimensional
subspace `V` (`TauCeti.HasMinMaxLowerBound.of_completeSpace`). The compressions `Q_i X P_i`
converge strongly to `X` (`ContinuousLinearMap.tendsto_comp_apply_of_eventually_norm_le`), and on
the finite-dimensional `V` this convergence holds in operator norm
(`ContinuousLinearMap.tendsto_opNorm_zero_of_forall_tendsto_zero`), so the compressions are
eventually `(s + r)/2`-coercive on `V`, and `r < aₙ(Q_i X P_i)` eventually
(`TauCeti.eventually_lt_singularValue_comp_comp`).

The case `n = 0` is the lower semicontinuity of the operator norm along compressions,
`‖X‖ ≤ liminf ‖Q_i X P_i‖` (`TauCeti.enorm_le_liminf_enorm_comp_comp`).
-/

public section

noncomputable section

open Filter
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  {ι : Type*} {l : Filter ι} {P : ι → E →L[𝕜] E} {Q : ι → F →L[𝕜] F}

/-- **Approximation numbers under strongly convergent compressions.** If `P_i` converges strongly
to the identity, eventually uniformly bounded `Q_i` converge strongly to the identity and
`r < aₙ(X)`, then eventually `r < aₙ(Q_i X P_i)`. -/
theorem eventually_lt_singularValue_comp_comp {C : ℝ} (hQ : ∀ᶠ i in l, ‖Q i‖ ≤ C)
    (hQt : ∀ y, Tendsto (fun i ↦ Q i y) l (𝓝 y)) (hPt : ∀ x, Tendsto (fun i ↦ P i x) l (𝓝 x))
    (X : E →L[𝕜] F) (n : ℕ) {r : ℝ} (hr : r < X.singularValue n) :
    ∀ᶠ i in l, r < ((Q i).comp (X.comp (P i))).singularValue n := by
  rcases lt_or_ge r 0 with hr0 | hr0
  · exact Eventually.of_forall fun i ↦ hr0.trans_le (NNReal.coe_nonneg _)
  obtain ⟨s, hrs, v, hv, hvs⟩ :=
    hasMinMaxLowerBound_iff.mp (HasMinMaxLowerBound.of_completeSpace (𝕜 := 𝕜) (E := E) (F := F))
      X n hr0 hr
  set V := Submodule.span 𝕜 (Set.range v)
  have : FiniteDimensional 𝕜 V := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range v)
  -- The compressions converge strongly to `X`, hence in operator norm on `V`.
  have hA : ∀ x, Tendsto (fun i ↦ ((Q i).comp (X.comp (P i)) - X) x) l (𝓝 0) := fun x ↦ by
    simpa using (ContinuousLinearMap.tendsto_comp_apply_of_eventually_norm_le
      (T := fun i ↦ X.comp (P i)) (S₀ := ContinuousLinearMap.id 𝕜 F) hQt
      (fun x ↦ (X.continuous.tendsto x).comp (hPt x)) hQ x).sub_const (X x)
  have hV := ContinuousLinearMap.tendsto_opNorm_zero_of_forall_tendsto_zero
    (T := fun i ↦ ((Q i).comp (X.comp (P i)) - X).comp V.subtypeL) fun x ↦ hA x
  filter_upwards [hV.eventually (eventually_le_nhds (half_pos (sub_pos.2 hrs)))] with i hi
  have hc : (s + r) / 2 ≤ ((Q i).comp (X.comp (P i))).singularValue n := by
    refine ContinuousLinearMap.le_singularValue_of_linearIndependent _ hv fun x hx ↦ ?_
    have h₁ := hvs x hx
    have h₂ : ‖((Q i).comp (X.comp (P i)) - X) x‖ ≤ (s - r) / 2 * ‖x‖ := by
      simpa using (((Q i).comp (X.comp (P i)) - X).comp V.subtypeL).le_of_opNorm_le hi ⟨x, hx⟩
    have h₃ : ‖X x‖ ≤ ‖((Q i).comp (X.comp (P i))) x‖ +
        ‖((Q i).comp (X.comp (P i)) - X) x‖ :=
      calc ‖X x‖ = ‖((Q i).comp (X.comp (P i))) x - ((Q i).comp (X.comp (P i)) - X) x‖ := by
            simp
        _ ≤ _ := norm_sub_le _ _
    nlinarith [norm_nonneg x]
  linarith

/-- **Approximation numbers are lower semicontinuous along compressions.** If `P_i` converges
strongly to the identity and eventually uniformly bounded `Q_i` converge strongly to the identity,
then `aₙ(X) ≤ liminf_i aₙ(Q_i X P_i)`. -/
theorem singularValue_le_liminf_singularValue_comp_comp {C : ℝ} (hQ : ∀ᶠ i in l, ‖Q i‖ ≤ C)
    (hQt : ∀ y, Tendsto (fun i ↦ Q i y) l (𝓝 y)) (hPt : ∀ x, Tendsto (fun i ↦ P i x) l (𝓝 x))
    (X : E →L[𝕜] F) (n : ℕ) :
    (X.singularValue n : ℝ≥0∞) ≤
      liminf (fun i ↦ (((Q i).comp (X.comp (P i))).singularValue n : ℝ≥0∞)) l := by
  refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ le_liminf_of_le (by isBoundedDefault) ?_
  lift c to ℝ≥0 using hc.ne_top
  have hc' : (c : ℝ) < X.singularValue n := by exact_mod_cast hc
  filter_upwards [eventually_lt_singularValue_comp_comp hQ hQt hPt X n hc'] with i hi
  exact_mod_cast hi.le

/-- **The operator norm under compressions.** If `P_i` converges strongly to the identity and
eventually uniformly bounded `Q_i` converge strongly to the identity, then
`‖X‖ ≤ liminf_i ‖Q_i X P_i‖`. This is the case `n = 0` of
`TauCeti.singularValue_le_liminf_singularValue_comp_comp`, the part of the Schatten compression
bound that survives at `p = ∞`. -/
theorem enorm_le_liminf_enorm_comp_comp {C : ℝ} (hQ : ∀ᶠ i in l, ‖Q i‖ ≤ C)
    (hQt : ∀ y, Tendsto (fun i ↦ Q i y) l (𝓝 y)) (hPt : ∀ x, Tendsto (fun i ↦ P i x) l (𝓝 x))
    (X : E →L[𝕜] F) : ‖X‖ₑ ≤ liminf (fun i ↦ ‖(Q i).comp (X.comp (P i))‖ₑ) l := by
  simpa only [ContinuousLinearMap.singularValue_zero, eNorm_eq_nnNorm] using
    singularValue_le_liminf_singularValue_comp_comp hQ hQt hPt X 0

end TauCeti
