/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.InnerProductSpace.Modulus
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.TietzeExtension
import TauCeti.Analysis.InnerProductSpace.Positive.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Calkin
import TauCeti.Analysis.Normed.Operator.Compact.Interpolation

/-!
# The functional calculus and compact perturbations

The functional calculus preserves compact perturbations: polynomials do
(`IsCompactOperator.aeval_sub_aeval`), and the ideal of compact operators is closed, so the
Weierstrass approximation theorem extends this to continuous functions.

## Main results

* `IsCompactOperator.cfc_sub_cfc`: if `S - T` is compact for self-adjoint operators `S` and `T` on a
  real or complex Hilbert space, then so is `f(S) - f(T)`.
* `IsCompactOperator.modulus_sub_of_adjoint_comp_self_sub`: if `T† T - p` and `p p - p` are
  compact, then so is `|T| - p`.
* `IsCompactOperator.cfc`: a function vanishing at zero preserves compactness.
-/

public section

namespace IsCompactOperator

section CompactPerturbation

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [Algebra ℝ (E →L[𝕜] E)] [ContinuousFunctionalCalculus ℝ (E →L[𝕜] E) IsSelfAdjoint]

open Filter Topology in
/-- **The functional calculus preserves compact perturbations.** If `S` and `T` are self-adjoint
operators on a Hilbert space over `ℝ` or `ℂ` and `S - T` is compact, then `f(S) - f(T)` is compact
for every real function `f` continuous on both spectra. -/
theorem cfc_sub_cfc {S T : E →L[𝕜] E} (h : IsCompactOperator (S - T))
    {f : ℝ → ℝ} (hf : ContinuousOn f (spectrum ℝ S ∪ spectrum ℝ T))
    (hS : IsSelfAdjoint S := by cfc_tac) (hT : IsSelfAdjoint T := by cfc_tac) :
    IsCompactOperator (cfc f S - cfc f T : E →L[𝕜] E) := by
  have hK : IsCompact (spectrum ℝ S ∪ spectrum ℝ T) :=
    (ContinuousFunctionalCalculus.isCompact_spectrum S).union
      (ContinuousFunctionalCalculus.isCompact_spectrum T)
  -- Extend `f` to the line, and approximate the extension by polynomials on an interval.
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hK.isClosed
    ⟨_, continuousOn_iff_continuous_domRestrict.1 hf⟩
  obtain ⟨a, ha⟩ := hK.bddBelow
  obtain ⟨b, hb⟩ := hK.bddAbove
  choose p hp using fun n : ℕ ↦ exists_polynomial_near_of_continuousOn a b g
    g.continuous.continuousOn _ (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
  have hu : TendstoUniformlyOn (fun n ↦ (p n).eval) f atTop (spectrum ℝ S ∪ spectrum ℝ T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hε] with n hn x hx
    have hgx : g x = f x := congrArg (fun k ↦ k ⟨x, hx⟩) hg
    rw [← hgx, dist_comm, Real.dist_eq]
    exact (hp n x ⟨ha hx, hb hx⟩).trans hn
  have hlim (R : E →L[𝕜] E) (hR : IsSelfAdjoint R)
      (hsub : spectrum ℝ R ⊆ spectrum ℝ S ∪ spectrum ℝ T) :
      Tendsto (fun n ↦ Polynomial.aeval R (p n)) atTop (𝓝 (cfc f R)) := by
    simp only [← cfc_polynomial _ R hR]
    exact tendsto_cfc_fun (hu.mono hsub) (.of_forall fun n ↦ (p n).continuous.continuousOn)
  exact isCompactOperator_of_tendsto
    ((hlim S hS Set.subset_union_left).sub (hlim T hT Set.subset_union_right))
    (.of_forall fun n ↦ h.aeval_sub_aeval (p n))

/-- A real function vanishing at zero takes compact operators to compact operators under the
continuous functional calculus. Outside its domain of definition the calculus returns zero. -/
protected theorem cfc {T : E →L[𝕜] E} (hT : IsCompactOperator T) {f : ℝ → ℝ} (h0 : f 0 = 0) :
    IsCompactOperator (cfc f T : E →L[𝕜] E) := by
  refine cfc_cases (fun S : E →L[𝕜] E ↦ IsCompactOperator S) T f isCompactOperator_zero
    fun hf hsa ↦ ?_
  have hf₀ : ContinuousOn f (spectrum ℝ (0 : E →L[𝕜] E)) := by
    rw [← map_zero (algebraMap ℝ (E →L[𝕜] E))]
    exact (continuousOn_singleton f _).mono (CFC.spectrum_algebraMap_subset 0)
  have h : IsCompactOperator (T - 0 : E →L[𝕜] E) := by rwa [sub_zero]
  have hc := h.cfc_sub_cfc (hf.union_of_isClosed hf₀
    (ContinuousFunctionalCalculus.isCompact_spectrum _).isClosed
    (ContinuousFunctionalCalculus.isCompact_spectrum _).isClosed) hsa (.zero _)
  rwa [cfc_apply_zero, h0, map_zero, sub_zero, cfc_apply f T hsa hf] at hc

end CompactPerturbation

open ContinuousLinearMap

/-- If the Gram operator of `T` differs from `p` by a compact operator, where `p` is idempotent
up to a compact operator, so does the modulus of `T`. The operator `p` need not be self-adjoint. -/
theorem modulus_sub_of_adjoint_comp_self_sub {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    {T : E →L[𝕜] F} {p : E →L[𝕜] E} (hT : IsCompactOperator (T.adjoint ∘L T - p))
    (hp : IsCompactOperator (p ∘L p - p)) : IsCompactOperator (T.modulus - p) := by
  have h : IsCompactOperator (T.modulus.adjoint ∘L T.modulus - p) := by
    rwa [adjoint_modulus, modulus_comp_modulus]
  -- Multiplication by `1 + |T|` reduces the claim to compactness on the complement of `p`.
  have hc : IsCompactOperator ((1 + T.modulus) * (T.modulus - p) : E →L[𝕜] E) := by
    rw [show (1 + T.modulus) * (T.modulus - p) =
        T.modulus ∘L (1 - p) + (T.adjoint ∘L T - p) by
      rw [← modulus_comp_modulus, ← mul_def, ← mul_def]
      noncomm_ring]
    exact (h.comp_one_sub_of_adjoint_comp_self_sub hp).add hT
  obtain ⟨V, hV⟩ := T.isPositive_modulus.isUnit_one_add.exists_left_inv
  have hc' := hc.mul_left V
  rwa [← mul_assoc, hV, one_mul] at hc'

end IsCompactOperator
