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
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.TietzeExtension
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Eigenvector
import TauCeti.Analysis.Normed.Operator.Compact.Calkin
import TauCeti.Analysis.Normed.Operator.Compact.Spectrum
import TauCeti.Topology.Algebra.GroupWithZero.DifferenceQuotient

/-!
# The functional calculus and compact operators

The nonzero spectral values of a compact operator are isolated
(`IsCompactOperator.eventually_mem_spectrum_real_imp_eq`), so the difference quotient at such a
value of a function continuous on the spectrum is again continuous on the spectrum. Hence the
continuous functional calculus of a compact self-adjoint operator `T` on a complex Hilbert space
acts on an eigenvector for a nonzero eigenvalue `μ` as multiplication by `f μ`, for every real
function `f` continuous on the spectrum of `T`. Unlike the finite-dimensional statement
`ContinuousLinearMap.cfc_apply_of_apply_eq_smul`, this needs continuity of `f`. The same holds for
the complex functional calculus of a compact normal operator, using
`IsCompactOperator.eventually_mem_spectrum_imp_eq`.

The functional calculus also preserves compact perturbations: polynomials do, as the compact
operators form a two-sided ideal, and this ideal is closed, so the Weierstrass approximation theorem
extends this to continuous functions.

## Main results

* `IsCompactOperator.cfc_apply_of_apply_eq_smul`: if `T x = μ x` with `μ ≠ 0`, then
  `f(T) x = f(μ) x`.
* `IsCompactOperator.cfc_complex_apply_of_apply_eq_smul`: the same for a compact normal operator,
  a complex eigenvalue `μ ≠ 0` and a complex function `f`.
* `IsCompactOperator.cfc_sub_cfc`: if `S - T` is compact for self-adjoint operators `S` and `T` on a
  real or complex Hilbert space, then so is `f(S) - f(T)`.
-/

public section

namespace IsCompactOperator

section EigenvectorAction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Eigenvector action of the functional calculus of a compact self-adjoint operator.** If
`T x = μ x` for a real `μ ≠ 0`, then `f(T) x = f(μ) x` for every real function `f` continuous on
the spectrum of `T`. -/
theorem cfc_apply_of_apply_eq_smul {T : H →L[ℂ] H} (hT : IsCompactOperator T) (f : ℝ → ℝ)
    {x : H} {μ : ℝ} (hμ : μ ≠ 0) (hx : T x = (μ : ℂ) • x)
    (hf : ContinuousOn f (spectrum ℝ T) := by cfc_cont_tac)
    (hT' : IsSelfAdjoint T := by cfc_tac) :
    cfc f T x = (f μ : ℂ) • x := by
  have halg (r : ℝ) : algebraMap ℝ (H →L[ℂ] H) r • x = (r : ℂ) • x := by
    rw [ContinuousLinearMap.smul_def, IsScalarTower.algebraMap_apply ℝ ℂ (H →L[ℂ] H),
      ContinuousLinearMap.algebraMap_apply, Complex.coe_algebraMap]
  rw [← ContinuousLinearMap.smul_def, ← halg] at hx ⊢
  exact TauCeti.cfc_smul_of_smul_eq_algebraMap_smul f hx
    (hf.sub_div_sub_of_eventually_imp_eq (hT.eventually_mem_spectrum_real_imp_eq hμ)) hT'

/-- **Eigenvector action of the complex functional calculus of a compact normal operator.** If
`T x = μ x` for a complex `μ ≠ 0`, then `f(T) x = f(μ) x` for every complex function `f` continuous
on the spectrum of `T`. -/
theorem cfc_complex_apply_of_apply_eq_smul {T : H →L[ℂ] H} (hT : IsCompactOperator T)
    (f : ℂ → ℂ) {x : H} {μ : ℂ} (hμ : μ ≠ 0) (hx : T x = μ • x)
    (hf : ContinuousOn f (spectrum ℂ T) := by cfc_cont_tac)
    (hT' : IsStarNormal T := by cfc_tac) :
    cfc f T x = f μ • x := by
  have halg (c : ℂ) : algebraMap ℂ (H →L[ℂ] H) c • x = c • x := by
    rw [ContinuousLinearMap.smul_def, ContinuousLinearMap.algebraMap_apply]
  rw [← ContinuousLinearMap.smul_def, ← halg] at hx ⊢
  exact TauCeti.cfc_smul_of_smul_eq_algebraMap_smul f hx
    (hf.sub_div_sub_of_eventually_imp_eq (hT.eventually_mem_spectrum_imp_eq hμ)) hT'

end EigenvectorAction

section CompactPerturbation

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]

open Polynomial in
omit [CompleteSpace E] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)] in
/-- If `S - T` is compact, then so is `p(S) - p(T)` for every real polynomial `p`. -/
private theorem isCompactOperator_aeval_sub_aeval {S T : E →L[𝕜] E}
    (h : IsCompactOperator (S - T)) (p : ℝ[X]) :
    IsCompactOperator (aeval S p - aeval T p : E →L[𝕜] E) := by
  rw [← TauCeti.CalkinAlgebra.mk_eq_mk_iff] at h ⊢
  have hp (R : E →L[𝕜] E) := p.hom_eval₂ (algebraMap ℝ (E →L[𝕜] E))
    (TauCeti.CalkinAlgebra.mk 𝕜 E : (E →L[𝕜] E) →+* TauCeti.CalkinAlgebra 𝕜 E) R
  simp only [RingHom.coe_coe] at hp
  rw [aeval_def, aeval_def, hp, hp, h]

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
    (.of_forall fun n ↦ isCompactOperator_aeval_sub_aeval h (p n))

end CompactPerturbation

end IsCompactOperator
