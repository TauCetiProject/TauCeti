/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import TauCeti.Analysis.Normed.Operator.Compact.RieszTheory
import TauCeti.LinearAlgebra.Eigenspace.KernelChain
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Intertwining

/-!
# Eigenvalue thresholds for compact operators

Let `K` be a compact operator on a normed space over a nontrivially normed field `𝕜`. Then `K` has
only finitely many eigenvalues outside any ball of positive radius about zero. Neither `𝕜` nor the
ambient normed space needs to be complete; only the nontrivial norm on `𝕜` is used. For
eigenvectors `v n` with distinct eigenvalues `μ n`, the kernels of the operators
`∏ i < n, (K - μ i • 1)` form a strictly increasing chain of closed subspaces that
`K - μ n • 1` steps down, which the ascending-chain criterion
`IsCompactOperator.exists_succ_eq_of_ascending_chain` rules out when the `μ n` are bounded away
from zero.

By Riesz's theorem, `1 - K` is invertible as soon as it is injective
(`IsCompactOperator.isUnit_one_sub_iff_injective`), so the nonzero points of the spectrum are
eigenvalues (`IsCompactOperator.mem_spectrum_iff_hasEigenvalue`). Hence the spectrum is countable
and can accumulate only at zero, still without completeness of `𝕜` or of the space. In particular,
each nonzero point `μ` of the spectrum is isolated
(`IsCompactOperator.eventually_mem_spectrum_imp_eq`) and forms a clopen part `{μ}` of the spectrum.

On an infinite-dimensional space over a complete field, `IsCompactOperator.zero_mem_spectrum` uses
`IsCompactOperator.finiteDimensional_of_norm_le_mul_norm` to put zero in the spectrum without
requiring completeness of the space.

## References

* J. B. Conway, *A Course in Functional Analysis*, 2nd edition, Springer, 1990, Chapter VII,
  Section 7 (Theorems 7.1 and 7.9).
* R. Kress, *Linear Integral Equations*, Theorems 3.4 and 3.9.
-/

public section

open Module Submodule

namespace IsCompactOperator

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {K : E →L[𝕜] E}

/-- For a compact operator on a normed space over a nontrivially normed field, a sequence of
eigenvalues whose norms are bounded below by a positive constant is not injective. -/
private theorem not_injective_eigenvalues_of_norm_ge (hK : IsCompactOperator K)
    {ε : ℝ} (hε : 0 < ε) (μ : ℕ → 𝕜)
    (hμ : ∀ n, Module.End.HasEigenvalue (K : Module.End 𝕜 E) (μ n)) (hnorm : ∀ n, ε ≤ ‖μ n‖) :
    ¬ Function.Injective μ := by
  intro hinj
  let f : Module.End 𝕜 E := K
  let q (n : ℕ) : Polynomial 𝕜 :=
    ∏ i ∈ Finset.range n, (Polynomial.X - Polynomial.C (μ i))
  have hlt (n : ℕ) :
      LinearMap.ker (Polynomial.aeval f (q n)) < LinearMap.ker (Polynomial.aeval f (q (n + 1))) :=
    f.ker_aeval_prod_range_lt_succ (fun _ hi ↦ hinj.ne hi.ne') (hμ n)
  have hclosed (n : ℕ) : IsClosed (LinearMap.ker (Polynomial.aeval f (q n)) : Set E) := by
    rw [← ContinuousLinearMap.toLinearMap_aeval K (q n)]
    exact (Polynomial.aeval K (q n)).isClosed_ker
  obtain ⟨p, hp⟩ := hK.exists_succ_eq_of_ascending_chain hε hnorm (fun n ↦ (hlt n).le)
    (fun n ↦ (hclosed n).preimage continuous_subtypeVal)
    (fun n _ hx ↦ (f.mem_ker_aeval_prod_range_succ_iff μ n).1 hx)
  exact (hlt p).ne' hp

/-- A compact operator on a normed space over a nontrivially normed field has only finitely many
eigenvalues whose norm is at least a fixed positive number. Neither the scalar field nor the
ambient normed space needs to be complete. -/
theorem finite_eigenvalues_norm_ge (hK : IsCompactOperator K) {ε : ℝ} (hε : 0 < ε) :
    {μ : 𝕜 | Module.End.HasEigenvalue (K : Module.End 𝕜 E) μ ∧ ε ≤ ‖μ‖}.Finite := by
  classical
  by_contra h
  let e := (Set.not_finite.mp h).natEmbedding
  exact hK.not_injective_eigenvalues_of_norm_ge hε (fun n ↦ (e n).val)
    (fun n ↦ (e n).property.1) (fun n ↦ (e n).property.2) (Subtype.coe_injective.comp e.injective)

/-- The set of eigenvalues of a compact operator on a normed space over a nontrivially normed field
is countable. Neither the scalar field nor the ambient normed space needs to be complete. -/
theorem countable_eigenvalues (hK : IsCompactOperator K) :
    {μ : 𝕜 | Module.End.HasEigenvalue (K : Module.End 𝕜 E) μ}.Countable := by
  have hc := Set.countable_iUnion fun n : ℕ ↦
    (hK.finite_eigenvalues_norm_ge (by positivity : 0 < 1 / (n + 1 : ℝ))).countable
  refine ((Set.countable_singleton (0 : 𝕜)).union hc).mono ?_
  intro μ hμ
  by_cases hzero : μ = 0
  · exact Or.inl hzero
  · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hzero)
    exact Or.inr (Set.mem_iUnion.mpr ⟨n, hμ, hn.le⟩)

/-- Zero belongs to the spectrum of a compact operator on an infinite-dimensional normed space
over a complete field, even when the space is not complete (Kress, Theorem 3.9). -/
theorem zero_mem_spectrum [CompleteSpace 𝕜] (hK : IsCompactOperator K)
    (hE : ¬FiniteDimensional 𝕜 E) : (0 : 𝕜) ∈ spectrum 𝕜 K := by
  rw [spectrum.zero_mem_iff]
  rintro ⟨u, rfl⟩
  refine hE (hK.finiteDimensional_of_norm_le_mul_norm (C := ‖(↑u⁻¹ : E →L[𝕜] E)‖) ?_)
  intro x
  have h := (↑u⁻¹ : E →L[𝕜] E).le_opNorm ((u : E →L[𝕜] E) x)
  simpa only [← mul_apply_eq_comp, Units.inv_mul, one_apply_eq_self] using h

/-- For a compact operator `K` on a normed space over a nontrivially normed field, `1 - K` is
invertible as soon as it is injective (Kress, *Linear Integral Equations*, Theorem 3.4). Neither
the scalar field nor the ambient normed space needs to be complete. -/
theorem isUnit_one_sub_iff_injective (hK : IsCompactOperator K) :
    IsUnit (1 - K) ↔ Function.Injective (1 - K : E →L[𝕜] E) := by
  constructor
  · rintro ⟨u, hu⟩
    rw [← hu]
    exact Function.LeftInverse.injective (g := (↑u⁻¹ : E →L[𝕜] E)) fun x ↦ by
      rw [← mul_apply_eq_comp, Units.inv_mul, one_apply_eq_self]
  intro h
  -- By Riesz's theorem `1 - K` is bijective. It is bounded below, so its inverse is continuous.
  let e : E ≃ₗ[𝕜] E := .ofBijective ((1 - K : E →L[𝕜] E) : E →ₗ[𝕜] E) <| by
    rw [ContinuousLinearMap.coe_coe]
    exact hK.bijective_one_sub_iff_injective.2 h
  have he (x : E) : e x = (1 - K : E →L[𝕜] E) x := by
    rw [LinearEquiv.ofBijective_apply, ContinuousLinearMap.coe_coe]
  obtain ⟨c, hc, hbound⟩ := hK.exists_pos_mul_norm_le_of_disjoint_ker (M := ⊤) isClosed_univ (by
    rw [LinearMap.ker_eq_bot.2 (by rwa [ContinuousLinearMap.coe_coe])]
    exact disjoint_bot_left)
  let S : E →L[𝕜] E := (e.symm : E →ₗ[𝕜] E).mkContinuous c⁻¹ fun x ↦ by
    rw [LinearEquiv.coe_toLinearMap, inv_mul_eq_div, le_div_iff₀' hc]
    simpa only [← he, e.apply_symm_apply] using hbound (e.symm x) mem_top
  have hS (x : E) : S x = e.symm x := by
    rw [LinearMap.mkContinuous_apply, LinearEquiv.coe_toLinearMap]
  refine isUnit_iff_exists.2 ⟨S, ?_, ?_⟩
  · ext x
    rw [mul_apply_eq_comp, one_apply_eq_self, hS, ← he, e.apply_symm_apply]
  · ext x
    rw [mul_apply_eq_comp, one_apply_eq_self, hS, ← he, e.symm_apply_apply]

/-- **The Fredholm alternative for compact operators on a normed space.** A nonzero scalar lies in
the spectrum of a compact operator exactly when it is an eigenvalue. Mathlib's
`IsCompactOperator.hasEigenvalue_iff_mem_spectrum` assumes that the space is complete; here neither
the scalar field nor the space needs to be. -/
theorem mem_spectrum_iff_hasEigenvalue (hK : IsCompactOperator K) {μ : 𝕜} (hμ : μ ≠ 0) :
    μ ∈ spectrum 𝕜 K ↔ Module.End.HasEigenvalue (K : Module.End 𝕜 E) μ := by
  have hK' : IsCompactOperator (μ⁻¹ • K) := by
    rw [FunLike.coe_smul]
    exact hK.smul μ⁻¹
  have h : algebraMap 𝕜 (E →L[𝕜] E) μ - K = μ • (1 - μ⁻¹ • K) := by
    rw [smul_sub, smul_inv_smul₀ hμ, Algebra.algebraMap_eq_smul_one]
  have hx (x : E) : (1 - μ⁻¹ • K) x = 0 ↔ K x = μ • x := by
    rw [sub_apply, one_apply_eq_self, smul_apply, sub_eq_zero, eq_inv_smul_iff₀ hμ, eq_comm]
  rw [spectrum.mem_iff, h, ← Units.smul_mk0 hμ, isUnit_smul_iff, hK'.isUnit_one_sub_iff_injective,
    injective_iff_map_eq_zero, Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff]
  simp only [hx, Module.End.mem_eigenspace_iff, ContinuousLinearMap.coe_coe, not_forall,
    exists_prop, ne_eq]

/-- Away from any ball of positive radius about zero, the spectrum of a compact operator on a normed
space over a nontrivially normed field is finite. Neither the scalar field nor the space needs to be
complete. -/
theorem finite_spectrum_norm_ge (hK : IsCompactOperator K) {ε : ℝ} (hε : 0 < ε) :
    {μ : 𝕜 | μ ∈ spectrum 𝕜 K ∧ ε ≤ ‖μ‖}.Finite :=
  (hK.finite_eigenvalues_norm_ge hε).subset fun _ hμ ↦
    ⟨(hK.mem_spectrum_iff_hasEigenvalue (norm_pos_iff.mp (hε.trans_le hμ.2))).mp hμ.1,
      hμ.2⟩

/-- The spectrum of a compact operator on a normed space over a nontrivially normed field is
countable. Neither the scalar field nor the space needs to be complete. -/
theorem countable_spectrum (hK : IsCompactOperator K) : (spectrum 𝕜 K).Countable := by
  refine ((Set.countable_singleton (0 : 𝕜)).union hK.countable_eigenvalues).mono ?_
  intro μ hμ
  by_cases hzero : μ = 0
  · exact Or.inl hzero
  · exact Or.inr ((hK.mem_spectrum_iff_hasEigenvalue hzero).mp hμ)

open Filter Topology in
/-- Zero is the only possible accumulation point of the spectrum of a compact operator on a normed
space over a nontrivially normed field. In particular, every nonzero spectral value is isolated. -/
theorem eq_zero_of_accPt_spectrum (hK : IsCompactOperator K) {μ : 𝕜}
    (hμ : AccPt μ (𝓟 (spectrum 𝕜 K))) : μ = 0 := by
  by_contra hzero
  have hpos : 0 < ‖μ‖ / 2 := by positivity
  let S := {ν : 𝕜 | ν ∈ spectrum 𝕜 K ∧ ‖μ‖ / 2 ≤ ‖ν‖}
  have hS : S.Finite := hK.finite_spectrum_norm_ge hpos
  have hnear : ∀ᶠ ν in 𝓝 μ, ‖μ‖ / 2 < ‖ν‖ :=
    (isOpen_lt continuous_const continuous_norm).mem_nhds
      (half_lt_self (norm_pos_iff.mpr hzero))
  have havoid : ∀ᶠ ν in 𝓝 μ, ν ∉ S \ {μ} :=
    (hS.sdiff).isClosed.compl_mem_nhds (by simp)
  obtain ⟨ν, ⟨hne, hν⟩, hnorm, hnot⟩ :=
    ((accPt_iff_frequently.mp hμ).and_eventually (hnear.and havoid)).exists
  exact hnot ⟨⟨hν, hnorm.le⟩, hne⟩

open Filter Topology in
/-- The nonzero points of the spectrum of a compact operator on a normed space over a nontrivially
normed field are isolated. -/
theorem eventually_mem_spectrum_imp_eq (hK : IsCompactOperator K) {μ : 𝕜} (hμ : μ ≠ 0) :
    ∀ᶠ y in 𝓝 μ, y ∈ spectrum 𝕜 K → y = μ :=
  (not_frequently.1 fun hacc ↦ hμ (hK.eq_zero_of_accPt_spectrum (accPt_iff_frequently.2 hacc))).mono
    fun _ hy hmem ↦ not_not.1 fun hne ↦ hy ⟨hne, hmem⟩

open Filter Topology in
/-- For a compact operator on a normed space over a nontrivially normed field and a nonzero scalar
`μ`, the points of the spectrum equal to `μ` form a clopen part of the spectrum, empty when `μ` is
not a spectral value. -/
theorem isClopen_setOf_coe_eq (hK : IsCompactOperator K) {μ : 𝕜} (hμ : μ ≠ 0) :
    IsClopen {x : spectrum 𝕜 K | (x : 𝕜) = μ} := by
  refine ⟨isClosed_eq continuous_subtypeVal continuous_const,
    isOpen_iff_mem_nhds.mpr fun x (hx : (x : 𝕜) = μ) ↦ ?_⟩
  have h := hK.eventually_mem_spectrum_imp_eq hμ
  rw [← hx] at h
  filter_upwards [(continuous_subtypeVal.tendsto x).eventually h] with y hy
  exact (hy y.property).trans hx

open Filter Topology in
/-- The nonzero points of the real spectrum of a compact operator on a complex normed space are
isolated. -/
theorem eventually_mem_spectrum_real_imp_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T : E →L[ℂ] E} (hT : IsCompactOperator T) {μ : ℝ}
    (hμ : μ ≠ 0) : ∀ᶠ y in 𝓝 μ, y ∈ spectrum ℝ T → y = μ :=
  ((Complex.continuous_ofReal.tendsto μ).eventually
    (hT.eventually_mem_spectrum_imp_eq (Complex.ofReal_ne_zero.2 hμ))).mono
    fun _ hy hmem ↦ Complex.ofReal_injective <| hy <| by
      rw [← Complex.coe_algebraMap]
      exact (spectrum.algebraMap_mem_iff ℂ).2 hmem

end IsCompactOperator
