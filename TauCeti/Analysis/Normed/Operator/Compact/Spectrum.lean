/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Banach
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
from zero. On a complete ambient space, the Fredholm alternative then shows that the spectrum is
countable and can accumulate only at zero, still without completeness of `𝕜`. In particular,
each nonzero point `μ` of the spectrum is isolated
(`IsCompactOperator.eventually_mem_spectrum_imp_eq`) and forms a clopen part `{μ}` of the
spectrum. The same alternative makes `1 - K` invertible as soon as it is injective
(`IsCompactOperator.isUnit_one_sub_iff_injective`). On an infinite-dimensional space over a
complete field, `IsCompactOperator.zero_mem_spectrum` uses
`IsCompactOperator.finiteDimensional_of_norm_le_mul_norm` to put zero in the spectrum without
requiring completeness of the space.

For an isomorphism `T` and a compact operator `B`, the parameters `t` at which `T + t • B` fails to
be injective are the negative inverses of nonzero eigenvalues of `T⁻¹ B`, so only finitely many lie
in any ball (`IsCompactOperator.finite_not_injective_add_smul`).

## References

* J. B. Conway, *A Course in Functional Analysis*, Chapter VI, Section 5.
* R. Kress, *Linear Integral Equations*, Theorem 3.9.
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

/-- **Degenerate parameters of an affine family with compact direction.** Let `T : E ≃L[𝕜] F` be
an isomorphism and `B : E →L[𝕜] F` a compact operator. In every ball of `𝕜`, only finitely many
parameters `t` make `T + t • B` fail to be injective: these `t` are nonzero, and `-t⁻¹` is then an
eigenvalue of the compact operator `T⁻¹ B`. Neither the scalar field nor the spaces need to be
complete. -/
theorem finite_not_injective_add_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (T : E ≃L[𝕜] F) {B : E →L[𝕜] F} (hB : IsCompactOperator B) (r : ℝ) :
    {t : 𝕜 | ‖t‖ ≤ r ∧ ¬ Function.Injective ((T : E →L[𝕜] F) + t • B)}.Finite := by
  have hK : IsCompactOperator ((T.symm : F →L[𝕜] E).comp B) := hB.clm_comp (T.symm : F →L[𝕜] E)
  refine Set.Finite.of_finite_image (f := fun t ↦ -t⁻¹)
    ((hK.finite_eigenvalues_norm_ge (ε := (max r 1)⁻¹) (by positivity)).subset ?_)
    (fun a _ b _ hab ↦ inv_injective (neg_injective hab))
  rintro _ ⟨t, ⟨htr, hinj⟩, rfl⟩
  rw [injective_iff_map_eq_zero] at hinj
  push Not at hinj
  obtain ⟨x, hx, hx0⟩ := hinj
  have hx' : x + t • T.symm (B x) = 0 := by simpa using congrArg T.symm hx
  have ht : t ≠ 0 := by
    rintro rfl
    exact hx0 (by simpa using hx')
  refine ⟨Module.End.hasEigenvalue_of_hasEigenvector (x := x)
    ⟨Module.End.mem_eigenspace_iff.2 ?_, hx0⟩, ?_⟩
  · change T.symm (B x) = -t⁻¹ • x
    rw [neg_smul, ← smul_neg, ← eq_neg_of_add_eq_zero_right hx', inv_smul_smul₀ ht]
  · rw [norm_neg, norm_inv]
    exact inv_anti₀ (norm_pos_iff.2 ht) (htr.trans (le_max_left _ _))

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

variable [CompleteSpace E]

/-- Away from any ball of positive radius about zero, the spectrum of a compact operator on a
Banach space over a nontrivially normed field is finite. The scalar field need not be complete. -/
theorem finite_spectrum_norm_ge (hK : IsCompactOperator K) {ε : ℝ} (hε : 0 < ε) :
    {μ : 𝕜 | μ ∈ spectrum 𝕜 K ∧ ε ≤ ‖μ‖}.Finite :=
  (hK.finite_eigenvalues_norm_ge hε).subset fun _ hμ ↦
    ⟨(hK.hasEigenvalue_iff_mem_spectrum (norm_pos_iff.mp (hε.trans_le hμ.2))).mpr hμ.1,
      hμ.2⟩

/-- The spectrum of a compact operator on a Banach space over a nontrivially normed field is
countable. The scalar field need not be complete. -/
theorem countable_spectrum (hK : IsCompactOperator K) : (spectrum 𝕜 K).Countable := by
  refine ((Set.countable_singleton (0 : 𝕜)).union hK.countable_eigenvalues).mono ?_
  intro μ hμ
  by_cases hzero : μ = 0
  · exact Or.inl hzero
  · exact Or.inr ((hK.hasEigenvalue_iff_mem_spectrum hzero).mpr hμ)

/-- For a compact operator `K` on a Banach space over a nontrivially normed field, `1 - K` is
invertible as soon as it is injective (Kress, *Linear Integral Equations*, Theorem 3.4). -/
theorem isUnit_one_sub_iff_injective (hK : IsCompactOperator K) :
    IsUnit (1 - K) ↔ Function.Injective (1 - K : E →L[𝕜] E) := by
  refine ⟨fun h ↦ (ContinuousLinearMap.isUnit_iff_bijective.1 h).1, fun h ↦ ?_⟩
  have hnot : ¬ Module.End.HasEigenvalue (K : Module.End 𝕜 E) 1 := fun he ↦ by
    obtain ⟨x, hx⟩ := he.exists_hasEigenvector
    refine hx.2 (h ?_)
    have hKx : K x = x := by simpa using Module.End.mem_eigenspace_iff.1 hx.1
    rw [map_zero, sub_apply, one_apply_eq_self, hKx, sub_self]
  simpa [spectrum.mem_resolventSet_iff] using
    (hK.hasEigenvalue_or_mem_resolventSet one_ne_zero).resolve_left hnot

open Filter Topology in
/-- Zero is the only possible accumulation point of the spectrum of a compact operator on a Banach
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
/-- The nonzero points of the spectrum of a compact operator on a Banach space over a nontrivially
normed field are isolated. -/
theorem eventually_mem_spectrum_imp_eq (hK : IsCompactOperator K) {μ : 𝕜} (hμ : μ ≠ 0) :
    ∀ᶠ y in 𝓝 μ, y ∈ spectrum 𝕜 K → y = μ :=
  (not_frequently.1 fun hacc ↦ hμ (hK.eq_zero_of_accPt_spectrum (accPt_iff_frequently.2 hacc))).mono
    fun _ hy hmem ↦ not_not.1 fun hne ↦ hy ⟨hne, hmem⟩

open Filter Topology in
/-- For a compact operator on a Banach space over a nontrivially normed field and a nonzero scalar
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
/-- The nonzero points of the real spectrum of a compact operator on a complex Banach space are
isolated. -/
theorem eventually_mem_spectrum_real_imp_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {T : E →L[ℂ] E} (hT : IsCompactOperator T) {μ : ℝ}
    (hμ : μ ≠ 0) : ∀ᶠ y in 𝓝 μ, y ∈ spectrum ℝ T → y = μ :=
  ((Complex.continuous_ofReal.tendsto μ).eventually
    (hT.eventually_mem_spectrum_imp_eq (Complex.ofReal_ne_zero.2 hμ))).mono
    fun _ hy hmem ↦ Complex.ofReal_injective (hy ((spectrum.algebraMap_mem_iff ℂ).2 hmem))

end IsCompactOperator
