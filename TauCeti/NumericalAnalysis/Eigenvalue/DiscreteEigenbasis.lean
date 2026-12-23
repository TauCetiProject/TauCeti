/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.CompactFormPair.SolutionMap
public import TauCeti.Analysis.InnerProductSpace.Variational.CourantFischer
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Family
import TauCeti.Analysis.InnerProductSpace.Variational.CompactFormPair.SuccessiveMinima
import TauCeti.Analysis.InnerProductSpace.Variational.RitzGalerkin
import TauCeti.LinearAlgebra.FiniteDimensional.Kernel

/-!
# Eigenbases of the discrete variational eigenproblem

Let `P` be a compact form pair over `𝕜 = ℝ` or `ℂ`, with inclusion `j : V → H`, form `a` and energy
`q`, and let `L` be a finite-dimensional subspace of `V`, of dimension `d`. The Galerkin
approximation of the variational eigenproblem on `L` asks for `w ∈ L` and `μ ∈ ℝ` with
`a(w, v) = μ ⟪j w, j v⟫` for every `v ∈ L`. This file defines its ordered orthonormal eigenbases
`w₀, …, w_{d-1}`, `μ₀ ≤ ⋯ ≤ μ_{d-1}`, and proves that they exist, that they diagonalize the energy
on `L`, and that `μₖ` is the `k`-th Ritz value of `L`. In particular the discrete eigenvalues do not
depend on the choice of the basis.

The families `w` and `μ` are indexed by `ℕ`, so that eigenbases of subspaces of different dimensions
have the same type; their values at the indices `k ≥ d` are not constrained. In the statements `d`
is `Module.finrank 𝕜 L`, which is `0` for an infinite-dimensional `L`. The predicate
`TauCeti.CompactFormPair.IsDiscreteEigenbasis` therefore holds trivially for every `w` and `μ` on
such an `L`, and says nothing about its eigenvectors; the results that need a genuine basis of `L`
assume that `L` is finite-dimensional.

## Main definitions

* `TauCeti.CompactFormPair.IsDiscreteEigenbasis`: `w` and `μ` restrict to an ordered orthonormal
  eigenbasis of the discrete eigenproblem on `L`.

## Main results

* `TauCeti.CompactFormPair.exists_isDiscreteEigenbasis`: discrete eigenbases of finite-dimensional
  subspaces exist.
* `TauCeti.CompactFormPair.IsDiscreteEigenbasis.energy_eq_sum`: `q(v) = ∑ₖ μₖ |⟪j wₖ, j v⟫|²` for
  `v ∈ L`.
* `TauCeti.CompactFormPair.IsDiscreteEigenbasis.eq_rayleighMinMax`: `μₖ` is the min–max value
  `P.rayleighMinMax L k`; hence `μₖ` is an upper bound for the `k`-th eigenvalue of `P`
  (`TauCeti.CompactFormPair.IsDiscreteEigenbasis.eigenvalue_le`).
* `TauCeti.CompactFormPair.IsDiscreteEigenbasis.inner_inclusion_solutionMap_apply_eq_sum`: for the
  solution map `S` of a real pair on `L`, `⟪f, j (S f)⟫ = ∑ₖ ⟪f, j wₖ⟫² / μₖ`. If the `μₖ` are
  nonnegative, the partial sums are lower bounds
  (`TauCeti.CompactFormPair.IsDiscreteEigenbasis.sum_inner_sq_div_le_inner_inclusion_solutionMap`).

## References

* D. Boffi, *Finite element approximation of eigenvalue problems*, Acta Numerica 19 (2010),
  1–120, Section 7, pp. 46–47.
-/

public section

open Module RCLike Submodule
open scoped InnerProductSpace

namespace TauCeti

namespace CompactFormPair

variable {𝕜 V H : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The vectors `w₀, …, w_{d-1}` and the reals `μ₀ ≤ ⋯ ≤ μ_{d-1}`, `d = finrank 𝕜 L`, form an
**ordered eigenbasis of the discrete eigenproblem** on the finite-dimensional subspace `L`: the `wₖ`
lie in `L`, their images `j wₖ` are orthonormal, and `a(wₖ, v) = μₖ ⟪j wₖ, j v⟫` for every `v ∈ L`.
The values of `w` and `μ` at indices `k ≥ d` are not constrained. For an infinite-dimensional `L`,
where `finrank 𝕜 L = 0`, there are no conditions at all, and every `w` and `μ` qualify. -/
structure IsDiscreteEigenbasis (P : CompactFormPair 𝕜 V H) (L : Submodule 𝕜 V) (w : ℕ → V)
    (μ : ℕ → ℝ) : Prop where
  /-- The discrete eigenvectors lie in `L`. -/
  mem : ∀ k < finrank 𝕜 L, w k ∈ L
  /-- The images of the discrete eigenvectors are orthonormal in `H`. -/
  orthonormal : Orthonormal 𝕜 fun k : Fin (finrank 𝕜 L) ↦ P.inclusion (w k)
  /-- The discrete eigenvalues are nondecreasing. -/
  monotoneOn : MonotoneOn μ (Set.Iio (finrank 𝕜 L))
  /-- The discrete eigenvalue equation, tested on `L`. -/
  form_apply : ∀ k < finrank 𝕜 L, ∀ v ∈ L,
    P.form (w k) v = (μ k : 𝕜) * ⟪P.inclusion (w k), P.inclusion v⟫_𝕜

namespace IsDiscreteEigenbasis

-- `w k` cannot be a pattern, because `w` is a variable; so match the hypotheses, in particular the
-- bound `k < finrank 𝕜 L` on the index.
attribute [grind →] mem form_apply

variable {P : CompactFormPair 𝕜 V H} {L : Submodule 𝕜 V} {w : ℕ → V} {μ : ℕ → ℝ}

/-- The energy of a discrete eigenvector is its eigenvalue. -/
theorem energy_eq (h : P.IsDiscreteEigenbasis L w μ) {k : ℕ} (hk : k < finrank 𝕜 L) :
    P.energy (w k) = μ k := by
  have hnorm : ‖P.inclusion (w k)‖ = 1 := h.orthonormal.1 ⟨k, hk⟩
  rw [energy_def, h.form_apply k hk _ (h.mem k hk), inner_self_eq_norm_sq_to_K, hnorm]
  simp

/-- The images of the first `N ≤ finrank 𝕜 L` discrete eigenvectors are orthonormal. -/
theorem orthonormal_of_le (h : P.IsDiscreteEigenbasis L w μ) {N : ℕ} (hN : N ≤ finrank 𝕜 L) :
    Orthonormal 𝕜 fun k : Fin N ↦ P.inclusion (w k) :=
  h.orthonormal.comp (Fin.castLE hN) (Fin.castLE_injective hN)

/-- The first `N ≤ finrank 𝕜 L` discrete eigenvectors span a subspace of `L`. -/
theorem span_range_le (h : P.IsDiscreteEigenbasis L w μ) {N : ℕ} (hN : N ≤ finrank 𝕜 L) :
    span 𝕜 (Set.range fun k : Fin N ↦ w k) ≤ L :=
  span_le.2 (Set.range_subset_iff.2 fun k ↦ h.mem k (k.isLt.trans_le hN))

/-- The first `N ≤ finrank 𝕜 L` discrete eigenvectors span a subspace of dimension `N`. -/
theorem finrank_span_range (h : P.IsDiscreteEigenbasis L w μ) {N : ℕ} (hN : N ≤ finrank 𝕜 L) :
    finrank 𝕜 (span 𝕜 (Set.range fun k : Fin N ↦ w k)) = N := by
  rw [finrank_span_eq_card (linearIndependent_of_orthonormal_inclusion (h.orthonormal_of_le hN)),
    Fintype.card_fin]

section FiniteDimensional

variable [FiniteDimensional 𝕜 L]

/-- A discrete eigenbasis on `L` spans `L`. -/
theorem span_range_eq (h : P.IsDiscreteEigenbasis L w μ) :
    span 𝕜 (Set.range fun k : Fin (finrank 𝕜 L) ↦ w k) = L :=
  eq_of_le_of_finrank_eq (h.span_range_le le_rfl) (h.finrank_span_range le_rfl)

/-- The image of a vector of `L` lies in the span of the images of a discrete eigenbasis. -/
private theorem inclusion_mem_span_range (h : P.IsDiscreteEigenbasis L w μ) {v : V} (hv : v ∈ L) :
    P.inclusion v ∈
      span 𝕜 (Set.range fun k : Fin (finrank 𝕜 L) ↦ P.inclusion (w k)) := by
  rw [← h.span_range_eq] at hv
  simpa only [← Set.range_comp', ContinuousLinearMap.coe_coe] using
    apply_mem_span_image_of_mem_span P.inclusion.toLinearMap hv

/-- The expansion `v = ∑ₖ ⟪j wₖ, j v⟫ wₖ` of the vectors of `L` in a discrete eigenbasis. -/
theorem sum_inner_smul_eq (h : P.IsDiscreteEigenbasis L w μ) {v : V} (hv : v ∈ L) :
    ∑ k : Fin (finrank 𝕜 L), ⟪P.inclusion (w k), P.inclusion v⟫_𝕜 • w k = v := by
  apply P.injective
  simpa only [map_sum, map_smul] using
    h.orthonormal.sum_inner_smul_eq_of_mem_span (h.inclusion_mem_span_range hv)

/-- Parseval's identity on `L`: `∑ₖ |⟪j wₖ, j v⟫|² = ‖j v‖²` for `v ∈ L`. -/
theorem sum_norm_inner_sq_eq (h : P.IsDiscreteEigenbasis L w μ) {v : V} (hv : v ∈ L) :
    ∑ k : Fin (finrank 𝕜 L), ‖⟪P.inclusion (w k), P.inclusion v⟫_𝕜‖ ^ 2 =
      ‖P.inclusion v‖ ^ 2 := by
  have := FiniteDimensional.span_of_finite 𝕜
    (Set.finite_range fun k : Fin (finrank 𝕜 L) ↦ P.inclusion (w k))
  rw [← h.orthonormal.norm_starProjection_sq_eq_sum rfl,
    starProjection_eq_self_iff.2 (h.inclusion_mem_span_range hv)]

/-- **A discrete eigenbasis diagonalizes the energy**: `q(v) = ∑ₖ μₖ |⟪j wₖ, j v⟫|²` for `v ∈ L`. -/
theorem energy_eq_sum (h : P.IsDiscreteEigenbasis L w μ) {v : V} (hv : v ∈ L) :
    P.energy v =
      ∑ k : Fin (finrank 𝕜 L), μ k * ‖⟪P.inclusion (w k), P.inclusion v⟫_𝕜‖ ^ 2 := by
  have key : P.form v v = ∑ k : Fin (finrank 𝕜 L),
      ((μ k * ‖⟪P.inclusion (w k), P.inclusion v⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
    nth_rw 1 [← h.sum_inner_smul_eq hv]
    simp only [map_sum, map_smulₛₗ, sum_apply, smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [h.form_apply k k.isLt v hv, mul_left_comm, RCLike.conj_mul]
    push_cast
    rfl
  rw [energy_def, key, ← ofReal_sum, ofReal_re]

end FiniteDimensional

/-- **The discrete eigenvalues are the Ritz values** of the subspace: `μₖ` is the min–max value of
the Rayleigh quotient `q(u) / ‖j u‖²` over the `(k + 1)`-dimensional subspaces of `L`. -/
theorem eq_rayleighMinMax (h : P.IsDiscreteEigenbasis L w μ) {k : ℕ} (hk : k < finrank 𝕜 L) :
    μ k = P.rayleighMinMax L k := by
  have : FiniteDimensional 𝕜 L := finite_of_finrank_pos (by omega)
  -- The test space is the span of `w₀, …, wₖ`.
  have hlt (i : Fin (k + 1)) : i.val < finrank 𝕜 L := by omega
  set M := span 𝕜 (Set.range fun i : Fin (k + 1) ↦ w i)
  have hML : M ≤ L := h.span_range_le hk
  refine le_antisymm (le_rayleighMinMax ⟨M, hML, h.finrank_span_range hk⟩ fun N hNL hN ↦ ?_)
    (rayleighMinMax_le_of_forall_mem hML (h.finrank_span_range hk) fun v hv ↦ ?_)
  · -- Some nonzero `v ∈ N` satisfies `⟪j wᵢ, j v⟫ = 0` for `i < k`.
    have : FiniteDimensional 𝕜 N := finiteDimensional_of_le hNL
    obtain ⟨v, hv0, hv⟩ := exists_ne_zero_forall_apply_eq_zero_of_card_lt_finrank
      (fun i : Fin k ↦
        (innerₛₗ 𝕜 (P.inclusion (w i))).comp ((P.inclusion : V →ₗ[𝕜] H).comp N.subtype))
      (by rw [Nat.card_fin]; omega)
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, innerₛₗ_apply_apply,
      subtype_apply] at hv
    have hv0' : v.val ≠ 0 := fun h0 ↦ hv0 (Subtype.ext h0)
    have hjv := P.norm_inclusion_pos hv0'
    refine ⟨v, v.property, hv0', (le_div_iff₀ (by positivity)).2 ?_⟩
    rw [h.energy_eq_sum (hNL v.property), ← h.sum_norm_inner_sq_eq (hNL v.property),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rcases lt_or_ge i.val k with hi | hi
    · have h0 : ⟪P.inclusion (w i), P.inclusion v⟫_𝕜 = 0 := hv ⟨i, hi⟩
      simp [h0]
    · exact mul_le_mul_of_nonneg_right (h.monotoneOn hk i.isLt hi) (sq_nonneg _)
  · -- On `M` the coordinates with index larger than `k` vanish.
    rw [h.energy_eq_sum (hML hv), ← h.sum_norm_inner_sq_eq (hML hv), Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rcases le_or_gt i.val k with hi | hi
    · exact mul_le_mul_of_nonneg_right (h.monotoneOn i.isLt hk hi) (sq_nonneg _)
    · have h0 : M ≤ LinearMap.ker
          ((innerₛₗ 𝕜 (P.inclusion (w i))).comp (P.inclusion : V →ₗ[𝕜] H)) := by
        refine span_le.2 (Set.range_subset_iff.2 fun m ↦ ?_)
        rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
          innerₛₗ_apply_apply]
        exact h.orthonormal.2 (i := i) (j := ⟨m, hlt m⟩) (by rw [ne_eq, Fin.ext_iff]; simp; omega)
      have h0' : ⟪P.inclusion (w i), P.inclusion v⟫_𝕜 = 0 := by
        simpa only [LinearMap.mem_ker, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
          innerₛₗ_apply_apply] using h0 hv
      simp [h0']

/-- **Discrete eigenvalues are upper bounds.** Let `j u₀, j u₁, …` be a Hilbert basis of `H` formed
by variational eigenvectors with nondecreasing eigenvalues `λₖ`. Then `λₖ ≤ μₖ` for
`k < finrank 𝕜 L`. -/
theorem eigenvalue_le (h : P.IsDiscreteEigenbasis L w μ) (b : HilbertBasis ℕ 𝕜 H) {u : ℕ → V}
    {lam : ℕ → ℝ} (hb : ∀ k, P.inclusion (u k) = b k) (hlam : Monotone lam)
    (heq : ∀ k, u k ∈ P.formEigenspace (lam k)) {k : ℕ} (hk : k < finrank 𝕜 L) :
    lam k ≤ μ k := by
  rw [h.eq_rayleighMinMax hk]
  exact eigenvalue_le_rayleighMinMax b hb hlam heq
    ⟨_, h.span_range_le hk, h.finrank_span_range hk⟩

/-- **The discrete solution operator in a discrete eigenbasis.** If `S` is the solution map of a
real pair on `L`, then `⟪f, j (S f)⟫ = ∑ₖ ⟪f, j wₖ⟫² / μₖ`. If `μₖ = 0`, then `⟪f, j wₖ⟫ = 0` and
the term `0 / 0 = 0` is correct. -/
theorem inner_inclusion_solutionMap_apply_eq_sum {V H : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {P : CompactFormPair ℝ V H} {L : Submodule ℝ V} [FiniteDimensional ℝ L]
    {w : ℕ → V} (h : P.IsDiscreteEigenbasis L w μ) {S : H →L[ℝ] V} (hS : P.IsSolutionMap L S)
    (f : H) :
    ⟪f, P.inclusion (S f)⟫_ℝ =
      ∑ k : Fin (finrank ℝ L), ⟪f, P.inclusion (w k)⟫_ℝ ^ 2 / μ k := by
  have henergy : ⟪f, P.inclusion (S f)⟫_ℝ = P.energy (S f) := by
    rw [hS.inner_inclusion_apply, energy_def, re_to_real]
  rw [henergy, h.energy_eq_sum (hS.apply_mem f)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  -- Testing with `wₖ` gives `⟪f, j wₖ⟫ = μₖ ⟪j wₖ, j (S f)⟫`.
  have hk : ⟪f, P.inclusion (w k)⟫_ℝ = μ k * ⟪P.inclusion (w k), P.inclusion (S f)⟫_ℝ := by
    rw [← hS.form_apply f (h.mem k k.isLt), P.hermitian, star_trivial]
    exact h.form_apply k k.isLt _ (hS.apply_mem f)
  rw [hk, Real.norm_eq_abs, sq_abs]
  rcases eq_or_ne (μ k) 0 with h0 | h0
  · simp [h0]
  · field_simp

/-- **Partial sums for the discrete solution operator.** Let `S` be the solution map of a real pair
on `L`, and let the discrete eigenvalues be nonnegative. Then
`∑_{m < N} ⟪f, j wₘ⟫² / μₘ ≤ ⟪f, j (S f)⟫` for `N ≤ finrank ℝ L`. -/
theorem sum_inner_sq_div_le_inner_inclusion_solutionMap {V H : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {P : CompactFormPair ℝ V H} {L : Submodule ℝ V} [FiniteDimensional ℝ L]
    {w : ℕ → V} (h : P.IsDiscreteEigenbasis L w μ) {S : H →L[ℝ] V} (hS : P.IsSolutionMap L S)
    (hμ : ∀ m < finrank ℝ L, 0 ≤ μ m) {N : ℕ} (hN : N ≤ finrank ℝ L) (f : H) :
    ∑ m : Fin N, ⟪f, P.inclusion (w m)⟫_ℝ ^ 2 / μ m ≤ ⟪f, P.inclusion (S f)⟫_ℝ := by
  rw [h.inner_inclusion_solutionMap_apply_eq_sum hS]
  calc _ = ∑ m ∈ Finset.univ.map (Fin.castLEEmb hN), ⟪f, P.inclusion (w m)⟫_ℝ ^ 2 / μ m := by
        simp
    _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun m ↦ div_nonneg (sq_nonneg _) (hμ m m.isLt)

end IsDiscreteEigenbasis

/-- **A discrete eigenbasis is a discrete eigenbasis of every shifted pair**, with eigenvalues
shifted by the same amount. -/
theorem IsDiscreteEigenbasis.shift {P : CompactFormPair 𝕜 V H} {L : Submodule 𝕜 V} {w : ℕ → V}
    {μ : ℕ → ℝ} (h : P.IsDiscreteEigenbasis L w μ) (ω : ℝ) :
    (P.shift ω).IsDiscreteEigenbasis L w fun k ↦ μ k + ω where
  mem := h.mem
  orthonormal := by simpa only [shift_inclusion] using h.orthonormal
  monotoneOn _ hi _ hk hik := add_le_add_left (h.monotoneOn hi hk hik) ω
  form_apply k hk v hv := by
    rw [shift_form_apply, h.form_apply k hk v hv, shift_inclusion, ofReal_add, add_mul]

/-- **Discrete eigenbases exist** on every finite-dimensional subspace of the form domain. -/
theorem exists_isDiscreteEigenbasis (P : CompactFormPair 𝕜 V H) (L : Submodule 𝕜 V)
    [FiniteDimensional 𝕜 L] :
    ∃ (w : ℕ → V) (μ : ℕ → ℝ), P.IsDiscreteEigenbasis L w μ := by
  -- Restrict the pair to `L`; the ambient space becomes `j L`, of the same dimension as `L`.
  set K := (L.map P.inclusion.toLinearMap).topologicalClosure
  have hK : K = L.map P.inclusion.toLinearMap := topologicalClosure_eq_self _
  have hfin : finrank 𝕜 K = finrank 𝕜 L := by
    rw [hK]
    exact (equivMapOfInjective _ P.injective L).finrank_eq.symm
  have : FiniteDimensional 𝕜 K := by rw [hK]; infer_instance
  obtain ⟨b, u, lam, hb, hlam, heq⟩ := (P.restrict L).exists_ordered_eigenbasis_fin
  -- Extend the eigenbasis by zero to all indices.
  refine ⟨fun k ↦ if hk : k < finrank 𝕜 K then u ⟨k, hk⟩ else 0,
    fun k ↦ if hk : k < finrank 𝕜 K then lam ⟨k, hk⟩ else 0, fun k hk ↦ ?_, ?_,
    fun i hi k hk hik ↦ ?_, fun k hk v hv ↦ ?_⟩
  · simp [hfin, hk]
  · have hincl i : (b i : H) = P.inclusion (u i) := by rw [← hb, restrict_inclusion_coe]
    have hon := (b.orthonormal.comp_linearIsometry K.subtypeₗᵢ).comp
      (fun k : Fin (finrank 𝕜 L) ↦ ⟨k, k.isLt.trans_eq hfin.symm⟩)
      fun _ _ h ↦ Fin.ext (Fin.mk.inj h)
    simpa [hfin, hincl, Function.comp_def] using hon
  · rw [Set.mem_Iio] at hi hk
    simpa [hfin, hi, hk] using hlam (Fin.mk_le_mk.2 hik)
  · have := mem_formEigenspace.1 (heq ⟨k, hfin ▸ hk⟩) ⟨v, hv⟩
    simpa [hfin, hk, coe_inner] using this

end CompactFormPair

end TauCeti
