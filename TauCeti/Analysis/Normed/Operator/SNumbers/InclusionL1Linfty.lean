/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import TauCeti.Analysis.Normed.Lp.Inclusion
public import TauCeti.Analysis.Normed.Operator.SNumbers.Gelfand
public import TauCeti.Analysis.Normed.Operator.SNumbers.Hilbert
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.LpInclusion
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.HilbertSchmidt

/-!
# Gelfand and Hilbert numbers of the inclusion `ℓ¹ → ℓ∞`

Let `I : ℓ¹(ι) → ℓ∞(ι)` be the inclusion over `𝕜 = ℝ` or `ℂ`, for an infinite index type `ι`. Then
for every `n`

* `1 / 2 ≤ cₙ(I) ≤ 1`, and
* `hₙ(I) = 1 / (n + 1)`.

Hence `(n + 1) / 2 * hₙ(I) ≤ cₙ(I) ≤ aₙ(I)`. The general upper bound `aₙ(T) ≤ e (n + 1) hₙ(T)`
(`ContinuousLinearMap.singularValue_le_exp_mul_hilbertNumber`) therefore has the right order: no
bound `aₙ(T) ≤ φ(n) hₙ(T)` with `φ(n) = o(n)` holds for all operators.

For the Gelfand numbers, let `M` be a closed subspace of `ℓ¹` of finite codimension. The images of
the coordinate vectors `eₖ` in the finite-dimensional quotient `ℓ¹ ⧸ M` are bounded, so two of them,
those of `eₖ` and `eₗ`, are as close as we like. Correcting `eₖ - eₗ` by a small vector gives a
vector of `M` with `ℓ¹` norm close to `2` and sup norm close to `1`.

For the Hilbert numbers, a compression `B ∘ I ∘ A` with `A : ℓ² → ℓ¹` and `B : ℓ∞ → ℓ²` factors
through `ℓ²(ι)` as `(B ∘ (ℓ² → ℓ∞)) ∘ ((ℓ¹ → ℓ²) ∘ A)`, a product of two Hilbert–Schmidt operators
of Hilbert–Schmidt norm at most `‖B‖` and `‖A‖`. So `(n + 1) aₙ(B I A)`, which is at most the sum of
the first `n + 1` approximation numbers, is at most `‖B‖ ‖A‖`. The bound is attained by the
compression to `n + 1` coordinates, which is `1 / (n + 1)` times the identity of `ℓ₂^{n+1}`.

## Main results

* `ContinuousLinearMap.half_le_gelfandNumber_inclusion` and
  `ContinuousLinearMap.gelfandNumber_inclusion_le_one`: `1 / 2 ≤ cₙ(I) ≤ 1`.
* `ContinuousLinearMap.hilbertNumber_inclusion_l1_linfty`: `hₙ(I) = 1 / (n + 1)`.
* `ContinuousLinearMap.mul_hilbertNumber_le_gelfandNumber_inclusion`:
  `(n + 1) / 2 * hₙ(I) ≤ cₙ(I)`.
* `ContinuousLinearMap.exists_mul_hilbertNumber_lt_singularValue_inclusion`: if `φ(n) = o(n)`, then
  `φ(n) hₙ(I) < aₙ(I)` for some `n`.

## References

* M. Ullrich, *On bounds between all s-numbers and widths of convex sets*, arXiv:2608.05024
  (2026).
* M. Ullrich, Lean-SNumbers (Apache-2.0), <https://github.com/mario-ullrich/Lean-SNumbers>,
  blueprint Chapter 8 (Theorem 8.10 and Corollary 8.14): an earlier Lean formalization of these
  estimates.
-/

public section

open Filter
open scoped ENNReal NNReal lp

namespace ContinuousLinearMap

variable (𝕜 ι : Type*)

section Gelfand

variable [NontriviallyNormedField 𝕜]

/-- The Gelfand numbers of the inclusion `ℓ¹ → ℓ∞` are at most one. -/
theorem gelfandNumber_inclusion_le_one (n : ℕ) :
    (lp.inclusionCLM 𝕜 (fun _ : ι ↦ 𝕜) (le_top : 1 ≤ ∞)).gelfandNumber n ≤ 1 :=
  (gelfandNumber_le_nnnorm _ n).trans (mod_cast lp.norm_inclusionCLM_le 𝕜 _ _)

variable [LocallyCompactSpace 𝕜] [Infinite ι]

/-- A closed subspace `M` of `ℓ¹` of finite codimension contains, for every `ε > 0`, a vector whose
`ℓ¹` norm is at most `2 + ε` and one of whose coordinates has norm at least `1 - ε`. -/
private theorem exists_mem_norm_le_two_add (M : Submodule 𝕜 ℓ¹(ι, 𝕜)) [IsClosed (M : Set ℓ¹(ι, 𝕜))]
    [FiniteDimensional 𝕜 (ℓ¹(ι, 𝕜) ⧸ M)] {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ M, ‖x‖ ≤ 2 + ε ∧ ∃ k, 1 - ε ≤ ‖x k‖ := by
  classical
  have : ProperSpace (ℓ¹(ι, 𝕜) ⧸ M) := FiniteDimensional.proper 𝕜 _
  let e (k : ℕ) : ℓ¹(ι, 𝕜) := lp.single 1 (Infinite.natEmbedding ι k) 1
  have he (k : ℕ) : ‖e k‖ = 1 := by simp [e, lp.norm_single]
  -- Two of the coordinate vectors have images in the quotient at distance less than `ε`.
  obtain ⟨_, -, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : ℓ¹(ι, 𝕜) ⧸ M) 1).tendsto_subseq
    (x := fun k ↦ Submodule.Quotient.mk (e k)) fun k ↦ by
      simpa using (Submodule.Quotient.norm_mk_le M (e k)).trans_eq (he k)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp hlim.cauchySeq ε hε
  have hdist := hN (N + 1) N.le_succ
  rw [dist_eq_norm, Function.comp_apply, Function.comp_apply, ← Submodule.Quotient.mk_sub] at hdist
  set k := φ (N + 1)
  set l := φ N
  have hkl : l ≠ k := (hφ N.lt_succ_self).ne
  -- Lift the difference of the images to a vector `y` of norm less than `ε`.
  obtain ⟨y, hy, hyε⟩ := Submodule.Quotient.norm_mk_lt
    (Submodule.Quotient.mk (e k - e l) : ℓ¹(ι, 𝕜) ⧸ M) (sub_pos.mpr hdist)
  rw [add_sub_cancel] at hyε
  refine ⟨e k - e l - y, ?_, ?_, Infinite.natEmbedding ι k, ?_⟩
  · rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, hy, sub_self]
  · linarith [norm_sub_le (e k - e l) y, norm_sub_le (e k) (e l), he k, he l]
  · have hk : (e k - e l) (Infinite.natEmbedding ι k) = 1 := by
      simp [e, hkl.symm]
    have hyk := lp.norm_apply_le_norm one_ne_zero y (Infinite.natEmbedding ι k)
    rw [FunLike.coe_sub, Pi.sub_apply, hk]
    linarith [norm_sub_norm_le (1 : 𝕜) (y (Infinite.natEmbedding ι k)), norm_one (α := 𝕜)]

/-- **Gelfand numbers of the inclusion `ℓ¹ → ℓ∞`.** On an infinite index type they are all at least
`1 / 2`. -/
theorem half_le_gelfandNumber_inclusion (n : ℕ) :
    1 / 2 ≤ (lp.inclusionCLM 𝕜 (fun _ : ι ↦ 𝕜) (le_top : 1 ≤ ∞)).gelfandNumber n := by
  refine le_gelfandNumber_iff.mpr fun M hMc hMr ↦ ?_
  have : FiniteDimensional 𝕜 (ℓ¹(ι, 𝕜) ⧸ M) :=
    Module.rank_lt_aleph0_iff.mp (hMr.trans_lt Cardinal.natCast_lt_aleph0)
  set T := lp.inclusionCLM 𝕜 (fun _ : ι ↦ 𝕜) (le_top : 1 ≤ ∞) ∘L M.subtypeL
  have key {ε : ℝ} (hε : 0 < ε) : 1 - ε ≤ ‖T‖ * (2 + ε) := by
    obtain ⟨x, hxM, hx, k, hk⟩ := exists_mem_norm_le_two_add 𝕜 ι M hε
    calc 1 - ε ≤ ‖x k‖ := hk
      _ = ‖T ⟨x, hxM⟩ k‖ := by simp [T]
      _ ≤ ‖T ⟨x, hxM⟩‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero _ k
      _ ≤ ‖T‖ * ‖x‖ := T.le_opNorm ⟨x, hxM⟩
      _ ≤ ‖T‖ * (2 + ε) := by gcongr
  have h2 : (1 : ℝ) ≤ ‖T‖ * 2 := le_of_forall_pos_le_add fun ε hε ↦ by
    have h1 : 0 < 1 + ‖T‖ := by positivity
    have h := key (div_pos hε h1)
    have hmul : ε / (1 + ‖T‖) * (1 + ‖T‖) = ε := div_mul_cancel₀ ε h1.ne'
    linarith
  rw [← NNReal.coe_le_coe]
  push_cast
  linarith

end Gelfand

section Hilbert

variable [RCLike 𝕜]

/-- The Hilbert numbers of the inclusion `ℓ¹ → ℓ∞` are at most `1 / (n + 1)`, for every index
type. -/
theorem hilbertNumber_inclusion_le (n : ℕ) :
    (lp.inclusionCLM 𝕜 (fun _ : ι ↦ 𝕜) (le_top : 1 ≤ ∞)).hilbertNumber n ≤ 1 / (n + 1) := by
  refine hilbertNumber_le_iff.mpr fun A B hA hB ↦ ?_
  -- Factor the compression through `ℓ²(ι)`.
  have hfac : B ∘L lp.inclusionCLM 𝕜 (fun _ : ι ↦ 𝕜) (le_top : 1 ≤ ∞) ∘L A =
      (B ∘L lp.inclusionCLM 𝕜 (fun _ : ι ↦ 𝕜) (le_top : 2 ≤ ∞)) ∘L
        (lp.inclusionCLM 𝕜 (fun _ : ι ↦ 𝕜) one_le_two ∘L A) := by
    ext; simp
  rw [le_div_iff₀' (by positivity), hfac]
  let b : HilbertBasis ℕ 𝕜 ℓ²(ℕ, 𝕜) := default
  let c : HilbertBasis ι 𝕜 ℓ²(ι, 𝕜) := default
  calc
    _ ≤ _ := mul_singularValue_le_kyFanGauge_succ _ n
    _ ≤ ‖B‖₊ * ‖A‖₊ := kyFanGauge_comp_le_mul b c
        (B.hilbertSchmidtEnergy_comp_inclusionCLM_le c)
        (A.hilbertSchmidtEnergy_inclusionCLM_comp_le b) _
    _ ≤ 1 := mul_le_one (mod_cast hB) (mod_cast hA)

/-- The compression of `ℓ¹ → ℓ∞` to `m` coordinates, between copies of `ℓ₂^m`, scaled by `m⁻¹`. -/
private theorem exists_comp_inclusionCLM_comp_eq {m : ℕ} (hm : 0 < m) (f : Fin m ↪ ι) :
    ∃ (A : EuclideanSpace 𝕜 (Fin m) →L[𝕜] ℓ¹(ι, 𝕜)) (B : ℓ^∞(ι, 𝕜) →L[𝕜] EuclideanSpace 𝕜 (Fin m)),
      ‖A‖ ≤ 1 ∧ ‖B‖ ≤ 1 ∧ B ∘L lp.inclusionCLM 𝕜 (fun _ : ι ↦ 𝕜) (le_top : 1 ≤ ∞) ∘L A =
        (m : 𝕜)⁻¹ • ContinuousLinearMap.id 𝕜 (EuclideanSpace 𝕜 (Fin m)) := by
  classical
  have hm' : (0 : ℝ) < m := mod_cast hm
  let c : 𝕜 := ((√m)⁻¹ : ℝ)
  have hc : ‖c‖ = (√m)⁻¹ := by simp [c, abs_of_nonneg]
  let A₀ : EuclideanSpace 𝕜 (Fin m) →L[𝕜] ℓ¹(ι, 𝕜) :=
    ∑ i, lp.singleContinuousLinearMap 𝕜 (fun _ : ι ↦ 𝕜) 1 (f i) ∘L EuclideanSpace.proj i
  let B₀ : ℓ^∞(ι, 𝕜) →L[𝕜] EuclideanSpace 𝕜 (Fin m) :=
    (EuclideanSpace.equiv (Fin m) 𝕜).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.pi fun i ↦ lp.evalCLM 𝕜 (fun _ : ι ↦ 𝕜) ∞ (f i)
  have hA₀ (x : EuclideanSpace 𝕜 (Fin m)) : A₀ x = ∑ i, lp.single 1 (f i) (x i) := by
    simp [A₀]
  have hB₀ (y : ℓ^∞(ι, 𝕜)) (i : Fin m) : B₀ y i = y (f i) := by
    simp [B₀, lp.evalCLM_apply]
  refine ⟨c • A₀, c • B₀, ?_, ?_, ?_⟩
  · -- `∑ |xᵢ| ≤ √m ‖x‖₂` by Cauchy–Schwarz.
    refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
    have hsum : ‖A₀ x‖ ≤ √m * ‖x‖ := by
      calc ‖A₀ x‖ ≤ ∑ i, ‖x i‖ := by
            rw [hA₀]
            exact (norm_sum_le _ _).trans_eq (by simp [lp.norm_single])
        _ ≤ √m * ‖x‖ := by
            rw [EuclideanSpace.norm_eq, ← Real.sqrt_mul hm'.le]
            refine Real.le_sqrt_of_sq_le ?_
            simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i ↦ ‖x i‖)
    rw [smul_apply, norm_smul, hc, one_mul, inv_mul_le_iff₀ (by positivity)]
    exact hsum
  · refine opNorm_le_bound _ zero_le_one fun y ↦ ?_
    have hsum : ‖B₀ y‖ ≤ √m * ‖y‖ := by
      rw [EuclideanSpace.norm_eq]
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      calc ∑ i, ‖B₀ y i‖ ^ 2 ≤ ∑ _i : Fin m, ‖y‖ ^ 2 := by
            gcongr with i
            rw [hB₀]
            exact lp.norm_apply_le_norm ENNReal.top_ne_zero y (f i)
        _ = (√m * ‖y‖) ^ 2 := by simp [mul_pow, Real.sq_sqrt hm'.le]
    rw [smul_apply, norm_smul, hc, one_mul, inv_mul_le_iff₀ (by positivity)]
    exact hsum
  · have hcc : c * c = (m : 𝕜)⁻¹ := by
      rw [← RCLike.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hm'.le]
      simp
    ext x i
    have hcoord : A₀ x (f i) = x i := by
      rw [hA₀, lp.sum_single_apply_of_injOn_of_mem f.injective.injOn (Finset.mem_univ i)]
    simp [hB₀, hcoord, ← hcc, mul_assoc]

variable [Infinite ι]

/-- **Hilbert numbers of the inclusion `ℓ¹ → ℓ∞`.** On an infinite index type,
`hₙ = 1 / (n + 1)`. -/
theorem hilbertNumber_inclusion_l1_linfty (n : ℕ) :
    (lp.inclusionCLM 𝕜 (fun _ : ι ↦ 𝕜) (le_top : 1 ≤ ∞)).hilbertNumber n = 1 / (n + 1) := by
  refine (hilbertNumber_inclusion_le 𝕜 ι n).antisymm ?_
  obtain ⟨A, B, hA, hB, hBA⟩ := exists_comp_inclusionCLM_comp_eq 𝕜 ι n.succ_pos
    (Fin.valEmbedding.trans (Infinite.natEmbedding ι))
  refine le_trans ?_
    (singularValue_comp_comp_euclideanSpace_le_hilbertNumber_of_norm_le_one _ hA hB n)
  have hnorm : ‖((n.succ : ℕ) : 𝕜)⁻¹‖₊ = 1 / (n + 1) := by
    rw [nnNorm_inv, RCLike.nnNorm_natCast, one_div, Nat.cast_succ]
  rw [hBA, singularValue_smul, singularValue_id_of_finiteDimensional, hnorm]
  simp

/-- The Gelfand numbers of the inclusion `ℓ¹ → ℓ∞` exceed its Hilbert numbers by a factor of at
least `(n + 1) / 2`. Since `cₙ ≤ aₙ`, the factor `n + 1` in the bound `aₙ ≤ e (n + 1) hₙ` has the
right order. -/
theorem mul_hilbertNumber_le_gelfandNumber_inclusion (n : ℕ) :
    (n + 1) / 2 * (lp.inclusionCLM 𝕜 (fun _ : ι ↦ 𝕜) (le_top : 1 ≤ ∞)).hilbertNumber n ≤
      (lp.inclusionCLM 𝕜 (fun _ : ι ↦ 𝕜) (le_top : 1 ≤ ∞)).gelfandNumber n := by
  refine le_trans (le_of_eq ?_) (half_le_gelfandNumber_inclusion 𝕜 ι n)
  rw [hilbertNumber_inclusion_l1_linfty]
  field_simp

/-- For `n ≥ 2` the `n`-th Hilbert number of the inclusion `ℓ¹ → ℓ∞` is less than its `n`-th
Gelfand number. -/
theorem hilbertNumber_lt_gelfandNumber_inclusion {n : ℕ} (hn : 2 ≤ n) :
    (lp.inclusionCLM 𝕜 (fun _ : ι ↦ 𝕜) (le_top : 1 ≤ ∞)).hilbertNumber n <
      (lp.inclusionCLM 𝕜 (fun _ : ι ↦ 𝕜) (le_top : 1 ≤ ∞)).gelfandNumber n := by
  refine lt_of_lt_of_le ?_ (half_le_gelfandNumber_inclusion 𝕜 ι n)
  rw [hilbertNumber_inclusion_l1_linfty]
  exact one_div_lt_one_div_of_lt two_pos (by exact_mod_cast Nat.lt_succ_of_le hn)

/-- **No bound of smaller order.** If `φ(n) = o(n)`, then the inclusion `ℓ¹ → ℓ∞` violates
`aₙ ≤ φ(n) hₙ` for some `n`. -/
theorem exists_mul_hilbertNumber_lt_singularValue_inclusion {φ : ℕ → ℝ}
    (hφ : φ =o[atTop] fun n ↦ (n : ℝ)) :
    ∃ n, φ n * (lp.inclusionCLM 𝕜 (fun _ : ι ↦ 𝕜) (le_top : 1 ≤ ∞)).hilbertNumber n <
      (lp.inclusionCLM 𝕜 (fun _ : ι ↦ 𝕜) (le_top : 1 ≤ ∞)).singularValue n := by
  obtain ⟨n, hn⟩ := (hφ.bound (show (0 : ℝ) < 1 / 2 by norm_num)).exists
  refine ⟨n, ?_⟩
  have hφn : φ n ≤ 1 / 2 * n := (le_abs_self _).trans (by simpa using hn)
  have hhalf : (1 / 2 : ℝ) ≤
      (lp.inclusionCLM 𝕜 (fun _ : ι ↦ 𝕜) (le_top : 1 ≤ ∞)).singularValue n := by
    exact_mod_cast (half_le_gelfandNumber_inclusion 𝕜 ι n).trans
      (gelfandNumber_le_singularValue _ n)
  refine lt_of_lt_of_le ?_ hhalf
  rw [hilbertNumber_inclusion_l1_linfty]
  push_cast
  rw [mul_one_div, div_lt_iff₀ (by positivity)]
  linarith

end Hilbert

end ContinuousLinearMap
