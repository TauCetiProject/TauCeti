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
import TauCeti.Analysis.Normed.Lp.FiniteCodimension
import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.HilbertSchmidt
import TauCeti.Topology.Order.OrderClosed

/-!
# Gelfand and Hilbert numbers of the inclusion `ℓ¹ → ℓ∞`

Let `I : ℓ¹(ι) → ℓ∞(ι)` be the inclusion, over a nontrivially normed field `𝕜`. Then for every `n`

* `cₙ(I) ≤ 1`, for every index type `ι`;
* `1 / 2 ≤ cₙ(I)`, if `𝕜` is locally compact and `ι` is infinite;
* `hₙ(I) = 1 / (n + 1)`, if `𝕜 = ℝ` or `ℂ` and `ι` has at least `n + 1` elements.

Hence `(n + 1) / 2 * hₙ(I) ≤ cₙ(I) ≤ aₙ(I)` for `𝕜 = ℝ` or `ℂ` and `ι` infinite. The general
upper bound `aₙ(T) ≤ e (n + 1) hₙ(T)`
(`ContinuousLinearMap.singularValue_le_exp_mul_hilbertNumber`) therefore has the right order: no
bound `aₙ(T) ≤ φ(n) hₙ(T)` with `φ(n) = o(n)` holds for all operators.

For the lower bound on the Gelfand numbers, every subspace of `ℓ¹` of finite codimension contains,
for every `ε > 0`, a vector of `ℓ¹` norm at most `2 + ε` with a coordinate of norm at least `1 - ε`
(`lp.exists_mem_norm_le_two_add_and_one_sub_le_norm_apply`).

For the Hilbert numbers, a compression `B ∘ I ∘ A` with `A : ℓ² → ℓ¹` and `B : ℓ∞ → ℓ²` factors
through `ℓ²(ι)` as `(B ∘ (ℓ² → ℓ∞)) ∘ ((ℓ¹ → ℓ²) ∘ A)`, a product of two Hilbert–Schmidt operators
of Hilbert–Schmidt norm at most `‖B‖` and `‖A‖`. So `(n + 1) aₙ(B I A)`, which is at most the sum of
the first `n + 1` approximation numbers, is at most `‖B‖ ‖A‖`. The bound is attained by the
compression to `n + 1` coordinates, which is `1 / (n + 1)` times the identity of `ℓ₂^{n+1}`
(`lp.exists_comp_inclusionCLM_comp_eq_inv_card_smul_id`).

## Main results

* `ContinuousLinearMap.half_le_gelfandNumber_inclusion` and
  `ContinuousLinearMap.gelfandNumber_inclusion_le_one`: `1 / 2 ≤ cₙ(I) ≤ 1`.
* `ContinuousLinearMap.hilbertNumber_inclusion_l1_linfty_of_embedding` and
  `ContinuousLinearMap.hilbertNumber_inclusion_l1_linfty`: `hₙ(I) = 1 / (n + 1)`, for an index type
  with at least `n + 1` elements and for an infinite one.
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

/-- **Gelfand numbers of the inclusion `ℓ¹ → ℓ∞`.** On an infinite index type they are all at least
`1 / 2`. -/
theorem half_le_gelfandNumber_inclusion (n : ℕ) :
    1 / 2 ≤ (lp.inclusionCLM 𝕜 (fun _ : ι ↦ 𝕜) (le_top : 1 ≤ ∞)).gelfandNumber n := by
  refine le_gelfandNumber_iff.mpr fun M _ hMr ↦ ?_
  have : FiniteDimensional 𝕜 (ℓ¹(ι, 𝕜) ⧸ M) :=
    Module.rank_lt_aleph0_iff.mp (hMr.trans_lt Cardinal.natCast_lt_aleph0)
  set T := lp.inclusionCLM 𝕜 (fun _ : ι ↦ 𝕜) (le_top : 1 ≤ ∞) ∘L M.subtypeL
  have key {ε : ℝ} (hε : 0 < ε) : 1 - ε ≤ ‖T‖ * (2 + ε) := by
    obtain ⟨x, hxM, hx, k, hk⟩ :=
      lp.exists_mem_norm_le_two_add_and_one_sub_le_norm_apply M hε
    calc 1 - ε ≤ ‖x k‖ := hk
      _ = ‖T ⟨x, hxM⟩ k‖ := by simp [T]
      _ ≤ ‖T ⟨x, hxM⟩‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero _ k
      _ ≤ ‖T‖ * ‖x‖ := T.le_opNorm ⟨x, hxM⟩
      _ ≤ ‖T‖ * (2 + ε) := by gcongr
  have h2 : (1 : ℝ) ≤ ‖T‖ * 2 :=
    TauCeti.le_of_forall_pos_le_add_smul (𝕜 := ℝ) (z := 1 + ‖T‖) fun ε hε ↦ by
      rw [smul_eq_mul]
      linarith [key hε]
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
    _ ≤ ‖B‖₊ * ‖A‖₊ := kyFanGauge_comp_le_mul _ _ b c
        (B.hilbertSchmidtEnergy_comp_inclusionCLM_le c)
        (A.hilbertSchmidtEnergy_inclusionCLM_comp_le b) _
    _ ≤ 1 := mul_le_one (mod_cast hB) (mod_cast hA)

variable {ι} in
/-- **Hilbert numbers of the inclusion `ℓ¹ → ℓ∞`.** If the index type has at least `n + 1` elements,
then `hₙ = 1 / (n + 1)`. -/
theorem hilbertNumber_inclusion_l1_linfty_of_embedding {n : ℕ} (f : Fin (n + 1) ↪ ι) :
    (lp.inclusionCLM 𝕜 (fun _ : ι ↦ 𝕜) (le_top : 1 ≤ ∞)).hilbertNumber n = 1 / (n + 1) := by
  refine (hilbertNumber_inclusion_le 𝕜 ι n).antisymm ?_
  obtain ⟨A, B, hA, hB, hBA⟩ := lp.exists_comp_inclusionCLM_comp_eq_inv_card_smul_id 𝕜 f
  refine le_trans ?_
    (singularValue_comp_comp_euclideanSpace_le_hilbertNumber_of_norm_le_one _ hA hB n)
  have hnorm : ‖((n + 1 : ℕ) : 𝕜)⁻¹‖₊ = 1 / (n + 1) := by
    rw [nnNorm_inv, RCLike.nnNorm_natCast, one_div, Nat.cast_succ]
  rw [hBA, Fintype.card_fin, singularValue_smul, singularValue_id_of_finiteDimensional, hnorm]
  simp

variable [Infinite ι]

/-- On an infinite index type, the Hilbert numbers of the inclusion `ℓ¹ → ℓ∞` are
`hₙ = 1 / (n + 1)` for every `n`. -/
theorem hilbertNumber_inclusion_l1_linfty (n : ℕ) :
    (lp.inclusionCLM 𝕜 (fun _ : ι ↦ 𝕜) (le_top : 1 ≤ ∞)).hilbertNumber n = 1 / (n + 1) :=
  hilbertNumber_inclusion_l1_linfty_of_embedding 𝕜
    (Fin.valEmbedding.trans (Infinite.natEmbedding ι))

/-- The `n`-th Gelfand number of the inclusion `ℓ¹ → ℓ∞` is at least `(n + 1) / 2` times its `n`-th
Hilbert number. Since `cₙ ≤ aₙ`, the factor `n + 1` in the bound `aₙ ≤ e (n + 1) hₙ` has the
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
