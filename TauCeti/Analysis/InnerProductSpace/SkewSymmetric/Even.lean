/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Data.Fin.Sum
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Basic
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Extension
import TauCeti.Analysis.InnerProductSpace.OrthonormalSplitting
import TauCeti.Analysis.InnerProductSpace.SkewSymmetric.NormalForm

/-!
# Paired orthonormal bases for real skew-symmetric operators

In even dimension the kernel of a skew-symmetric operator can be grouped into planes too.
We complete the planes of `TauCeti.exists_orthonormal_apply_eq_smul_of_skew` using
`TauCeti.exists_orthonormalBasis_fin_apply_castLE_eq` and orient each pair so that the upper
right entry of the corresponding block is nonnegative. This gives the basis for the orthogonal
normal form in A. Yu. Kitaev, *Unpaired Majorana fermions in quantum wires*, (12).
-/

public section

open TauCeti
open scoped InnerProductSpace

namespace LinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {N : ℕ}

-- Keep the first vector of each pair and reverse the second exactly where necessary.
private theorem orient_skew_pairs (T : E →ₗ[ℝ] E) (b : OrthonormalBasis (Fin (2 * N)) ℝ E)
    (a : Fin N → ℝ)
    (hb : ∀ k, T (b (finSumFinInterleaveEquiv N (.inl k))) =
        a k • b (finSumFinInterleaveEquiv N (.inr k)) ∧
      T (b (finSumFinInterleaveEquiv N (.inr k))) =
        -a k • b (finSumFinInterleaveEquiv N (.inl k))) :
    ∃ (c : OrthonormalBasis (Fin (2 * N)) ℝ E) (ε : Fin N → ℝ), (∀ k, 0 ≤ ε k) ∧
      ∀ k, T (c (finSumFinInterleaveEquiv N (.inl k))) =
          -ε k • c (finSumFinInterleaveEquiv N (.inr k)) ∧
        T (c (finSumFinInterleaveEquiv N (.inr k))) =
          ε k • c (finSumFinInterleaveEquiv N (.inl k)) := by
  let e := finSumFinInterleaveEquiv N
  let v : Fin (2 * N) → E := Sum.elim (fun k ↦ b (e (.inl k)))
    (fun k ↦ if a k ≤ 0 then b (e (.inr k)) else -b (e (.inr k))) ∘ e.symm
  have hv : Orthonormal ℝ v := by
    apply b.orthonormal.orthonormal_of_forall_eq_or_eq_neg
    intro i
    obtain ⟨k | k, rfl⟩ := e.surjective i
    · simp [v]
    · by_cases h : a k ≤ 0 <;> simp [v, h]
  have : FiniteDimensional ℝ E := Module.Finite.of_basis b.toBasis
  obtain ⟨c, hc⟩ := hv.exists_orthonormalBasis_coe_eq (Module.finrank_eq_card_basis b.toBasis)
  refine ⟨c, fun k ↦ |a k|, fun _ ↦ abs_nonneg _, fun k ↦ ?_⟩
  rcases le_or_gt (a k) 0 with h | h
  · simp [hc, v, e, h, abs_of_nonpos h, (hb k).1, (hb k).2]
  · simp [hc, v, e, h.not_ge, abs_of_pos h, (hb k).1, (hb k).2]

/-- In dimension `2 * N`, a real skew-symmetric map admits an orthonormal basis of consecutive
pairs with action `T q = -ε • p`, `T p = ε • q` and `ε ≥ 0`. Pairs with `ε = 0` account for
the kernel. -/
theorem exists_orthonormalBasis_apply_eq_smul_of_skew [FiniteDimensional ℝ E] (T : E →ₗ[ℝ] E)
    (hT : ∀ x y, ⟪T x, y⟫_ℝ = -⟪x, T y⟫_ℝ) (hdim : Module.finrank ℝ E = 2 * N) :
    ∃ (b : OrthonormalBasis (Fin (2 * N)) ℝ E) (ε : Fin N → ℝ), (∀ k, 0 ≤ ε k) ∧
      ∀ k, T (b (finSumFinInterleaveEquiv N (.inl k))) =
          -ε k • b (finSumFinInterleaveEquiv N (.inr k)) ∧
        T (b (finSumFinInterleaveEquiv N (.inr k))) =
          ε k • b (finSumFinInterleaveEquiv N (.inl k)) := by
  obtain ⟨r, q, p, a, hon, hact, -, hker⟩ := exists_orthonormal_apply_eq_smul_of_skew
    (fun _ : Unit ↦ T) (fun _ ↦ hT) (fun _ _ _ ↦ Commute.refl _)
  rw [iInf_const] at hker
  have hv := hon.comp _ (finSumFinInterleaveEquiv r).symm.injective
  have hr : 2 * r ≤ 2 * N := by simpa [hdim] using hv.linearIndependent.fintype_card_le_finrank
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_fin_apply_castLE_eq hdim hr hv
  have he (i : Fin r ⊕ Fin r) :
      b (Fin.castLE hr (finSumFinInterleaveEquiv r i)) = Sum.elim q p i := by
    simp [hb]
  -- Every new basis vector is orthogonal to the given planes, hence in the kernel.
  have hz (i : Fin (2 * N)) (hi : 2 * r ≤ i.val) : T (b i) = 0 := by
    rw [← LinearMap.mem_ker, ← hker, Submodule.mem_orthogonal_span_range_iff]
    intro j
    rw [← he]
    apply b.orthonormal.2
    exact ne_of_lt (Fin.lt_def.mpr ((finSumFinInterleaveEquiv r j).isLt.trans_le hi))
  let d : Fin N → ℝ := fun k ↦ if h : k.val < r then a ⟨k, h⟩ () else 0
  apply orient_skew_pairs T b d
  intro k
  by_cases hk : k.val < r
  · let j : Fin r := ⟨k, hk⟩
    have hl : b (finSumFinInterleaveEquiv N (.inl k)) = q j := by
      simpa [finSumFinInterleaveEquiv_inl_eq, j] using he (.inl j)
    have hr' : b (finSumFinInterleaveEquiv N (.inr k)) = p j := by
      simpa [finSumFinInterleaveEquiv_inr_eq, j] using he (.inr j)
    rw [hl, hr']
    simpa [d, hk, j] using hact j ()
  · rw [hz _ (by simp; omega), hz _ (by simp; omega)]
    simp [d, hk]

end LinearMap
