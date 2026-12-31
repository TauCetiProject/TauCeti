/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.Adelic.GeneralLinear
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Minkowski.Reduction
import Mathlib.Topology.Algebra.Group.Matrix

/-!
# Reduction theory for `GL_n` over the adeles with a bound for the height

Let `K` be a number field and `‖·‖` the dual-augmented height on `GL_ι(𝔸_K)`. Reduction theory moves
a matrix `y ∈ GL_ι(𝔸_K)` by a rational matrix `γ ∈ GL_ι(K)` to a matrix `γ y` whose finite component
lies in a fixed compact set. This file proves that `γ` can be chosen such that also
`‖γ y‖ ≤ C ‖y‖`, with a constant `C` that depends only on `K` and `ι`.

By the dyadic form of Minkowski's second theorem, `y = Y D(x)⁻¹ m⁻¹` with `Y ∈ GL_ι(K)`, with `m`
in a compact set and with `D(x) = diag(2_∞ ^ x i)`, which is trivial at the finite places. Take
`γ = Y⁻¹`. Then `‖γ y‖ ≤ ‖D(x)‖ ‖m‖`, and the exponents `x i` are bounded by the height of `y`: the
entries of `y m = Y D(x)⁻¹` in the column `j` are `2_∞ ^ (-x j)` times elements of `K`, not all of
them zero, so the product formula gives `2 ^ (-[K : ℚ] x j) ≤ ‖y m‖`. The inverse matrix gives the
bound for `x j` from above.

## Main results

* `Matrix.GeneralLinearGroup.exists_isCompact_forall_exists_dualAugmentedHeight_map_mul_le`: the
  reduction with a bound for the height.

## References

* A. Borel, *Some finiteness properties of adele groups over number fields*, Publ. Math. IHÉS 16
  (1963), 5–30, §§4–5.
-/

public section

noncomputable section

open Module NumberField Matrix TauCeti TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing NNReal

namespace Matrix.GeneralLinearGroup

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If an entry of `g` or of `g⁻¹` is `2_∞ ^ k` times a nonzero element of `K`, then
`(2 ^ [K : ℚ]) ^ k` is at most the height of `g`. -/
private theorem two_pow_zpow_le_dualAugmentedHeight {g : GL ι 𝔸[K]} {s : (ι × ι) ⊕ (ι × ι)} {a : K}
    (ha : a ≠ 0) {k : ℤ}
    (h : g.entriesAndInv s = ((twoInf K ^ k : 𝔸[K]ˣ) : 𝔸[K]) * algebraMap K 𝔸[K] a) :
    ((2 : ℝ) ^ finrank ℚ K) ^ k ≤ dualAugmentedHeight g := by
  have hu : ((ideleNorm (twoInf K ^ k * IdeleGroup.unitEmbedding (𝓞 K) K (Units.mk0 a ha)) :
      ℝ≥0) : ℝ) = ((2 : ℝ) ^ finrank ℚ K) ^ k := by
    rw [map_mul, ideleNorm_unitEmbedding, mul_one, coe_ideleNorm_twoInf_zpow]
  rw [← hu, dualAugmentedHeight_def]
  exact coe_ideleNorm_le_adelicTupleHeight (i := s) (h.trans (by simp))

/-- An entry of `D(x) = diag(2_∞ ^ x i)` or of its inverse is `0` or a power `2_∞ ^ k` with
`|k| = |x i|` for some `i`. -/
private theorem entriesAndInv_diagonal_twoInf_zpow (x : ι → ℤ) (s : (ι × ι) ⊕ (ι × ι)) :
    (GeneralLinearGroup.diagonal fun i ↦ twoInf K ^ x i).entriesAndInv s = 0 ∨
      ∃ i, ∃ k : ℤ, |k| = |x i| ∧
        (GeneralLinearGroup.diagonal fun i ↦ twoInf K ^ x i).entriesAndInv s =
          ((twoInf K ^ k : 𝔸[K]ˣ) : 𝔸[K]) := by
  obtain ⟨i, j⟩ | ⟨i, j⟩ := s <;> obtain rfl | hij := eq_or_ne i j
  · exact .inr ⟨i, x i, rfl, by
      rw [entriesAndInv_inl, GeneralLinearGroup.coe_diagonal_apply, Matrix.diagonal_apply_eq]⟩
  · exact .inl (by
      rw [entriesAndInv_inl, GeneralLinearGroup.coe_diagonal_apply, Matrix.diagonal_apply_ne _ hij])
  · exact .inr ⟨i, -x i, abs_neg _, by
      rw [entriesAndInv_inr, coe_inv_diagGL_twoInf_zpow, Matrix.diagonal_apply_eq]⟩
  · exact .inl (by
      rw [entriesAndInv_inr, coe_inv_diagGL_twoInf_zpow, Matrix.diagonal_apply_ne _ hij])

/-- The height of `D(x) = diag(2_∞ ^ x i)` is bounded by a constant times any `B ≥ 1` which bounds
the numbers `(2 ^ [K : ℚ]) ^ |x i|`. -/
private theorem exists_forall_dualAugmentedHeight_diagonal_twoInf_zpow_le :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (x : ι → ℤ) (B : ℝ), 1 ≤ B →
      (∀ i, ((2 : ℝ) ^ finrank ℚ K) ^ |x i| ≤ B) →
        dualAugmentedHeight (GeneralLinearGroup.diagonal fun i ↦ twoInf K ^ x i) ≤ C * B := by
  set c : ℝ := Fintype.card ((ι × ι) ⊕ (ι × ι)) + 1
  have hc : 1 ≤ c := le_add_of_nonneg_left (Nat.cast_nonneg _)
  refine ⟨c ^ finrank ℚ K, one_le_pow₀ hc, fun x B hB h ↦ ?_⟩
  obtain hι | hι := isEmpty_or_nonempty ι
  · rw [dualAugmentedHeight_of_isEmpty]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc) hB
  -- all entries are at most `b = 2 ^ max |x i|` at the infinite places, and integral at the others
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i ↦ |x i|
  set b : ℝ := 2 ^ |x i₀|
  have hb : 1 ≤ b := one_le_zpow₀ one_le_two (abs_nonneg _)
  have hinf (s) (w : InfinitePlace K) :
      ‖((GeneralLinearGroup.diagonal fun i ↦ twoInf K ^ x i).entriesAndInv s).1 w‖ ≤ b := by
    obtain hs | ⟨i, k, hk, hs⟩ := entriesAndInv_diagonal_twoInf_zpow (K := K) x s
    · rw [hs, Prod.fst_zero, Pi.zero_apply, norm_zero]
      exact zero_le_one.trans hb
    · have := norm_fst_twoInf_zpow_mul_apply (K := K) k 1 w
      rw [mul_one, Prod.fst_one, Pi.one_apply, norm_one, mul_one] at this
      rw [hs, this]
      exact zpow_le_zpow_right₀ one_le_two ((le_abs_self k).trans (hk.trans_le (hi₀ i)))
  have hfin (v) : supLocalHeight (fun s ↦
      ((GeneralLinearGroup.diagonal fun i ↦ twoInf K ^ x i).entriesAndInv s).2 v) = 1 := by
    refine supLocalHeight_eq_one_iff_mem_adicCompletionIntegers.2 fun s ↦ ?_
    obtain hs | ⟨i, k, -, hs⟩ := entriesAndInv_diagonal_twoInf_zpow (K := K) x s
    · rw [hs]
      exact zero_mem _
    · rw [hs, coe_twoInf_zpow]
      exact one_mem _
  have hloc (w : InfinitePlace K) : euclideanLocalHeight (fun s ↦
      ((GeneralLinearGroup.diagonal fun i ↦ twoInf K ^ x i).entriesAndInv s).1 w) ≤ c * b := by
    refine (euclideanLocalHeight_le_iff (one_le_mul_of_one_le_of_one_le hc hb)).2 ?_
    calc _ ≤ ∑ _s : (ι × ι) ⊕ (ι × ι), b ^ 2 := by gcongr with s; exact hinf s w
      _ ≤ c * b ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
        gcongr
        exact le_add_of_nonneg_right zero_le_one
      _ ≤ (c * b) ^ 2 := by
        rw [mul_pow]
        gcongr
        exact le_self_pow₀ hc two_ne_zero
  rw [dualAugmentedHeight_def, adelicTupleHeight_def]
  simp only [hfin, finprod_one, mul_one]
  calc _ ≤ ∏ w : InfinitePlace K, (c * b) ^ w.mult :=
        Finset.prod_le_prod₀ (fun w _ ↦ (pow_pos (euclideanLocalHeight_pos _) _).le) fun w _ ↦
          pow_le_pow_left₀ (euclideanLocalHeight_pos _).le (hloc w) _
    _ = c ^ finrank ℚ K * b ^ finrank ℚ K := by
        rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, mul_pow]
    _ ≤ c ^ finrank ℚ K * B := by
        gcongr
        refine le_trans (le_of_eq ?_) (h i₀)
        rw [← zpow_natCast, ← zpow_natCast, zpow_comm]

/-- If `z = Y D(x)⁻¹` with `Y ∈ GL_ι(K)` and `D(x) = diag(2_∞ ^ x i)`, then the numbers
`(2 ^ [K : ℚ]) ^ |x j|` are at most the height of `z`. -/
private theorem two_pow_zpow_abs_le_dualAugmentedHeight (Y : GL ι K) (x : ι → ℤ) (j : ι) :
    ((2 : ℝ) ^ finrank ℚ K) ^ |x j| ≤ dualAugmentedHeight (map (algebraMap K 𝔸[K]) Y *
      (GeneralLinearGroup.diagonal fun i ↦ twoInf K ^ x i)⁻¹) := by
  obtain h | h := abs_choice (x j) <;> rw [h]
  · -- the row `j` of `Y⁻¹` is not zero
    obtain ⟨i, hi⟩ := Function.ne_iff.1
      ((Matrix.linearIndependent_rows_of_isUnit (Y⁻¹).isUnit).ne_zero j)
    refine two_pow_zpow_le_dualAugmentedHeight (s := .inr (j, i)) hi ?_
    rw [entriesAndInv_inr, _root_.mul_inv_rev, inv_inv, ← map_inv, Units.val_mul,
      GeneralLinearGroup.coe_diagonal_apply, Matrix.diagonal_mul, GeneralLinearGroup.map_apply,
      Matrix.row_apply]
  · -- the column `j` of `Y` is not zero
    obtain ⟨i, hi⟩ := Function.ne_iff.1
      ((Matrix.linearIndependent_cols_of_isUnit Y.isUnit).ne_zero j)
    refine two_pow_zpow_le_dualAugmentedHeight (s := .inl (i, j)) hi ?_
    rw [entriesAndInv_inl, Units.val_mul, coe_inv_diagGL_twoInf_zpow, Matrix.mul_diagonal,
      GeneralLinearGroup.map_apply, mul_comm, Matrix.col_apply]

/-- **Reduction theory for `GL_n` with a bound for the height.** There are a compact set `S` of
finite adelic matrices and a constant `C` such that every `y ∈ GL_ι(𝔸_K)` has a translate `γ y` by a
rational matrix `γ` with finite component in `S` and height at most `C` times that of `y`. -/
theorem exists_isCompact_forall_exists_dualAugmentedHeight_map_mul_le :
    ∃ (S : Set (GL ι 𝔸ᶠ[K])) (C : ℝ), IsCompact S ∧ ∀ y : GL ι 𝔸[K], ∃ γ : GL ι K,
      map (RingHom.snd (InfiniteAdeleRing K) 𝔸ᶠ[K]) (map (algebraMap K 𝔸[K]) γ * y) ∈ S ∧
        dualAugmentedHeight (map (algebraMap K 𝔸[K]) γ * y) ≤ C * dualAugmentedHeight y := by
  obtain ⟨M, _, hM, h⟩ := exists_isCompact_forall_exists_inv_mul_map_mul_inv_diagGL_mem
    (K := K) (ι := ι)
  obtain ⟨B, hB⟩ := hM.bddAbove_image continuous_dualAugmentedHeight.continuousOn
  replace hB {m} (hm : m ∈ M) : dualAugmentedHeight m ≤ B := hB (Set.mem_image_of_mem _ hm)
  obtain ⟨C, hC, hD⟩ := exists_forall_dualAugmentedHeight_diagonal_twoInf_zpow_le (K := K) (ι := ι)
  have hsnd : Continuous (map (n := ι) (RingHom.snd (InfiniteAdeleRing K) 𝔸ᶠ[K])) :=
    Continuous.generalLinearGroup_map continuous_snd
  refine ⟨(fun m ↦ map (RingHom.snd (InfiniteAdeleRing K) 𝔸ᶠ[K]) m⁻¹) '' M, C * B * B,
    hM.image (hsnd.comp continuous_inv), fun y ↦ ?_⟩
  obtain ⟨x, Y, hm, -⟩ := h y
  set D : GL ι 𝔸[K] := GeneralLinearGroup.diagonal fun i ↦ twoInf K ^ x i with hDdef
  set m := y⁻¹ * map (algebraMap K 𝔸[K]) Y * D⁻¹ with hmdef
  have hγ : map (algebraMap K 𝔸[K]) Y⁻¹ * y = D⁻¹ * m⁻¹ := by
    rw [map_inv, hmdef]
    group
  have hy : map (algebraMap K 𝔸[K]) Y * D⁻¹ = y * m := by
    rw [hmdef]
    group
  have hDsnd : map (RingHom.snd (InfiniteAdeleRing K) 𝔸ᶠ[K]) D⁻¹ = 1 := by
    rw [map_inv, inv_eq_one]
    ext i j
    rw [GeneralLinearGroup.map_apply, hDdef, GeneralLinearGroup.coe_diagonal_apply,
      Matrix.diagonal_apply, Units.val_one, Matrix.one_apply]
    split_ifs <;> simp
  have hB₀ : 0 ≤ B := (dualAugmentedHeight_pos m).le.trans (hB hm)
  refine ⟨Y⁻¹, ⟨m, hm, by rw [hγ, map_mul, hDsnd, one_mul]⟩, ?_⟩
  calc dualAugmentedHeight (map (algebraMap K 𝔸[K]) Y⁻¹ * y)
      ≤ dualAugmentedHeight D * dualAugmentedHeight m := by
        rw [hγ, ← dualAugmentedHeight_inv D, ← dualAugmentedHeight_inv m]
        exact dualAugmentedHeight_mul_le _ _
    _ ≤ C * dualAugmentedHeight (y * m) * B := by
        gcongr
        · exact (dualAugmentedHeight_pos _).le
        · exact mul_nonneg (zero_le_one.trans hC) (dualAugmentedHeight_pos _).le
        · refine hD x _ (one_le_dualAugmentedHeight _) fun j ↦ ?_
          rw [← hy]
          exact two_pow_zpow_abs_le_dualAugmentedHeight Y x j
        · exact hB hm
    _ ≤ C * (dualAugmentedHeight y * B) * B := by
        gcongr
        refine (dualAugmentedHeight_mul_le y m).trans ?_
        gcongr
        · exact (dualAugmentedHeight_pos _).le
        · exact hB hm
    _ = C * B * B * dualAugmentedHeight y := by ring

end Matrix.GeneralLinearGroup
