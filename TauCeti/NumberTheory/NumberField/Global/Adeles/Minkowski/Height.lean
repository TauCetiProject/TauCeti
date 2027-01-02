/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.Adelic.GeneralLinear
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Minkowski.Reduction
import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.NumberTheory.NumberField.Global.Adeles.Minkowski.DyadicDiagonal

/-!
# Reduction theory for `GL_n` over the adeles with a bound for the height

Let `K` be a number field and `‖·‖` the dual-augmented height on `GL_ι(𝔸_K)`. Reduction theory moves
a matrix `y ∈ GL_ι(𝔸_K)` by a rational matrix `γ ∈ GL_ι(K)` to a matrix `γ y` whose finite component
lies in a fixed compact set. This file proves that `γ` can be chosen such that also
`‖γ y‖ ≤ C ‖y‖`, with a constant `C` that depends only on `K` and `ι`.

By the dyadic form of Minkowski's second theorem, `y = Y D(x)⁻¹ m⁻¹` with `Y ∈ GL_ι(K)`, with `m`
in a compact set and with `D(x) = diag(2_∞ ^ x i)`, which is trivial at the finite places. Take
`γ = Y⁻¹`. Then `γ y = D(-x) m⁻¹`, and such a matrix has the least height in its orbit under
`GL_ι(K)`, up to a factor which depends on the height of `m` only. Indeed the height of `D(x)` is
governed by the numbers `2 ^ |x i|`, and these are bounded by the height of `Y D(x)` for every
`Y ∈ GL_ι(K)`: the entries of `Y D(x)` in the column `j` are `2_∞ ^ x j` times elements of `K`, not
all of them zero, so the product formula gives `2 ^ ([K : ℚ] x j) ≤ ‖Y D(x)‖`. The inverse matrix
gives the bound for `-x j`.

## Main results

* `Matrix.GeneralLinearGroup.exists_forall_dualAugmentedHeight_diagonal_twoInf_zpow_mul_le`: the
  bound for the height of `D(x) m` by the heights of its rational translates.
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

/-- The finite component of `D(x) = diag(2_∞ ^ x i)` is `1`. -/
theorem map_snd_diagonal_twoInf_zpow (x : ι → ℤ) :
    map (RingHom.snd (InfiniteAdeleRing K) 𝔸ᶠ[K])
      (GeneralLinearGroup.diagonal fun i ↦ twoInf K ^ x i) = 1 := by
  simpa only [dyadicDiagonal_def, prodEquiv_apply] using dyadicDiagonal_snd (E := K) x

/-- At the infinite places the entries of `D(x) = diag(2_∞ ^ x i)` and of its inverse are at most
`2 ^ m` if `|x i| ≤ m` for all `i`. -/
private theorem norm_entriesAndInv_diagonal_twoInf_zpow_le {x : ι → ℤ} {m : ℤ}
    (hm : ∀ i, |x i| ≤ m) (s : (ι × ι) ⊕ (ι × ι)) (w : InfinitePlace K) :
    ‖((GeneralLinearGroup.diagonal fun i ↦ twoInf K ^ x i).entriesAndInv s).1 w‖ ≤ 2 ^ m := by
  obtain ⟨i, j⟩ | ⟨i, j⟩ := s
  · have h := norm_coe_dyadicDiagonal_fst_apply_le (E := K) x i j w
    rw [dyadicDiagonal_def, prodEquiv_apply, GeneralLinearGroup.map_apply, RingHom.coe_fst] at h
    rw [entriesAndInv_inl]
    exact h.trans (zpow_le_zpow_right₀ one_le_two ((le_abs_self _).trans (hm i)))
  · have h := norm_coe_dyadicDiagonal_fst_apply_le (E := K) (-x) i j w
    rw [dyadicDiagonal_neg, dyadicDiagonal_def, prodEquiv_apply, Prod.fst_inv, ← map_inv,
      GeneralLinearGroup.map_apply, RingHom.coe_fst] at h
    rw [entriesAndInv_inr]
    exact h.trans (zpow_le_zpow_right₀ one_le_two ((neg_le_abs _).trans (hm i)))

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
  have hloc (w : InfinitePlace K) : euclideanLocalHeight (fun s ↦
      ((GeneralLinearGroup.diagonal fun i ↦ twoInf K ^ x i).entriesAndInv s).1 w) ≤ c * b := by
    refine (euclideanLocalHeight_le_iff (one_le_mul_of_one_le_of_one_le hc hb)).2 ?_
    calc _ ≤ ∑ _s : (ι × ι) ⊕ (ι × ι), b ^ 2 := by
          gcongr with s
          exact norm_entriesAndInv_diagonal_twoInf_zpow_le hi₀ s w
      _ ≤ c * b ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
        gcongr
        exact le_add_of_nonneg_right zero_le_one
      _ ≤ (c * b) ^ 2 := by
        rw [mul_pow]
        gcongr
        exact le_self_pow₀ hc two_ne_zero
  rw [dualAugmentedHeight_def, adelicTupleHeight_def]
  simp only [supLocalHeight_entriesAndInv_of_map_snd_eq_one (map_snd_diagonal_twoInf_zpow x),
    finprod_one, mul_one]
  calc _ ≤ ∏ w : InfinitePlace K, (c * b) ^ w.mult :=
        Finset.prod_le_prod₀ (fun w _ ↦ (pow_pos (euclideanLocalHeight_pos _) _).le) fun w _ ↦
          pow_le_pow_left₀ (euclideanLocalHeight_pos _).le (hloc w) _
    _ = c ^ finrank ℚ K * b ^ finrank ℚ K := by
        rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, mul_pow]
    _ ≤ c ^ finrank ℚ K * B := by
        gcongr
        refine le_trans (le_of_eq ?_) (h i₀)
        rw [← zpow_natCast, ← zpow_natCast, zpow_comm]

/-- If `z = Y D(x)` with `Y ∈ GL_ι(K)` and `D(x) = diag(2_∞ ^ x i)`, then the numbers
`(2 ^ [K : ℚ]) ^ |x j|` are at most the height of `z`. -/
private theorem two_pow_zpow_abs_le_dualAugmentedHeight (Y : GL ι K) (x : ι → ℤ) (j : ι) :
    ((2 : ℝ) ^ finrank ℚ K) ^ |x j| ≤ dualAugmentedHeight (map (algebraMap K 𝔸[K]) Y *
      GeneralLinearGroup.diagonal fun i ↦ twoInf K ^ x i) := by
  obtain h | h := abs_choice (x j) <;> rw [h]
  · -- the column `j` of `Y` is not zero
    obtain ⟨i, hi⟩ := Function.ne_iff.1
      ((Matrix.linearIndependent_cols_of_isUnit Y.isUnit).ne_zero j)
    refine two_pow_zpow_le_dualAugmentedHeight (s := .inl (i, j)) hi ?_
    rw [entriesAndInv_inl, Units.val_mul, GeneralLinearGroup.coe_diagonal_apply,
      Matrix.mul_diagonal, GeneralLinearGroup.map_apply, mul_comm, Matrix.col_apply]
  · -- the row `j` of `Y⁻¹` is not zero
    obtain ⟨i, hi⟩ := Function.ne_iff.1
      ((Matrix.linearIndependent_rows_of_isUnit (Y⁻¹).isUnit).ne_zero j)
    refine two_pow_zpow_le_dualAugmentedHeight (s := .inr (j, i)) hi ?_
    rw [entriesAndInv_inr, _root_.mul_inv_rev, ← map_inv (map (algebraMap K 𝔸[K])), Units.val_mul,
      coe_inv_diagGL_twoInf_zpow, Matrix.diagonal_mul, GeneralLinearGroup.map_apply,
      Matrix.row_apply]

/-- **Dyadic diagonal matrices have least height in their rational orbits, up to a factor.** Let
`D(x) = diag(2_∞ ^ x i)`. There is a constant `C` such that the height of `y = D(x) m` is at most
`C ‖m‖ ^ 2` times the height of `γ y`, for all `x`, all `m ∈ GL_ι(𝔸_K)` and all `γ ∈ GL_ι(K)`. -/
theorem exists_forall_dualAugmentedHeight_diagonal_twoInf_zpow_mul_le :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (x : ι → ℤ) (m : GL ι 𝔸[K]) (γ : GL ι K),
      dualAugmentedHeight ((GeneralLinearGroup.diagonal fun i ↦ twoInf K ^ x i) * m) ≤
        C * dualAugmentedHeight m ^ 2 * dualAugmentedHeight (map (algebraMap K 𝔸[K]) γ *
          ((GeneralLinearGroup.diagonal fun i ↦ twoInf K ^ x i) * m)) := by
  obtain ⟨C, hC, h⟩ := exists_forall_dualAugmentedHeight_diagonal_twoInf_zpow_le (K := K) (ι := ι)
  refine ⟨C, hC, fun x m γ ↦ ?_⟩
  set D : GL ι 𝔸[K] := GeneralLinearGroup.diagonal fun i ↦ twoInf K ^ x i
  set g : GL ι 𝔸[K] := map (algebraMap K 𝔸[K]) γ
  have hm := (dualAugmentedHeight_pos m).le
  calc dualAugmentedHeight (D * m) ≤ dualAugmentedHeight D * dualAugmentedHeight m :=
        dualAugmentedHeight_mul_le _ _
    _ ≤ C * dualAugmentedHeight (g * D) * dualAugmentedHeight m := by
        gcongr
        exact h x _ (one_le_dualAugmentedHeight _) (two_pow_zpow_abs_le_dualAugmentedHeight γ x)
    _ ≤ C * (dualAugmentedHeight (g * (D * m)) * dualAugmentedHeight m) *
          dualAugmentedHeight m := by
        gcongr
        simpa [mul_assoc] using dualAugmentedHeight_mul_le (g * (D * m)) m⁻¹
    _ = _ := by ring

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
  obtain ⟨C, hC, hD⟩ :=
    exists_forall_dualAugmentedHeight_diagonal_twoInf_zpow_mul_le (K := K) (ι := ι)
  have hsnd : Continuous (map (n := ι) (RingHom.snd (InfiniteAdeleRing K) 𝔸ᶠ[K])) :=
    Continuous.generalLinearGroup_map continuous_snd
  refine ⟨(fun m ↦ map (RingHom.snd (InfiniteAdeleRing K) 𝔸ᶠ[K]) m⁻¹) '' M, C * B ^ 2,
    hM.image (hsnd.comp continuous_inv), fun y ↦ ?_⟩
  obtain ⟨x, Y, hm, -⟩ := h y
  set m := y⁻¹ * map (algebraMap K 𝔸[K]) Y *
    (GeneralLinearGroup.diagonal fun i ↦ twoInf K ^ x i)⁻¹ with hmdef
  have hγ : map (algebraMap K 𝔸[K]) Y⁻¹ * y =
      (GeneralLinearGroup.diagonal fun i ↦ twoInf K ^ (-x) i) * m⁻¹ := by
    have hD : (GeneralLinearGroup.diagonal fun i ↦ twoInf K ^ (-x) i) =
        (GeneralLinearGroup.diagonal fun i ↦ twoInf K ^ x i)⁻¹ := by
      simp only [Pi.neg_apply, _root_.zpow_neg, ← map_inv, Pi.inv_def]
    rw [map_inv, hD, hmdef]
    group
  refine ⟨Y⁻¹, ⟨m, hm, by rw [hγ, map_mul, map_snd_diagonal_twoInf_zpow, one_mul]⟩, ?_⟩
  rw [hγ]
  refine (hD (-x) m⁻¹ Y).trans ?_
  rw [← hγ, map_inv, mul_inv_cancel_left, dualAugmentedHeight_inv]
  gcongr
  · exact (dualAugmentedHeight_pos _).le
  · exact (dualAugmentedHeight_pos _).le
  · exact hB hm

end Matrix.GeneralLinearGroup
