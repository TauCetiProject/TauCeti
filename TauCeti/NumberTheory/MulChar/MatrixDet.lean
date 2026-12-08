/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.NumberTheory.MulChar.Basic
import TauCeti.LinearAlgebra.Matrix.OneSubVecMulVec
import TauCeti.LinearAlgebra.Matrix.Range

/-!
# Spanning by determinant-character column data over a finite field

Let `χ` be a nontrivial multiplicative character of a finite field `K` with values in a field
of characteristic zero. Then the functions `y ↦ χ(det(s * y))⁻¹` span the functions on
column frames transforming by the inverse determinant character. A determinant-character
sum over the row matrices `s` separates distinct column spaces: an invertible change of
variables fixes the first frame and scales the pairing with the second by a nontrivial
character value. On the diagonal the same sum counts left pairings with unit determinant.

This is a finite-field generation step for the passage from standard to matched theta data
in `New/Determinant/Exchange/StableSpacesStandardData.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1/grh/src/New/Determinant/Exchange).
The proof here uses finite character orthogonality.
-/

public section

open Matrix LinearMap Finset

namespace MulChar

variable {K C m b : Type*} [Field K] [Field C] [Fintype K] [Fintype m] [Fintype b]
  [DecidableEq m] [DecidableEq b] (χ : MulChar K C)

/-- The determinant-character pairing of two matrices vanishes if the second column space is
not contained in the first and the character is nontrivial. -/
theorem sum_det_mul_inv_eq_zero_of_not_le_range {x y : Matrix m b K}
    (hχ : χ ≠ 1) (hxy : ¬ range y.mulVecLin ≤ range x.mulVecLin) :
    ∑ s : Matrix b m K, χ (s * x).det * (χ (s * y).det)⁻¹ = 0 := by
  classical
  obtain ⟨u, hu⟩ := MulChar.ne_one_iff.mp hχ
  obtain ⟨v, ⟨w, rfl⟩, hv⟩ := Set.not_subset.mp hxy
  obtain ⟨q, hqx, hq⟩ : ∃ q : m → K, q ᵥ* x = 0 ∧ q ⬝ᵥ (y *ᵥ w) ≠ 0 := by
    rw [SetLike.mem_coe, Matrix.mem_range_mulVecLin_iff_forall_vecMul_eq_zero,
      mulVecLin_apply] at hv
    push Not at hv
    exact hv
  let c : K := (u - 1) / (q ⬝ᵥ (y *ᵥ w))
  let G : Matrix m m K := 1 + c • vecMulVec (y *ᵥ w) q
  let T : Matrix b b K := 1 + c • vecMulVec w (q ᵥ* y)
  have hdet (z : K) (hz : z = q ⬝ᵥ (y *ᵥ w)) : 1 + c * z = (u : K) := by
    rw [hz, div_mul_cancel₀ _ hq, add_sub_cancel]
  have hG : G.det = u := (TauCeti.det_one_add_smul_vecMulVec ..).trans (hdet _ rfl)
  have hT : T.det = u := (TauCeti.det_one_add_smul_vecMulVec ..).trans
    (hdet _ (dotProduct_mulVec q y w).symm)
  have hfix : G * x = x := by
    simp [G, Matrix.add_mul, vecMulVec_mul, hqx]
  have hmove : G * y = y * T := by
    simp [G, T, Matrix.add_mul, Matrix.mul_add, vecMulVec_mul, mul_vecMulVec]
  let g : GL m K := GeneralLinearGroup.mkOfDetNeZero G (hG ▸ u.ne_zero)
  -- Use the left action on transposed matrices to reindex by right multiplication.
  let e₀ : Matrix b m K ≃ Matrix m b K := (Matrix.transposeAddEquiv b m K).toEquiv
  let e := (e₀.trans (MulAction.toPerm (GeneralLinearGroup.transposeMulEquiv m g).unop)).trans
    e₀.symm
  have he (s : Matrix b m K) :
      χ (e s * x).det * (χ (e s * y).det)⁻¹ =
        χ (s * x).det * (χ (s * y).det)⁻¹ * (χ u)⁻¹ := by
    have heq : e s = s * G := by
      simp [e, e₀, g, Matrix.transpose_mul]
    rw [heq, Matrix.mul_assoc _ G x, hfix, Matrix.mul_assoc _ G y, hmove,
      ← Matrix.mul_assoc, det_mul, hT, map_mul, mul_inv]
    ac_rfl
  have hsum := e.sum_comp (fun s ↦ χ (s * x).det * (χ (s * y).det)⁻¹)
  simp only [he, ← Finset.sum_mul] at hsum
  exact (mul_right_eq_self₀.mp hsum).resolve_left (by simpa using hu)

/-- The diagonal determinant-character sum is the number of row matrices pairing invertibly
with the column matrix. -/
theorem sum_det_mul_inv_self (x : Matrix m b K) :
    ∑ s : Matrix b m K, χ (s * x).det * (χ (s * x).det)⁻¹ =
      (Nat.card {s : Matrix b m K // (s * x).det ≠ 0} : C) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  conv_rhs => rw [← nsmul_one (n := (univ.filter fun s : Matrix b m K ↦ (s * x).det ≠ 0).card)]
  rw [← sum_const, sum_filter]
  refine sum_congr rfl fun s _ ↦ ?_
  by_cases hs : (s * x).det = 0
  · simp [hs]
  · simp [hs, MulChar.apply_ne_zero_iff.mpr (isUnit_iff_ne_zero.mpr hs)]

/-- The diagonal determinant-character sum of a frame with full column rank is nonzero:
a left inverse of the frame pairs invertibly with it. -/
theorem sum_det_mul_inv_self_ne_zero [CharZero C] {x : Matrix m b K}
    (hx : Function.Injective x.mulVecLin) :
    ∑ s : Matrix b m K, χ (s * x).det * (χ (s * x).det)⁻¹ ≠ 0 := by
  rw [χ.sum_det_mul_inv_self]
  obtain ⟨l, hl⟩ := exists_mul_eq_one_of_linearIndependent_col (Matrix.mulVec_injective_iff.mp hx)
  let : Nonempty {s : Matrix b m K // (s * x).det ≠ 0} := ⟨⟨l, by simp [hl]⟩⟩
  exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'

/-- The determinant-character pairing is covariant in its second frame: right multiplication
by `t` scales it by `χ(det t)⁻¹`. -/
theorem sum_det_mul_inv_mul_right (y x : Matrix m b K) (t : Matrix b b K) :
    ∑ s : Matrix b m K, χ (s * y).det * (χ (s * (x * t)).det)⁻¹ =
      (χ t.det)⁻¹ * ∑ s : Matrix b m K, χ (s * y).det * (χ (s * x).det)⁻¹ := by
  rw [Finset.mul_sum]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [← Matrix.mul_assoc, det_mul, map_mul, mul_inv]
  ac_rfl

/-- The determinant-character pairing vanishes when the second frame does not have full
column rank, since then every determinant `det(s * x)` is zero. -/
theorem sum_det_mul_inv_eq_zero_of_not_injective (y : Matrix m b K) {x : Matrix m b K}
    (hx : ¬ Function.Injective x.mulVecLin) :
    ∑ s : Matrix b m K, χ (s * y).det * (χ (s * x).det)⁻¹ = 0 := by
  refine sum_eq_zero fun s _ ↦ ?_
  have hs : (s * x).det = 0 := by
    by_contra! h
    apply hx
    have hi : Function.Injective ((s * x).mulVecLin) := mulVec_injective_iff_isUnit.mpr
      ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))
    rw [Matrix.mulVecLin_mul, LinearMap.coe_comp] at hi
    exact hi.of_comp
  simp [hs]

omit [DecidableEq m] [Fintype K] [Fintype m] in
/-- Covariance under a nontrivial inverse determinant character forces vanishing on matrices
without full column rank. The coefficient field need not have characteristic zero. -/
theorem eq_zero_of_det_covariant_of_not_injective (hχ : χ ≠ 1)
    {f : Matrix m b K → C} (hcov : ∀ (x : Matrix m b K) (t : GL b K),
      f (x * (t : Matrix b b K)) = (χ (t : Matrix b b K).det)⁻¹ * f x)
    {x : Matrix m b K} (hx : ¬ Function.Injective x.mulVecLin) : f x = 0 := by
  obtain ⟨u, hu⟩ := MulChar.ne_one_iff.mp hχ
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot'] at hx
  push Not at hx
  obtain ⟨w, hw, hw₀⟩ := hx
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact hw₀ (funext h)
  -- Scaling a line in the kernel fixes `x` and has the prescribed determinant.
  let q : b → K := Pi.single i (w i)⁻¹
  let T : Matrix b b K := 1 + ((u : K) - 1) • vecMulVec w q
  have hdot : q ⬝ᵥ w = 1 := by simp [q, single_dotProduct, hi]
  have hdet : T.det = u := by
    rw [TauCeti.det_one_add_smul_vecMulVec, hdot, mul_one, add_sub_cancel]
  have hfix : x * T = x := by
    have hw' : x *ᵥ w = 0 := hw
    simp [T, Matrix.mul_add, mul_vecMulVec, hw']
  have ht := hcov x (GeneralLinearGroup.mkOfDetNeZero T (hdet ▸ u.ne_zero))
  rw [GeneralLinearGroup.val_mkOfDetNeZero, hfix, hdet] at ht
  exact (mul_left_eq_self₀.mp ht.symm).resolve_left (by simpa using hu)

omit [Fintype K] [Fintype m] [DecidableEq m] [DecidableEq b] in
/-- Two frames with full column rank and nested column spaces have equal column spaces. -/
private theorem range_eq_of_le_of_injective {x y : Matrix m b K}
    (hx : Function.Injective x.mulVecLin) (hy : Function.Injective y.mulVecLin)
    (h : range x.mulVecLin ≤ range y.mulVecLin) : range x.mulVecLin = range y.mulVecLin :=
  Submodule.eq_of_le_of_finrank_le h (by
    simp only [LinearMap.finrank_range_of_inj hx, LinearMap.finrank_range_of_inj hy, le_refl])

omit [Fintype K] [Fintype m] [DecidableEq m] in
/-- Two frames with full column rank and the same column space differ by an invertible change
of basis on the right. -/
private theorem exists_gl_mul_eq_of_range_eq {x x' : Matrix m b K}
    (hx : Function.Injective x.mulVecLin) (h : range x.mulVecLin = range x'.mulVecLin) :
    ∃ t₀ : GL b K, x = x' * (t₀ : Matrix b b K) := by
  obtain ⟨t, ht⟩ := Matrix.exists_mul_eq_of_range_le fun j ↦ h ▸ x.col_mem_range_mulVecLin j
  obtain ⟨t₀, rfl⟩ : IsUnit t := mulVec_injective_iff_isUnit.mp fun v w hv ↦ hx <| by
    rw [← ht, mulVecLin_apply, mulVecLin_apply, ← mulVec_mulVec, ← mulVec_mulVec, hv]
  exact ⟨t₀, ht.symm⟩

omit [DecidableEq m] [Fintype K] in
/-- Every function covariant under right multiplication by the inverse of a nontrivial
determinant character, with values in a field of characteristic zero, is in the span of the
standard determinant-character columns. The covariance forces vanishing on matrices without full
column rank. -/
theorem mem_span_det_character_columns [Finite K] [CharZero C] (hχ : χ ≠ 1)
    {f : Matrix m b K → C} (hcov : ∀ (x : Matrix m b K) (t : GL b K),
      f (x * (t : Matrix b b K)) = (χ (t : Matrix b b K).det)⁻¹ * f x) :
    f ∈ Submodule.span C (Set.range fun s : Matrix b m K ↦
      fun x : Matrix m b K ↦ (χ (s * x).det)⁻¹) := by
  classical
  let : Fintype K := Fintype.ofFinite K
  -- Choose one full-rank representative `a U` of each column space `U`.
  let ρ (x : Matrix m b K) := range x.mulVecLin
  let W := {U // U ∈ Set.range (fun x : {x : Matrix m b K // Function.Injective x.mulVecLin} ↦
    ρ x.val)}
  let : Fintype W := Fintype.ofFinite W
  choose a ha using fun U : W ↦ U.property
  let S := Submodule.span C (Set.range fun s : Matrix b m K ↦
    fun x : Matrix m b K ↦ (χ (s * x).det)⁻¹)
  -- The pairing kernels `k y` lie in the span, so their combination `F` does too.
  let k (y : Matrix m b K) : Matrix m b K → C := fun x ↦
    ∑ s : Matrix b m K, χ (s * y).det * (χ (s * x).det)⁻¹
  have hk (y : Matrix m b K) : k y ∈ S := by
    have heq : k y = ∑ s : Matrix b m K, χ (s * y).det •
        (fun x : Matrix m b K ↦ (χ (s * x).det)⁻¹) := by ext x; simp [k]
    rw [heq]
    exact S.sum_mem fun s _ ↦ S.smul_mem _ (Submodule.subset_span ⟨s, rfl⟩)
  let F : Matrix m b K → C := ∑ U : W, (f (a U).val / k (a U).val (a U).val) • k (a U).val
  have hF : F ∈ S := S.sum_mem fun U _ ↦ S.smul_mem _ (hk _)
  suffices F = f by rwa [← this]
  funext x
  simp only [F, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hx : Function.Injective x.mulVecLin
  · -- On a full-rank frame only the term for its own column space survives, and equals `f x`.
    let U : W := ⟨ρ x, ⟨⟨x, hx⟩, rfl⟩⟩
    obtain ⟨t₀, ht⟩ := exists_gl_mul_eq_of_range_eq hx (ha U).symm
    have hd : k (a U).val (a U).val ≠ 0 := χ.sum_det_mul_inv_self_ne_zero (a U).property
    rw [sum_eq_single U]
    · rw [ht, show k (a U).val _ = _ from χ.sum_det_mul_inv_mul_right (a U).val (a U).val t₀,
        hcov (a U).val t₀, mul_left_comm, div_mul_cancel₀ _ hd]
    · intro V _ hVU
      have hn : ¬ ρ x ≤ ρ (a V).val := fun h ↦ hVU (Subtype.ext
        ((ha V).symm.trans (range_eq_of_le_of_injective hx (a V).property h).symm))
      rw [show k (a V).val x = 0 from χ.sum_det_mul_inv_eq_zero_of_not_le_range hχ hn, mul_zero]
    · simp
  · -- On a rank-deficient frame both `f` and every kernel vanish.
    rw [χ.eq_zero_of_det_covariant_of_not_injective hχ hcov hx]
    exact sum_eq_zero fun U _ ↦
      mul_eq_zero_of_right _ (χ.sum_det_mul_inv_eq_zero_of_not_injective _ hx)

end MulChar
