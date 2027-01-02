/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.AssociationScheme.Hamming.Basic
public import TauCeti.Combinatorics.AssociationScheme.Eigenmatrices
public import TauCeti.InformationTheory.Coding.Krawtchouk.Basic
public import TauCeti.InformationTheory.Hamming.Ball
public import TauCeti.InformationTheory.Hamming.Junta
import TauCeti.InformationTheory.Coding.Krawtchouk.Kernel
import TauCeti.Data.Fintype.BigOperators

/-!
# The spectrum of the Hamming scheme

The normalized Krawtchouk kernels give the primitive idempotents of the Hamming scheme
in their standard order. Both eigenmatrices are the Krawtchouk table. The column space
through degree `t` is the span of functions depending on at most `t` coordinates, the
space on which an orthogonal array of strength `t` reproduces uniform averages.

We use the coordinate expansion of `krawtchouk_hammingDist_eq_sum` (see C. Godsil,
*Generalized Hamming Schemes*, §4) and the sphere action
`sum_filter_hammingDist_eq_krawtchouk`. For the eigenvalues see W. J. Martin and
H. Tanaka, *Commutative association schemes*, Examples 2.2 and 2.4.
-/

public section

noncomputable section

namespace TauCeti

open Finset Matrix

variable {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]

/-- The degree-`j` Krawtchouk kernel normalized by the size of Hamming space. -/
def hammingIdempotent (j : Fin (Fintype.card ι + 1)) : Matrix (ι → α) (ι → α) ℝ :=
  Matrix.of fun x y ↦ ((Fintype.card α : ℝ) ^ Fintype.card ι)⁻¹ *
    krawtchouk (Fintype.card α) (Fintype.card ι) j (hammingDist x y)

@[simp]
theorem hammingIdempotent_apply (j : Fin (Fintype.card ι + 1)) (x y : ι → α) :
    hammingIdempotent j x y = ((Fintype.card α : ℝ) ^ Fintype.card ι)⁻¹ *
      krawtchouk (Fintype.card α) (Fintype.card ι) j (hammingDist x y) := (rfl)

private theorem hammingIdempotent_col_mem (j : Fin (Fintype.card ι + 1)) (y : ι → α) :
    (hammingIdempotent j).col y ∈ juntaSpan ℝ j := by
  let c := ((Fintype.card α : ℝ) ^ Fintype.card ι)⁻¹
  let g (s : Finset ι) (x : ι → α) : ℝ :=
    ∏ i ∈ s, if x i = y i then (Fintype.card α : ℝ) - 1 else -1
  have he : (hammingIdempotent j).col y = c • ∑ s ∈ univ.powersetCard j, g s := by
    funext x
    simp [Matrix.col, c, g, krawtchouk_hammingDist_eq_sum]
  rw [he]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun s hs ↦ ?_)
  refine mem_juntaSpan_of_dependsOn ?_ (mem_powersetCard.mp hs).2.le
  intro x z hx
  exact prod_congr rfl fun i hi ↦ by rw [hx i hi]

variable [DecidableEq ι]

private theorem hammingIdempotent_mulVec_eq_zero_of_dependsOn
    (j : Fin (Fintype.card ι + 1)) {f : (ι → α) → ℝ} {S : Finset ι}
    (hf : DependsOn f S) (hS : #S < j.val) : hammingIdempotent j *ᵥ f = 0 := by
  funext x
  let a (i : ι) (b : α) : ℝ := if x i = b then (Fintype.card α : ℝ) - 1 else -1
  have ha (i : ι) : ∑ b, a i b = 0 := by
    have h (b : α) : a i b = (if x i = b then (Fintype.card α : ℝ) else 0) - 1 := by
      simp [a, ite_sub]
    simp [h, sum_sub_distrib]
  -- Each product has a coordinate outside S. Summing over that letter cancels the product.
  have hz (s : Finset ι) (hs : s ∈ univ.powersetCard j) :
      ∑ y : ι → α, (∏ i ∈ s, a i (y i)) * f y = 0 := by
    obtain ⟨i, hi, hiS⟩ := not_subset.mp (fun h : s ⊆ S ↦
      hS.not_ge ((mem_powersetCard.mp hs).2 ▸ card_le_card h))
    simp_rw [← mul_prod_erase _ _ hi, mul_assoc]
    refine Fintype.sum_apply_mul_eq_zero (α := fun _ : ι ↦ α) i (ha i) ?_
    intro y b
    rw [hf (x := Function.update y i b) (y := y) fun k hk ↦
      Function.update_of_ne (by rintro rfl; exact hiS hk) _ _]
    congr 1
    exact prod_congr rfl fun k hk ↦ by rw [Function.update_of_ne (mem_erase.mp hk).1]
  simp only [mulVec, dotProduct, hammingIdempotent_apply, krawtchouk_hammingDist_eq_sum,
    Int.cast_sum, Int.cast_prod, Int.cast_ite, Int.cast_sub, Int.cast_natCast, Int.cast_one,
    Int.cast_neg, mul_assoc, ← Finset.mul_sum, Finset.sum_mul, Pi.zero_apply]
  rw [sum_comm]
  simp only [a] at hz
  rw [sum_eq_zero hz, mul_zero]

/-- Every degree above the junta cutoff annihilates the entire span. -/
theorem hammingIdempotent_mulVec_eq_zero {j : Fin (Fintype.card ι + 1)}
    {t : ℕ} {f : (ι → α) → ℝ} (hf : f ∈ juntaSpan ℝ t) (ht : t < j.val) :
    hammingIdempotent j *ᵥ f = 0 := by
  have h : juntaSpan ℝ t ≤ LinearMap.ker (Matrix.mulVecLin (hammingIdempotent (α := α) j)) := by
    refine juntaSpan_le_iff.mpr fun g S hg hS ↦ ?_
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact hammingIdempotent_mulVec_eq_zero_of_dependsOn j hg (hS.trans_lt ht)
  simpa only [LinearMap.mem_ker, Matrix.mulVecLin_apply] using h hf

omit [DecidableEq ι] in
/-- The normalized Krawtchouk kernels resolve the identity. -/
theorem sum_hammingIdempotent :
    ∑ j, hammingIdempotent (ι := ι) (α := α) j = 1 := by
  ext x y
  let K := krawtchouk (Fintype.card α) (Fintype.card ι)
  rw [Matrix.sum_apply, Matrix.one_apply]
  simp only [hammingIdempotent_apply, ← Finset.mul_sum, ← Int.cast_sum]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ K j (hammingDist x y))]
  unfold K
  rw [sum_range_krawtchouk_hammingDist]
  split_ifs with h
  · have : Nonempty (ι → α) := ⟨x⟩
    classical
    have hc : Fintype.card α ^ Fintype.card ι ≠ 0 := by
      rw [← Fintype.card_fun]
      exact Fintype.card_ne_zero
    push_cast
    exact inv_mul_cancel₀ (by exact_mod_cast hc)
  · simp

/-- The first `t + 1` Hamming eigenspaces span exactly the functions generated by
juntas on at most `t` coordinates. -/
theorem range_sum_hammingIdempotent (t : Fin (Fintype.card ι + 1)) :
    LinearMap.range (∑ j ∈ Iic t, hammingIdempotent (α := α) j).mulVecLin =
      juntaSpan ℝ t := by
  apply le_antisymm
  · rw [Matrix.range_mulVecLin, Submodule.span_le]
    rintro _ ⟨y, rfl⟩
    rw [Matrix.col_sum, Finset.sum_apply]
    exact Submodule.sum_mem _ fun j hj ↦
      juntaSpan_mono (Fin.le_def.mp (mem_Iic.mp hj)) (hammingIdempotent_col_mem j y)
  · intro f hf
    refine ⟨f, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.sum_mulVec]
    calc
      _ = ∑ j, hammingIdempotent j *ᵥ f := by
        refine sum_subset (subset_univ _) fun j _ hj ↦ ?_
        exact hammingIdempotent_mulVec_eq_zero hf (Fin.lt_def.mp (not_le.mp (mt mem_Iic.mpr hj)))
      _ = f := by rw [← Matrix.sum_mulVec, sum_hammingIdempotent, one_mulVec]

private theorem hammingIdempotent_mul_eq_zero {i j : Fin (Fintype.card ι + 1)} (h : j < i) :
    hammingIdempotent (α := α) i * hammingIdempotent j = 0 := by
  ext x y
  rw [← Matrix.col_apply (hammingIdempotent (α := α) i * hammingIdempotent j),
    Matrix.col_mul_eq_mulVec_col,
    hammingIdempotent_mulVec_eq_zero (hammingIdempotent_col_mem j y) (Fin.lt_def.mp h)]
  rfl

/-- The Krawtchouk kernels in degree order form a complete orthogonal family. -/
theorem completeOrthogonalIdempotents_hammingIdempotent :
    CompleteOrthogonalIdempotents (hammingIdempotent (ι := ι) (α := α)) := by
  refine CompleteOrthogonalIdempotents.iff_ortho_complete.mpr ⟨?_, sum_hammingIdempotent⟩
  intro i j hij
  rcases hij.lt_or_gt with h | h
  · have hs (k : Fin (Fintype.card ι + 1)) :
        (hammingIdempotent (α := α) k)ᵀ = hammingIdempotent k := by
      ext x y
      simp [hammingDist_comm y x]
    simpa only [transpose_mul, hs, transpose_zero] using
      congrArg Matrix.transpose (hammingIdempotent_mul_eq_zero (α := α) h)
  · exact hammingIdempotent_mul_eq_zero h

/-- The multiplicity of the `j`th Hamming idempotent is the number `C(n, j) (q - 1)^j` of words of
weight `j`. -/
@[simp]
theorem trace_hammingIdempotent [Nonempty α] (j : Fin (Fintype.card ι + 1)) :
    (hammingIdempotent (ι := ι) (α := α) j).trace =
      ((Fintype.card ι).choose j * (Fintype.card α - 1) ^ (j : ℕ) : ℕ) := by
  have hq : (Fintype.card α : ℝ) ^ Fintype.card ι ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  simp only [Matrix.trace, diag_apply, hammingIdempotent_apply, hammingDist_self, sum_const,
    card_univ, Fintype.card_fun, nsmul_eq_mul, krawtchouk_zero_right]
  push_cast [Nat.cast_pred Fintype.card_pos]
  rw [mul_inv_cancel_left₀ hq, mul_comm]

/-- The multiplicities of the Hamming idempotents of index at most `t` add up to the volume
`V_q(n, t) = ∑_(j ≤ t) C(n, j) (q - 1)^j` of a Hamming ball of radius `t`, the number of words of
weight at most `t`. -/
theorem sum_filter_trace_hammingIdempotent [Nonempty α] (t : ℕ) :
    ∑ j ∈ univ.filter (fun j : Fin (Fintype.card ι + 1) ↦ (j : ℕ) ≤ t),
        (hammingIdempotent (ι := ι) (α := α) j).trace =
      ((Fintype.card α).hammingBallVolume (Fintype.card ι) t : ℝ) := by
  simp only [Nat.hammingBallVolume_def, trace_hammingIdempotent, ← Nat.cast_sum]
  rw [sum_filter, Fin.sum_univ_eq_sum_range
    (fun j ↦ if j ≤ t then (Fintype.card ι).choose j * (Fintype.card α - 1) ^ j else 0),
    ← sum_filter]
  congr 1
  -- the terms with `j > n` vanish
  refine sum_subset (fun j hj ↦ ?_) fun j hj hj' ↦ ?_ <;>
    simp only [mem_filter, mem_range] at *
  · omega
  · rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]

variable [Nontrivial α]

/-- The standard primitive idempotents of the Hamming association scheme. -/
theorem isPrimitiveIdempotents_hammingIdempotent :
    IsPrimitiveIdempotents (hammingRel (ι := ι) (α := α)) hammingIdempotent where
  complete := completeOrthogonalIdempotents_hammingIdempotent
  ne_zero j := by
    let x : ι → α := fun _ ↦ Classical.arbitrary α
    have hq : (1 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.one_lt_card
    have hp : 0 < hammingIdempotent j x x := by
      rw [hammingIdempotent_apply, krawtchouk_hammingDist_eq_sum, Int.cast_sum]
      refine mul_pos (by positivity) (Finset.sum_pos (fun s _ ↦ ?_) ?_)
      · simp only [ite_true, Int.cast_prod, Int.cast_sub, Int.cast_natCast, Int.cast_one]
        exact prod_pos fun _ _ ↦ sub_pos.mpr hq
      · rw [powersetCard_nonempty, card_univ]
        exact Nat.le_of_lt_succ j.isLt
    intro he
    rw [he, Matrix.zero_apply] at hp
    exact lt_irrefl _ hp
  mem_bmAlgebra j := by
    refine (mem_bmAlgebra_iff _).mpr fun x y z w h ↦ ?_
    have hd := congrArg Fin.val h
    simp only [hammingRel_val] at hd
    simp [hd]
  apply_zero := by
    ext x y
    simp [krawtchouk_zero]

/-- The first eigenmatrix of the Hamming scheme has the Krawtchouk values as columns. -/
theorem eigenmatrix_hammingRel (i j : Fin (Fintype.card ι + 1)) :
    eigenmatrix (hammingRel (α := α)) hammingIdempotent i j =
      krawtchouk (Fintype.card α) (Fintype.card ι) j i := by
  apply eigenmatrix_eq_of_adjMat_mul_eq_smul isPrimitiveIdempotents_hammingIdempotent
  ext x y
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [adjMat_apply, hammingRel_eq_iff, hammingIdempotent_apply,
    hammingDist_comm x, hammingDist_comm _ y, ite_mul, one_mul, zero_mul,
    ← sum_filter, ← Finset.mul_sum, ← Int.cast_sum]
  rw [sum_filter_hammingDist_eq_krawtchouk, Int.cast_mul]
  ring

/-- The second eigenmatrix has the same Krawtchouk entries as the first. -/
theorem dualEigenmatrix_hammingRel (i j : Fin (Fintype.card ι + 1)) :
    dualEigenmatrix (hammingRel (α := α)) hammingIdempotent i j =
      krawtchouk (Fintype.card α) (Fintype.card ι) j i := by
  have h := isAssocScheme_hammingRel (ι := ι) (α := α)
  obtain ⟨x, y, rfl⟩ := h.exists_rel_eq i
  have he := isPrimitiveIdempotents_hammingIdempotent.apply_eq_dualEigenmatrix j x y
  rw [hammingIdempotent_apply, Fintype.card_fun, Nat.cast_pow] at he
  rw [hammingRel_val]
  refine mul_left_cancel₀ ?_ he.symm
  exact inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))

end TauCeti
