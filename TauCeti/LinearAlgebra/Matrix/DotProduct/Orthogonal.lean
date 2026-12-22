/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Star.Pi
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import TauCeti.LinearAlgebra.Matrix.Range

/-!
# Orthogonal complements and orthogonal bases for the standard form

Let `K` be a field with an involution `star` and `κ` a finite set, and consider the standard form
`(x, y) ↦ star x ⬝ᵥ y` on `K^κ`. It is nondegenerate, so every subspace `T ⊂ K^κ` has an
orthogonal complement `W` with `dim T + dim W = #κ`, and `T` is in turn cut out by any family
spanning `W`: `z ∈ T` exactly when `star x ⬝ᵥ z = 0` for every member `x` of the family. Both come
from the kernel of `xᴴ` for a matrix `x` whose columns are a basis: `xᴴ` has the right inverse
`lᴴ` for a left inverse `l` of `x`.

Suppose moreover that the form is anisotropic: `star x ⬝ᵥ x = 0` only for `x = 0`. This holds for
the complex conjugation of a CM field, and for `ℝ` and `ℂ`. Then Gram–Schmidt works over `K`:
every subspace `W ⊂ K^κ` of dimension `n` is spanned by the independent columns of a `κ × n`
matrix `y` whose Gram matrix `yᴴ * y` is diagonal.

These are the linear algebra behind Siegel's lemma in the form
`NumberField.FiniteAdeleRing.exists_mem_iff_forall_star_dotProduct_eq_zero_prod_le_mul_latticeDiscriminant`,
where a subspace of `E^κ` over a CM field `E` is cut out by short vectors of a lattice in its
orthogonal complement.

## Main results

* `Matrix.conjTranspose_mul_apply_eq_star_dotProduct`: the entries of `Aᴴ * B` are the values of
  the standard form on the columns.
* `Matrix.conjTranspose_mulVec_eq_zero_iff`: `xᴴ z = 0` exactly when `z` is orthogonal to the
  span of the columns of `x`.
* `Matrix.finrank_ker_conjTranspose_mulVecLin_add_card`: for `x` with independent columns, the
  kernel of `xᴴ` has dimension `#κ` minus the number of columns.
* `Submodule.exists_finrank_add_eq_card_forall_star_dotProduct_eq_zero`: an orthogonal
  complement of complementary dimension.
* `Submodule.mem_iff_forall_star_dotProduct_eq_zero_of_span_eq`: a subspace is cut out by any
  family spanning an orthogonal complement of complementary dimension.
* `Submodule.exists_linearIndependent_col_span_eq_isDiag`: for an anisotropic form, an orthogonal
  basis of a subspace, as the columns of a matrix with diagonal Gram matrix.
-/

public section

open Matrix Module

/-- The entries of `Aᴴ * B` are the values of the standard form `(x, y) ↦ star x ⬝ᵥ y` on the
columns of `A` and `B`. -/
theorem Matrix.conjTranspose_mul_apply_eq_star_dotProduct {α κ ι ι' : Type*} [Fintype κ]
    [Mul α] [AddCommMonoid α] [Star α] (A : Matrix κ ι α) (B : Matrix κ ι' α) (i : ι) (j : ι') :
    (Aᴴ * B) i j = star (A.col i) ⬝ᵥ B.col j := by
  rw [mul_apply']
  rfl

namespace Matrix

/-- `xᴴ z = 0` exactly when `star w ⬝ᵥ z = 0` for every `w` in the span of the columns of `x`. -/
theorem conjTranspose_mulVec_eq_zero_iff {R κ ι : Type*} [CommSemiring R] [StarRing R]
    [Fintype κ] [Finite ι] (x : Matrix κ ι R) (z : κ → R) :
    xᴴ *ᵥ z = 0 ↔ ∀ w ∈ Submodule.span R (Set.range x.col), star w ⬝ᵥ z = 0 := by
  have := Fintype.ofFinite ι
  refine ⟨fun h w hw ↦ ?_, fun h ↦ funext fun j ↦ ?_⟩
  · rw [← range_mulVecLin] at hw
    obtain ⟨c, rfl⟩ := hw
    rw [mulVecLin_apply, star_mulVec, ← dotProduct_mulVec, h, dotProduct_zero]
  · -- The `j`-th entry of `xᴴ z` is the form at the `j`-th column of `x`.
    exact h _ (Submodule.subset_span (Set.mem_range_self j))

/-- If the columns of `x` are independent, the kernel of `xᴴ` has dimension `#κ` minus their
number: `xᴴ` is onto, with the right inverse `lᴴ` for a left inverse `l` of `x`. -/
theorem finrank_ker_conjTranspose_mulVecLin_add_card {K κ ι : Type*} [Field K] [StarRing K]
    [Fintype κ] [Fintype ι]
    {x : Matrix κ ι K} (hx : LinearIndependent K x.col) :
    finrank K (LinearMap.ker xᴴ.mulVecLin) + Fintype.card ι = Fintype.card κ := by
  classical
  obtain ⟨l, hl⟩ := exists_mul_eq_one_of_linearIndependent_col hx
  have hsurj : LinearMap.range xᴴ.mulVecLin = ⊤ := LinearMap.range_eq_top.2 fun v ↦
    ⟨lᴴ *ᵥ v, by rw [mulVecLin_apply, mulVec_mulVec, ← conjTranspose_mul, hl, conjTranspose_one,
      one_mulVec]⟩
  have h := LinearMap.finrank_range_add_finrank_ker xᴴ.mulVecLin
  rw [hsurj, finrank_top, finrank_fintype_fun_eq_card, finrank_fintype_fun_eq_card] at h
  omega

end Matrix

namespace Submodule

/-- A subspace `S ⊂ K^κ` is spanned by the independent columns of a `κ × dim S` matrix. -/
theorem exists_linearIndependent_col_span_eq {K κ : Type*} [DivisionRing K] [Finite κ]
    (S : Submodule K (κ → K)) :
    ∃ x : Matrix κ (Fin (finrank K S)) K, LinearIndependent K x.col ∧
      span K (Set.range x.col) = S := by
  let b := Module.finBasis K S
  refine ⟨of fun k j ↦ (b j : κ → K) k, b.linearIndependent.map' S.subtype S.ker_subtype, ?_⟩
  rw [show (of fun k j ↦ (b j : κ → K) k).col = S.subtype ∘ b from rfl, Set.range_comp,
    ← map_span, b.span_eq, map_top, range_subtype]

variable {K κ : Type*} [Field K] [StarRing K] [Fintype κ]

/-- Every subspace `T ⊂ K^κ` has an orthogonal complement `W` for the standard form:
`dim T + dim W = #κ` and `star x ⬝ᵥ y = 0` for `x ∈ T` and `y ∈ W`. -/
theorem exists_finrank_add_eq_card_forall_star_dotProduct_eq_zero (T : Submodule K (κ → K)) :
    ∃ W : Submodule K (κ → K), finrank K T + finrank K W = Fintype.card κ ∧
      ∀ x ∈ T, ∀ y ∈ W, star x ⬝ᵥ y = 0 := by
  obtain ⟨x, hx, hxT⟩ := T.exists_linearIndependent_col_span_eq
  refine ⟨LinearMap.ker xᴴ.mulVecLin, ?_, fun w hw z hz ↦
    (conjTranspose_mulVec_eq_zero_iff x z).1 (LinearMap.mem_ker.1 hz) w (by rwa [hxT])⟩
  have h := finrank_ker_conjTranspose_mulVecLin_add_card hx
  rw [Fintype.card_fin] at h
  omega

/-- **The orthogonal complement of an orthogonal complement.** Let `W` be an orthogonal
complement of `T` for the standard form, of complementary dimension, and let the family `X` span
`W`. Then `z ∈ T` exactly when `star (X i) ⬝ᵥ z = 0` for every `i`. -/
theorem mem_iff_forall_star_dotProduct_eq_zero_of_span_eq {T W : Submodule K (κ → K)}
    (hdim : finrank K T + finrank K W = Fintype.card κ)
    (horth : ∀ x ∈ T, ∀ y ∈ W, star x ⬝ᵥ y = 0) {ι : Type*} {X : ι → κ → K}
    (hX : span K (Set.range X) = W) (z : κ → K) :
    z ∈ T ↔ ∀ i, star (X i) ⬝ᵥ z = 0 := by
  obtain ⟨x, hx, hxW⟩ := W.exists_linearIndependent_col_span_eq
  -- `T` is the kernel of `xᴴ`: it lies in it, and both have dimension `#κ - dim W`.
  have hT : T = LinearMap.ker xᴴ.mulVecLin := by
    refine eq_of_le_of_finrank_le (fun t ht ↦ (conjTranspose_mulVec_eq_zero_iff x t).2
      fun w hw ↦ ?_) ?_
    · rw [star_dotProduct, horth t ht w (hxW ▸ hw), star_zero]
    · have h := finrank_ker_conjTranspose_mulVecLin_add_card hx
      rw [Fintype.card_fin] at h
      omega
  rw [hT, LinearMap.mem_ker, mulVecLin_apply, conjTranspose_mulVec_eq_zero_iff, hxW, ← hX]
  refine ⟨fun h i ↦ h _ (subset_span (Set.mem_range_self i)), fun h w hw ↦ ?_⟩
  induction hw using span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact h i
  | zero => rw [star_zero, zero_dotProduct]
  | add y y' _ _ hy hy' => rw [star_add, add_dotProduct, hy, hy', add_zero]
  | smul c y _ hy => rw [star_smul, smul_dotProduct, hy, smul_zero]

/-- One step of Gram–Schmidt: for `w ∈ W` with `star w ⬝ᵥ w ≠ 0`, `W` is the sum of the line
through `w` and the orthogonal complement `W'` of `w` in `W`, which has one dimension less. -/
private theorem span_singleton_sup_inf_ker_eq_and_finrank_add_one {W : Submodule K (κ → K)}
    {w : κ → K} (hwW : w ∈ W) (hww : star w ⬝ᵥ w ≠ 0) :
    (K ∙ w) ⊔ (W ⊓ LinearMap.ker (dotProductBilin K K (star w))) = W ∧
      finrank K ↥(W ⊓ LinearMap.ker (dotProductBilin K K (star w))) + 1 = finrank K W := by
  set W' := W ⊓ LinearMap.ker (dotProductBilin K K (star w))
  have hmem {x : κ → K} : x ∈ W' ↔ x ∈ W ∧ star w ⬝ᵥ x = 0 := by
    simp [W']
  have hw : w ≠ 0 := by
    rintro rfl
    simp at hww
  have hdisj : (K ∙ w) ⊓ W' = ⊥ := by
    refine eq_bot_iff.2 fun x hx ↦ ?_
    obtain ⟨⟨c, rfl⟩, hx⟩ := And.imp mem_span_singleton.1 hmem.1 hx
    rw [dotProduct_smul, smul_eq_mul, mul_eq_zero] at hx
    simp [hx.2.resolve_right hww]
  have hsup : (K ∙ w) ⊔ W' = W := by
    refine le_antisymm (sup_le ((span_singleton_le_iff_mem _ _).2 hwW) inf_le_left)
      fun x hx ↦ mem_sup.2 ⟨(star w ⬝ᵥ x / star w ⬝ᵥ w) • w, mem_span_singleton.2 ⟨_, rfl⟩,
        x - (star w ⬝ᵥ x / star w ⬝ᵥ w) • w, hmem.2 ⟨sub_mem hx (W.smul_mem _ hwW), ?_⟩,
        add_sub_cancel _ _⟩
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hww, sub_self]
  refine ⟨hsup, ?_⟩
  have h := finrank_sup_add_finrank_inf_eq (K ∙ w) W'
  rw [hsup, hdisj, finrank_bot, finrank_span_singleton hw] at h
  omega

/-- **Gram–Schmidt for an anisotropic standard form.** If `star x ⬝ᵥ x = 0` only for `x = 0`,
every subspace `W ⊂ K^κ` of dimension `n` is spanned by the independent columns of a `κ × n`
matrix `y` whose Gram matrix `yᴴ * y` is diagonal. -/
theorem exists_linearIndependent_col_span_eq_isDiag
    (hK : ∀ x : κ → K, star x ⬝ᵥ x = 0 → x = 0) (W : Submodule K (κ → K)) {n : ℕ}
    (hn : finrank K W = n) :
    ∃ y : Matrix κ (Fin n) K, LinearIndependent K y.col ∧ span K (Set.range y.col) = W ∧
      (yᴴ * y).IsDiag := by
  induction n generalizing W with
  | zero =>
    refine ⟨0, linearIndependent_empty_type, ?_, fun i ↦ i.elim0⟩
    rw [Set.range_eq_empty, span_empty, eq_comm]
    exact finrank_eq_zero.1 hn
  | succ n ih =>
    obtain ⟨w, hwW, hw⟩ := W.exists_mem_ne_zero_of_ne_bot (by rintro rfl; simp at hn)
    have hww : star w ⬝ᵥ w ≠ 0 := fun h ↦ hw (hK w h)
    -- The orthogonal complement `W'` of `w` in `W` has dimension `n`.
    set W' := W ⊓ LinearMap.ker (dotProductBilin K K (star w))
    have hmem {x : κ → K} : x ∈ W' ↔ x ∈ W ∧ star w ⬝ᵥ x = 0 := by
      simp [W']
    obtain ⟨hsup, hn'⟩ := span_singleton_sup_inf_ker_eq_and_finrank_add_one hwW hww
    obtain ⟨y', hy'ind, hy'span, hy'diag⟩ := ih W' (Nat.add_right_cancel (hn'.trans hn))
    -- Put `w` in front of the columns of `y'`.
    let y : Matrix κ (Fin (n + 1)) K := of fun k i ↦ (Fin.cons w y'.col : Fin (n + 1) → κ → K) i k
    have hcol : y.col = Fin.cons w y'.col := rfl
    have hy'W' (j : Fin n) : y'.col j ∈ W' := hy'span ▸ subset_span (Set.mem_range_self j)
    refine ⟨y, ?_, ?_, ?_⟩
    · rw [hcol, linearIndependent_finCons, hy'span]
      exact ⟨hy'ind, fun h ↦ hww (hmem.1 h).2⟩
    · rw [hcol, Fin.range_cons, span_insert, hy'span, hsup]
    · intro i j hij
      rw [conjTranspose_mul_apply_eq_star_dotProduct]
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j => exact (hmem.1 (hy'W' j)).2
      | succ i =>
        induction j using Fin.cases with
        | zero =>
          rw [hcol, Fin.cons_succ, Fin.cons_zero, star_dotProduct, (hmem.1 (hy'W' i)).2,
            star_zero]
        | succ j =>
          rw [hcol, Fin.cons_succ, Fin.cons_succ, ← conjTranspose_mul_apply_eq_star_dotProduct]
          exact hy'diag (fun h ↦ hij (congrArg Fin.succ h))

end Submodule
