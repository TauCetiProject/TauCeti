/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import TauCeti.LinearAlgebra.BilinearForm.Lagrangian.Basis
import TauCeti.LinearAlgebra.BilinearForm.LinearIndependent

/-!
# Antidiagonal bases extending a basis of a maximal isotropic subspace

Let `B` be a nondegenerate symmetric bilinear form on a vector space `V` of dimension `l` over a
field in which `2` is invertible and every element is a square (for instance an algebraically closed
field of characteristic not two). Every basis `e` of a totally isotropic subspace of dimension
`l / 2` extends to a basis `b` of `V` whose Gram matrix is the antidiagonal matrix `J_l`
(`TauCeti.AntidiagonalSpecialOrthogonal.formMatrix`), with `e` in the first `l / 2` positions, in
its given order. So an ordered basis adapted to a flag in the isotropic subspace gives coordinates
in which `B` is the form of `SO_l^J` and the flag is the standard one. This is the orthogonal
counterpart of `LinearMap.BilinForm.IsAlt.exists_basis_toMatrix_eq_J_inl_eq`.

The dual partners `f'` of `e` are chosen isotropic
(`LinearMap.BilinForm.IsSymm.exists_dual_isotropic_family`) and placed in the mirror positions
`l - 1 - i`. For odd `l` the middle vector is a vector of square length `1` orthogonal to `e` and
`f'`: the orthogonal complement of their span is a line on which `B` does not vanish, and a square
root rescales it.

## Main declarations

* `TauCeti.AntidiagonalSpecialOrthogonal.exists_basis_toMatrix_eq_formMatrix`: the extension.
-/

public section

namespace TauCeti.AntidiagonalSpecialOrthogonal

open LinearMap (BilinForm)
open LinearMap.BilinForm Module Submodule

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {B : BilinForm K V}

/-- For odd dimension `2n + 1`, a hyperbolic family `e, f` of size `n` has a unit vector orthogonal
to it. -/
private theorem exists_apply_self_eq_one [Invertible (2 : K)] (hsq : ∀ a : K, IsSquare a)
    (hB : B.IsSymm) (hnd : B.Nondegenerate) {n : ℕ} (e f : Fin n → V)
    (he : ∀ i j, B (e i) (e j) = 0) (hfe : ∀ i j, B (f i) (e j) = if i = j then 1 else 0)
    (hff : ∀ i j, B (f i) (f j) = 0) (hdim : finrank K V = 2 * n + 1) :
    ∃ u : V, (∀ i, B (e i) u = 0) ∧ (∀ i, B (f i) u = 0) ∧ B u u = 1 := by
  classical
  let W := span K (Set.range (Sum.elim e f))
  have heW (i : Fin n) : e i ∈ W := subset_span ⟨Sum.inl i, rfl⟩
  have hfW (i : Fin n) : f i ∈ W := subset_span ⟨Sum.inr i, rfl⟩
  -- `W` meets its orthogonal complement only in zero.
  have hWW : W ⊓ B.orthogonal W = ⊥ := by
    refine eq_bot_iff.mpr fun x ⟨hxW, hxO⟩ ↦ ?_
    obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun K).mp hxW
    have hc (s : Fin n ⊕ Fin n) : c s = 0 := by
      rcases s with i | i
      · have h : B (f i) (∑ s, c s • Sum.elim e f s) = 0 := hxO _ (hfW i)
        simpa [Fintype.sum_sum_type, hfe, hff, Finset.sum_ite_eq] using h
      · have h : B (e i) (∑ s, c s • Sum.elim e f s) = 0 := hxO _ (heW i)
        simpa [Fintype.sum_sum_type, he, hB.eq (e i) (f _), hfe, eq_comm,
          Finset.sum_ite_eq] using h
    simp [hc]
  have hrank : finrank K W ≤ 2 * n := by
    have := finrank_range_le_card (R := K) (Sum.elim e f)
    simp only [Fintype.card_sum, Fintype.card_fin] at this
    change finrank K W ≤ _ at this
    omega
  have hO : finrank K (B.orthogonal W) = finrank K V - finrank K W := finrank_orthogonal hnd W
  -- The form does not vanish on `Wᗮ`, a nonzero subspace meeting `W` trivially.
  have hne : B.restrict (B.orthogonal W) ≠ 0 := by
    intro h0
    have hle : B.orthogonal W ≤ W := by
      intro x hx
      rw [← orthogonal_orthogonal hnd hB.isRefl W]
      intro y hy
      exact congrArg (fun F : BilinForm K (B.orthogonal W) ↦ F ⟨y, hy⟩ ⟨x, hx⟩) h0
    have hbot : B.orthogonal W = ⊥ := by
      rw [← hWW]
      exact (inf_eq_right.mpr hle).symm
    rw [hbot, finrank_bot] at hO
    omega
  obtain ⟨⟨x, hx⟩, hxx⟩ := exists_bilinForm_self_ne_zero hne (isSymm_iff.mp (hB.restrict _))
  change B x x ≠ 0 at hxx
  obtain ⟨r, hr⟩ := hsq (B x x)
  have hr0 : r ≠ 0 := by rintro rfl; exact hxx (by rw [hr, mul_zero])
  refine ⟨r⁻¹ • x, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · rw [map_smul, hx _ (heW i), smul_zero]
  · rw [map_smul, hx _ (hfW i), smul_zero]
  · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hr]
    field_simp

/-- **Antidiagonal bases.** For a nondegenerate symmetric form on a space of dimension `l`, over a
field in which `2` is invertible and every element is a square, every basis `e` of a totally
isotropic subspace of dimension `l / 2` extends to a basis whose Gram matrix is `J_l`, with `e` in
the first `l / 2` positions. -/
theorem exists_basis_toMatrix_eq_formMatrix [Invertible (2 : K)] (hsq : ∀ a : K, IsSquare a)
    (hB : B.IsSymm) (hnd : B.Nondegenerate) {l : ℕ} (hl : finrank K V = l)
    {U : Submodule K V} (hU : U ≤ B.orthogonal U) (e : Basis (Fin (l / 2)) K U) :
    ∃ b : Basis (Fin l) K V, toMatrix b B = formMatrix K l ∧
      ∀ i : Fin (l / 2), b (Fin.castLE (Nat.div_le_self l 2) i) = e i := by
  classical
  let f (i : Fin (l / 2)) : V := (B.toDual hnd).symm (Subspace.dualLift U (e.coord i))
  have hfe (i j : Fin (l / 2)) : B (f i) (e j) = if i = j then 1 else 0 := by
    by_cases hij : i = j <;> simp [f, hij]
  have he (i j : Fin (l / 2)) : B (e i) (e j) = 0 :=
    (mem_orthogonal_iff.mp (hU (e j).property)) (e i) (e i).property
  obtain ⟨f', hf'e, hf'f'⟩ := hB.exists_dual_isotropic_family (fun i ↦ (e i : V)) f he hfe
  -- The middle vector, needed only for odd `l`.
  obtain ⟨u, heu, hfu, huu⟩ : ∃ u : V, (∀ i, B (e i) u = 0) ∧ (∀ i, B (f' i) u = 0) ∧
      (l % 2 = 1 → B u u = 1) := by
    rcases Nat.mod_two_eq_zero_or_one l with h | h
    · exact ⟨0, by simp, by simp, by omega⟩
    · obtain ⟨u, h1, h2, h3⟩ := exists_apply_self_eq_one hsq hB hnd (fun i ↦ (e i : V)) f' he
        hf'e hf'f' (by omega)
      exact ⟨u, h1, h2, fun _ ↦ h3⟩
  let d (i : Fin l) : V :=
    if h : (i : ℕ) < l / 2 then e ⟨i, h⟩
    else if h' : l - 1 - i < l / 2 then f' ⟨l - 1 - i, h'⟩ else u
  have hef' (i j : Fin (l / 2)) : B (e i) (f' j) = if j = i then 1 else 0 := by rw [hB.eq, hf'e]
  have hue (i : Fin (l / 2)) : B u (e i) = 0 := by rw [hB.eq]; exact heu i
  have huf (i : Fin (l / 2)) : B u (f' i) = 0 := by rw [hB.eq]; exact hfu i
  have hd (i j : Fin l) : B (d i) (d j) = formMatrix K l i j := by
    have := i.isLt
    have := j.isLt
    rw [formMatrix_apply]
    simp only [d]
    split_ifs <;>
      simp_all only [Fin.ext_iff, Fin.is_lt, Fin.val_rev, tsub_lt_self_iff, Order.lt_add_one_iff,
        zero_le, and_true, zero_ne_one, one_ne_zero, not_lt, ite_eq_left_iff, ite_eq_right_iff,
        imp_false, Decidable.not_not, ne_eq] <;>
      first | omega | exact huu (by omega)
  have hli : LinearIndependent K d :=
    linearIndependent_of_isUnit_det (B := B) (a := 1) (one_mem _)
      (fun i j ↦ by rw [hd, one_mul]) isUnit_det_formMatrix
  have hcard : Fintype.card (Fin l) = finrank K V := by rw [Fintype.card_fin, hl]
  let b := basisOfLinearIndependentOfCardEqFinrank' d hli hcard
  have hb : ⇑b = d := coe_basisOfLinearIndependentOfCardEqFinrank' d hli hcard
  refine ⟨b, Matrix.ext fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [toMatrix_apply, hb, hd]
  · rw [hb]
    simp [d]

end TauCeti.AntidiagonalSpecialOrthogonal
