/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Mackey
public import TauCeti.RepresentationTheory.CharacterTable.CentralIdempotent
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Radical
import TauCeti.GroupTheory.Coset.Fiber
import TauCeti.LinearAlgebra.Matrix.Submatrix
import TauCeti.RepresentationTheory.Character.CosetAverage

/-!
# Unipotent radical sums for Hall-cuspidal characters

The Hall block average at two identity blocks is the average over the unipotent radical
of the corresponding coordinate parabolic. For a representation whose character is
Hall-cuspidal, this forces the entire radical averaging operator to vanish. Consequently
its central character element has zero coefficient sum on every translate of the radical,
not just on translates in the parabolic. In particular, if the character is realized by
Green's function `τ_P`, Hall cuspidality is supplied by `HallAlgebra.isCuspidal_greenTau`.

This is the finite cancellation used in `New.sum_coeff_labelIdem_radicalHom` in
`Lib/Adelic/TraceFormula/CuspidalType.lean` of [lsernau/grh-lean][short-proof]. The Hall
cuspidality input for the functions `τ_P` is Green's *The characters of the finite general
linear groups* (1955).

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/TraceFormula/CuspidalType.lean
-/

public section

open Matrix Multiplicative Module TauCeti.SimilarityClass
open scoped BigOperators

namespace TauCeti.HallAlgebra

variable {k n : Type*} [Field k] [Fintype k] [Fintype n] [DecidableEq n]

/-- The sum of a Hall-cuspidal function over a proper coordinate parabolic's unipotent radical
vanishes. Summing over all square matrices, rather than over the radical itself, counts every
upper-right block equally often. -/
theorem IsCuspidal.sum_radicalHom_eq_zero {F : HallAlgebra k} (hF : F.IsCuspidal)
    (T : Set n) (hT : T.Nonempty) (hTc : Tᶜ.Nonempty) :
    ∑ Z : Matrix n n k,
      (F.toClassFunction n).val ((isIdempotentElem_diagonal_indicator_one T).radicalHom (ofAdd Z)) =
      0 := by
  classical
  let e := Equiv.Set.sumCompl T
  let A : Matrix T T k := 1
  let B : Matrix (Tᶜ : Set n) (Tᶜ : Set n) k := 1
  let R : Matrix n n k →ₗ[k] Matrix T (Tᶜ : Set n) k :=
    submatrixLinearMap k Subtype.val Subtype.val
  have hR : Function.Surjective R := by
    intro X
    refine ⟨(fromBlocks 0 X 0 0).submatrix e.symm e.symm, ?_⟩
    ext i j
    simp [R, e]
  let C (Z : Matrix n n k) : GL n k :=
    (isIdempotentElem_diagonal_indicator_one T).radicalHom (ofAdd Z)
  have hblock (Z : Matrix n n k) : (C Z : Matrix n n k).submatrix e e =
      fromBlocks A (R Z) 0 B := by
    simpa only [C, e, A, B, R, submatrixLinearMap_apply] using submatrix_sumCompl_radicalHom T Z
  have havg : (𝔼 Z : Matrix n n k, (F.toClassFunction n).val (C Z)) =
      blockAverage F (ofEnd (toLin' A)) (ofEnd (toLin' B)) := by
    simp_rw [toClassFunction_apply, ← ofEnd_toLin'_submatrix e, hblock, ofEnd_toLin'_fromBlocks]
    have := Fintype.ofEquiv (Matrix T (Tᶜ : Set n) k) Matrix.toLin'.toEquiv
    rw [blockAverage_ofEnd]
    exact (R.toAddMonoidHom.expect_comp_of_surjective hR
      (fun X ↦ F (ofEnd (End.blockTriangular (toLin' A) (toLin' B) (toLin' X))))).trans
        (Fintype.expect_equiv Matrix.toLin'.toEquiv _ _ fun _ ↦ rfl)
  have : Nonempty T := hT.to_subtype
  have : Nonempty (Tᶜ : Set n) := hTc.to_subtype
  have hz := havg.trans (hF.blockAverage_eq_zero
    (a := ofEnd (toLin' A)) (b := ofEnd (toLin' B))
    (by rw [dim_ofEnd, Module.finrank_fintype_fun_eq_card]; exact Fintype.card_ne_zero)
    (by rw [dim_ofEnd, Module.finrank_fintype_fun_eq_card]; exact Fintype.card_ne_zero))
  exact (div_eq_zero_iff.mp (by simpa only [Fintype.expect_eq_sum_div_card] using hz)).resolve_right
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

end TauCeti.HallAlgebra

namespace Representation

variable {k n V : Type*} [Field k] [Fintype k] [Fintype n] [DecidableEq n]
  [Fintype (GL n k)] [AddCommGroup V] [Module ℂ V]

/-- The central character element of a representation with Hall-cuspidal character has
vanishing coefficient sum on every coordinate unipotent radical translate. This uses the
character of the actual representation, not just a class function with zero block averages. -/
theorem sum_primitiveCentralIdempotent_coeff_radicalHom_mul_eq_zero
    (ρ : Representation ℂ (GL n k) V) {F : TauCeti.HallAlgebra k}
    (hF : F.IsCuspidal) (hρ : ρ.character = (F.toClassFunction n).val)
    (T : Set n) (hT : T.Nonempty) (hTc : Tᶜ.Nonempty) (t : GL n k) :
    ∑ Z : Matrix n n k, (TauCeti.Representation.primitiveCentralIdempotent ρ).coeff
      ((isIdempotentElem_diagonal_indicator_one T).radicalHom (ofAdd Z) * t) = 0 := by
  let f := (isIdempotentElem_diagonal_indicator_one (A := k) T).radicalHom
  have h0 : ∑ u : Multiplicative (Matrix n n k), ρ.character (f u) = 0 := by
    rw [hρ]
    exact (Fintype.sum_equiv (ofAdd : Matrix n n k ≃ _)
      (fun Z ↦ (F.toClassFunction n).val (f (ofAdd Z)))
      (fun u ↦ (F.toClassFunction n).val (f u)) (fun _ ↦ rfl)).symm.trans
      (hF.sum_radicalHom_eq_zero T hT hTc)
  have hcoset : ∑ Z : Matrix n n k, ρ.character (t⁻¹ * (f (ofAdd Z))⁻¹) = 0 := by
    refine (Fintype.sum_equiv (ofAdd.trans (Equiv.inv (Multiplicative (Matrix n n k))))
      _ (fun u ↦ ρ.character (f u * t⁻¹)) ?_).trans
        (ρ.sum_character_comp_mul_eq_zero f h0 t⁻¹)
    intro Z
    rw [ρ.char_mul_comm (f (ofAdd Z))⁻¹ t⁻¹]
    simp
  simp only [TauCeti.Representation.primitiveCentralIdempotent_coeff, _root_.mul_inv_rev,
    ← Finset.mul_sum]
  exact mul_eq_zero_of_right _ hcoset

end Representation
