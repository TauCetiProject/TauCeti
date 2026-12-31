/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.Reach
import TauCeti.CategoryTheory.Monoidal.FSymbols.UnitTriangle
import TauCeti.LinearAlgebra.Matrix.Range
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic

/-!
# F-symbols are determined by a generating third or first slot

Let `G` be a set of labels from which every label other than the unit is reachable, that is, occurs
in a nonempty word in `G` (`TauCeti.FusionRules.reach`). Two families of F-symbols for the same
fusion rules are equal as soon as their matrices `F^{abv}_d` agree for all `v ∈ G`, and also as soon
as their matrices `F^{vbc}_d` agree for all `v ∈ G`.

For the third slot, let `c` occur in `w ⊗ v` with `w` reachable and `v ∈ G`. In the pentagon at
`(a, b, w, v, d)` all matrices other than `F^{abc}_d` have third index `w` or `v`, and `F^{abc}_d`
is multiplied by an invertible matrix, so it is determined by the others. For the first slot the
pentagon at `(w, v, b, c, d)` does the same. The matrices with the unit in the third or first slot
are identity matrices (`TauCeti.PreFSymbols.F_unit_third`, `TauCeti.PreFSymbols.F_unit_first`).

This compares two solutions of the pentagon equations. It does not say that matrices given for
`v ∈ G` extend to F-symbols.

## Main results

* `TauCeti.PreFSymbols.F_eq_of_mem_reach_third` and `TauCeti.PreFSymbols.F_eq_of_mem_reach_first`:
  agreement of F-matrices passes from generators to reachable labels.
* `TauCeti.FSymbols.ext_of_generators_third` and `TauCeti.FSymbols.ext_of_generators_first`:
  F-symbols that agree on generators in the third, respectively first, slot are equal.
-/

public section

open scoped Matrix

namespace TauCeti

universe u v

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {R : Type v} [CommSemiring R]
  {N : FusionRules ι}

namespace PreFSymbols

variable (P : PreFSymbols R N)

/-- Multiplication by the columns `(f, k, -)` of an F-matrix can be cancelled on the left. -/
private theorem eq_of_forall_sum_F_mul_eq {a b c d f : ι} (k : Fin (N.N b c f))
    {x y : Fin (N.N a f d) → R}
    (h : ∀ e i j, ∑ l, P.F a b c d ⟨e, i, j⟩ ⟨f, k, l⟩ * x l =
      ∑ l, P.F a b c d ⟨e, i, j⟩ ⟨f, k, l⟩ * y l) : x = y := by
  let s (l : Fin (N.N a f d)) : N.Right a b c d := ⟨f, k, l⟩
  have hs : Function.Injective s := fun l l' hl ↦ by simpa [s] using hl
  have hF : (P.Finv a b c d).submatrix s id * (P.F a b c d).submatrix id s = 1 :=
    Matrix.submatrix_mul_submatrix_eq_one hs (P.Finv_mul_F a b c d)
  have h' : (P.F a b c d).submatrix id s *ᵥ x = (P.F a b c d).submatrix id s *ᵥ y :=
    funext fun ⟨e, i, j⟩ ↦ by simpa [Matrix.mulVec, dotProduct] using h e i j
  exact Matrix.mulVec_injective_of_mul_eq_one hF h'

/-- Multiplication by the rows `(e, i, -)` of an F-matrix can be cancelled on the right. -/
private theorem eq_of_forall_sum_mul_F_eq {a b c d e : ι} (i : Fin (N.N a b e))
    {x y : Fin (N.N e c d) → R}
    (h : ∀ f k l, ∑ j, x j * P.F a b c d ⟨e, i, j⟩ ⟨f, k, l⟩ =
      ∑ j, y j * P.F a b c d ⟨e, i, j⟩ ⟨f, k, l⟩) : x = y := by
  let s (j : Fin (N.N e c d)) : N.Left a b c d := ⟨e, i, j⟩
  have hs : Function.Injective s := fun j j' hj ↦ by simpa [s] using hj
  have hF : (P.F a b c d).submatrix s id * (P.Finv a b c d).submatrix id s = 1 :=
    Matrix.submatrix_mul_submatrix_eq_one hs (P.F_mul_Finv a b c d)
  have h' : x ᵥ* (P.F a b c d).submatrix s id = y ᵥ* (P.F a b c d).submatrix s id :=
    funext fun ⟨f, k, l⟩ ↦ by simpa [Matrix.vecMul, dotProduct] using h f k l
  -- The rows of the F-matrix are the columns of its transpose.
  have hF' : ((P.Finv a b c d).submatrix id s)ᵀ * ((P.F a b c d).submatrix s id)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hF, Matrix.transpose_one]
  exact Matrix.mulVec_injective_of_mul_eq_one hF' (by simpa only [Matrix.mulVec_transpose] using h')

variable {P} {Q : PreFSymbols R N} {G : Set ι}

/-- **Third slot.** Let `P` and `Q` satisfy the pentagon equations with a label reachable from
`G` in the third slot and a label of `G` in the fourth slot. If their F-matrices with a label of `G`
in the third slot agree, then so do those with a label reachable from `G` in the third slot. -/
theorem F_eq_of_mem_reach_third
    (hP : ∀ a b, ∀ w ∈ N.reach G, ∀ v ∈ G, ∀ e, P.PentagonAt a b w v e)
    (hQ : ∀ a b, ∀ w ∈ N.reach G, ∀ v ∈ G, ∀ e, Q.PentagonAt a b w v e)
    (h : ∀ a b d, ∀ v ∈ G, P.F a b v d = Q.F a b v d) {c : ι} (hc : c ∈ N.reach G) (a b d : ι) :
    P.F a b c d = Q.F a b c d := by
  induction hc using FusionRules.reach_induction generalizing a b d with
  | of_mem v hv => exact h a b d v hv
  | step w v c hw ih hv hc =>
    ext ⟨p, i, l⟩ ⟨s, m, n⟩
    -- A fusion channel `w ⊗ v → c`.
    let k : Fin (N.N w v c) := ⟨0, Nat.pos_of_ne_zero hc⟩
    refine congrFun (P.eq_of_forall_sum_F_mul_eq (a := p) (d := d) k
      (x := fun l ↦ P.F a b c d ⟨p, i, l⟩ ⟨s, m, n⟩)
      (y := fun l ↦ Q.F a b c d ⟨p, i, l⟩ ⟨s, m, n⟩) fun q i₂ i₃ ↦ ?_) l
    have hP' := (P.pentagonAt_iff ..).mp (hP a b w hw v hv d) p q c s i i₂ i₃ k m n
    have hQ' := (Q.pentagonAt_iff ..).mp (hQ a b w hw v hv d) p q c s i i₂ i₃ k m n
    simp only [ih, h _ _ _ v hv] at hP' ⊢
    exact hP'.trans hQ'.symm

/-- **First slot.** Let `P` and `Q` satisfy the pentagon equations with a label reachable from
`G` in the first slot and a label of `G` in the second slot. If their F-matrices with a label of `G`
in the first slot agree, then so do those with a label reachable from `G` in the first slot.
The pentagons are the ones for words that grow on the right, as in `TauCeti.FusionRules.reach`. -/
theorem F_eq_of_mem_reach_first
    (hP : ∀ w ∈ N.reach G, ∀ v ∈ G, ∀ b c d, P.PentagonAt w v b c d)
    (hQ : ∀ w ∈ N.reach G, ∀ v ∈ G, ∀ b c d, Q.PentagonAt w v b c d)
    (h : ∀ b c d, ∀ v ∈ G, P.F v b c d = Q.F v b c d) {a : ι} (ha : a ∈ N.reach G) (b c d : ι) :
    P.F a b c d = Q.F a b c d := by
  induction ha using FusionRules.reach_induction generalizing b c d with
  | of_mem v hv => exact h b c d v hv
  | step w v a hw ih hv ha =>
    ext ⟨q, i₂, i₃⟩ ⟨r, k, l⟩
    -- A fusion channel `w ⊗ v → a`.
    let i : Fin (N.N w v a) := ⟨0, Nat.pos_of_ne_zero ha⟩
    refine congrFun (P.eq_of_forall_sum_mul_F_eq (c := r) (d := d) i
      (x := fun l ↦ P.F a b c d ⟨q, i₂, i₃⟩ ⟨r, k, l⟩)
      (y := fun l ↦ Q.F a b c d ⟨q, i₂, i₃⟩ ⟨r, k, l⟩) fun s m n ↦ ?_) l
    have hP' := (P.pentagonAt_iff ..).mp (hP w hw v hv b c d) a q r s i i₂ i₃ k m n
    have hQ' := (Q.pentagonAt_iff ..).mp (hQ w hw v hv b c d) a q r s i i₂ i₃ k m n
    simp only [ih, h _ _ _ v hv] at hP' ⊢
    exact hP'.trans hQ'.symm

end PreFSymbols

namespace FSymbols

variable {P Q : FSymbols R N}

/-- **F-symbols are determined by a generating third slot.** Let every label other than the unit be
reachable from `G`. If the matrices `F^{abv}_d` of two families of F-symbols agree for all `v ∈ G`,
then the families are equal. -/
theorem ext_of_generators_third (G : Set ι) (hG : ∀ c, c ≠ N.unit → c ∈ N.reach G)
    (h : ∀ a b d, ∀ v ∈ G, P.F a b v d = Q.F a b v d) : P = Q := by
  refine FSymbols.ext <| funext fun a ↦ funext fun b ↦ funext fun c ↦ funext fun d ↦ ?_
  by_cases hc : c ∈ N.reach G
  · exact PreFSymbols.F_eq_of_mem_reach_third (fun a b w _ v _ e ↦ P.pentagon a b w v e)
      (fun a b w _ v _ e ↦ Q.pentagon a b w v e) h hc a b d
  obtain rfl : c = N.unit := by_contra fun hne ↦ hc (hG c hne)
  ext ⟨e, i, j⟩ ⟨f, k, l⟩
  obtain rfl := N.eq_of_unit_right j
  obtain rfl := N.eq_of_unit_right k
  rw [Subsingleton.elim j (N.unitRight _), Subsingleton.elim k (N.unitRight _),
    P.F_unit_third (P.pentagon ..), Q.F_unit_third (Q.pentagon ..)]

/-- **F-symbols are determined by a generating first slot.** Let every label other than the unit be
reachable from `G`. If the matrices `F^{vbc}_d` of two families of F-symbols agree for all `v ∈ G`,
then the families are equal. -/
theorem ext_of_generators_first (G : Set ι) (hG : ∀ a, a ≠ N.unit → a ∈ N.reach G)
    (h : ∀ b c d, ∀ v ∈ G, P.F v b c d = Q.F v b c d) : P = Q := by
  refine FSymbols.ext <| funext fun a ↦ funext fun b ↦ funext fun c ↦ funext fun d ↦ ?_
  by_cases ha : a ∈ N.reach G
  · exact PreFSymbols.F_eq_of_mem_reach_first (fun w _ v _ b c d ↦ P.pentagon w v b c d)
      (fun w _ v _ b c d ↦ Q.pentagon w v b c d) h ha b c d
  obtain rfl : a = N.unit := by_contra fun hne ↦ ha (hG a hne)
  ext ⟨e, i, j⟩ ⟨f, k, l⟩
  obtain rfl := N.eq_of_unit_left i
  obtain rfl := N.eq_of_unit_left l
  rw [Subsingleton.elim i (N.unitLeft _), Subsingleton.elim l (N.unitLeft _),
    P.F_unit_first (P.pentagon ..), Q.F_unit_first (Q.pentagon ..)]

end FSymbols

end TauCeti
