/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cellular.JucysMurphy
public import TauCeti.Algebra.TypeAHeckeAlgebra.Young.Murphy.BaseChange
public import TauCeti.Algebra.TypeAHeckeAlgebra.JucysMurphy.Finite
public import TauCeti.Combinatorics.Young.StandardTableau.Lifting
public import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Split
import all TauCeti.Algebra.TypeAHeckeAlgebra.Young.Murphy.Seminormal
import TauCeti.Algebra.TypeAHeckeAlgebra.JucysMurphy.Reverse
import TauCeti.Algebra.TypeAHeckeAlgebra.JucysMurphy.Polynomial
import TauCeti.Algebra.Polynomial.Laurent.Units
import TauCeti.LinearAlgebra.Matrix.Triangular.Diagonalization
import TauCeti.Combinatorics.Young.StandardTableau.Separation

/-!
# Dominance triangularity on Murphy's Specht modules

Both families of Jucys–Murphy elements act triangularly on the Murphy basis. In column
convention the coefficient at `(u, s)` vanishes unless `u` dominates `s`. The diagonal entries
are the additive and multiplicative contents. The results are stated as
`CellularBasis.IsJucysMurphyFamily` so that separation by units gives the unitriangular
seminormal basis and the product formula for the Gram determinant. On split fibres the
basis vector at a tableau is the column of its path idempotent at that tableau. Every
element diagonal in the seminormal block acts with the same eigenvalues in this basis.

On a split fibre the Young row symmetrizer singles out the row-reading line. Following
adjacent exchanges down from this line shows that the change to seminormal coordinates
respects dominance, even at incomparable pairs. As in
`TauCeti.Algebra.TypeAHeckeAlgebra.Young.Murphy.JucysMurphy`, specialization from the
fraction field of the integral Laurent polynomials then gives the result at every unit
parameter over every commutative ring.

## References

* G. E. Murphy, *The representations of Hecke algebras of type Aₙ*, J. Algebra 173 (1995),
  97–121.
* A. Mathas, *Seminormal forms and Gram determinants for cellular algebras*, J. Reine
  Angew. Math. 619 (2008), 141–173, Example 2.15.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

open Matrix YoungTableau StandardYoungTableau
open YoungDiagram (ofPartition card_ofPartition)
open OrderDual (ofDual)
open scoped TauCeti.PartitionLex

variable {n : ℕ}

section Split

variable {K : Type*} [Field K] {q : Kˣ}
  {hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((q : K) ^ 2) d ≠ 0}
  {p : (n.Partition)ᵒᵈ}
  {P : Matrix (StandardYoungTableau (ofPartition (ofDual p)))
    (StandardYoungTableau (ofPartition (ofDual p))) K}

/-- The row-reading column of an intertwiner is supported on the row-reading tableau. -/
private theorem intertwiner_rowSuperstandard (hp : IsUnit P)
    (he : ∀ a, P * (murphyCellularBasis q n).cellRep p a =
      seminormalPiEquiv hn a (ofDual p) * P)
    (u : StandardYoungTableau (ofPartition (ofDual p)))
    (hu : ¬ rowSuperstandard _ ≤ u) : P u (rowSuperstandard _) = 0 := by
  let t := rowSuperstandard (ofPartition (ofDual p))
  let c := murphyCellularBasis q n
  let x := youngRowSymmetrizer q (ofDual p)
  obtain ⟨v, hv⟩ := mulVec_surjective_iff_isUnit.mpr hp (Pi.single t 1)
  have hx : c.cellRep p x *ᵥ v = ((c.gramMatrix p).row t ⬝ᵥ v) • Pi.single t 1 := by
    have hxt : x = c.basis ⟨p, t, t⟩ := (murphyCellularBasis_basis_rowSuperstandard q n p).symm
    rw [hxt]
    funext w
    by_cases hw : w = t
    · subst w
      simp [mulVec, dotProduct]
    · simp [mulVec, dotProduct, hw]
  have h := congrArg (· *ᵥ v) (he x)
  rw [← mulVec_mulVec, ← mulVec_mulVec, hv, hx, mulVec_smul, mulVec_single_one,
    ← seminormalBlockRep_apply, seminormalBlockRep_youngRowSymmetrizer_single_rowSuperstandard] at h
  have hne : (c.gramMatrix p).row t ⬝ᵥ v ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at h
    exact smul_ne_zero (prod_qFactorial_parts_ne_zero hn (ofDual p))
      (Pi.single_ne_zero_iff.mpr one_ne_zero) h.symm
  have hut : u ≠ t := fun h ↦ hu h.ge
  have h' := congrFun h u
  rw [Pi.smul_apply, Pi.smul_apply, Pi.single_eq_of_ne hut, smul_zero, smul_eq_mul] at h'
  exact (mul_eq_zero.mp h').resolve_left hne

/-- When exchanging consecutive labels raises a tableau, the corresponding generator sends
the raised Murphy basis vector back to the original one. -/
theorem col_cellRep_murphyCellularBasis_T_swap {R : Type*} [CommRing R] (q : Rˣ)
    (p : (n.Partition)ᵒᵈ) (s : StandardYoungTableau (ofPartition (ofDual p)))
    (k : ℕ) (hk : k + 1 < (ofPartition (ofDual p)).card) {h}
    (hs : s < s.swap k hk h) :
    ((murphyCellularBasis q n).cellRep p
      (T q ⟨k, by rw [card_ofPartition] at hk; omega⟩)).col (s.swap k hk h) = Pi.single s 1 := by
  let i : Fin ((ofPartition (ofDual p)).card - 1) := ⟨k, by omega⟩
  rw [lt_swap_iff] at hs
  have hi : BraidGroup.strand i = ⟨k, by omega⟩ := Fin.ext (by simp [i])
  have hi' : BraidGroup.strandSucc i = ⟨k + 1, hk⟩ := Fin.ext (by simp [i])
  have hrow : rowIndex (s.swap k hk h).toRowStandard.toTableau (BraidGroup.strand i) <
      rowIndex (s.swap k hk h).toRowStandard.toTableau (BraidGroup.strandSucc i) := by
    simpa only [toRowStandard_toTableau, toTableau_swap, rowIndex_relabel, Equiv.swap_inv,
      hi, hi', Equiv.swap_apply_left, Equiv.swap_apply_right] using hs
  have he := T_mul_murphyElement_of_rowIndex_lt q hrow (s.swap k hk h).toRowStandard
  rw [toRowStandard_swap, BraidGroup.transposition_eq_swap, hi,
    hi', smul_smul, Equiv.swap_mul_self, one_smul] at he
  have ha := congrArg (AlgEquiv.cast (R := R) (A := TypeAHeckeAlgebra R q)
    (card_ofPartition (ofDual p))) he
  rw [map_mul, cast_T] at ha
  simp only [i, Fin.cast_mk] at ha
  have hb : T q (n := n) ⟨k, by rw [card_ofPartition] at hk; omega⟩ *
      (murphyCellularBasis q n).basis ⟨p, s.swap k hk h, s.swap k hk h⟩ =
      (murphyCellularBasis q n).basis ⟨p, s, s.swap k hk h⟩ := by
    simpa only [murphyCellularBasis_basis, murphyFamily_apply, toRowStandard_swap] using ha
  funext u
  rw [Matrix.col_apply, CellularBasis.cellRep_apply]
  rw [hb, Module.Basis.repr_self]
  simp [Finsupp.single_apply, Pi.single_apply, eq_comm]

/-- **Triangular change to seminormal coordinates.** Every isomorphism from a Murphy cell
representation to its seminormal block sends the basis vector of `s` to a combination of
vectors indexed by tableaux dominating `s`. -/
private theorem apply_eq_zero_of_mul_cellRep_murphyCellularBasis_eq (hp : IsUnit P)
    (he : ∀ a, P * (murphyCellularBasis q n).cellRep p a =
      seminormalPiEquiv hn a (ofDual p) * P)
    (u s : StandardYoungTableau (ofPartition (ofDual p)))
    (hsu : ¬ s ≤ u) : P u s = 0 := by
  induction s using induction_swap generalizing u with
  | top => exact intertwiner_rowSuperstandard hp he u hsu
  | swap s k hk h ih =>
    have hs := (s.lt_swap_iff k hk (s.abs_axialDistance_ne_one_of_rowIndex_lt hk h)).mpr h
    let i : Fin (n - 1) := ⟨k, by rw [card_ofPartition] at hk; omega⟩
    have hcol := congrArg (fun M ↦ M.col
      (s.swap k hk (s.abs_axialDistance_ne_one_of_rowIndex_lt hk h))) (he (T q i))
    dsimp only [i] at hcol
    rw [col_mul_eq_mulVec_col, col_mul_eq_mulVec_col,
      col_cellRep_murphyCellularBasis_T_swap q p s k hk hs, mulVec_single_one,
      ← seminormalBlockRep_apply, seminormalBlockRep_apply_eq_seminormalRep, cast_T] at hcol
    have hu := congrFun hcol u
    rw [seminormalRep_T_apply] at hu
    simp only [Matrix.col_apply, Fin.val_cast, ih u (fun hle ↦ hsu (hs.le.trans hle)),
      mul_zero, zero_add] at hu
    split at hu
    · simpa using hu
    · rw [ih _ (fun hle ↦ hsu (le_of_le_swap hs (hs.le.trans hle))), mul_zero, mul_zero] at hu
      exact hu

/-- Whenever an element acts diagonally on a seminormal block, its action on the Murphy
basis of the same shape agrees with that diagonal outside the strict lower part for
dominance. This applies to the path idempotents as well as to the Jucys–Murphy elements. -/
theorem cellRep_murphyCellularBasis_apply_of_seminormalPiEquiv_eq_diagonal
    {a : TypeAHeckeAlgebra K q n} {d : StandardYoungTableau (ofPartition (ofDual p)) → K}
    (ha : seminormalPiEquiv hn a (ofDual p) = diagonal d)
    {u s : StandardYoungTableau (ofPartition (ofDual p))} (hsu : ¬ s < u) :
    (murphyCellularBasis q n).cellRep p a u s = diagonal d u s := by
  obtain ⟨P, hp, he⟩ := exists_isUnit_mul_cellRep_murphyCellularBasis_eq hn p
  exact apply_eq_diagonal_of_mul_eq_diagonal_mul hp
    (apply_eq_zero_of_mul_cellRep_murphyCellularBasis_eq hp he)
    (by rw [he, ha]) hsu

end Split

open LaurentPolynomial (genericUnit fractionGenericUnit val_fractionGenericUnit)

/-- Over the universal Laurent ring the entries outside the strict lower part of the
additive action are determined by the diagonal seminormal action over its fraction field. -/
private theorem cellRep_additiveJucysMurphy_generic (i : Fin n) (p : (n.Partition)ᵒᵈ)
    (u s : StandardYoungTableau (ofPartition (ofDual p))) (hsu : ¬ s < u) :
    (murphyCellularBasis (genericUnit ℤ) n).cellRep p (additiveJucysMurphy _ i) u s =
      if u = s then unitAdditiveContent (genericUnit ℤ ^ 2)
        (labelContent s.toTableau (Fin.cast (card_ofPartition (ofDual p)).symm i)) else 0 := by
  have hn : ∀ d : ℕ, 0 < d → d ≤ n →
      additiveContent ((fractionGenericUnit : FractionRing (LaurentPolynomial ℤ)) ^ 2) d ≠ 0 :=
    fun _ hd _ ↦ additiveContent_fractionGenericUnit_ne_zero hd
  have ht := cellRep_murphyCellularBasis_apply_of_seminormalPiEquiv_eq_diagonal
    (p := p) (seminormalPiEquiv_additiveJucysMurphy hn i (ofDual p)) hsu
  apply IsFractionRing.injective (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ))
  rw [← map_additiveJucysMurphy val_fractionGenericUnit.symm,
    cellRep_murphyCellularBasis_map, Matrix.map_apply] at ht
  rw [ht, apply_ite (algebraMap (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ))),
    map_zero, map_unitAdditiveContent_of_eq (v := fractionGenericUnit ^ 2) (by
      simp only [Units.val_pow_eq_pow_val, map_pow, ← val_fractionGenericUnit]),
    unitAdditiveContent_eq_additiveContent, Units.val_pow_eq_pow_val]
  by_cases hus : u = s <;> simp [hus]

section Integral

variable {R : Type*} [CommRing R] (q : Rˣ) (n : ℕ)

/-- **Murphy triangularity for the additive elements.** On each Specht module `Lᵢ` acts
triangularly for dominance with diagonal entry `[c]_(q²)` at a tableau whose label `i`
has content `c`. At `q² = 1` this is the integer content. -/
theorem isJucysMurphyFamily_murphyCellularBasis_additiveJucysMurphy :
    (murphyCellularBasis q n).IsJucysMurphyFamily (additiveJucysMurphy q)
      (fun p s i ↦ unitAdditiveContent (q ^ 2)
        (labelContent s.toTableau (Fin.cast (card_ofPartition (ofDual p)).symm i))) := by
  refine CellularBasis.isJucysMurphyFamily_iff.mpr
    ⟨commute_additiveJucysMurphy, fun i ↦ by simp, fun i p u s hsu ↦ ?_⟩
  let : Algebra (LaurentPolynomial ℤ) R := (laurentEval (R := ℤ) q).toRingHom.toAlgebra
  have hq : algebraMap (LaurentPolynomial ℤ) R (genericUnit ℤ) = q := laurentEval_genericUnit q
  rw [← map_additiveJucysMurphy hq, cellRep_murphyCellularBasis_map, Matrix.map_apply,
    cellRep_additiveJucysMurphy_generic i p u s hsu,
    apply_ite (algebraMap (LaurentPolynomial ℤ) R), map_zero,
    map_unitAdditiveContent_of_eq (v := q ^ 2) (by
      simp only [Units.val_pow_eq_pow_val, map_pow, hq])]

/-- **Murphy triangularity for the normalized elements.** On each Specht module `Jᵢ` acts
triangularly for dominance with diagonal entry `q^(2c)` at a tableau whose label `i`
has content `c`, including when the eigenvalues coincide. -/
theorem isJucysMurphyFamily_murphyCellularBasis_jucysMurphy :
    (murphyCellularBasis q n).IsJucysMurphyFamily (jucysMurphy q)
      (fun p s i ↦ ((q ^ (2 * labelContent s.toTableau
        (Fin.cast (card_ofPartition (ofDual p)).symm i)) : Rˣ) : R)) := by
  refine CellularBasis.isJucysMurphyFamily_iff.mpr ⟨commute_jucysMurphy, fun i ↦ ?_,
    fun i p u s hsu ↦ ?_⟩
  · simp [jucysMurphy_eq_one_add_smul_additiveJucysMurphy]
  · have ha := isJucysMurphyFamily_murphyCellularBasis_additiveJucysMurphy q n
    rw [jucysMurphy_eq_one_add_smul_additiveJucysMurphy, map_add, map_one, map_smul,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hus : u = s
    · subst u
      rw [ite_eq_left rfl, Matrix.one_apply_eq, ha.cellRep_apply_self,
        ← Units.val_pow_eq_pow_val, sub_one_mul_unitAdditiveContent, add_sub_cancel,
        ← zpow_natCast, ← _root_.zpow_mul, Nat.cast_ofNat]
    · rw [ite_eq_right hus, Matrix.one_apply_ne hus,
        ha.cellRep_apply_of_not_le i (fun hle ↦ hsu (lt_of_le_of_ne hle (Ne.symm hus))),
        mul_zero, add_zero]

end Integral

section Path

variable {K : Type*} [Field K] {q : Kˣ}
  (hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((q : K) ^ 2) d ≠ 0)
  (p : (n.Partition)ᵒᵈ)

include hn in
/-- Under the split criterion the additive contents of distinct standard tableaux of a
cell differ by a unit at some label, including at the group-algebra parameter. -/
theorem exists_isUnit_sub_unitAdditiveContent_labelContent
    (s u : StandardYoungTableau (ofPartition (ofDual p))) (hsu : s ≠ u) :
    ∃ i : Fin n, IsUnit
      (unitAdditiveContent (q ^ 2)
          (labelContent s.toTableau (Fin.cast (card_ofPartition (ofDual p)).symm i)) -
        unitAdditiveContent (q ^ 2)
          (labelContent u.toTableau (Fin.cast (card_ofPartition (ofDual p)).symm i))) := by
  have hinj := sigma_comp_labelContent_injective_of_injOn_addables (n := n)
    (additiveContent ((q : K) ^ 2)) (fun μ hμ ↦
      μ.injOn_additiveContent_cellContent_of_forall_ne_zero (pow_ne_zero 2 q.ne_zero)
        (fun d hd hdμ ↦ hn d hd (hdμ.trans hμ)))
  by_contra! h
  apply hsu
  have he : (⟨ofDual p, s⟩ : Σ μ : n.Partition, StandardYoungTableau (ofPartition μ)) =
      ⟨ofDual p, u⟩ := hinj (funext fun i ↦ by
    simpa only [unitAdditiveContent_eq_additiveContent, Units.val_pow_eq_pow_val,
      isUnit_iff_ne_zero, not_not, sub_eq_zero] using h i)
  simpa using he

/-- **The seminormal basis in Murphy coordinates.** Projecting the Murphy basis vector
of a tableau onto its own path gives the unitriangular seminormal basis vector, with
no further normalization. -/
@[simp]
theorem col_cellRep_murphyCellularBasis_seminormalPathIdempotent
    (s : StandardYoungTableau (ofPartition (ofDual p))) :
    ((murphyCellularBasis q n).cellRep p (seminormalPathIdempotent hn ⟨ofDual p, s⟩)).col s =
      triangularEigenvector
        (fun i ↦ (murphyCellularBasis q n).cellRep p (additiveJucysMurphy q i)) s := by
  have h := isJucysMurphyFamily_murphyCellularBasis_additiveJucysMurphy q n
  have ht {u} := cellRep_murphyCellularBasis_apply_of_seminormalPiEquiv_eq_diagonal
    (p := p) (u := u) (s := s)
    (seminormalPiEquiv_seminormalPathIdempotent hn ⟨ofDual p, s⟩ (ofDual p))
  refine h.eq_triangularEigenvector (μ := p) (t := s)
    (fun u hsu ↦ exists_isUnit_sub_unitAdditiveContent_labelContent hn p s u hsu.ne) ?_ ?_ ?_
  · rw [Matrix.col_apply, ht (lt_irrefl s), diagonal_apply_eq, ite_eq_left rfl]
  · intro u hsu
    rw [Matrix.col_apply, ht (u := u) (fun hlt ↦ hsu hlt.le),
      diagonal_apply_ne _ (fun he ↦ hsu he.ge)]
  · intro i
    rw [← col_mul_eq_mulVec_col, ← map_mul, additiveJucysMurphy_mul_seminormalPathIdempotent,
      map_smul, unitAdditiveContent_eq_additiveContent, Units.val_pow_eq_pow_val]
    simp

/-- **Simultaneous diagonalization in the unitriangular basis.** If an element acts diagonally
in the seminormal block, it acts with the same eigenvalues on the unitriangular eigenvectors
of the additive elements in Murphy coordinates. In particular this identifies the eigenvalues
of the normalized elements and of every path projection on that same basis. -/
theorem cellRep_murphyCellularBasis_mulVec_triangularEigenvector
    {a : TypeAHeckeAlgebra K q n} {d : StandardYoungTableau (ofPartition (ofDual p)) → K}
    (ha : seminormalPiEquiv hn a (ofDual p) = diagonal d)
    (s : StandardYoungTableau (ofPartition (ofDual p))) :
    (murphyCellularBasis q n).cellRep p a *ᵥ
        triangularEigenvector
          (fun i ↦ (murphyCellularBasis q n).cellRep p (additiveJucysMurphy q i)) s =
      d s • triangularEigenvector
        (fun i ↦ (murphyCellularBasis q n).cellRep p (additiveJucysMurphy q i)) s := by
  obtain ⟨P, hp, he⟩ := exists_isUnit_mul_cellRep_murphyCellularBasis_eq hn p
  rw [← col_cellRep_murphyCellularBasis_seminormalPathIdempotent hn p s]
  apply (Matrix.mulVec_injective_iff_isUnit.mpr hp)
  rw [mulVec_mulVec, he, ha, ← mulVec_mulVec, mulVec_smul,
    ← col_mul_eq_mulVec_col, he, col_mul_eq_mulVec_col]
  funext u
  rw [mulVec_diagonal, Pi.smul_apply, seminormalPiEquiv_seminormalPathIdempotent_mulVec]
  by_cases hus : u = s <;> simp [hus]

end Path

end TauCeti.TypeAHeckeAlgebra
