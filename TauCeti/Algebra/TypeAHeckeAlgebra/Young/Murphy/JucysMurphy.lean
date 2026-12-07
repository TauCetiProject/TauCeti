/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.JucysMurphy.Content
public import TauCeti.Algebra.TypeAHeckeAlgebra.JucysMurphy.Finite
public import TauCeti.Algebra.TypeAHeckeAlgebra.Young.Murphy.BaseChange
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Combinatorics.Young.StandardTableau.Reading
import TauCeti.Algebra.Polynomial.Laurent.Units
import TauCeti.Algebra.TypeAHeckeAlgebra.Young.Murphy.Seminormal
import TauCeti.Algebra.TypeAHeckeAlgebra.JucysMurphy.Polynomial

/-!
# Jucys–Murphy elements on Murphy's Specht modules

Let `S^p` be the Specht module of a partition `p` of `n`, the cell module of Murphy's cellular
basis (`TauCeti.TypeAHeckeAlgebra.murphyCellularBasis`), free on the standard `p`-tableaux, and
let `J_i` and `L_i` be the normalized and additive Jucys–Murphy elements of `H_n(q)`, with
`J_i = 1 + (Q - 1) L_i` and `Q = q²`. For a standard `p`-tableau `t`, let `c_t(i)` be the content
`column - row` of the cell of `t` holding the label `i`.

This file computes the characteristic polynomials of `J_i` and `L_i` on `S^p` in its tableau
basis:

`det(X - J_i | S^p) = ∏_t (X - Q^(c_t(i)))`, `det(X - L_i | S^p) = ∏_t (X - [c_t(i)]_Q)`,

the products running over the standard `p`-tableaux `t`. The first holds over every commutative
ring and at every unit parameter, the second over every field and at every nonzero parameter,
`Q = 1` included, where `[c]_1 = c`. In particular, over a field, the eigenvalues of `J_i` and
`L_i` on `S^p`, counted with algebraic multiplicity, are the values of the contents of the label
`i` in the standard `p`-tableaux, also at roots of unity and in positive characteristic, where
these values may collide and `S^p` need not be simple. Murphy shows that the Jucys–Murphy
elements act triangularly on his basis with these values on the diagonal; the characteristic
polynomials are computed here without that triangularity.

The proof is a specialization argument, and no quantum integer is inverted at the target
parameter. Over the fraction field of the Laurent polynomials `ℤ[v, v⁻¹]`, at the generic
parameter `v`, the Specht module is isomorphic to the seminormal module
(`TauCeti.TypeAHeckeAlgebra.exists_isUnit_mul_cellRep_murphyCellularBasis_eq`), on which the
Jucys–Murphy elements act diagonally with these eigenvalues. The characteristic polynomials of
the cell representations are therefore the stated products over `ℤ[v, v⁻¹]` itself, and they
specialize along `v ↦ q` because the cell representations do
(`TauCeti.TypeAHeckeAlgebra.cellRep_murphyCellularBasis_map`).

## Main results

* `TauCeti.TypeAHeckeAlgebra.charpoly_cellRep_murphyCellularBasis_jucysMurphy`: the
  characteristic polynomial of `J_i` on `S^p`, over every commutative ring.
* `TauCeti.TypeAHeckeAlgebra.charpoly_cellRep_murphyCellularBasis_additiveJucysMurphy`: the
  characteristic polynomial of `L_i` on `S^p`, over every field.
* `TauCeti.TypeAHeckeAlgebra.trace_cellRep_murphyCellularBasis_jucysMurphy` and
  `TauCeti.TypeAHeckeAlgebra.trace_cellRep_murphyCellularBasis_additiveJucysMurphy`: the traces,
  the sums of the content values.

## References

* G. E. Murphy, *The representations of Hecke algebras of type `A_n`*, J. Algebra 173 (1995),
  97–121.
* A. Mathas, *Iwahori–Hecke algebras and Schur algebras of the symmetric group*,
  University Lecture Series 15, AMS (1999), Chapter 3.
* A. Mathas, *Seminormal forms and Gram determinants for cellular algebras*, J. Reine Angew. Math.
  619 (2008), 141–173.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

open Polynomial
open LaurentPolynomial (genericUnit genericUnit_val)
open YoungDiagram (ofPartition card_ofPartition)
open OrderDual (ofDual)
open scoped TauCeti.PartitionLex

variable {n : ℕ}

/-! ### The generic fibre -/

section Generic

/-- Over a field at which the `Q`-integers `[d]_Q`, `0 < d ≤ n`, are nonzero, the characteristic
polynomial of an element on the Specht module `S^p` is that of its seminormal matrix. -/
private theorem charpoly_cellRep_murphyCellularBasis_eq_of_seminormal {K : Type*} [Field K]
    {q : Kˣ} (hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((q : K) ^ 2) d ≠ 0)
    (p : (n.Partition)ᵒᵈ) (a : TypeAHeckeAlgebra K q n) :
    ((murphyCellularBasis q n).cellRep p a).charpoly =
      (seminormalPiEquiv hn a (ofDual p)).charpoly := by
  obtain ⟨P, hP, hPa⟩ := exists_isUnit_mul_cellRep_murphyCellularBasis_eq hn p
  have hdet : (C P.det : K[X]) ≠ 0 :=
    C_ne_zero.mpr ((Matrix.isUnit_iff_isUnit_det P).mp hP).ne_zero
  exact mul_left_cancel₀ hdet (Matrix.C_det_mul_charpoly_of_mul_eq_mul (hPa a).symm).symm

/-- **The generic characteristic polynomial.** Over `ℤ[v, v⁻¹]` at the generic parameter, if the
seminormal matrix of `a` on the shape of `p` is diagonal with entries `d t` read in the fraction
field, then the characteristic polynomial of `a` on `S^p` is `∏_t (X - d t)`. -/
private theorem charpoly_cellRep_murphyCellularBasis_generic (p : (n.Partition)ᵒᵈ)
    (a : TypeAHeckeAlgebra (LaurentPolynomial ℤ) (genericUnit ℤ) n)
    (d : StandardYoungTableau (ofPartition (ofDual p)) → LaurentPolynomial ℤ)
    (hd : seminormalPiEquiv (fun _ hd _ ↦ additiveContent_fractionGenericUnit_ne_zero hd)
        (map n val_fractionGenericUnit.symm a) (ofDual p) =
      Matrix.diagonal fun t ↦ algebraMap (LaurentPolynomial ℤ)
        (FractionRing (LaurentPolynomial ℤ)) (d t)) :
    ((murphyCellularBasis (genericUnit ℤ) n).cellRep p a).charpoly =
      ∏ t, (X - C (d t)) := by
  apply Polynomial.map_injective _ (IsFractionRing.injective (LaurentPolynomial ℤ)
    (FractionRing (LaurentPolynomial ℤ)))
  rw [← Matrix.charpoly_map, ← cellRep_murphyCellularBasis_map val_fractionGenericUnit.symm,
    charpoly_cellRep_murphyCellularBasis_eq_of_seminormal
      (fun _ hd _ ↦ additiveContent_fractionGenericUnit_ne_zero hd), hd,
    Matrix.charpoly_diagonal, Polynomial.map_prod]
  simp only [Polynomial.map_sub, map_X, map_C]

/-- **Specialization of the generic characteristic polynomial.** Let `a` be a generic element over
`ℤ[v, v⁻¹]` whose seminormal matrix on the shape of `p` is diagonal with entries `d t`, and let
`b ∈ H_n(q)` be its image along every specialization `v ↦ q`. Then the characteristic polynomial
of `b` on `S^p` is `∏_t (X - d t (q))`. -/
private theorem charpoly_cellRep_murphyCellularBasis_of_generic {R : Type*} [CommRing R]
    (q : Rˣ) (p : (n.Partition)ᵒᵈ) (a : TypeAHeckeAlgebra (LaurentPolynomial ℤ) (genericUnit ℤ) n)
    (b : TypeAHeckeAlgebra R q n)
    (hab : ∀ [Algebra (LaurentPolynomial ℤ) R]
      (h : algebraMap (LaurentPolynomial ℤ) R (genericUnit ℤ) = q), map n h a = b)
    (d : StandardYoungTableau (ofPartition (ofDual p)) → LaurentPolynomial ℤ)
    (hd : seminormalPiEquiv (fun _ hd _ ↦ additiveContent_fractionGenericUnit_ne_zero hd)
        (map n val_fractionGenericUnit.symm a) (ofDual p) =
      Matrix.diagonal fun t ↦ algebraMap (LaurentPolynomial ℤ)
        (FractionRing (LaurentPolynomial ℤ)) (d t)) :
    ((murphyCellularBasis q n).cellRep p b).charpoly =
      ∏ t, (X - C (laurentEval (R := ℤ) q (d t))) := by
  let : Algebra (LaurentPolynomial ℤ) R := (laurentEval (R := ℤ) q).toRingHom.toAlgebra
  rw [← hab (laurentEval_genericUnit q), cellRep_murphyCellularBasis_map, Matrix.charpoly_map,
    charpoly_cellRep_murphyCellularBasis_generic p a d hd, Polynomial.map_prod]
  simp only [Polynomial.map_sub, map_X, map_C, RingHom.algebraMap_toAlgebra,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]

/-- If the characteristic polynomial of a square matrix is `∏_t (X - d t)`, then its trace is
`∑_t d t`. -/
private theorem trace_eq_sum_of_charpoly_eq_prod {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {M : Matrix ι ι R} {d : ι → R}
    (h : M.charpoly = ∏ t, (X - C (d t))) : M.trace = ∑ t, d t := by
  rw [Matrix.trace_eq_neg_charpoly_coeff, h, Fintype.card,
    prod_X_sub_C_coeff_card_pred _ _ Finset.univ_nonempty.card_pos, neg_neg]

end Generic

/-! ### The normalized Jucys–Murphy elements -/

/-- A monoid homomorphism sending a unit `u` to a unit `v` sends `u ^ k` to `v ^ k`. -/
private theorem map_val_zpow {A B G : Type*} [Monoid A] [Monoid B] [FunLike G A B]
    [MonoidHomClass G A B] {g : G} {u : Aˣ} {v : Bˣ} (h : g u = v) (k : ℤ) :
    g ((u ^ k : Aˣ) : A) = ((v ^ k : Bˣ) : B) := by
  have hu : Units.map (g : A →* B) u = v :=
    Units.ext (by rw [Units.coe_map, MonoidHom.coe_ofClass, h])
  rw [← hu, ← map_zpow, Units.coe_map, MonoidHom.coe_ofClass]

/-- The multiplicative content `v^(2c)` of the label `i` in a standard tableau, as a Laurent
polynomial. -/
private noncomputable abbrev genericContent {μ : n.Partition} (i : Fin n)
    (t : StandardYoungTableau (ofPartition μ)) : LaurentPolynomial ℤ :=
  ((genericUnit ℤ ^ (2 * YoungTableau.labelContent t.toTableau
    (Fin.cast (card_ofPartition μ).symm i)) : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ)

/-- **The eigenvalues of `J_i` on the Specht modules.** Over every commutative ring and at every
unit parameter `q`, with `Q = q²`, the characteristic polynomial of the normalized Jucys–Murphy
element `J_i` on the Specht module `S^p`, in its basis of standard `p`-tableaux, is
`∏_t (X - Q^(c_t(i)))`, where `c_t(i)` is the content of the cell of `t` holding the label `i`. -/
theorem charpoly_cellRep_murphyCellularBasis_jucysMurphy {R : Type*} [CommRing R] (q : Rˣ)
    (p : (n.Partition)ᵒᵈ) (i : Fin n) :
    ((murphyCellularBasis q n).cellRep p (jucysMurphy q i)).charpoly =
      ∏ t : StandardYoungTableau (ofPartition (ofDual p)),
        (X - C ((q ^ (2 * YoungTableau.labelContent t.toTableau
          (Fin.cast (card_ofPartition (ofDual p)).symm i)) : Rˣ) : R)) := by
  rw [charpoly_cellRep_murphyCellularBasis_of_generic q p (jucysMurphy _ i) _
    (fun h ↦ map_jucysMurphy h i) (genericContent i) (by
      rw [map_jucysMurphy, seminormalPiEquiv_jucysMurphy]
      congr 1
      funext t
      rw [genericContent, map_val_zpow val_fractionGenericUnit.symm])]
  congr 1
  funext t
  rw [genericContent, map_val_zpow (laurentEval_genericUnit q)]

/-- **The trace of `J_i` on the Specht modules.** Over every commutative ring and at every unit
parameter, the trace of `J_i` on `S^p` is the sum of `Q^(c_t(i))` over the standard
`p`-tableaux `t`. -/
theorem trace_cellRep_murphyCellularBasis_jucysMurphy {R : Type*} [CommRing R] (q : Rˣ)
    (p : (n.Partition)ᵒᵈ) (i : Fin n) :
    ((murphyCellularBasis q n).cellRep p (jucysMurphy q i)).trace =
      ∑ t : StandardYoungTableau (ofPartition (ofDual p)),
        ((q ^ (2 * YoungTableau.labelContent t.toTableau
          (Fin.cast (card_ofPartition (ofDual p)).symm i)) : Rˣ) : R) :=
  trace_eq_sum_of_charpoly_eq_prod (charpoly_cellRep_murphyCellularBasis_jucysMurphy q p i)

/-! ### The additive Jucys–Murphy elements -/

/-- The additive content `[c]_(v²)` as a Laurent polynomial, written without division so that
it specializes to `[c]_Q` in every field. -/
private noncomputable def genericAdditiveContent : ℤ → LaurentPolynomial ℤ
  | .ofNat m => ∑ k ∈ Finset.range m, ((genericUnit ℤ ^ 2 : (LaurentPolynomial ℤ)ˣ) :
      LaurentPolynomial ℤ) ^ k
  | .negSucc m => -∑ k ∈ Finset.range (m + 1), (((genericUnit ℤ ^ 2)⁻¹ :
      (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) ^ (k + 1)

/-- A ring homomorphism to a field sends the generic additive content to the additive content
at the square of the image of the generic parameter. -/
private theorem map_genericAdditiveContent {K G : Type*} [Field K]
    [FunLike G (LaurentPolynomial ℤ) K] [RingHomClass G (LaurentPolynomial ℤ) K] (g : G) (c : ℤ) :
    g (genericAdditiveContent c) = additiveContent (g (genericUnit ℤ) ^ 2) c := by
  have hsq : g ((genericUnit ℤ ^ 2 : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) =
      g (genericUnit ℤ) ^ 2 := by
    rw [Units.val_pow_eq_pow_val, map_pow]
  cases c with
  | ofNat m =>
    rw [genericAdditiveContent, Int.ofNat_eq_natCast, additiveContent_natCast, map_sum]
    simp only [map_pow, hsq]
  | negSucc m =>
    rw [genericAdditiveContent, Int.negSucc_eq, ← Nat.cast_succ,
      additiveContent_neg_natCast, map_neg, map_sum]
    have hinv : g (((genericUnit ℤ ^ 2)⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) =
        (g ((genericUnit ℤ ^ 2 : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ))⁻¹ :=
      map_units_inv g _
    simp only [map_pow, hinv, hsq]

/-- **The eigenvalues of `L_i` on the Specht modules.** Over every field and at every nonzero
parameter `q`, with `Q = q²`, `Q = 1` included, the characteristic polynomial of the additive
Jucys–Murphy element `L_i` on the Specht module `S^p`, in its basis of standard `p`-tableaux, is
`∏_t (X - [c_t(i)]_Q)`, where `c_t(i)` is the content of the cell of `t` holding the label `i` and
`[c]_Q` is the additive content `TauCeti.TypeAHeckeAlgebra.additiveContent`. -/
theorem charpoly_cellRep_murphyCellularBasis_additiveJucysMurphy {K : Type*} [Field K] (q : Kˣ)
    (p : (n.Partition)ᵒᵈ) (i : Fin n) :
    ((murphyCellularBasis q n).cellRep p (additiveJucysMurphy q i)).charpoly =
      ∏ t : StandardYoungTableau (ofPartition (ofDual p)),
        (X - C (additiveContent ((q : K) ^ 2) (YoungTableau.labelContent t.toTableau
          (Fin.cast (card_ofPartition (ofDual p)).symm i)))) := by
  rw [charpoly_cellRep_murphyCellularBasis_of_generic q p (additiveJucysMurphy _ i) _
    (fun h ↦ map_additiveJucysMurphy h i)
    (fun t ↦ genericAdditiveContent (YoungTableau.labelContent t.toTableau
      (Fin.cast (card_ofPartition (ofDual p)).symm i))) (by
      rw [map_additiveJucysMurphy, seminormalPiEquiv_additiveJucysMurphy]
      congr 1
      funext t
      rw [map_genericAdditiveContent, ← val_fractionGenericUnit])]
  congr 1
  funext t
  rw [map_genericAdditiveContent, laurentEval_genericUnit]

/-- **The trace of `L_i` on the Specht modules.** Over every field and at every nonzero parameter,
the trace of `L_i` on `S^p` is the sum of `[c_t(i)]_Q` over the standard `p`-tableaux `t`. At
`Q = 1` this is the sum of the contents `c_t(i)`. -/
theorem trace_cellRep_murphyCellularBasis_additiveJucysMurphy {K : Type*} [Field K] (q : Kˣ)
    (p : (n.Partition)ᵒᵈ) (i : Fin n) :
    ((murphyCellularBasis q n).cellRep p (additiveJucysMurphy q i)).trace =
      ∑ t : StandardYoungTableau (ofPartition (ofDual p)),
        additiveContent ((q : K) ^ 2) (YoungTableau.labelContent t.toTableau
          (Fin.cast (card_ofPartition (ofDual p)).symm i)) :=
  trace_eq_sum_of_charpoly_eq_prod (charpoly_cellRep_murphyCellularBasis_additiveJucysMurphy q p i)

end TauCeti.TypeAHeckeAlgebra
