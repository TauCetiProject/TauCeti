/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Matroid.KazhdanLusztig.Inverse.Reciprocity
public import TauCeti.Combinatorics.Matroid.Sum
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.Restriction
import TauCeti.Combinatorics.Matroid.Flat.Interval
import TauCeti.Combinatorics.Matroid.Flat.Sum
import TauCeti.Combinatorics.Matroid.KazhdanLusztig.Inverse.ConstantTerm
import TauCeti.Combinatorics.Matroid.KazhdanLusztig.Sum
import TauCeti.Combinatorics.Matroid.Loop
import TauCeti.Order.Interval.Set.Prod

/-!
# Inverse Kazhdan–Lusztig polynomials of direct sums and of free matroids

The inverse Kazhdan–Lusztig polynomial is multiplicative over direct sums of finite matroids
(`Matroid.inverseKazhdanLusztigPolynomial_sum`): `Q_{M ⊕ N} = Q_M Q_N`. Consequently a matroid
whose lattice of flats is the product of the lattices of flats of `M` and `N` has inverse
polynomial `Q_M Q_N`, the inverse polynomial of a direct sum of finitely many matroids with disjoint
ground sets is the product of their inverse polynomials, and the free matroid on a finite set, a
direct sum of matroids of rank one, has inverse polynomial `1`.

Unlike the corresponding results for the Kazhdan–Lusztig polynomial `P`, these hold for matroids
with loops: the inverse polynomial is defined from the lattice of flats of any finite matroid.

The lattice of flats of `M ⊕ N` is the product of those of `M` and `N`
(`Matroid.Flat.sumOrderIso`). By multiplicativity of `P`
(`Matroid.kazhdanLusztigPolynomial_eq_mul_of_orderIso`), the sign-twisted Kazhdan–Lusztig function
of `M ⊕ N` is the product of those of `M` and `N`, so its inverse is the product of their inverses.

## Main results

* `Matroid.inverseKazhdanLusztigPolynomial_sum`: `Q_{M ⊕ N} = Q_M Q_N`.
* `Matroid.inverseKazhdanLusztigPolynomial_eq_mul_of_orderIso`: the same for any finite matroid
  whose lattice of flats is isomorphic to the product of those of `M` and `N`.
* `Matroid.inverseKazhdanLusztigPolynomial_disjointSum`,
  `Matroid.inverseKazhdanLusztigPolynomial_disjointSigma`: direct sums of matroids on one type with
  disjoint ground sets.
* `Matroid.inverseKazhdanLusztigPolynomial_freeOn`: the inverse polynomial of a free (Boolean)
  matroid is `1`.
* `TauCeti.isInvKL_sum`: multiplicativity for any families satisfying the inverse Kazhdan–Lusztig
  conditions, at finite loopless matroids.

## References

* T. Braden, J. Huh, J. P. Matherne, N. Proudfoot and B. Wang, *Singular Hodge theory for
  combinatorial geometries*, arXiv:2010.06088v2, p. 5 and Remark 1.16.
* A. L. L. Gao and M. H. Y. Xie, *The inverse Kazhdan–Lusztig polynomial of a matroid*,
  arXiv:2007.15349.
-/

public section

open Finset Polynomial TauCeti
open scoped Function

namespace Matroid

variable {α β : Type*}

/-- The Kazhdan–Lusztig function of the lattice of flats of `M.sum N` is the product of those of `M`
and `N`, evaluated at the components of the flats. -/
private theorem kazhdanLusztigIncidence_sum_apply (M : Matroid α) (N : Matroid β) [M.Finite]
    [N.Finite] {F G : (M.sum N).Flat} (hFG : F ≤ G) :
    (M.sum N).kazhdanLusztigIncidence F G =
      M.kazhdanLusztigIncidence (Flat.sumOrderIso M N F).1 (Flat.sumOrderIso M N G).1 *
        N.kazhdanLusztigIncidence (Flat.sumOrderIso M N F).2 (Flat.sumOrderIso M N G).2 := by
  have h := (Flat.sumOrderIso M N).monotone hFG
  have := Flat.restrict_contract_loopless F G
  have := Flat.restrict_contract_loopless (Flat.sumOrderIso M N F).1 (Flat.sumOrderIso M N G).1
  have := Flat.restrict_contract_loopless (Flat.sumOrderIso M N F).2 (Flat.sumOrderIso M N G).2
  rw [kazhdanLusztigIncidence_apply_of_le hFG, kazhdanLusztigIncidence_apply_of_le h.1,
    kazhdanLusztigIncidence_apply_of_le h.2]
  exact kazhdanLusztigPolynomial_eq_mul_of_orderIso <| (Flat.iccOrderIso hFG).symm.trans <|
    ((Flat.sumOrderIso M N).Icc F G).trans <| (Prod.iccOrderIso _ _).trans <|
      (Flat.iccOrderIso h.1).prodCongr (Flat.iccOrderIso h.2)

/-- **The inverse Kazhdan–Lusztig polynomial is multiplicative over direct sums**: for finite
matroids `M` and `N`, the inverse polynomial of `M.sum N` is the product of those of `M` and `N`.
The matroids may have loops. -/
@[simp]
theorem inverseKazhdanLusztigPolynomial_sum (M : Matroid α) (N : Matroid β) [M.Finite]
    [N.Finite] :
    (M.sum N).inverseKazhdanLusztigPolynomial =
      M.inverseKazhdanLusztigPolynomial * N.inverseKazhdanLusztigPolynomial := by
  classical
  simp only [← inverseKazhdanLusztigIncidence_bot_top]
  have hbot : Flat.sumOrderIso M N ⊥ = ⊥ := map_bot _
  have htop : Flat.sumOrderIso M N ⊤ = ⊤ := map_top _
  -- Both sides are entries of inverses of sign-twisted Kazhdan–Lusztig functions, which agree.
  refine (((Flat.sumOrderIso M N).Icc ⊥ ⊤).inv_apply_eq_of_Icc
    (g := (incidenceSignTwist (grade ℕ) M.kazhdanLusztigIncidence).prod
      (incidenceSignTwist (grade ℕ) N.kazhdanLusztigIncidence))
    (g' := M.inverseKazhdanLusztigIncidence.prod N.inverseKazhdanLusztigIncidence)
    inverseKazhdanLusztigIncidence_mul_incidenceSignTwist_kazhdanLusztigIncidence ?_
    fun F G hFG ↦ ?_).trans ?_
  · rw [IncidenceAlgebra.prod_mul_prod,
      incidenceSignTwist_kazhdanLusztigIncidence_mul_inverseKazhdanLusztigIncidence,
      incidenceSignTwist_kazhdanLusztigIncidence_mul_inverseKazhdanLusztigIncidence,
      IncidenceAlgebra.one_prod_one]
  · have hgrade (F : (M.sum N).Flat) : grade ℕ F =
        grade ℕ (Flat.sumOrderIso M N F).1 + grade ℕ (Flat.sumOrderIso M N F).2 := by
      simp only [Flat.grade_eq_toNat_eRk]
      rw [← Flat.eRk_sumOrderIso_fst_add_eRk_sumOrderIso_snd,
        ENat.toNat_add (M.isRkFinite_set _).eRk_lt_top.ne (N.isRkFinite_set _).eRk_lt_top.ne]
    have he (F : Set.Icc (⊥ : (M.sum N).Flat) ⊤) :
        ((Flat.sumOrderIso M N).Icc ⊥ ⊤ F : M.Flat × N.Flat) = Flat.sumOrderIso M N F := rfl
    simp only [he, IncidenceAlgebra.prod_apply, incidenceSignTwist_apply, hgrade,
      kazhdanLusztigIncidence_sum_apply M N hFG]
    ring
  · rw [hbot, htop, IncidenceAlgebra.prod_apply]
    simp only [Prod.fst_bot, Prod.snd_bot, Prod.fst_top, Prod.snd_top]

/-- If the lattice of flats of a finite matroid `S` is the product of the lattices of flats of `M`
and `N`, then the inverse Kazhdan–Lusztig polynomial of `S` is the product of those of `M` and `N`.
In particular `S` need not be a direct sum on the ground set. -/
theorem inverseKazhdanLusztigPolynomial_eq_mul_of_orderIso {γ : Type*} {S : Matroid γ}
    {M : Matroid α} {N : Matroid β} [S.Finite] [M.Finite] [N.Finite]
    (e : S.Flat ≃o M.Flat × N.Flat) :
    S.inverseKazhdanLusztigPolynomial =
      M.inverseKazhdanLusztigPolynomial * N.inverseKazhdanLusztigPolynomial := by
  rw [inverseKazhdanLusztigPolynomial_eq_of_orderIso (e.trans (Flat.sumOrderIso M N).symm),
    inverseKazhdanLusztigPolynomial_sum]

/-- The inverse Kazhdan–Lusztig polynomial of the direct sum of two finite matroids with disjoint
ground sets is the product of their inverse Kazhdan–Lusztig polynomials. -/
@[simp]
theorem inverseKazhdanLusztigPolynomial_disjointSum {M N : Matroid α} [M.Finite] [N.Finite]
    (h : Disjoint M.E N.E) :
    (M.disjointSum N h).inverseKazhdanLusztigPolynomial =
      M.inverseKazhdanLusztigPolynomial * N.inverseKazhdanLusztigPolynomial := by
  simp only [disjointSum_eq_map_sum h, inverseKazhdanLusztigPolynomial_map,
    inverseKazhdanLusztigPolynomial_sum]

/-- The inverse Kazhdan–Lusztig polynomial of the direct sum of finitely many finite matroids with
disjoint ground sets is the product of their inverse Kazhdan–Lusztig polynomials. -/
@[simp]
theorem inverseKazhdanLusztigPolynomial_disjointSigma {ι : Type*} [Fintype ι] {M : ι → Matroid α}
    [∀ i, (M i).Finite] (h : Pairwise (Disjoint on fun i ↦ (M i).E)) :
    (Matroid.disjointSigma M h).inverseKazhdanLusztigPolynomial =
      ∏ i, (M i).inverseKazhdanLusztigPolynomial := by
  exact apply_disjointSigma_eq_prod Matroid.Finite _ inferInstance (fun M N h _ _ ↦ inferInstance)
    (by simp) (fun M N h _ _ ↦ inverseKazhdanLusztigPolynomial_disjointSum h) h inferInstance

/-- **The inverse Kazhdan–Lusztig polynomial of a Boolean matroid is `1`**: the free matroid on a
finite set, in which every set is independent and a flat, has inverse Kazhdan–Lusztig
polynomial `1`. -/
@[simp]
theorem inverseKazhdanLusztigPolynomial_freeOn {E : Set α} (hE : E.Finite) :
    (freeOn E).inverseKazhdanLusztigPolynomial = 1 := by
  induction E, hE using Set.Finite.induction_on with
  | empty => simp
  | @insert e E he hE ih =>
    have := hE.to_subtype
    rw [freeOn_insert he, inverseKazhdanLusztigPolynomial_disjointSum, ih, mul_one]
    exact inverseKazhdanLusztigPolynomial_eq_one_of_eRank_eq_one (by simp [eRank_freeOn])

end Matroid

namespace TauCeti

open Matroid

/-- Families of polynomials satisfying the inverse Kazhdan–Lusztig conditions are multiplicative
over direct sums of finite loopless matroids. The matroids `M`, `N` and `M.sum N` live on different
types, and each has its own family. -/
theorem isInvKL_sum {α β : Type*} {P : Matroid α → ℤ[X]} {Q : Matroid β → ℤ[X]}
    {R : Matroid (α ⊕ β) → ℤ[X]} (hP : IsInvKL P) (hQ : IsInvKL Q) (hR : IsInvKL R)
    (M : Matroid α) (N : Matroid β) [M.Finite] [N.Finite] [M.Loopless] [N.Loopless] :
    R (M.sum N) = P M * Q N := by
  rw [hP.eq_inverseKazhdanLusztigPolynomial, hQ.eq_inverseKazhdanLusztigPolynomial,
    hR.eq_inverseKazhdanLusztigPolynomial, inverseKazhdanLusztigPolynomial_sum]

end TauCeti
