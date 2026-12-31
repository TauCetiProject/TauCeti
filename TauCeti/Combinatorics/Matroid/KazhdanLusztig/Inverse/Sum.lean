/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Matroid.KazhdanLusztig.Inverse.Reciprocity
public import TauCeti.Combinatorics.Matroid.Sum
import TauCeti.Combinatorics.Matroid.Flat.Sum
import TauCeti.Combinatorics.Matroid.KazhdanLusztig.Inverse.ConstantTerm
import TauCeti.Combinatorics.Matroid.KazhdanLusztig.Sum
import TauCeti.Combinatorics.Matroid.Loop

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

The proof inducts on the size of the ground sets, using the relation
`∑ F, (-1) ^ r(F) Q_{M ↾ F} P_{M ／ F} = 0` in positive rank
(`Matroid.sum_neg_one_pow_mul_inverseKazhdanLusztigPolynomial_mul_kazhdanLusztigPolynomial`), the
splitting of a flat of `M ⊕ N` into a pair of flats, and multiplicativity of `P`
(`Matroid.kazhdanLusztigPolynomial_sum`).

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

/-- The sum over the flats of `M.sum N` of the terms of the relation between `P` and `Q`, with the
inverse polynomial of the restriction to a flat replaced by the product of the inverse polynomials
of the restrictions to its two components, is `1` in rank zero and `0` in positive rank. -/
private theorem sum_neg_one_pow_mul_inverseKazhdanLusztigPolynomial_mul_sum_contract
    (M : Matroid α) (N : Matroid β) [M.Finite] [N.Finite] :
    ∑ F ∈ Icc (⊥ : (M.sum N).Flat) ⊤, (-1) ^ ((M.sum N).eRk F).toNat *
      ((M ↾ ((Flat.sumOrderIso M N F).1 : Set α)).inverseKazhdanLusztigPolynomial *
        (N ↾ ((Flat.sumOrderIso M N F).2 : Set β)).inverseKazhdanLusztigPolynomial) *
      (M.sum N ／ (F : Set (α ⊕ β))).kazhdanLusztigPolynomial =
        if (M.sum N).eRank = 0 then 1 else 0 := by
  have hprod : (if (M.sum N).eRank = 0 then (1 : ℤ[X]) else 0) =
      (if M.eRank = 0 then 1 else 0) * (if N.eRank = 0 then 1 else 0) := by
    simp only [eRank_sum, add_eq_zero, ite_zero_mul_ite_zero, mul_one]
  rw [hprod, ← sum_neg_one_pow_mul_inverseKazhdanLusztigPolynomial_mul_kazhdanLusztigPolynomial,
    ← sum_neg_one_pow_mul_inverseKazhdanLusztigPolynomial_mul_kazhdanLusztigPolynomial,
    sum_mul_sum, ← sum_product']
  refine sum_equiv (Flat.sumOrderIso M N).toEquiv (by simp) fun F _ ↦ ?_
  have := F.isFlat.contract_loopless
  have := (Flat.sumOrderIso M N F).1.isFlat.contract_loopless
  have := (Flat.sumOrderIso M N F).2.isFlat.contract_loopless
  rw [kazhdanLusztigPolynomial_eq_of_orderIso (Flat.sumContractOrderIso M N F),
    kazhdanLusztigPolynomial_sum, ← Flat.eRk_sumOrderIso_fst_add_eRk_sumOrderIso_snd,
    ENat.toNat_add (M.isRkFinite_set _).eRk_lt_top.ne (N.isRkFinite_set _).eRk_lt_top.ne, pow_add,
    RelIso.coe_fn_toEquiv]
  ring

/-- **The inverse Kazhdan–Lusztig polynomial is multiplicative over direct sums**: for finite
matroids `M` and `N`, the inverse polynomial of `M.sum N` is the product of those of `M` and `N`.
The matroids may have loops. -/
@[simp]
theorem inverseKazhdanLusztigPolynomial_sum (M : Matroid α) (N : Matroid β) [M.Finite]
    [N.Finite] :
    (M.sum N).inverseKazhdanLusztigPolynomial =
      M.inverseKazhdanLusztigPolynomial * N.inverseKazhdanLusztigPolynomial := by
  -- Induction on the size of the two ground sets.
  induction hn : M.E.ncard + N.E.ncard using Nat.strong_induction_on generalizing M N with
  | ind n ih =>
    subst hn
    have h := sum_neg_one_pow_mul_inverseKazhdanLusztigPolynomial_mul_kazhdanLusztigPolynomial
      (M.sum N)
    rw [← sum_neg_one_pow_mul_inverseKazhdanLusztigPolynomial_mul_sum_contract,
      ← sum_Ico_add_eq_sum_Icc bot_le, ← sum_Ico_add_eq_sum_Icc bot_le] at h
    -- The terms of the proper flats agree by the induction hypothesis, so the terms of the whole
    -- ground set agree.
    rw [sum_congr rfl fun F hF ↦ ?_, add_right_inj] at h
    · have htop : Flat.sumOrderIso M N ⊤ = ⊤ := map_top _
      have hP : (M.sum N ／ ((⊤ : (M.sum N).Flat) : Set (α ⊕ β))).kazhdanLusztigPolynomial =
          1 := by
        rw [← kazhdanLusztigIncidence_top, kazhdanLusztigIncidence_self]
      rw [hP, mul_one, mul_one, htop] at h
      simp only [Prod.fst_top, Prod.snd_top, Flat.coe_top, restrict_ground_eq_self] at h
      exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) h
    -- One of the two components of a proper flat `F` is a proper flat, so restricting to the two
    -- components gives smaller matroids.
    rw [inverseKazhdanLusztigPolynomial_eq_of_orderIso (Flat.sumRestrictOrderIso M N F),
      ih _ ?_ _ _ rfl]
    have hle (G : M.Flat) : (M ↾ (G : Set α)).E.ncard ≤ M.E.ncard :=
      Set.ncard_le_ncard G.coe_subset_ground M.ground_finite
    have hle' (G : N.Flat) : (N ↾ (G : Set β)).E.ncard ≤ N.E.ncard :=
      Set.ncard_le_ncard G.coe_subset_ground N.ground_finite
    have hF' : Flat.sumOrderIso M N F < ⊤ :=
      map_top (Flat.sumOrderIso M N) ▸ (Flat.sumOrderIso M N).strictMono (mem_Ico.1 hF).2
    obtain ⟨h, -⟩ | ⟨-, h⟩ := Prod.lt_iff.1 hF'
    · exact add_lt_add_of_lt_of_le
        (Set.ncard_lt_ncard (SetLike.coe_ssubset_coe.2 h) M.ground_finite) (hle' _)
    · exact add_lt_add_of_le_of_lt (hle _)
        (Set.ncard_lt_ncard (SetLike.coe_ssubset_coe.2 h) N.ground_finite)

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
  refine Fintype.induction_empty_option (P := fun ι _ ↦ ∀ (M : ι → Matroid α) [∀ i, (M i).Finite]
    (h : Pairwise (Disjoint on fun i ↦ (M i).E)),
    (Matroid.disjointSigma M h).inverseKazhdanLusztigPolynomial =
      ∏ i, (M i).inverseKazhdanLusztigPolynomial)
    (fun κ ι _ e ih M _ h ↦ ?_) (fun M _ h ↦ ?_) (fun ι _ ih M _ h ↦ ?_) ι M h
  · let := Fintype.ofEquiv ι e.symm
    have (i : κ) : ((M ∘ e) i).Finite := inferInstanceAs (M (e i)).Finite
    rw [← disjointSigma_comp_equiv e, ih, ← e.prod_comp]
    rfl
  · have hE : Matroid.disjointSigma M h = emptyOn α := ground_eq_empty_iff.1 (by simp)
    simp [hE]
  · simp only [disjointSigma_option h]
    rw [inverseKazhdanLusztigPolynomial_disjointSum, ih, Fintype.prod_option]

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
    have hd : Disjoint (freeOn {e}).E (freeOn E).E := by simpa using he
    have h : freeOn (insert e E) = (freeOn {e}).disjointSum (freeOn E) hd :=
      ext_indep (by simp) fun I _ ↦ by simp
    simp only [h]
    rw [inverseKazhdanLusztigPolynomial_disjointSum, ih, mul_one]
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
