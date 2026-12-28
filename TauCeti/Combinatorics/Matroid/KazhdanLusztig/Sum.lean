/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Matroid.KazhdanLusztig.Existence
public import TauCeti.Combinatorics.Matroid.Sum
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.Combinatorics.Matroid.CharacteristicPolynomial.Flats
import TauCeti.Combinatorics.Matroid.CharacteristicPolynomial.Sum
import TauCeti.Combinatorics.Matroid.Flat.Sum
import TauCeti.Combinatorics.Matroid.KazhdanLusztig.ConstantCoeff
import TauCeti.Order.Interval.Set.Prod

/-!
# Kazhdan–Lusztig polynomials of direct sums and of free matroids

The Kazhdan–Lusztig polynomial is multiplicative over direct sums of finite loopless matroids
(`Matroid.kazhdanLusztigPolynomial_sum`). Consequently a matroid whose lattice of flats is the
product of the lattices of flats of `M` and `N` has polynomial `P_M P_N`
(`Matroid.kazhdanLusztigPolynomial_eq_mul_of_orderIso`), and the polynomial of the direct sum of
finitely many matroids with disjoint ground sets is the product of their polynomials
(`Matroid.kazhdanLusztigPolynomial_disjointSigma`). The free matroid on a finite set is a direct sum
of matroids of rank one, so its polynomial is `1`
(`Matroid.kazhdanLusztigPolynomial_freeOn`); its lattice of flats is a Boolean lattice.

## Main results

* `Matroid.kazhdanLusztigPolynomial_sum`: `P_{M ⊕ N} = P_M P_N`.
* `Matroid.kazhdanLusztigPolynomial_eq_mul_of_orderIso`: the same for any matroid whose lattice of
  flats is isomorphic to the product of those of `M` and `N`.
* `Matroid.kazhdanLusztigPolynomial_disjointSum`, `Matroid.kazhdanLusztigPolynomial_disjointSigma`:
  direct sums of matroids on one type with disjoint ground sets.
* `Matroid.kazhdanLusztigPolynomial_freeOn`: the polynomial of a free matroid is `1`.
* `TauCeti.isKL_sum`: multiplicativity for any families satisfying the Kazhdan–Lusztig conditions.

## References

* B. Elias, N. Proudfoot and M. Wakefield, *The Kazhdan–Lusztig polynomial of a matroid*,
  arXiv:1412.7408v2, Proposition 2.7 and Corollary 2.10.
-/

public section

open Finset Polynomial TauCeti
open scoped Function

namespace Matroid

variable {α β : Type*}

/-- The flats of the restriction of `M.sum N` to a flat `F` are the pairs of flats of the
restrictions to the two components of `F`. -/
private def sumRestrictOrderIso (M : Matroid α) (N : Matroid β) (F : (M.sum N).Flat) :
    (M.sum N ↾ (F : Set (α ⊕ β))).Flat ≃o
      ((M ↾ ((Flat.sumOrderIso M N F).1 : Set α)).sum
        (N ↾ ((Flat.sumOrderIso M N F).2 : Set β))).Flat :=
  (Flat.iicOrderIso F).symm.trans <| ((Flat.sumOrderIso M N).Iic F).trans <|
    (Prod.iicOrderIso _).trans <|
      ((Flat.iicOrderIso _).prodCongr (Flat.iicOrderIso _)).trans (Flat.sumOrderIso _ _).symm

/-- The flats of the contraction of `M.sum N` by a flat `F` are the pairs of flats of the
contractions by the two components of `F`. -/
private def sumContractOrderIso (M : Matroid α) (N : Matroid β) (F : (M.sum N).Flat) :
    (M.sum N ／ (F : Set (α ⊕ β))).Flat ≃o
      ((M ／ ((Flat.sumOrderIso M N F).1 : Set α)).sum
        (N ／ ((Flat.sumOrderIso M N F).2 : Set β))).Flat :=
  (Flat.iciOrderIso F).symm.trans <| ((Flat.sumOrderIso M N).Ici F).trans <|
    (Prod.iciOrderIso _).trans <|
      ((Flat.iciOrderIso _).prodCongr (Flat.iciOrderIso _)).trans (Flat.sumOrderIso _ _).symm

/-- The product `P_M P_N` satisfies the degree bound for the Kazhdan–Lusztig polynomial of
`M.sum N`. -/
private theorem two_mul_natDegree_kazhdanLusztigPolynomial_mul_lt (M : Matroid α) (N : Matroid β)
    [M.Finite] [N.Finite] [hM : M.Loopless] [hN : N.Loopless] (hr : 0 < (M.sum N).eRank) :
    2 * (M.kazhdanLusztigPolynomial * N.kazhdanLusztigPolynomial).natDegree <
      (M.sum N).eRank.toNat := by
  have hdeg := natDegree_mul_le (p := M.kazhdanLusztigPolynomial) (q := N.kazhdanLusztigPolynomial)
  have hM' := M.two_mul_natDegree_kazhdanLusztigPolynomial_le
  have hN' := N.two_mul_natDegree_kazhdanLusztigPolynomial_le
  rw [eRank_sum] at hr ⊢
  rw [ENat.toNat_add ((eRank_ne_top_iff _).2 inferInstance) ((eRank_ne_top_iff _).2 inferInstance)]
  obtain h | h := add_pos_iff.1 hr
  · have := isKL_kazhdanLusztigPolynomial.two_mul_natDegree_lt hM h
    omega
  · have := isKL_kazhdanLusztigPolynomial.two_mul_natDegree_lt hN h
    omega

/-- The reflection of `P_M P_N` in the rank of `M.sum N` is a sum over the flats of `M.sum N`. -/
private theorem reflect_kazhdanLusztigPolynomial_mul (M : Matroid α) (N : Matroid β) [M.Finite]
    [N.Finite] [M.Loopless] [N.Loopless] :
    (M.kazhdanLusztigPolynomial * N.kazhdanLusztigPolynomial).reflect (M.sum N).eRank.toNat =
      ∑ F ∈ Icc (⊥ : (M.sum N).Flat) ⊤, (M.sum N ↾ (F : Set (α ⊕ β))).characteristicPolynomial *
        ((M ／ ((Flat.sumOrderIso M N F).1 : Set α)).kazhdanLusztigPolynomial *
          (N ／ ((Flat.sumOrderIso M N F).2 : Set β)).kazhdanLusztigPolynomial) := by
  have hM := M.two_mul_natDegree_kazhdanLusztigPolynomial_le
  have hN := N.two_mul_natDegree_kazhdanLusztigPolynomial_le
  rw [eRank_sum, ENat.toNat_add ((eRank_ne_top_iff _).2 inferInstance)
    ((eRank_ne_top_iff _).2 inferInstance), reflect_mul _ _ (by omega) (by omega),
    isKL_kazhdanLusztigPolynomial.reflect_eq_sum ‹_›,
    isKL_kazhdanLusztigPolynomial.reflect_eq_sum ‹_›, sum_mul_sum, ← sum_product']
  refine (sum_equiv (Flat.sumOrderIso M N).toEquiv (by simp) fun F _ ↦ ?_).symm
  have := (M.sum N).restrict_isRestriction F F.coe_subset_ground |>.loopless
  have := M.restrict_isRestriction _ (Flat.sumOrderIso M N F).1.coe_subset_ground |>.loopless
  have := N.restrict_isRestriction _ (Flat.sumOrderIso M N F).2.coe_subset_ground |>.loopless
  rw [characteristicPolynomial_eq_of_orderIso (sumRestrictOrderIso M N F),
    characteristicPolynomial_sum, RelIso.coe_fn_toEquiv]
  ring

/-- **The Kazhdan–Lusztig polynomial is multiplicative over direct sums**: for finite loopless
matroids `M` and `N`, the polynomial of `M.sum N` is the product of those of `M` and `N`. -/
@[simp]
theorem kazhdanLusztigPolynomial_sum (M : Matroid α) (N : Matroid β) [M.Finite] [N.Finite]
    [hM : M.Loopless] [hN : N.Loopless] :
    (M.sum N).kazhdanLusztigPolynomial =
      M.kazhdanLusztigPolynomial * N.kazhdanLusztigPolynomial := by
  -- Induction on the size of the two ground sets.
  induction hn : M.E.ncard + N.E.ncard using Nat.strong_induction_on generalizing M N with
  | ind n ih =>
    subst hn
    obtain hr | hr := eq_zero_or_pos (M.sum N).eRank
    · obtain ⟨hr₁, hr₂⟩ := add_eq_zero.1 ((eRank_sum M N).symm.trans hr)
      rw [isKL_kazhdanLusztigPolynomial.eq_one_of_eRank_eq_zero inferInstance hr,
        isKL_kazhdanLusztigPolynomial.eq_one_of_eRank_eq_zero hM hr₁,
        isKL_kazhdanLusztigPolynomial.eq_one_of_eRank_eq_zero hN hr₂, one_mul]
    -- Both sides have degree less than half the rank, so it suffices to compare the differences
    -- with their reflections, which are sums over the nonempty flats.
    refine eq_of_reflect_sub_self_eq
      (isKL_kazhdanLusztigPolynomial.two_mul_natDegree_lt inferInstance hr)
      (two_mul_natDegree_kazhdanLusztigPolynomial_mul_lt M N hr) ?_
    rw [isKL_kazhdanLusztigPolynomial.reflect_sub_self_eq_sum inferInstance,
      reflect_kazhdanLusztigPolynomial_mul, ← sum_Ioc_add_eq_sum_Icc bot_le]
    have hbot : Flat.sumOrderIso M N ⊥ = ⊥ := map_bot _
    simp only [hbot, Prod.fst_bot, Prod.snd_bot, Flat.coe_bot, loops_eq_empty, restrict_empty,
      characteristicPolynomial_emptyOn, contract_empty, one_mul, add_sub_cancel_right]
    refine sum_congr rfl fun F hF ↦ ?_
    have := F.isFlat.contract_loopless
    have := (Flat.sumOrderIso M N F).1.isFlat.contract_loopless
    have := (Flat.sumOrderIso M N F).2.isFlat.contract_loopless
    rw [kazhdanLusztigPolynomial_eq_of_orderIso (sumContractOrderIso M N F), ih _ ?_ _ _ rfl]
    -- One of the two components of `F` is nonempty, so its contraction is a smaller matroid.
    have hle (G : M.Flat) : (M ／ (G : Set α)).E.ncard ≤ M.E.ncard :=
      Set.ncard_le_ncard Set.sdiff_subset M.ground_finite
    have hle' (G : N.Flat) : (N ／ (G : Set β)).E.ncard ≤ N.E.ncard :=
      Set.ncard_le_ncard Set.sdiff_subset N.ground_finite
    have hF' : ⊥ < Flat.sumOrderIso M N F :=
      hbot ▸ (Flat.sumOrderIso M N).strictMono (mem_Ioc.1 hF).1
    obtain ⟨h, -⟩ | ⟨-, h⟩ := Prod.lt_iff.1 hF'
    · exact add_lt_add_of_lt_of_le (Flat.ncard_ground_contract_lt h) (hle' _)
    · exact add_lt_add_of_le_of_lt (hle _) (Flat.ncard_ground_contract_lt h)

/-- If the lattice of flats of a finite loopless matroid `S` is the product of the lattices of flats
of `M` and `N`, then the Kazhdan–Lusztig polynomial of `S` is the product of those of `M` and `N`.
In particular `S` need not be a direct sum on the ground set. -/
theorem kazhdanLusztigPolynomial_eq_mul_of_orderIso {γ : Type*} {S : Matroid γ} {M : Matroid α}
    {N : Matroid β} [S.Finite] [M.Finite] [N.Finite] [S.Loopless] [M.Loopless] [N.Loopless]
    (e : S.Flat ≃o M.Flat × N.Flat) :
    S.kazhdanLusztigPolynomial = M.kazhdanLusztigPolynomial * N.kazhdanLusztigPolynomial := by
  rw [kazhdanLusztigPolynomial_eq_of_orderIso (e.trans (Flat.sumOrderIso M N).symm),
    kazhdanLusztigPolynomial_sum]

/-- The Kazhdan–Lusztig polynomial of the direct sum of two finite loopless matroids with disjoint
ground sets is the product of their Kazhdan–Lusztig polynomials. -/
@[simp]
theorem kazhdanLusztigPolynomial_disjointSum {M N : Matroid α} [M.Finite] [N.Finite] [M.Loopless]
    [N.Loopless] (h : Disjoint M.E N.E) :
    (M.disjointSum N h).kazhdanLusztigPolynomial =
      M.kazhdanLusztigPolynomial * N.kazhdanLusztigPolynomial := by
  simp only [disjointSum_eq_map_sum h, kazhdanLusztigPolynomial_map, kazhdanLusztigPolynomial_sum]

/-- The Kazhdan–Lusztig polynomial of the direct sum of finitely many finite loopless matroids with
disjoint ground sets is the product of their Kazhdan–Lusztig polynomials. -/
@[simp]
theorem kazhdanLusztigPolynomial_disjointSigma {ι : Type*} [Fintype ι] {M : ι → Matroid α}
    [∀ i, (M i).Finite] [∀ i, (M i).Loopless]
    (h : Pairwise (Disjoint on fun i ↦ (M i).E)) :
    (Matroid.disjointSigma M h).kazhdanLusztigPolynomial =
      ∏ i, (M i).kazhdanLusztigPolynomial := by
  refine Fintype.induction_empty_option (P := fun ι _ ↦ ∀ (M : ι → Matroid α) [∀ i, (M i).Finite]
    [∀ i, (M i).Loopless] (h : Pairwise (Disjoint on fun i ↦ (M i).E)),
    (Matroid.disjointSigma M h).kazhdanLusztigPolynomial = ∏ i, (M i).kazhdanLusztigPolynomial)
    (fun κ ι _ e ih M _ _ h ↦ ?_) (fun M _ _ h ↦ ?_) (fun ι _ ih M _ _ h ↦ ?_) ι M h
  · let := Fintype.ofEquiv ι e.symm
    have (i : κ) : ((M ∘ e) i).Finite := inferInstanceAs (M (e i)).Finite
    have (i : κ) : ((M ∘ e) i).Loopless := inferInstanceAs (M (e i)).Loopless
    rw [← disjointSigma_comp_equiv e, ih, ← e.prod_comp]
    rfl
  · have hE : Matroid.disjointSigma M h = emptyOn α := ground_eq_empty_iff.1 (by simp)
    simp [hE]
  · simp only [disjointSigma_option h]
    rw [kazhdanLusztigPolynomial_disjointSum, ih, Fintype.prod_option]

/-- **The Kazhdan–Lusztig polynomial of a Boolean matroid is `1`**: the free matroid on a finite
set, in which every set is independent and a flat, has Kazhdan–Lusztig polynomial `1`. -/
@[simp]
theorem kazhdanLusztigPolynomial_freeOn {E : Set α} (hE : E.Finite) :
    (freeOn E).kazhdanLusztigPolynomial = 1 := by
  induction E, hE using Set.Finite.induction_on with
  | empty => simp
  | @insert e E he hE ih =>
    have : (freeOn E).Finite := ⟨hE⟩
    have : (freeOn {e}).Finite := ⟨Set.finite_singleton e⟩
    have hloopless (F : Set α) : (freeOn F).Loopless :=
      loopless_iff_forall_not_isLoop.2 fun f _ ↦ freeOn_not_isLoop F f
    have hd : Disjoint (freeOn {e}).E (freeOn E).E := by simpa using he
    have h : freeOn (insert e E) = (freeOn {e}).disjointSum (freeOn E) hd :=
      ext_indep (by simp) fun I _ ↦ by simp
    simp only [h]
    rw [kazhdanLusztigPolynomial_disjointSum, ih, mul_one]
    exact kazhdanLusztigPolynomial_eq_one_of_eRank_le_two _ (by simp [eRank_freeOn])

end Matroid

namespace TauCeti

open Matroid

/-- Families of polynomials satisfying the Kazhdan–Lusztig conditions are multiplicative over direct
sums of finite loopless matroids. The matroids `M`, `N` and `M.sum N` live on different types, and
each has its own family. -/
theorem isKL_sum {α β : Type*} {P : Matroid α → ℤ[X]} {Q : Matroid β → ℤ[X]}
    {R : Matroid (α ⊕ β) → ℤ[X]} (hP : IsKL P) (hQ : IsKL Q) (hR : IsKL R) (M : Matroid α)
    (N : Matroid β) [M.Finite] [N.Finite] [M.Loopless] [N.Loopless] :
    R (M.sum N) = P M * Q N := by
  rw [hP.eq_kazhdanLusztigPolynomial, hQ.eq_kazhdanLusztigPolynomial,
    hR.eq_kazhdanLusztigPolynomial, kazhdanLusztigPolynomial_sum]

end TauCeti
