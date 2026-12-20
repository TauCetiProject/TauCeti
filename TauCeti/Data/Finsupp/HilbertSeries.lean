/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.PWO
public import Mathlib.Order.Filter.AtTopBot.Basic
public import TauCeti.Data.Finsupp.Weight
public import TauCeti.RingTheory.PowerSeries.InvOneSubPow
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Data.Finsupp.Interval
import TauCeti.Data.Nat.Choose.Monotone
import TauCeti.Order.WellFounded.Set

/-!
# Hilbert series of upper and lower sets of exponents

Let `ι` be a finite type with `d` elements. For a set `U` of exponents `c : ι →₀ ℕ`, count the
exponents of `U` of each total degree `n`, and collect these counts into the power series
`∑ₙ #{c ∈ U | deg c = n} Tⁿ`. When `U` is an upper set for the componentwise order, this is the
Hilbert series of the monomial ideal spanned by the monomials `X^c`, `c ∈ U`. When `U` is a lower
set it is the Hilbert series of the quotient by the complementary monomial ideal, as for the
standard monomials of an ideal with respect to a monomial order. In both cases the series is
rational, of the form `p / (1 - T)ᵈ` for a polynomial `p`.

The proof is combinatorial. There are `d.multichoose n` exponents of degree `n`
(`Finsupp.ncard_setOf_degree_eq`), whose series is `(1 - T)⁻ᵈ`
(`PowerSeries.mk_multichoose_eq_invOneSubPow`), and the exponents above a fixed
`m` contribute `T^(deg m) (1 - T)⁻ᵈ`. By Dickson's lemma an upper set is the union of the sets of
exponents above each of its finitely many minimal elements, and inclusion–exclusion, through
`Ici m ∩ Ici m' = Ici (m ⊔ m')`, assembles its series.

The coefficients of the series may lie in any commutative ring, so taking them in `ℤ` or `ℚ`
retains the counts. With coefficients in a field of characteristic zero, Mathlib's
`Polynomial.hilbertPoly p d` then agrees with the counts in all degrees above the degree of `p`
(`Polynomial.coeff_mul_invOneSubPow_eq_hilbertPoly_eval`).

The growth of the counts of a lower set `L` is governed by the coordinate subspaces that it
contains: if `L` contains all exponents supported in `T` only for sets `T` of at most `d` indices,
then `L` has at most `K * d.multichoose n` exponents of degree `n` for large `n`, for a constant
`K`. Indeed, `L` avoids finitely many exponents, all with entries below some `N`, and the indices
at which an element `c` of `L` has `N ≤ c i` form such a set `T`.

## Main results

* `Finsupp.mk_ncard_setOf_degree_eq_invOneSubPow`: the series counting all exponents by degree is
  `(1 - T)⁻ᵈ`.
* `Finsupp.mk_ncard_Ici_inter_setOf_degree_eq_X_pow_mul_invOneSubPow`: the series of the
  exponents above `m` is `T^(deg m) (1 - T)⁻ᵈ`.
* `IsUpperSet.exists_mk_ncard_inter_setOf_degree_eq_mul_invOneSubPow`: the series of an upper set
  of exponents is `p / (1 - T)ᵈ` for a polynomial `p`.
* `IsLowerSet.exists_mk_ncard_inter_setOf_degree_eq_mul_invOneSubPow`: the same for a lower set.
* `IsLowerSet.exists_eventually_ncard_inter_setOf_degree_eq_le`: a lower set containing only
  coordinate subspaces of dimension at most `d` has at most `K * d.multichoose n` elements of
  degree `n`, for large `n`.

## References

* D. Cox, J. Little, D. O'Shea, *Ideals, Varieties, and Algorithms*, 4th ed., Springer, 2015,
  Chapter 9, §2.
* The bound on the growth of a lower set is adapted from B. Braams, `lean-POLY`
  (<https://github.com/bjbraams/lean-POLY>), `POLY/Groebner/MonomialGrowth.lean`.
-/

public section

open PowerSeries Set
open scoped Polynomial

namespace Finsupp

variable {ι : Type*} [Fintype ι] (R : Type*) [CommRing R]

/-- The series counting the exponents `c : ι →₀ ℕ` by total degree is `(1 - T)⁻ᵈ`, where
`d = card ι`. -/
theorem mk_ncard_setOf_degree_eq_invOneSubPow :
    PowerSeries.mk (fun n ↦ ({c : ι →₀ ℕ | c.degree = n}.ncard : R)) =
      invOneSubPow R (Fintype.card ι) := by
  simp_rw [ncard_setOf_degree_eq]
  exact mk_multichoose_eq_invOneSubPow R _

/-- The series counting the exponents `c ≥ m` by total degree is `T^(deg m) (1 - T)⁻ᵈ`, where
`d = card ι`. -/
theorem mk_ncard_Ici_inter_setOf_degree_eq_X_pow_mul_invOneSubPow (m : ι →₀ ℕ) :
    PowerSeries.mk (fun n ↦ ((Ici m ∩ {c : ι →₀ ℕ | c.degree = n}).ncard : R)) =
      (X : R⟦X⟧) ^ m.degree * invOneSubPow R (Fintype.card ι) := by
  rw [← mk_ncard_setOf_degree_eq_invOneSubPow]
  ext n
  rw [coeff_mk, coeff_X_pow_mul', coeff_mk]
  split_ifs with h
  · rw [← ncard_image_of_injective {c : ι →₀ ℕ | c.degree = n - m.degree}
      (add_left_injective m)]
    congr 2
    ext c
    refine ⟨fun ⟨(hmc : m ≤ c), hc⟩ ↦ ⟨c - m, ?_, tsub_add_cancel_of_le hmc⟩, ?_⟩
    · have := congrArg degree (tsub_add_cancel_of_le hmc)
      simp only [mem_ofPred_eq, map_add] at hc this ⊢
      omega
    · rintro ⟨c, hc, rfl⟩
      simp only [mem_ofPred_eq] at hc
      exact ⟨le_add_self (a := m), by simp [hc, Nat.sub_add_cancel h]⟩
  · have : Ici m ∩ {c : ι →₀ ℕ | c.degree = n} = ∅ :=
      eq_empty_of_forall_notMem fun c ⟨hmc, hc⟩ ↦ h (hc ▸ degree_mono hmc)
    simp [this]

omit [Fintype ι] in
/-- Inclusion–exclusion for the exponents of degree `n` in a union of two sets. -/
private theorem ncard_union_inter_setOf_degree_eq [Finite ι] (A B : Set (ι →₀ ℕ)) (n : ℕ) :
    (((A ∪ B) ∩ {c : ι →₀ ℕ | c.degree = n}).ncard : R) =
      (A ∩ {c : ι →₀ ℕ | c.degree = n}).ncard + (B ∩ {c : ι →₀ ℕ | c.degree = n}).ncard -
        (A ∩ B ∩ {c : ι →₀ ℕ | c.degree = n}).ncard := by
  have h := ncard_union_add_ncard_inter (A ∩ {c : ι →₀ ℕ | c.degree = n})
    (B ∩ {c : ι →₀ ℕ | c.degree = n}) ((finite_of_degree_eq n).subset inter_subset_right)
    ((finite_of_degree_eq n).subset inter_subset_right)
  rw [← union_inter_distrib_right, ← inter_inter_distrib_right] at h
  rw [eq_sub_iff_add_eq]
  simpa using congrArg (Nat.cast : ℕ → R) h

/-- The exponents lying above some element of a finite set `F` have series `p / (1 - T)ᵈ` for a
polynomial `p`, where `d = card ι`. -/
private theorem exists_mk_ncard_setOf_exists_le_inter_setOf_degree_eq (F : Finset (ι →₀ ℕ)) :
    ∃ p : R[X], PowerSeries.mk (fun n ↦
      (({c | ∃ f ∈ F, f ≤ c} ∩ {c : ι →₀ ℕ | c.degree = n}).ncard : R)) =
        p * invOneSubPow R (Fintype.card ι) := by
  classical
  induction hk : F.card using Nat.strong_induction_on generalizing F with
  | _ k ih =>
  obtain rfl | ⟨m, hm⟩ := F.eq_empty_or_nonempty
  · exact ⟨0, by ext n; simp⟩
  -- The exponents above `F` are those above `m` and those above `F.erase m`, and the exponents
  -- above both are those above `(F.erase m).image (m ⊔ ·)`, a set with fewer elements than `F`.
  have hlt : (F.erase m).card < k := hk ▸ Finset.card_erase_lt_of_mem hm
  obtain ⟨p, hp⟩ := ih _ hlt (F.erase m) rfl
  obtain ⟨q, hq⟩ := ih _ (Finset.card_image_le.trans_lt hlt) ((F.erase m).image (m ⊔ ·)) rfl
  have hF : {c | ∃ f ∈ F, f ≤ c} = Ici m ∪ {c | ∃ f ∈ F.erase m, f ≤ c} := by
    ext c
    simp only [mem_ofPred_eq, mem_union, mem_Ici, Finset.mem_erase]
    exact ⟨fun ⟨f, hf, hfc⟩ ↦
        (eq_or_ne f m).imp (fun h : f = m ↦ h ▸ hfc) fun h ↦ ⟨f, ⟨h, hf⟩, hfc⟩,
      fun h ↦ h.elim (fun h ↦ ⟨m, hm, h⟩) fun ⟨f, ⟨_, hf⟩, hfc⟩ ↦ ⟨f, hf, hfc⟩⟩
  have hinter : Ici m ∩ {c | ∃ f ∈ F.erase m, f ≤ c} =
      {c | ∃ g ∈ (F.erase m).image (m ⊔ ·), g ≤ c} := by
    ext c
    simp only [mem_inter_iff, mem_Ici, mem_ofPred_eq, Finset.exists_mem_image, sup_le_iff]
    exact ⟨fun ⟨hmc, f, hf, hfc⟩ ↦ ⟨f, hf, hmc, hfc⟩, fun ⟨f, hf, hmc, hfc⟩ ↦ ⟨hmc, f, hf, hfc⟩⟩
  refine ⟨Polynomial.X ^ m.degree + p - q, ?_⟩
  calc _ = PowerSeries.mk (fun n ↦ ((Ici m ∩ {c : ι →₀ ℕ | c.degree = n}).ncard : R)) +
        PowerSeries.mk (fun n ↦
          (({c | ∃ f ∈ F.erase m, f ≤ c} ∩ {c : ι →₀ ℕ | c.degree = n}).ncard : R)) -
        PowerSeries.mk (fun n ↦ (({c | ∃ g ∈ (F.erase m).image (m ⊔ ·), g ≤ c} ∩
          {c : ι →₀ ℕ | c.degree = n}).ncard : R)) := by
        ext n
        simp only [coeff_mk, map_add, map_sub]
        rw [hF, ncard_union_inter_setOf_degree_eq, hinter]
    _ = _ := by
        rw [mk_ncard_Ici_inter_setOf_degree_eq_X_pow_mul_invOneSubPow, hp, hq]
        push_cast
        ring

end Finsupp

open Finsupp

variable {ι : Type*} [Fintype ι] (R : Type*) [CommRing R]

/-- **Rationality of the Hilbert series of a monomial ideal.** For an upper set `U` of exponents
`c : ι →₀ ℕ`, the series counting the elements of `U` by total degree is `p / (1 - T)ᵈ` for a
polynomial `p`, where `d = card ι`. -/
theorem IsUpperSet.exists_mk_ncard_inter_setOf_degree_eq_mul_invOneSubPow {U : Set (ι →₀ ℕ)}
    (hU : IsUpperSet U) :
    ∃ p : R[X], PowerSeries.mk (fun n ↦ ((U ∩ {c : ι →₀ ℕ | c.degree = n}).ncard : R)) =
      p * invOneSubPow R (Fintype.card ι) := by
  -- By Dickson's lemma `U` lies above finitely many of its elements.
  obtain ⟨t, htU, hcov⟩ := Set.PartiallyWellOrderedOn.exists_finset_subset_forall_exists
    (Set.isPWO_of_wellQuasiOrderedLE U)
  have hU' : {c | ∃ f ∈ t, f ≤ c} = U := by
    ext c
    simp only [mem_ofPred_eq]
    exact ⟨fun ⟨f, hf, hfc⟩ ↦ hU hfc (htU hf), hcov c⟩
  rw [← hU']
  exact exists_mk_ncard_setOf_exists_le_inter_setOf_degree_eq R t

/-- **Rationality of the Hilbert series of a monomial quotient.** For a lower set `L` of exponents
`c : ι →₀ ℕ`, such as the standard monomials of an ideal for a monomial order, the series
counting the elements of `L` by total degree is `p / (1 - T)ᵈ` for a polynomial `p`, where
`d = card ι`. -/
theorem IsLowerSet.exists_mk_ncard_inter_setOf_degree_eq_mul_invOneSubPow {L : Set (ι →₀ ℕ)}
    (hL : IsLowerSet L) :
    ∃ p : R[X], PowerSeries.mk (fun n ↦ ((L ∩ {c : ι →₀ ℕ | c.degree = n}).ncard : R)) =
      p * invOneSubPow R (Fintype.card ι) := by
  obtain ⟨p, hp⟩ := hL.compl.exists_mk_ncard_inter_setOf_degree_eq_mul_invOneSubPow R
  refine ⟨1 - p, ?_⟩
  -- The exponents of degree `n` split into those in `L` and those in its complement.
  have h (n : ℕ) : ((L ∩ {c : ι →₀ ℕ | c.degree = n}).ncard : R) =
      {c : ι →₀ ℕ | c.degree = n}.ncard - (Lᶜ ∩ {c : ι →₀ ℕ | c.degree = n}).ncard := by
    rw [eq_sub_iff_add_eq, inter_comm, inter_comm Lᶜ, ← sdiff_eq]
    simpa using congrArg (Nat.cast : ℕ → R)
      (ncard_inter_add_ncard_sdiff_eq_ncard _ L (finite_of_degree_eq n))
  calc _ = PowerSeries.mk (fun n ↦ ({c : ι →₀ ℕ | c.degree = n}.ncard : R)) -
        PowerSeries.mk (fun n ↦ ((Lᶜ ∩ {c : ι →₀ ℕ | c.degree = n}).ncard : R)) := by
        ext n
        simp [h]
    _ = _ := by
        rw [mk_ncard_setOf_degree_eq_invOneSubPow, hp]
        push_cast
        ring

/-- The case of finitely many indices of
`IsLowerSet.exists_eventually_ncard_inter_setOf_degree_eq_le`. -/
private theorem IsLowerSet.exists_eventually_ncard_inter_setOf_degree_eq_le_of_finite {ι : Type*}
    [Finite ι] {L : Set (ι →₀ ℕ)} (hL : IsLowerSet L) {d : ℕ}
    (hd : ∀ T : Finset ι, (∀ c : ι →₀ ℕ, c.support ⊆ T → c ∈ L) → T.card ≤ d) :
    ∃ K : ℕ, ∀ᶠ n in Filter.atTop,
      (L ∩ {c : ι →₀ ℕ | c.degree = n}).ncard ≤ K * d.multichoose n := by
  classical
  have := Fintype.ofFinite ι
  -- By Dickson's lemma `L` avoids finitely many exponents `f ∈ t`, with entries below `N`.
  obtain ⟨t, htL, hcov⟩ := Set.PartiallyWellOrderedOn.exists_finset_subset_forall_exists
    (Set.isPWO_of_wellQuasiOrderedLE Lᶜ)
  let N := t.sup degree + 1
  have hN (f) (hf : f ∈ t) (i : ι) : f i < N :=
    Nat.lt_succ_of_le ((le_degree i f).trans (Finset.le_sup hf))
  -- Sort the elements of `L` by their truncation `c ⊓ b` at `N`.
  let b : ι →₀ ℕ := equivFunOnFinite.symm fun _ ↦ N
  refine ⟨(Finset.Iic b).card, Filter.eventually_atTop.2 ⟨b.degree + 1, fun n hn ↦ ?_⟩⟩
  have hfin := (finite_of_degree_eq (σ := ι) n).subset (inter_subset_right (s := L))
  rw [ncard_eq_toFinset_card _ hfin, mul_comm]
  refine Finset.card_le_mul_card_image_of_maps_to (f := (· ⊓ b))
    (fun c _ ↦ Finset.mem_Iic.2 inf_le_right) _ fun u hu ↦ ?_
  obtain hempty | ⟨c₀, hc₀⟩ := Finset.eq_empty_or_nonempty {c ∈ hfin.toFinset | c ⊓ b = u}
  · simp [hempty]
  -- Let `T` be the set of indices at which the truncation is `N`; there are at most `d`.
  let T : Finset ι := {i | u i = N}
  have hT : T.card ≤ d := by
    refine hd T fun c hc ↦ by_contra fun hcL ↦ ?_
    obtain ⟨f, hf, hfc⟩ := hcov c hcL
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset] at hc₀
    refine htL hf (hL (fun i ↦ ?_) hc₀.1.1)
    by_cases hi : i ∈ c.support
    · have hu : u i = N := (Finset.mem_filter.1 (hc hi)).2
      rw [← hc₀.2] at hu
      exact (hN f hf i).le.trans (hu.symm.trans_le inf_le_left)
    · exact (hfc i).trans ((notMem_support_iff.1 hi).trans_le (Nat.zero_le _))
  have hub : u.degree ≤ b.degree := degree_mono (Finset.mem_Iic.1 hu)
  -- An exponent with truncation `u` is the sum of `u` and an exponent supported in `T`.
  calc _ ≤ (T.finsuppAntidiag (n - u.degree)).card := by
        refine Finset.card_le_card_of_injOn (· - u) (fun c hc ↦ ?_) fun c hc c' hc' h ↦ ?_
        · simp only [Finset.coe_filter, Set.Finite.mem_toFinset, mem_inter_iff, mem_ofPred_eq] at hc
          obtain ⟨⟨-, hcn⟩, rfl⟩ := hc
          have hdeg := congrArg degree (tsub_add_cancel_of_le (inf_le_left : c ⊓ b ≤ c))
          rw [map_add, hcn] at hdeg
          refine Finset.mem_finsuppAntidiag'.2 ⟨Nat.eq_sub_of_add_eq hdeg, fun i hi ↦ ?_⟩
          have hcb : min (c i) N < c i := by
            simpa [b, tsub_eq_zero_iff_le] using mem_support_iff.1 hi
          exact Finset.mem_filter.2 ⟨Finset.mem_univ i,
            min_eq_right (by simpa using hcb : N < c i).le⟩
        · simp only [Finset.coe_filter, mem_ofPred_eq] at hc hc'
          exact tsub_inj_left (hc.2 ▸ inf_le_left) (hc'.2 ▸ inf_le_left) h
    _ = T.card.multichoose (n - u.degree) := Finset.card_finsuppAntidiag_nat_eq_multichoose _
    _ ≤ d.multichoose n := Nat.multichoose_le_multichoose hT (by omega) (Nat.sub_le _ _)

/-- If a lower set of exponents has only finitely many elements of some degree `m ≠ 0`, then
finitely many indices support all its elements of degree at least `m`. -/
private theorem IsLowerSet.exists_finset_support_subset {ι : Type*} {L : Set (ι →₀ ℕ)}
    (hL : IsLowerSet L) {m : ℕ} (hm : m ≠ 0) (hfin : (L ∩ {c : ι →₀ ℕ | c.degree = m}).Finite) :
    ∃ S : Finset ι, ∀ c ∈ L, m ≤ c.degree → c.support ⊆ S := by
  classical
  refine ⟨hfin.toFinset.biUnion support, fun c hc hcm i hi ↦ ?_⟩
  -- There is an exponent of degree `m` between `single i 1` and `c`.
  have hi : single i 1 ≤ c := single_le_iff.2 (Nat.one_le_iff_ne_zero.2 (mem_support_iff.1 hi))
  have hdeg := congrArg degree (tsub_add_cancel_of_le hi)
  simp only [map_add, degree_single] at hdeg
  obtain ⟨e, hec, he⟩ := exists_le_degree_eq (c - single i 1) (m - 1) (by omega)
  refine Finset.mem_biUnion.2 ⟨e + single i 1, hfin.mem_toFinset.2 ⟨hL ?_ hc, ?_⟩, by simp⟩
  · exact (add_le_add_left hec _).trans_eq (tsub_add_cancel_of_le hi)
  · simp only [mem_ofPred_eq, map_add, degree_single, he]
    omega

/-- **Growth of a lower set of exponents.** Let `L` be a lower set of exponents `c : ι →₀ ℕ`, and
suppose that `L` contains all exponents supported in `T` only for finite sets `T` of at most `d`
indices. Then there is a constant `K` such that for all large `n` at most `K * d.multichoose n`
elements of `L` have degree `n`. For finite `ι` and `d = 0` this says that `L` has no element of
large degree. For infinite `ι` the number of elements of degree `n` is `0` by convention when there
are infinitely many. -/
theorem IsLowerSet.exists_eventually_ncard_inter_setOf_degree_eq_le {ι : Type*}
    {L : Set (ι →₀ ℕ)} (hL : IsLowerSet L) {d : ℕ}
    (hd : ∀ T : Finset ι, (∀ c : ι →₀ ℕ, c.support ⊆ T → c ∈ L) → T.card ≤ d) :
    ∃ K : ℕ, ∀ᶠ n in Filter.atTop,
      (L ∩ {c : ι →₀ ℕ | c.degree = n}).ncard ≤ K * d.multichoose n := by
  classical
  by_cases h : ∃ m ≠ 0, (L ∩ {c : ι →₀ ℕ | c.degree = m}).Finite
  swap
  · refine ⟨0, (Filter.eventually_ne_atTop 0).mono fun n hn ↦ ?_⟩
    rw [Set.Infinite.ncard fun hf ↦ h ⟨n, hn, hf⟩]
    exact Nat.zero_le _
  -- The elements of large degree involve only the indices in a finite set `S`; restrict to `S`.
  obtain ⟨m, hm, hfin⟩ := h
  obtain ⟨S, hS⟩ := hL.exists_finset_support_subset hm hfin
  have hmap (c : ι →₀ ℕ) (hc : c.support ⊆ S) :
      mapDomain Subtype.val (c.subtypeDomain (· ∈ S)) = c := by
    rw [← Function.Embedding.coe_subtype, ← embDomain_eq_mapDomain,
      ← extendDomain_eq_embDomain_subtype, extendDomain_subtypeDomain _ hc]
  let L' : Set (S →₀ ℕ) := mapDomain Subtype.val ⁻¹' L
  have hL' : IsLowerSet L' := hL.preimage mapDomain_mono
  obtain ⟨K, hK⟩ := hL'.exists_eventually_ncard_inter_setOf_degree_eq_le_of_finite (d := d)
    fun T hT ↦ by
      rw [← T.card_map (.subtype _)]
      refine hd _ fun c hc ↦ ?_
      rw [← hmap c (hc.trans (Finset.map_subtype_subset T))]
      exact hT _ fun i hi ↦ by simpa using hc (show (i : ι) ∈ c.support by simpa using hi)
  refine ⟨K, ?_⟩
  filter_upwards [hK, Filter.eventually_ge_atTop m] with n hn hmn
  have hf := (finite_of_degree_eq (σ := S) n).subset (inter_subset_right (s := L'))
  refine (ncard_le_ncard ?_ (hf.image (mapDomain Subtype.val))).trans
    ((ncard_image_le hf).trans hn)
  rintro c ⟨hc, hcn⟩
  have hc' := hmap c (hS c hc (hmn.trans_eq hcn.symm))
  refine ⟨_, ⟨?_, ?_⟩, hc'⟩
  · rwa [mem_preimage, hc']
  · rwa [mem_ofPred_eq, ← degree_mapDomain Subtype.val, hc']
