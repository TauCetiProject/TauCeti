/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.Liouville
import Mathlib.Analysis.Meromorphic.RCLike
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Analysis.Contour.Residue.Germ
import TauCeti.Analysis.Contour.Residue.LogDeriv

/-!
# The order of an elliptic function and Liouville's third theorem

The **order** `PeriodPair.ellipticOrder L f` of a function `f : ℂ → ℂ` for a period pair `L` is
the number of poles of `f` in the half-open period parallelogram with corner `0`, counted with
multiplicity (Whittaker–Watson §20.13, p. 432; Freitag–Busam V.1.5, p. 257). It depends only on
`f` up to equality off a discrete set (`PeriodPair.ellipticOrder_congr`) and is unchanged by adding
a constant (`PeriodPair.ellipticOrder_add_const`). For a function periodic under `L.lattice`, such
as an elliptic function, it can be computed in any period parallelogram
(`PeriodPair.ellipticOrder_eq_finsum_mem_periodParallelogram`), because the divisor of such a
function is periodic (`Function.Periodic.divisor`).

## Main results

* `PeriodPair.IsEllipticFunction.finsum_divisor_eq_zero`: **Liouville's third theorem**, an
  elliptic function has as many zeros as poles in a period parallelogram, counted with
  multiplicity (Lang, *Elliptic Functions*, Chapter 1, §1, Theorem 2, p. 6; Freitag–Busam
  Theorem V.1.7, p. 257; Stein–Shakarchi, *Complex Analysis*, Theorem 9.1.4, p. 266). The
  residue of `f′ / f` at a point is the order of `f` there, and `f′ / f` is elliptic, so this is
  Liouville's second theorem for `f′ / f`.
* `PeriodPair.IsEllipticFunction.finsum_toNat_divisor_sub_const`: an elliptic function takes
  every value `c` as often as its order in a period parallelogram, counted with multiplicity
  (Whittaker–Watson §20.13, p. 432), since `f - c` has the poles of `f`.
* `PeriodPair.IsEllipticFunction.ellipticOrder_eq_zero_iff_forall_meromorphicOrderAt_nonneg` and
  `PeriodPair.IsEllipticFunction.ellipticOrder_eq_zero_iff`: an elliptic function has order `0`
  exactly when it has no pole, and exactly when it is constant off a discrete set.
* `PeriodPair.IsEllipticFunction.neg_ellipticOrder_le_meromorphicOrderAt`: every pole of an
  elliptic function has order at most the order of the function.
* `PeriodPair.IsEllipticFunction.two_le_ellipticOrder`: a non-constant elliptic function has
  order at least `2` (Whittaker–Watson §20.13, p. 432; Freitag–Busam Proposition V.1.6, p. 257),
  because a single simple pole would carry a nonzero residue, against Liouville's second theorem.
* `PeriodPair.IsEllipticFunction.ellipticOrder_eq_two_iff` and
  `PeriodPair.IsEllipticFunction.residue_eq_zero_or_eq_neg_of_ellipticOrder_eq_two`: an elliptic
  function has order `2` exactly when its poles in a period parallelogram are one double pole or
  two distinct simple poles; the residue at a double pole is `0`, and those at two simple poles are
  opposite (Whittaker–Watson §20.13, p. 432).
* `PeriodPair.ellipticOrder_add_one_le_ellipticOrder_deriv` and
  `PeriodPair.ellipticOrder_deriv_le_two_mul`: a meromorphic function of order `m ≠ 0` has a
  derivative of order between `m + 1` and `2 m` (Freitag–Busam Exercise V.2.4, p. 267), since a
  pole of order `k` of `f` is a pole of order `k + 1` of its derivative. With
  `ellipticOrder_eq_zero_iff` this applies to every non-constant elliptic function
  (`PeriodPair.IsEllipticFunction.ellipticOrder_deriv`).

As everywhere for elliptic functions, orders are Mathlib's `meromorphicOrderAt` and divisors are
`MeromorphicOn.divisor f Set.univ`, so the identically zero function has divisor `0` and the
counts above need no hypothesis that `f` is not identically zero.

## References

* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, §20.13.
* S. Lang, *Elliptic Functions*, Chapter 1, §1.
* E. Freitag and R. Busam, *Complex Analysis*, Chapter V.1–V.2.
* E. M. Stein and R. Shakarchi, *Complex Analysis*, Chapter 9, §1.
-/

public section

open Filter Set MeromorphicOn

namespace PeriodPair

/-- The **order** of `f` for `L`: the number of poles of `f` in the period parallelogram with
corner `0`, counted with multiplicity. -/
noncomputable def ellipticOrder (L : PeriodPair) (f : ℂ → ℂ) : ℕ :=
  ∑ᶠ z ∈ L.periodParallelogram 0, (-divisor f univ z).toNat

/-- The order of `f` is the sum over the period parallelogram with corner `0` of the pole orders
of `f`. -/
theorem ellipticOrder_def (L : PeriodPair) (f : ℂ → ℂ) :
    L.ellipticOrder f = ∑ᶠ z ∈ L.periodParallelogram 0, (-divisor f univ z).toNat :=
  (rfl)

/-- A constant function has order `0`. -/
@[simp]
theorem ellipticOrder_const (L : PeriodPair) (c : ℂ) : L.ellipticOrder (fun _ ↦ c) = 0 := by
  simp [ellipticOrder_def]

/-- The order of `f` is the sum of the pole orders of `f` over the finitely many zeros and poles of
`f` in the period parallelogram with corner `0`. -/
theorem ellipticOrder_eq_sum (L : PeriodPair) (f : ℂ → ℂ)
    (hfin : (Function.support (divisor f univ) ∩ L.periodParallelogram 0).Finite) :
    L.ellipticOrder f = ∑ z ∈ hfin.toFinset, (-divisor f univ z).toNat :=
  (L.ellipticOrder_def f).trans
    (TauCeti.finsum_mem_eq_sum_of_support_inter_finite (fun z _ h ↦ by simp [h]) hfin)

/-- The pole orders of `f` at the points of a finite subset of the period parallelogram with
corner `0` add up to at most the order of `f`. -/
theorem sum_toNat_neg_divisor_le_ellipticOrder (L : PeriodPair) (f : ℂ → ℂ) {t : Finset ℂ}
    (ht : ↑t ⊆ L.periodParallelogram 0) :
    ∑ z ∈ t, (-divisor f univ z).toNat ≤ L.ellipticOrder f := by
  classical
  have hfin := L.finite_support_divisor_inter_periodParallelogram f 0
  -- The order is the sum over `t` together with the zeros and poles of `f` in `P(0)`.
  rw [ellipticOrder_def, finsum_mem_eq_sum_of_subset (t := t ∪ hfin.toFinset) _
    (fun z hz ↦ Finset.mem_union_right _ ((Finite.mem_toFinset hfin).2
      ⟨fun h ↦ hz.2 (by simp [h]), hz.1⟩))
    (by rw [Finset.coe_union, Finite.coe_toFinset]; exact union_subset ht inter_subset_right)]
  exact Finset.sum_le_sum_of_subset Finset.subset_union_left

/-- The pole order of `f` at a point of the period parallelogram with corner `0` is at most the
order of `f`. -/
theorem toNat_neg_divisor_le_ellipticOrder (L : PeriodPair) (f : ℂ → ℂ) {z : ℂ}
    (hz : z ∈ L.periodParallelogram 0) : (-divisor f univ z).toNat ≤ L.ellipticOrder f := by
  simpa using L.sum_toNat_neg_divisor_le_ellipticOrder f (t := {z}) (by simpa using hz)

/-- Adding a constant to `f` does not change its order, since `f + c` has the poles of `f`, with
the same orders. -/
@[simp]
theorem ellipticOrder_add_const (L : PeriodPair) (f : ℂ → ℂ) (c : ℂ) :
    L.ellipticOrder (fun z ↦ f z + c) = L.ellipticOrder f := by
  have h := (analyticOnNhd_const (v := c) (s := univ)).negPart_divisor_fun_add_right f
  rw [ellipticOrder_def, ellipticOrder_def]
  refine finsum_mem_congr rfl fun z _ ↦ ?_
  simpa only [negPart_divisor_apply_eq_toNat, Nat.cast_inj] using congrArg (· z) h

/-- Subtracting a constant from `f` does not change its order, since `f - c` has the poles of `f`,
with the same orders. -/
@[simp]
theorem ellipticOrder_sub_const (L : PeriodPair) (f : ℂ → ℂ) (c : ℂ) :
    L.ellipticOrder (fun z ↦ f z - c) = L.ellipticOrder f := by
  simp [sub_eq_add_neg]

/-- The order of `f` depends only on `f` up to equality off a discrete set. -/
theorem ellipticOrder_congr (L : PeriodPair) {f g : ℂ → ℂ} (h : f =ᶠ[codiscrete ℂ] g) :
    L.ellipticOrder f = L.ellipticOrder g := by
  rw [ellipticOrder_def, ellipticOrder_def, divisor_congr_codiscreteWithin h isOpen_univ]

/-- The order of a function periodic under every lattice vector, such as an elliptic function, can
be computed in the period parallelogram with any corner. -/
theorem ellipticOrder_eq_finsum_mem_periodParallelogram (L : PeriodPair) {f : ℂ → ℂ}
    (hf : ∀ l ∈ L.lattice, Function.Periodic f l) (a : ℂ) :
    L.ellipticOrder f = ∑ᶠ z ∈ L.periodParallelogram a, (-divisor f univ z).toNat := by
  rw [ellipticOrder_def]
  exact L.finsum_mem_periodParallelogram_eq (fun l hl z ↦ by rw [(hf l hl).divisor z]) 0 a

/-- A meromorphic function on `ℂ` that is analytic off the lattice and has a pole of order `n` at
`0` has order `n`: the only lattice point in the period parallelogram with corner `0` is `0`. -/
theorem ellipticOrder_eq_of_analyticOnNhd_compl_lattice (L : PeriodPair) {f : ℂ → ℂ}
    (hf : Meromorphic f) (ha : AnalyticOnNhd ℂ f L.latticeᶜ) {n : ℕ}
    (h0 : meromorphicOrderAt f 0 = ((-n : ℤ) : WithTop ℤ)) : L.ellipticOrder f = n := by
  have hmo : MeromorphicOn f univ := meromorphicOn_univ.2 hf
  rw [ellipticOrder_def, finsum_mem_def, finsum_eq_single _ 0 fun z hz ↦ ?_]
  · rw [indicator_of_mem (L.self_mem_periodParallelogram 0), divisor_apply hmo (mem_univ 0), h0,
      WithTop.untop₀_coe]
    omega
  by_cases hzP : z ∈ L.periodParallelogram 0
  · rw [indicator_of_mem hzP, Int.toNat_eq_zero, neg_nonpos, divisor_apply hmo (mem_univ z)]
    have hzl : z ∉ L.lattice := fun h ↦ hz <| L.eq_of_mem_periodParallelogram_of_sub_mem_lattice
      hzP (L.self_mem_periodParallelogram 0) (by rwa [sub_zero])
    exact WithTop.untop₀_nonneg.2 (ha z hzl).meromorphicOrderAt_nonneg
  · rw [indicator_of_notMem hzP]

namespace IsEllipticFunction

variable {L : PeriodPair} {f : ℂ → ℂ}

/-- **Liouville's third theorem.** An elliptic function has as many zeros as poles in a period
parallelogram, counted with multiplicity: its divisor sums to `0` there. -/
theorem finsum_divisor_eq_zero (hf : L.IsEllipticFunction f) (a : ℂ) :
    ∑ᶠ z ∈ L.periodParallelogram a, divisor f univ z = 0 := by
  have hmo : MeromorphicOn f univ := meromorphicOn_univ.2 hf.meromorphic
  have hfin := L.finite_support_divisor_inter_periodParallelogram f a
  -- If `f` vanishes near some point, it does so near every point and its divisor is `0`.
  by_cases htop : ∃ u, meromorphicOrderAt f u = ⊤
  · have h := hf.meromorphic.exists_meromorphicOrderAt_eq_top_iff_forall.1 htop
    exact finsum_mem_eq_zero_of_forall_eq_zero fun z _ ↦ by simp [hmo, h z]
  simp only [not_exists] at htop
  -- Otherwise the residue of `f′ / f` at each point is the order of `f` there, and Liouville's
  -- second theorem for the elliptic function `f′ / f` gives the claim.
  have h := hf.logDeriv.finsum_residue_eq_zero a
  rw [finsum_mem_congr rfl fun z _ ↦ TauCeti.Contour.residue_logDeriv_eq_meromorphicOrderAt
    (hf.meromorphic z) (hmo.coe_divisor_eq_meromorphicOrderAt (mem_univ z) (htop z)).symm,
    TauCeti.finsum_mem_eq_sum_of_support_inter_finite (fun z _ h ↦ by simp [h]) hfin] at h
  rw [TauCeti.finsum_mem_eq_sum_of_support_inter_finite (fun _ _ h ↦ h) hfin]
  exact_mod_cast h

/-- An elliptic function takes every value `c` as often as its order in a period parallelogram,
counted with multiplicity: the zeros of `f - c` there number `ellipticOrder L f`. For a constant
function both sides are `0`. -/
theorem finsum_toNat_divisor_sub_const (hf : L.IsEllipticFunction f) (a c : ℂ) :
    ∑ᶠ z ∈ L.periodParallelogram a, (divisor (fun w ↦ f w - c) univ z).toNat =
      L.ellipticOrder f := by
  set g : ℂ → ℂ := fun w ↦ f w - c with hg_def
  have hg : L.IsEllipticFunction g := hf.sub (.const L c)
  -- `f - c` has the same order as `f`.
  rw [← L.ellipticOrder_sub_const f c, ← hg_def,
    L.ellipticOrder_eq_finsum_mem_periodParallelogram hg.periodic a]
  -- The divisor of `f - c` sums to `0`, so its positive and negative parts have equal sums.
  have hfin := L.finite_support_divisor_inter_periodParallelogram g a
  have hsum : ∑ z ∈ hfin.toFinset, divisor g univ z = 0 := by
    rw [← hg.finsum_divisor_eq_zero a]
    exact (TauCeti.finsum_mem_eq_sum_of_support_inter_finite (fun _ _ h ↦ h) hfin).symm
  rw [TauCeti.finsum_mem_eq_sum_of_support_inter_finite (fun z _ h ↦ by simp [h]) hfin,
    TauCeti.finsum_mem_eq_sum_of_support_inter_finite (fun z _ h ↦ by simp [h]) hfin]
  have hsub : ∑ z ∈ hfin.toFinset, ((divisor g univ z).toNat : ℤ) -
      ∑ z ∈ hfin.toFinset, ((-divisor g univ z).toNat : ℤ) = 0 := by
    rw [← Finset.sum_sub_distrib]
    simpa [Int.toNat_sub_toNat_neg] using hsum
  exact_mod_cast sub_eq_zero.1 hsub

/-- Every pole of an elliptic function has order at most the order of the function: its pole
order is that at the representative of the point in the period parallelogram with corner `0`. -/
theorem neg_ellipticOrder_le_meromorphicOrderAt (hf : L.IsEllipticFunction f) (z : ℂ) :
    ((-L.ellipticOrder f : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f z := by
  obtain ⟨⟨l, hl⟩, hzl, -⟩ := L.existsUnique_add_mem_periodParallelogram 0 z
  have h := L.toNat_neg_divisor_le_ellipticOrder f hzl
  rw [(hf.periodic l hl).divisor z,
    divisor_apply (meromorphicOn_univ.2 hf.meromorphic) (mem_univ z)] at h
  cases hz : meromorphicOrderAt f z with
  | top => exact le_top
  | coe k =>
    rw [hz, WithTop.untop₀_coe] at h
    rw [WithTop.coe_le_coe]
    omega

/-- An elliptic function has order `0` exactly when it has no pole at all. -/
theorem ellipticOrder_eq_zero_iff_forall_meromorphicOrderAt_nonneg
    (hf : L.IsEllipticFunction f) : L.ellipticOrder f = 0 ↔ ∀ z, 0 ≤ meromorphicOrderAt f z := by
  have hmo : MeromorphicOn f univ := meromorphicOn_univ.2 hf.meromorphic
  refine ⟨fun h z ↦ ?_, fun h ↦ ?_⟩
  · -- The divisor is periodic, so it suffices to look at the representative of `z` in `P(0)`.
    obtain ⟨⟨l, hl⟩, hzl, -⟩ := L.existsUnique_add_mem_periodParallelogram 0 z
    refine (hmo.toNat_neg_divisor_apply_eq_zero_iff (mem_univ z)).1 ?_
    rw [← (hf.periodic l hl).divisor z]
    exact Nat.le_zero.1 (h ▸ L.toNat_neg_divisor_le_ellipticOrder f hzl)
  · rw [ellipticOrder_def]
    exact finsum_mem_eq_zero_of_forall_eq_zero fun z _ ↦
      (hmo.toNat_neg_divisor_apply_eq_zero_iff (mem_univ z)).2 (h z)

/-- An elliptic function has order `0` exactly when it is constant off a discrete set. -/
theorem ellipticOrder_eq_zero_iff (hf : L.IsEllipticFunction f) :
    L.ellipticOrder f = 0 ↔ ∃ c : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ c := by
  refine ⟨fun h ↦ hf.exists_eventuallyEq_const
    (hf.ellipticOrder_eq_zero_iff_forall_meromorphicOrderAt_nonneg.1 h), fun ⟨c, hc⟩ ↦ ?_⟩
  rw [L.ellipticOrder_congr hc, ellipticOrder_const]

/-- A non-constant elliptic function has order at least `2`. -/
theorem two_le_ellipticOrder (hf : L.IsEllipticFunction f)
    (hc : ¬ ∃ c : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ c) : 2 ≤ L.ellipticOrder f := by
  have hmo : MeromorphicOn f univ := meromorphicOn_univ.2 hf.meromorphic
  have hfin := L.finite_support_divisor_inter_periodParallelogram f 0
  have h0 : L.ellipticOrder f ≠ 0 := hf.ellipticOrder_eq_zero_iff.not.2 hc
  by_contra h2
  have h1 : ∑ z ∈ hfin.toFinset, (-divisor f univ z).toNat = 1 := by
    rw [← L.ellipticOrder_eq_sum f hfin]
    omega
  -- There is exactly one pole `z₀` in `P(0)`, and it is simple.
  obtain ⟨z₀, hz₀t, hz₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1.trans_ne one_ne_zero)
  have hz₀s := ((Finite.mem_toFinset hfin).1 hz₀t).2
  have hord : meromorphicOrderAt f z₀ = -1 := by
    have hiff := hmo.toNat_neg_divisor_apply_eq_iff (mem_univ z₀) one_ne_zero
    push_cast at hiff
    refine hiff.1 ?_
    have := L.toNat_neg_divisor_le_ellipticOrder f hz₀s
    omega
  -- So the residue at `z₀` is nonzero, against Liouville's second theorem.
  have hsum := hf.sum_residue_eq_zero_of_forall_notMem (a := 0) (t := {z₀}) (by simpa using hz₀s)
    fun z hz hne ↦ (hmo.toNat_neg_divisor_apply_eq_zero_iff (mem_univ z)).1 (by
      have := L.sum_toNat_neg_divisor_le_ellipticOrder f (t := {z₀, z})
        (by simpa [insert_subset_iff] using ⟨hz₀s, hz⟩)
      rw [Finset.sum_pair (by simpa [eq_comm] using hne)] at this
      omega)
  rw [Finset.sum_singleton] at hsum
  exact (TauCeti.Contour.meromorphicOrderAt_lt_zero_iff_residue_ne_zero (hf.meromorphic z₀)
    hord.ge).1 (by rw [hord]; decide) hsum

/-- An elliptic function has order `2` exactly when its poles in a given period parallelogram are
either one double pole or two distinct simple poles. -/
theorem ellipticOrder_eq_two_iff (hf : L.IsEllipticFunction f) (a : ℂ) :
    L.ellipticOrder f = 2 ↔
      (∃ u ∈ L.periodParallelogram a, meromorphicOrderAt f u = -2 ∧
        ∀ z ∈ L.periodParallelogram a, z ≠ u → 0 ≤ meromorphicOrderAt f z) ∨
      ∃ u ∈ L.periodParallelogram a, ∃ v ∈ L.periodParallelogram a, u ≠ v ∧
        meromorphicOrderAt f u = -1 ∧ meromorphicOrderAt f v = -1 ∧
        ∀ z ∈ L.periodParallelogram a, z ≠ u → z ≠ v → 0 ≤ meromorphicOrderAt f z := by
  have hmo : MeromorphicOn f univ := meromorphicOn_univ.2 hf.meromorphic
  -- Everything is expressed by the pole orders `n z`.
  let n (z : ℂ) : ℕ := (-divisor f univ z).toNat
  have h0 (z : ℂ) : 0 ≤ meromorphicOrderAt f z ↔ n z = 0 :=
    (hmo.toNat_neg_divisor_apply_eq_zero_iff (mem_univ z)).symm
  have h1 (z : ℂ) : meromorphicOrderAt f z = -1 ↔ n z = 1 := by
    simpa using (hmo.toNat_neg_divisor_apply_eq_iff (mem_univ z) one_ne_zero).symm
  have h2 (z : ℂ) : meromorphicOrderAt f z = -2 ↔ n z = 2 := by
    simpa using (hmo.toNat_neg_divisor_apply_eq_iff (mem_univ z) two_ne_zero).symm
  have hsum : L.ellipticOrder f = ∑ᶠ z ∈ L.periodParallelogram a, n z :=
    L.ellipticOrder_eq_finsum_mem_periodParallelogram hf.periodic a
  simp only [h0, h1, h2, hsum]
  have hfin := L.finite_support_divisor_inter_periodParallelogram f a
  constructor
  · rw [TauCeti.finsum_mem_eq_sum_of_support_inter_finite (fun z _ h ↦ by simp [n, h]) hfin]
    set t := hfin.toFinset
    have htP (z : ℂ) (hz : z ∈ t) : z ∈ L.periodParallelogram a :=
      ((Finite.mem_toFinset hfin).1 hz).2
    have hout (z : ℂ) (hz : z ∈ L.periodParallelogram a) (hzt : z ∉ t) : n z = 0 := by
      have : divisor f univ z = 0 := by simpa [t, hz] using hzt
      simp [n, this]
    intro h
    -- Some pole `u` contributes `1` or `2`; in the first case another pole `v` contributes `1`.
    obtain ⟨u, hut, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h.trans_ne two_ne_zero)
    rw [← Finset.add_sum_erase _ _ hut] at h
    by_cases h' : ∑ z ∈ t.erase u, n z = 0
    · refine .inl ⟨u, htP u hut, by omega, fun z hz hzu ↦ ?_⟩
      by_cases hzt : z ∈ t
      exacts [Finset.sum_eq_zero_iff.1 h' z (Finset.mem_erase.2 ⟨hzu, hzt⟩), hout z hz hzt]
    · obtain ⟨v, hv, hv0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h'
      rw [← Finset.add_sum_erase _ _ hv] at h
      obtain ⟨hvu, hvt⟩ := Finset.mem_erase.1 hv
      refine .inr ⟨u, htP u hut, v, htP v hvt, hvu.symm, by omega, by omega, fun z hz hzu hzv ↦ ?_⟩
      by_cases hzt : z ∈ t
      exacts [Finset.sum_eq_zero_iff.1 (by omega : ∑ z ∈ (t.erase u).erase v, n z = 0) z
        (Finset.mem_erase.2 ⟨hzv, Finset.mem_erase.2 ⟨hzu, hzt⟩⟩), hout z hz hzt]
  · rintro (⟨u, hu, hu2, h⟩ | ⟨u, hu, v, hv, huv, hu1, hv1, h⟩)
    · rw [finsum_mem_eq_sum_of_subset (t := {u}) _ (fun z hz ↦ ?_) (by simpa using hu),
        Finset.sum_singleton, hu2]
      simpa using not_imp_comm.1 (h z hz.1) hz.2
    · rw [finsum_mem_eq_sum_of_subset (t := {u, v}) _ (fun z hz ↦ ?_)
        (by simpa [insert_subset_iff] using ⟨hu, hv⟩), Finset.sum_pair huv, hu1, hv1]
      by_contra hne
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff,
        not_or] at hne
      exact hz.2 (h z hz.1 hne.1 hne.2)

/-- **The two kinds of elliptic functions of order `2`.** In every period parallelogram, an elliptic
function of order `2` has either one double pole, with residue `0`, and no other pole, or two
distinct simple poles, with opposite nonzero residues, and no other pole. -/
theorem residue_eq_zero_or_eq_neg_of_ellipticOrder_eq_two (hf : L.IsEllipticFunction f)
    (h : L.ellipticOrder f = 2) (a : ℂ) :
    (∃ u ∈ L.periodParallelogram a, meromorphicOrderAt f u = -2 ∧
        TauCeti.Contour.residue f u = 0 ∧
        ∀ z ∈ L.periodParallelogram a, z ≠ u → 0 ≤ meromorphicOrderAt f z) ∨
      ∃ u ∈ L.periodParallelogram a, ∃ v ∈ L.periodParallelogram a, u ≠ v ∧
        meromorphicOrderAt f u = -1 ∧ meromorphicOrderAt f v = -1 ∧
        TauCeti.Contour.residue f u ≠ 0 ∧
        TauCeti.Contour.residue f v = -TauCeti.Contour.residue f u ∧
        ∀ z ∈ L.periodParallelogram a, z ≠ u → z ≠ v → 0 ≤ meromorphicOrderAt f z := by
  refine ((hf.ellipticOrder_eq_two_iff a).1 h).imp ?_ ?_
  · rintro ⟨u, hu, hu2, hpole⟩
    refine ⟨u, hu, hu2, ?_, hpole⟩
    simpa using hf.sum_residue_eq_zero_of_forall_notMem (t := {u}) (by simpa using hu)
      (by simpa using hpole)
  · rintro ⟨u, hu, v, hv, huv, hu1, hv1, hpole⟩
    have hsum := hf.sum_residue_eq_zero_of_forall_notMem (t := {u, v})
      (by simpa [insert_subset_iff] using ⟨hu, hv⟩) (by simpa using hpole)
    rw [Finset.sum_pair huv] at hsum
    refine ⟨u, hu, v, hv, huv, hu1, hv1, ?_, (neg_eq_of_add_eq_zero_right hsum).symm, hpole⟩
    exact (TauCeti.Contour.meromorphicOrderAt_lt_zero_iff_residue_ne_zero (hf.meromorphic u)
      hu1.ge).1 (by rw [hu1]; decide)

end IsEllipticFunction

/-- The order of the derivative of a meromorphic function `f` is a sum over the finitely many zeros
and poles of `f` in the period parallelogram with corner `0`, since `deriv f` has no other
poles. -/
private theorem ellipticOrder_deriv_eq_sum (L : PeriodPair) {f : ℂ → ℂ} (hf : Meromorphic f)
    (hfin : (Function.support (divisor f univ) ∩ L.periodParallelogram 0).Finite) :
    L.ellipticOrder (deriv f) = ∑ z ∈ hfin.toFinset, (-divisor (deriv f) univ z).toNat :=
  (L.ellipticOrder_def _).trans (TauCeti.finsum_mem_eq_sum_of_support_inter_finite
    (fun z _ h ↦ by simp [(meromorphicOn_univ.2 hf).toNat_neg_divisor_deriv z, h]) hfin)

/-- The derivative of a meromorphic function `f` has at most twice as many poles as `f` in the
period parallelogram with corner `0`, counted with multiplicity: a pole of order `k` of `f` is a
pole of order `k + 1 ≤ 2 k` of `deriv f`. -/
theorem ellipticOrder_deriv_le_two_mul (L : PeriodPair) {f : ℂ → ℂ} (hf : Meromorphic f) :
    L.ellipticOrder (deriv f) ≤ 2 * L.ellipticOrder f := by
  have hfin := L.finite_support_divisor_inter_periodParallelogram f 0
  rw [L.ellipticOrder_deriv_eq_sum hf hfin, L.ellipticOrder_eq_sum f hfin, Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ ↦ ?_
  rw [(meromorphicOn_univ.2 hf).toNat_neg_divisor_deriv z]
  split_ifs <;> omega

/-- If a meromorphic function `f` has `m ≠ 0` poles in the period parallelogram with corner `0`,
counted with multiplicity, then `deriv f` has at least `m + 1`: each pole gains one in order. -/
theorem ellipticOrder_add_one_le_ellipticOrder_deriv (L : PeriodPair) {f : ℂ → ℂ}
    (hf : Meromorphic f) (h : L.ellipticOrder f ≠ 0) :
    L.ellipticOrder f + 1 ≤ L.ellipticOrder (deriv f) := by
  have hfin := L.finite_support_divisor_inter_periodParallelogram f 0
  rw [L.ellipticOrder_deriv_eq_sum hf hfin]
  rw [L.ellipticOrder_eq_sum f hfin] at h ⊢
  -- Some pole `z₀` lies in `P(0)`, and it contributes one more to the order of `deriv f`.
  obtain ⟨z₀, hz₀t, hz₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  calc ∑ z ∈ hfin.toFinset, (-divisor f univ z).toNat + 1
      = ∑ z ∈ hfin.toFinset, ((-divisor f univ z).toNat + if z₀ = z then 1 else 0) := by
        simp [Finset.sum_add_distrib, hz₀t]
    _ ≤ ∑ z ∈ hfin.toFinset, (-divisor (deriv f) univ z).toNat := by
        refine Finset.sum_le_sum fun z _ ↦ ?_
        rw [(meromorphicOn_univ.2 hf).toNat_neg_divisor_deriv z]
        split_ifs with h₁ h₂ <;> subst_vars <;> omega

/-- The derivative of a non-constant elliptic function of order `m` has order between `m + 1` and
`2 m`. -/
theorem IsEllipticFunction.ellipticOrder_deriv {L : PeriodPair} {f : ℂ → ℂ}
    (hf : L.IsEllipticFunction f) (hc : ¬ ∃ c : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ c) :
    L.ellipticOrder f + 1 ≤ L.ellipticOrder (deriv f) ∧
      L.ellipticOrder (deriv f) ≤ 2 * L.ellipticOrder f :=
  ⟨L.ellipticOrder_add_one_le_ellipticOrder_deriv hf.meromorphic
    (hf.ellipticOrder_eq_zero_iff.not.2 hc), L.ellipticOrder_deriv_le_two_mul hf.meromorphic⟩

end PeriodPair
