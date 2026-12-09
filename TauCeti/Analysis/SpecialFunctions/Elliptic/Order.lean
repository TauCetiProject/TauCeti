/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.Liouville
import Mathlib.Analysis.Meromorphic.RCLike
import TauCeti.Analysis.Contour.Residue.LogDeriv

/-!
# The order of an elliptic function and Liouville's third theorem

The **order** `PeriodPair.ellipticOrder L f` of a function `f : ℂ → ℂ` for a period pair `L` is
the number of poles of `f` in the half-open period parallelogram with corner `0`, counted with
multiplicity (Whittaker–Watson §20.13, p. 432; Freitag–Busam V.1.5, p. 257). For an elliptic
function it can be computed in any period parallelogram
(`PeriodPair.IsEllipticFunction.ellipticOrder_eq_finsum_mem_periodParallelogram`), because the
divisor of an elliptic function is periodic (`PeriodPair.IsEllipticFunction.periodic_divisor`).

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
* `PeriodPair.IsEllipticFunction.ellipticOrder_eq_zero_iff`: an elliptic function has order `0`
  exactly when it is constant off a discrete set.
* `PeriodPair.IsEllipticFunction.two_le_ellipticOrder`: a non-constant elliptic function has
  order at least `2` (Whittaker–Watson §20.13, p. 432; Freitag–Busam Proposition V.1.6, p. 257),
  because a single simple pole would carry a nonzero residue, against Liouville's second theorem.
* `PeriodPair.ellipticOrder_add_one_le_ellipticOrder_deriv` and
  `PeriodPair.ellipticOrder_deriv_le_two_mul`: a meromorphic function of order `m ≠ 0` has a
  derivative of order between `m + 1` and `2 m` (Freitag–Busam Exercise V.2.4, p. 267), since a
  pole of order `k` of `f` is a pole of order `k + 1` of its derivative. With
  `ellipticOrder_eq_zero_iff` this applies to every non-constant elliptic function.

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

/-- On a finite set `t` of points of `s` containing the zeros and poles of `f` in `s`, a sum over
`s` of a quantity vanishing where the divisor of `f` vanishes is the sum over `t`. -/
private theorem finsum_mem_comp_divisor_eq_sum {M : Type*} [AddCommMonoid M] {φ : ℤ → M}
    (hφ : φ 0 = 0) {f : ℂ → ℂ} {s : Set ℂ} (hfin : (Function.support (divisor f univ) ∩ s).Finite) :
    ∑ᶠ z ∈ s, φ (divisor f univ z) = ∑ z ∈ hfin.toFinset, φ (divisor f univ z) := by
  refine finsum_mem_eq_sum_of_subset _ (fun z hz ↦ ?_) fun z hz ↦ ?_
  · rw [Finite.coe_toFinset]
    refine ⟨fun h ↦ hz.2 ?_, hz.1⟩
    simp only [h, hφ]
  · rw [Finite.coe_toFinset] at hz
    exact hz.2

/-- A meromorphic function has no pole where its divisor is not negative. -/
private theorem meromorphicOrderAt_nonneg_of_toNat_neg_divisor_eq_zero {f : ℂ → ℂ}
    (hf : Meromorphic f) {z : ℂ} (h : (-divisor f univ z).toNat = 0) :
    0 ≤ meromorphicOrderAt f z :=
  ((meromorphicOn_univ.2 hf).negPart_divisor_apply_eq_zero_iff (mem_univ z)).1 (by
    rw [Function.locallyFinsuppWithin.negPart_apply, negPart_def]
    omega)

/-- The pole order of the derivative of a meromorphic function: a pole of order `k` of `f` is a
pole of order `k + 1` of `deriv f`, and `deriv f` has no other poles. -/
private theorem toNat_neg_divisor_deriv {f : ℂ → ℂ} (hf : Meromorphic f) (z : ℂ) :
    (-divisor (deriv f) univ z).toNat =
      if (-divisor f univ z).toNat = 0 then 0 else (-divisor f univ z).toNat + 1 := by
  have hmo : MeromorphicOn f univ := meromorphicOn_univ.2 hf
  rw [divisor_apply hmo.deriv (mem_univ z), divisor_apply hmo (mem_univ z)]
  by_cases h : 0 ≤ meromorphicOrderAt f z
  · -- Off the poles of `f`, `f` agrees near `z` with an analytic function, and so does `deriv f`.
    obtain ⟨g, hg, hfg⟩ := (hf z).meromorphicOrderAt_nonneg_iff.1 h
    have h' : 0 ≤ meromorphicOrderAt (deriv f) z := by
      rw [meromorphicOrderAt_congr hfg.nhdsNE_deriv]
      exact hg.deriv.meromorphicOrderAt_nonneg
    have hnn {x : WithTop ℤ} (hx : 0 ≤ x) : (-x.untop₀).toNat = 0 := by
      induction x using WithTop.recTopCoe with
      | top => simp
      | coe n => simpa using (WithTop.coe_nonneg.1 hx)
    simp [hnn h, hnn h']
  · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 (not_le.1 h).ne_top
    have hneg : n < 0 := WithTop.coe_lt_coe.1 (hn ▸ not_le.1 h)
    rw [← hn, meromorphicOrderAt_deriv_eq_sub_one (by exact_mod_cast hneg.ne) hn.symm,
      WithTop.untop₀_coe, WithTop.untop₀_coe]
    split_ifs <;> omega

namespace IsEllipticFunction

variable {L : PeriodPair} {f : ℂ → ℂ}

/-- The divisor of an elliptic function has every lattice vector as a period. -/
theorem periodic_divisor (hf : L.IsEllipticFunction f) {l : ℂ} (hl : l ∈ L.lattice) :
    Function.Periodic (divisor f univ) l := fun z ↦ by
  have h := divisor_fun_comp_add_const_eq_divisor (U := univ) (c := l) (x := z + l) (f := f)
  rw [univ_add (singleton_nonempty l), add_sub_cancel_right, funext (hf.periodic l hl)] at h
  exact h.symm

/-- The order of an elliptic function can be computed in the period parallelogram with any
corner. -/
theorem ellipticOrder_eq_finsum_mem_periodParallelogram (hf : L.IsEllipticFunction f) (a : ℂ) :
    L.ellipticOrder f = ∑ᶠ z ∈ L.periodParallelogram a, (-divisor f univ z).toNat := by
  rw [ellipticOrder_def]
  exact L.finsum_mem_periodParallelogram_eq (fun l hl z ↦ by rw [hf.periodic_divisor hl z]) 0 a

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
    finsum_mem_comp_divisor_eq_sum Int.cast_zero hfin] at h
  have hid := finsum_mem_comp_divisor_eq_sum (φ := id) rfl hfin
  simp only [id] at hid
  rw [hid]
  exact_mod_cast h

/-- An elliptic function takes every value `c` as often as its order in a period parallelogram,
counted with multiplicity: the zeros of `f - c` there number `ellipticOrder L f`. For a constant
function both sides are `0`. -/
theorem finsum_toNat_divisor_sub_const (hf : L.IsEllipticFunction f) (a c : ℂ) :
    ∑ᶠ z ∈ L.periodParallelogram a, (divisor (fun w ↦ f w - c) univ z).toNat =
      L.ellipticOrder f := by
  set g : ℂ → ℂ := fun w ↦ f w - c with hg_def
  have hg : L.IsEllipticFunction g := hf.sub (.const L c)
  -- `f - c` has the same poles as `f`, with the same orders.
  have hpole (z : ℂ) : (-divisor g univ z).toNat = (-divisor f univ z).toNat := by
    have h := congrArg (· z)
      ((analyticOnNhd_const (v := -c) (s := univ)).negPart_divisor_fun_add_right f)
    simp only [Function.locallyFinsuppWithin.negPart_apply, ← sub_eq_add_neg, ← hg_def] at h
    rw [negPart_def, negPart_def] at h
    omega
  rw [hf.ellipticOrder_eq_finsum_mem_periodParallelogram a,
    ← finsum_mem_congr rfl fun z _ ↦ hpole z]
  -- The divisor of `f - c` sums to `0`, so its positive and negative parts have equal sums.
  have hfin := L.finite_support_divisor_inter_periodParallelogram g a
  have hsum : ∑ z ∈ hfin.toFinset, divisor g univ z = 0 := by
    rw [← hg.finsum_divisor_eq_zero a]
    exact (finsum_mem_comp_divisor_eq_sum (φ := id) rfl hfin).symm
  rw [finsum_mem_comp_divisor_eq_sum (φ := Int.toNat) rfl hfin,
    finsum_mem_comp_divisor_eq_sum (φ := fun n ↦ (-n).toNat) rfl hfin]
  have hsub : ∑ z ∈ hfin.toFinset, ((divisor g univ z).toNat : ℤ) -
      ∑ z ∈ hfin.toFinset, ((-divisor g univ z).toNat : ℤ) = 0 := by
    rw [← Finset.sum_sub_distrib]
    simpa [Int.toNat_sub_toNat_neg] using hsum
  exact_mod_cast sub_eq_zero.1 hsub

/-- An elliptic function of order `0` has no pole at all. -/
private theorem meromorphicOrderAt_nonneg_of_ellipticOrder_eq_zero (hf : L.IsEllipticFunction f)
    (h : L.ellipticOrder f = 0) (z : ℂ) : 0 ≤ meromorphicOrderAt f z := by
  have hfin := L.finite_support_divisor_inter_periodParallelogram f 0
  rw [ellipticOrder_def, finsum_mem_comp_divisor_eq_sum (φ := fun n ↦ (-n).toNat) rfl hfin,
    Finset.sum_eq_zero_iff] at h
  -- The divisor is periodic, so it suffices to look at the representative of `z` in `P(0)`.
  obtain ⟨⟨l, hl⟩, hzl, -⟩ := L.existsUnique_add_mem_periodParallelogram 0 z
  refine meromorphicOrderAt_nonneg_of_toNat_neg_divisor_eq_zero hf.meromorphic ?_
  rw [← hf.periodic_divisor hl z]
  by_cases hs : z + l ∈ Function.support (divisor f univ)
  · exact h (z + l) ((Finite.mem_toFinset hfin).2 ⟨hs, hzl⟩)
  · simp [Function.notMem_support.1 hs]

/-- An elliptic function has order `0` exactly when it is constant off a discrete set. -/
theorem ellipticOrder_eq_zero_iff (hf : L.IsEllipticFunction f) :
    L.ellipticOrder f = 0 ↔ ∃ c : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ c := by
  refine ⟨fun h ↦ hf.exists_eventuallyEq_const
    (hf.meromorphicOrderAt_nonneg_of_ellipticOrder_eq_zero h), fun ⟨c, hc⟩ ↦ ?_⟩
  rw [ellipticOrder_def, divisor_congr_codiscreteWithin hc isOpen_univ]
  simp

/-- A non-constant elliptic function has order at least `2`. -/
theorem two_le_ellipticOrder (hf : L.IsEllipticFunction f)
    (hc : ¬ ∃ c : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ c) : 2 ≤ L.ellipticOrder f := by
  have hmo : MeromorphicOn f univ := meromorphicOn_univ.2 hf.meromorphic
  have hfin := L.finite_support_divisor_inter_periodParallelogram f 0
  have h0 : L.ellipticOrder f ≠ 0 := hf.ellipticOrder_eq_zero_iff.not.2 hc
  by_contra h2
  have h1 : ∑ z ∈ hfin.toFinset, (-divisor f univ z).toNat = 1 := by
    rw [← finsum_mem_comp_divisor_eq_sum (φ := fun n ↦ (-n).toNat) rfl hfin, ← ellipticOrder_def]
    omega
  -- There is exactly one pole `z₀` in `P(0)`, and it is simple.
  obtain ⟨z₀, hz₀t, hz₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1.trans_ne one_ne_zero)
  have hz₀s := ((Finite.mem_toFinset hfin).1 hz₀t).2
  have hle (z : ℂ) (hz : z ∈ hfin.toFinset) (hne : z ≠ z₀) :
      (-divisor f univ z₀).toNat + (-divisor f univ z).toNat ≤ 1 := by
    have := Finset.sum_le_sum_of_subset (f := fun z ↦ (-divisor f univ z).toNat)
      (Finset.insert_subset hz₀t (Finset.singleton_subset_iff.2 hz))
    rwa [Finset.sum_pair hne.symm, h1] at this
  have hord : meromorphicOrderAt f z₀ = -1 := by
    have hd : divisor f univ z₀ = -1 := by
      have := Finset.single_le_sum (f := fun z ↦ (-divisor f univ z).toNat)
        (fun _ _ ↦ Nat.zero_le _) hz₀t
      simp only [h1] at this
      omega
    have htop : meromorphicOrderAt f z₀ ≠ ⊤ := fun h ↦ by simp [hmo, h] at hd
    rw [← hmo.coe_divisor_eq_meromorphicOrderAt (mem_univ z₀) htop, hd]
    rfl
  -- Every other point of `P(0)` is not a pole, so carries no residue.
  have hres (z : ℂ) (hz : z ∈ L.periodParallelogram 0) (hne : z ≠ z₀) :
      TauCeti.Contour.residue f z = 0 := by
    refine TauCeti.Contour.residue_eq_zero_of_meromorphicOrderAt_nonneg (hf.meromorphic z)
      (meromorphicOrderAt_nonneg_of_toNat_neg_divisor_eq_zero hf.meromorphic ?_)
    by_cases hs : z ∈ Function.support (divisor f univ)
    · have := hle z ((Finite.mem_toFinset hfin).2 ⟨hs, hz⟩) hne
      omega
    · simp [Function.notMem_support.1 hs]
  -- So the residues in `P(0)` add up to the nonzero residue at the simple pole `z₀`, against
  -- Liouville's second theorem.
  have hsum := hf.finsum_residue_eq_zero 0
  rw [finsum_mem_eq_sum_of_subset (t := {z₀}) _ (fun z hz ↦ by
      by_contra hne
      exact hz.2 (hres z hz.1 (by simpa using hne)))
    (by simpa using hz₀s), Finset.sum_singleton,
    TauCeti.Contour.residue_eq_meromorphicTrailingCoeffAt_of_order_eq_neg_one hord] at hsum
  exact (hf.meromorphic z₀).meromorphicTrailingCoeffAt_ne_zero (by simp [hord]) hsum

end IsEllipticFunction

/-- The derivative of a meromorphic function `f` has at most twice as many poles as `f` in the
period parallelogram with corner `0`, counted with multiplicity: a pole of order `k` of `f` is a
pole of order `k + 1 ≤ 2 k` of `deriv f`. -/
theorem ellipticOrder_deriv_le_two_mul (L : PeriodPair) {f : ℂ → ℂ} (hf : Meromorphic f) :
    L.ellipticOrder (deriv f) ≤ 2 * L.ellipticOrder f := by
  have hfin := L.finite_support_divisor_inter_periodParallelogram f 0
  rw [ellipticOrder_def, ellipticOrder_def,
    finsum_mem_eq_sum_of_subset (t := hfin.toFinset) _ (fun z hz ↦ ?_) fun z hz ↦ ?_,
    finsum_mem_comp_divisor_eq_sum (φ := fun n ↦ (-n).toNat) rfl hfin, Finset.mul_sum]
  · refine Finset.sum_le_sum fun z _ ↦ ?_
    rw [toNat_neg_divisor_deriv hf z]
    split_ifs <;> omega
  · rw [Finite.coe_toFinset]
    refine ⟨fun h ↦ hz.2 ?_, hz.1⟩
    simp [toNat_neg_divisor_deriv hf z, h]
  · rw [Finite.coe_toFinset] at hz
    exact hz.2

/-- If a meromorphic function `f` has `m ≠ 0` poles in the period parallelogram with corner `0`,
counted with multiplicity, then `deriv f` has at least `m + 1`: each pole gains one in order. -/
theorem ellipticOrder_add_one_le_ellipticOrder_deriv (L : PeriodPair) {f : ℂ → ℂ}
    (hf : Meromorphic f) (h : L.ellipticOrder f ≠ 0) :
    L.ellipticOrder f + 1 ≤ L.ellipticOrder (deriv f) := by
  have hfin := L.finite_support_divisor_inter_periodParallelogram f 0
  have hsupp : ∀ z ∈ L.periodParallelogram 0 ∩
      Function.support fun z ↦ (-divisor (deriv f) univ z).toNat,
      z ∈ (hfin.toFinset : Set ℂ) := fun z hz ↦ by
    rw [Finite.coe_toFinset]
    refine ⟨fun h ↦ hz.2 ?_, hz.1⟩
    simp [toNat_neg_divisor_deriv hf z, h]
  rw [ellipticOrder_def, ellipticOrder_def,
    finsum_mem_eq_sum_of_subset (t := hfin.toFinset) _ hsupp fun z hz ↦ ?_,
    finsum_mem_comp_divisor_eq_sum (φ := fun n ↦ (-n).toNat) rfl hfin] at *
  · -- Some pole `z₀` lies in `P(0)`, and it contributes one more to the order of `deriv f`.
    obtain ⟨z₀, hz₀t, hz₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    calc ∑ z ∈ hfin.toFinset, (-divisor f univ z).toNat + 1
        = ∑ z ∈ hfin.toFinset, ((-divisor f univ z).toNat + if z₀ = z then 1 else 0) := by
          simp [Finset.sum_add_distrib, hz₀t]
      _ ≤ ∑ z ∈ hfin.toFinset, (-divisor (deriv f) univ z).toNat := by
          refine Finset.sum_le_sum fun z _ ↦ ?_
          rw [toNat_neg_divisor_deriv hf z]
          split_ifs with h₁ h₂ <;> subst_vars <;> omega
  · rw [Finite.coe_toFinset] at hz
    exact hz.2

end PeriodPair
