/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Order
import Mathlib.Analysis.Analytic.Polynomial
import TauCeti.Analysis.Meromorphic.PrincipalPart
import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.EvenFunctions
import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.RationalFunction
import TauCeti.FieldTheory.RatFunc.NumDenom
import TauCeti.Topology.Codiscrete

/-!
# The field of elliptic functions in `RatFunc` form

Every elliptic function `f` for a period pair `L` is, off a discrete set, `R(℘) + ℘′ S(℘)` for
rational functions `R, S : RatFunc ℂ` evaluated at the Weierstrass function `℘`
(`PeriodPair.IsEllipticFunction.exists_ratFunc`), and this representation is unique
(`PeriodPair.ratFunc_eq_zero_of_eventuallyEq_zero`). An elliptic function whose germ at `0` is
even is `R(℘)` off a discrete set (`PeriodPair.IsEllipticFunction.exists_ratFunc_of_even`); if its
poles lie on the lattice, it is `p(℘)` for a polynomial `p` with `2 deg p` equal to its order
(`PeriodPair.IsEllipticFunction.exists_polynomial_of_even`).

The existence statements transport the forms `P(℘) / Q(℘)` of
`TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.RationalFunction` to `RatFunc`: the
evaluation of `P / Q` at `℘(z)` is `P(℘(z)) / Q(℘(z))` wherever `Q(℘(z)) ≠ 0`, which holds off a
discrete set. The degree clause holds because a polynomial `p` in `℘` has its only poles on the
lattice, of order `2 deg p` (`PeriodPair.ellipticOrder_eval_weierstrassP`). Uniqueness: replacing
`z` by `-z` turns `R(℘) + ℘′ S(℘)` into `R(℘) - ℘′ S(℘)`, so both `R(℘)` and `S(℘)` vanish off a
discrete set, and a nonzero rational function of `℘` vanishes only on a discrete set
(`PeriodPair.eventually_codiscrete_ratFunc_eval_weierstrassP_ne_zero`).

Evaluation is Mathlib's `RatFunc.eval (RingHom.id ℂ)`, which divides the values of the reduced
numerator and denominator; equalities of meromorphic functions are stated off a discrete set,
since the values at poles and removable singularities carry no meaning.

## Main results

* `PeriodPair.eventually_codiscrete_ratFunc_eval_weierstrassP_ne_zero`: a nonzero rational function
  of `℘` vanishes only on a discrete set.
* `PeriodPair.ellipticOrder_eval_weierstrassP`: the order of `p(℘)` is `2 deg p`.
* `PeriodPair.IsEllipticFunction.exists_ratFunc_of_even`: an even elliptic function is `R(℘)`.
* `PeriodPair.IsEllipticFunction.exists_polynomial_of_even`: an even elliptic function with poles
  only on the lattice is `p(℘)` with `2 deg p` equal to its order.
* `PeriodPair.IsEllipticFunction.exists_ratFunc`: every elliptic function is `R(℘) + ℘′ S(℘)`.
* `PeriodPair.ratFunc_eq_zero_of_eventuallyEq_zero`: the representation `R(℘) + ℘′ S(℘)` is
  unique.

## References

* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 4th ed., Cambridge University
  Press, 1927, §20.51, pp. 448-449.
* E. Freitag and R. Busam, *Complex Analysis*, 2nd ed., Springer, 2009, Propositions V.3.1-V.3.2,
  pp. 268-269, and Theorem V.3.3, p. 270.
* S. Lang, *Elliptic Functions*, 2nd ed., Springer GTM 112, 1987, Chapter 1, §2, Theorem 4, p. 8.
-/

open Filter Polynomial Set
open scoped Topology

public section

namespace PeriodPair

variable (L : PeriodPair)

/-- A nonzero rational function of `℘` vanishes only on a discrete set: so do its reduced
numerator and denominator, as polynomials in `℘`. -/
theorem eventually_codiscrete_ratFunc_eval_weierstrassP_ne_zero {R : RatFunc ℂ} (hR : R ≠ 0) :
    ∀ᶠ z in codiscrete ℂ, R.eval (RingHom.id ℂ) (L.weierstrassP z) ≠ 0 := by
  filter_upwards [L.eventually_codiscrete_eval_weierstrassP_ne_zero (RatFunc.num_ne_zero hR),
    L.eventually_codiscrete_eval_weierstrassP_ne_zero (RatFunc.denom_ne_zero R)] with z h₁ h₂
  rw [RatFunc.eval_id_eq_div]
  exact div_ne_zero h₁ h₂

/-- A rational function of `℘` that vanishes off a discrete set is zero. -/
theorem ratFunc_eq_zero_of_eventually_eval_weierstrassP_eq_zero {R : RatFunc ℂ}
    (h : ∀ᶠ z in codiscrete ℂ, R.eval (RingHom.id ℂ) (L.weierstrassP z) = 0) : R = 0 := by
  by_contra hR
  have hne := L.eventually_codiscrete_ratFunc_eval_weierstrassP_ne_zero hR
  obtain ⟨z, hz, hz'⟩ := ((h.and hne).filter_mono (nhdsNE_le_codiscrete 0)).exists
  exact hz' hz

/-- A nonzero polynomial `p` in `℘` has a pole of order `2 deg p` at every lattice point. -/
theorem meromorphicOrderAt_eval_weierstrassP {P : ℂ[X]} (hP : P ≠ 0) {l : ℂ}
    (hl : l ∈ L.lattice) :
    meromorphicOrderAt (fun z ↦ P.eval (L.weierstrassP z)) l =
      ((-2 * P.natDegree : ℤ) : WithTop ℤ) :=
  TauCeti.meromorphicOrderAt_polynomial_eval (by rw [L.order_weierstrassP l hl]; norm_cast)
    (by norm_num) hP

/-- The order of the elliptic function `p(℘)` is `2 deg p`: its only poles are the lattice points,
each of order `2 deg p`. -/
theorem ellipticOrder_eval_weierstrassP (P : ℂ[X]) :
    L.ellipticOrder (fun z ↦ P.eval (L.weierstrassP z)) = 2 * P.natDegree := by
  rcases eq_or_ne P 0 with rfl | hP
  · simp [ellipticOrder_const]
  have hmo : MeromorphicOn (fun z ↦ P.eval (L.weierstrassP z)) univ :=
    meromorphicOn_univ.2 (L.isEllipticFunction_weierstrassP.polynomial_eval P).meromorphic
  rw [ellipticOrder_def, finsum_mem_def, finsum_eq_single _ 0 fun z hz ↦ ?_]
  · rw [indicator_of_mem (L.self_mem_periodParallelogram 0),
      MeromorphicOn.divisor_apply hmo (mem_univ 0),
      L.meromorphicOrderAt_eval_weierstrassP hP (zero_mem _), WithTop.untop₀_coe]
    omega
  by_cases hzP : z ∈ L.periodParallelogram 0
  · rw [indicator_of_mem hzP, Int.toNat_eq_zero, neg_nonpos,
      MeromorphicOn.divisor_apply hmo (mem_univ z)]
    have hzl : z ∉ L.lattice := fun h ↦ hz <| L.eq_of_mem_periodParallelogram_of_sub_mem_lattice
      hzP (L.self_mem_periodParallelogram 0) (by rwa [sub_zero])
    exact WithTop.untop₀_nonneg.2 ((AnalyticOnNhd.eval_polynomial P _ (mem_univ _)).comp
      (L.analyticOnNhd_weierstrassP z hzl)).meromorphicOrderAt_nonneg
  · rw [indicator_of_notMem hzP]

/-- Off a discrete set, the quotient `P(℘) / Q(℘)` is the evaluation at `℘` of the rational
function `P / Q`: for `Q ≠ 0` this holds wherever `Q(℘) ≠ 0`, and for `Q = 0` both sides are
`0`. -/
private theorem eventually_eval_div_eq_ratFunc_eval (P Q : ℂ[X]) :
    ∀ᶠ z in codiscrete ℂ, P.eval (L.weierstrassP z) / Q.eval (L.weierstrassP z) =
      (algebraMap ℂ[X] (RatFunc ℂ) P / algebraMap ℂ[X] (RatFunc ℂ) Q).eval (RingHom.id ℂ)
        (L.weierstrassP z) := by
  rcases eq_or_ne Q 0 with rfl | hQ
  · simp
  filter_upwards [L.eventually_codiscrete_eval_weierstrassP_ne_zero hQ] with z hz
  rw [TauCeti.RatFunc.eval_algebraMap_div_algebraMap _ (by rwa [eval₂_id]), eval₂_id, eval₂_id]

namespace IsEllipticFunction

variable {L} {f : ℂ → ℂ}

/-- **Even elliptic functions are rational in `℘`** (Whittaker-Watson §20.51; Freitag-Busam
Proposition V.3.2). An elliptic function whose germ at `0` is even agrees off a discrete set with
`R(℘)` for a rational function `R`. -/
theorem exists_ratFunc_of_even (hf : L.IsEllipticFunction f)
    (heven : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f (-z) = f z) :
    ∃ R : RatFunc ℂ, f =ᶠ[codiscrete ℂ] fun z ↦ R.eval (RingHom.id ℂ) (L.weierstrassP z) := by
  obtain ⟨P, Q, -, hPQ⟩ := hf.exists_eventuallyEq_div_of_even heven
  exact ⟨_, hPQ.trans (L.eventually_eval_div_eq_ratFunc_eval P Q)⟩

/-- **Even elliptic functions with poles on the lattice** (Freitag-Busam Proposition V.3.1). An
elliptic function whose germ at `0` is even and which has no poles off the lattice agrees off a
discrete set with `p(℘)` for a polynomial `p` with `2 deg p` equal to the order of `f`. -/
theorem exists_polynomial_of_even (hf : L.IsEllipticFunction f)
    (heven : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f (-z) = f z)
    (hpole : ∀ z ∉ L.lattice, 0 ≤ meromorphicOrderAt f z) :
    ∃ p : ℂ[X], (f =ᶠ[codiscrete ℂ] fun z ↦ p.eval (L.weierstrassP z)) ∧
      2 * p.natDegree = L.ellipticOrder f := by
  obtain ⟨p, hp⟩ := hf.exists_eventuallyEq_eval_weierstrassP_of_even heven hpole
  exact ⟨p, hp, by rw [L.ellipticOrder_congr hp, ellipticOrder_eval_weierstrassP]⟩

/-- **The field of elliptic functions** (Whittaker-Watson §20.51; Lang, Chapter 1, Theorem 4;
Freitag-Busam Theorem V.3.3). Every elliptic function agrees off a discrete set with
`R(℘) + ℘′ S(℘)` for rational functions `R` and `S`. -/
theorem exists_ratFunc (hf : L.IsEllipticFunction f) :
    ∃ R S : RatFunc ℂ, f =ᶠ[codiscrete ℂ] fun z ↦
      R.eval (RingHom.id ℂ) (L.weierstrassP z) +
        L.derivWeierstrassP z * S.eval (RingHom.id ℂ) (L.weierstrassP z) := by
  obtain ⟨P₁, Q₁, P₂, Q₂, -, -, h⟩ := hf.exists_eventuallyEq_div_add_mul_div
  refine ⟨algebraMap ℂ[X] (RatFunc ℂ) P₁ / algebraMap ℂ[X] (RatFunc ℂ) Q₁,
    algebraMap ℂ[X] (RatFunc ℂ) P₂ / algebraMap ℂ[X] (RatFunc ℂ) Q₂, ?_⟩
  filter_upwards [h, L.eventually_eval_div_eq_ratFunc_eval P₁ Q₁,
    L.eventually_eval_div_eq_ratFunc_eval P₂ Q₂] with z hz h₁ h₂
  rw [hz, h₁, h₂]

end IsEllipticFunction

/-- **Uniqueness of the representation `R(℘) + ℘′ S(℘)`.** If `R(℘) + ℘′ S(℘)` vanishes off a
discrete set, then `R = 0` and `S = 0`. -/
theorem ratFunc_eq_zero_of_eventuallyEq_zero (R S : RatFunc ℂ)
    (h : (fun z ↦ R.eval (RingHom.id ℂ) (L.weierstrassP z) +
      L.derivWeierstrassP z * S.eval (RingHom.id ℂ) (L.weierstrassP z)) =ᶠ[codiscrete ℂ] 0) :
    R = 0 ∧ S = 0 := by
  -- the same relation at `-z`, where `℘` takes the same value and `℘′` the opposite one
  have hneg : ∀ᶠ z in codiscrete ℂ, R.eval (RingHom.id ℂ) (L.weierstrassP z) -
      L.derivWeierstrassP z * S.eval (RingHom.id ℂ) (L.weierstrassP z) = 0 := by
    have h' := ((Homeomorph.neg ℂ).preimage_mem_codiscreteWithin (t := univ)).2 h
    rw [preimage_univ] at h'
    filter_upwards [h'] with z hz
    simpa [weierstrassP_neg, derivWeierstrassP_neg, sub_eq_add_neg] using hz
  have hR : ∀ᶠ z in codiscrete ℂ, R.eval (RingHom.id ℂ) (L.weierstrassP z) = 0 := by
    filter_upwards [h, hneg] with z hz hz'
    rw [Pi.zero_apply] at hz
    linear_combination (hz + hz') / 2
  refine ⟨L.ratFunc_eq_zero_of_eventually_eval_weierstrassP_eq_zero hR,
    L.ratFunc_eq_zero_of_eventually_eval_weierstrassP_eq_zero ?_⟩
  filter_upwards [h, hR, L.eventually_codiscrete_derivWeierstrassP_ne_zero] with z hz hz' hd
  rw [Pi.zero_apply, hz', zero_add] at hz
  exact (mul_eq_zero.1 hz).resolve_left hd

end PeriodPair
