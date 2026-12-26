/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.LFunction.Basic
import Mathlib.NumberTheory.LSeries.Injectivity
import TauCeti.AlgebraicGeometry.EllipticCurve.LFunction.Summable

/-!
# Nonvanishing of the `L`-function of a Weierstrass curve at `s = 1`

Let `W` be a Weierstrass curve over a number field, with `L`-series `∑ aₙ n⁻ˢ`
(`WeierstrassCurve.LSeries`). For an elliptic curve the Hasse bound makes the series absolutely
convergent on the half-plane `3 / 2 < re s`, which does not contain `s = 1`. The statement
`L(W, 1) ≠ 0` is therefore about an analytic continuation, and it has to say which one. The
predicate `WeierstrassCurve.LNonvanishingAtOne W` asserts that there is an entire function agreeing
with the `L`-series on the half-plane `3 / 2 < re s` whose value at `1` is not zero. The existence
of the continuation is part of the assertion, so the predicate cannot hold vacuously. It is the
conclusion of rank-zero converse theorems, and the property counted in statements on the proportion
of quadratic twists with nonzero central value.

An entire function is determined by its values on a half-plane, so the continuation is unique: when
the predicate holds, every entire function agreeing with the series on a right half-plane is
nonzero at `1` (`WeierstrassCurve.LNonvanishingAtOne.apply_one_ne_zero`), and for an entire
function agreeing with the series on `3 / 2 < re s` the predicate says exactly that its order of
vanishing at `s = 1` is zero. The predicate also forces the series to converge absolutely
somewhere, so that the coefficients have an entire extension in the sense of
`LSeries.HasEntireExtension`, and every analytic continuation in the sense of
`LSeries.IsContinuationOn` to a domain containing `1` is nonzero there. Finally the predicate
depends only on the formal Dirichlet series `WeierstrassCurve.LFunction`, so it is shared by curves
with the same `L`-function, possibly over different number fields.

The curve is not required to be elliptic. For a singular Weierstrass equation the Euler factors of
`WeierstrassCurve.LFunction` depend on a choice of minimal model, and the predicate is then a
statement about that choice.

## Main definitions

* `WeierstrassCurve.LNonvanishingAtOne W`: the `L`-series of `W` has an entire continuation that
  does not vanish at `s = 1`.

## Main results

* `WeierstrassCurve.LNonvanishingAtOne.apply_one_ne_zero`: every entire function agreeing with the
  `L`-series on a right half-plane is then nonzero at `1`.
* `WeierstrassCurve.lNonvanishingAtOne_iff_apply_one_ne_zero` and
  `WeierstrassCurve.lNonvanishingAtOne_iff_analyticOrderAt_eq_zero`: the predicate read on a given
  entire continuation, as nonvanishing and as order of vanishing zero.
* `WeierstrassCurve.lNonvanishingAtOne_iff_exists_analyticOrderNatAt_eq_zero` characterizes
  nonvanishing by the existence of an entire continuation of analytic rank zero.
* `WeierstrassCurve.LNonvanishingAtOne.hasEntireExtension`: the coefficients have an entire
  extension.
* `WeierstrassCurve.LNonvanishingAtOne.apply_one_ne_zero_of_isContinuationOn`: every analytic
  continuation of the `L`-series to a domain containing `1` is nonzero at `1`.
* `WeierstrassCurve.lNonvanishingAtOne_congr`: curves with the same `L`-function share the
  predicate.

## References

* A. Burungale, Y. Tian, *A rank zero p-converse to a theorem of Gross–Zagier, Kolyvagin and
  Rubin*, Ann. of Math. 203 (2026), Theorem 1.1, whose conclusion is this nonvanishing.
* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], Appendix C, §16.
-/

public section

namespace WeierstrassCurve

variable {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K)

/-- **The `L`-function of `W` does not vanish at `s = 1`**: there is an entire function `F`
agreeing with the `L`-series `∑ aₙ n⁻ˢ` of `W` (`WeierstrassCurve.LSeries`) on the half-plane
`3 / 2 < re s`, and `F 1 ≠ 0`. The half-plane does not contain `s = 1`, so the value there is that
of a continuation, whose existence is part of the assertion; by the identity theorem every entire
continuation is nonzero at `1` (`WeierstrassCurve.LNonvanishingAtOne.apply_one_ne_zero`). -/
def LNonvanishingAtOne : Prop :=
  ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ s : ℂ, 3 / 2 < s.re → F s = W.LSeries s) ∧ F 1 ≠ 0

variable {W}

/-- The `L`-function of `W` does not vanish at `s = 1` exactly when some entire function agrees
with the `L`-series of `W` on `3 / 2 < re s` and is nonzero at `1`. -/
theorem lNonvanishingAtOne_def :
    W.LNonvanishingAtOne ↔
      ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ s : ℂ, 3 / 2 < s.re → F s = W.LSeries s) ∧ F 1 ≠ 0 :=
  Iff.rfl

namespace LNonvanishingAtOne

/-- **Every entire continuation is nonzero at `1`**: if the `L`-function of `W` does not vanish at
`s = 1`, then every entire function agreeing with the `L`-series of `W` on some right half-plane
`c < re s` is nonzero at `1`. -/
theorem apply_one_ne_zero (h : W.LNonvanishingAtOne) {G : ℂ → ℂ} {c : ℝ}
    (hG : Differentiable ℂ G) (hGW : ∀ s : ℂ, c < s.re → G s = W.LSeries s) : G 1 ≠ 0 := by
  obtain ⟨F, hF, hFW, hF₁⟩ := h
  -- `F` and `G` agree on the half-plane `max c (3 / 2) < re s`, hence everywhere.
  have hFG : F = G :=
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr hF).eq_of_eventuallyEq
      (Complex.analyticOnNhd_univ_iff_differentiable.mpr hG)
      (z₀ := ((max c (3 / 2) + 1 : ℝ) : ℂ))
      (Filter.eventuallyEq_of_mem (s := {s : ℂ | max c (3 / 2) < s.re})
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
          (by simpa only [Set.mem_ofPred_eq, Complex.ofReal_re] using lt_add_one (max c (3 / 2))))
        fun s hs ↦ (hFW s ((le_max_right _ _).trans_lt hs)).trans
          (hGW s ((le_max_left _ _).trans_lt hs)).symm)
  exact hFG ▸ hF₁

/-- If the `L`-function of `W` does not vanish at `s = 1`, then the coefficients of its `L`-series
have an entire extension: the series converges absolutely on some right half-plane, and extends
from there to an entire function. -/
theorem hasEntireExtension (h : W.LNonvanishingAtOne) :
    LSeries.HasEntireExtension ((↑) ∘ W.LFunction) := by
  have hlt : LSeries.abscissaOfAbsConv ((↑) ∘ W.LFunction) < ⊤ := by
    -- Otherwise the series is the junk value `0` everywhere, with entire continuation `0`.
    refine lt_top_iff_ne_top.mpr fun htop ↦ h.apply_one_ne_zero (G := fun _ ↦ 0) (c := 0)
      (differentiable_const 0) (fun s _ ↦ ?_) rfl
    simp [WeierstrassCurve.LSeries, LSeries_eq_zero_of_abscissaOfAbsConv_eq_top htop]
  obtain ⟨F, hF, hFW, -⟩ := h
  exact .of_extension_of_eq_on_lt_re hlt hF fun {s} hs ↦ by
    simpa only [WeierstrassCurve.LSeries] using hFW s hs

/-- If the `L`-function of `W` does not vanish at `s = 1`, then every analytic continuation of the
`L`-series of `W` to a connected open set containing `1` (`LSeries.IsContinuationOn`) is nonzero
at `1`. -/
theorem apply_one_ne_zero_of_isContinuationOn (h : W.LNonvanishingAtOne) {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ W.LFunction) F U) (h₁ : 1 ∈ U) : F 1 ≠ 0 := by
  obtain ⟨G, hG⟩ := h.hasEntireExtension.exists_isContinuationOn_univ
  obtain ⟨σ, hσ, -⟩ := EReal.exists_between_coe_real hG.abscissaOfAbsConv_lt_top
  rw [hF.eqOn_of_subset hG (Set.subset_univ U) h₁]
  exact h.apply_one_ne_zero (c := σ)
    (Complex.analyticOnNhd_univ_iff_differentiable.mp hG.analyticOnNhd) fun s hs ↦
      hG.eq_LSeries (Set.mem_univ s) (hσ.trans (by exact_mod_cast hs))

end LNonvanishingAtOne

/-- For an entire function `F` agreeing with the `L`-series of `W` on `3 / 2 < re s`, the
`L`-function of `W` does not vanish at `s = 1` exactly when `F 1 ≠ 0`. -/
theorem lNonvanishingAtOne_iff_apply_one_ne_zero {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hFW : ∀ s : ℂ, 3 / 2 < s.re → F s = W.LSeries s) : W.LNonvanishingAtOne ↔ F 1 ≠ 0 :=
  ⟨fun h ↦ h.apply_one_ne_zero hF hFW, fun h ↦ ⟨F, hF, hFW, h⟩⟩

/-- For an entire function `F` agreeing with the `L`-series of `W` on `3 / 2 < re s`, the
`L`-function of `W` does not vanish at `s = 1` exactly when `F` has order of vanishing zero at
`1`. -/
theorem lNonvanishingAtOne_iff_analyticOrderAt_eq_zero {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hFW : ∀ s : ℂ, 3 / 2 < s.re → F s = W.LSeries s) :
    W.LNonvanishingAtOne ↔ analyticOrderAt F 1 = 0 := by
  rw [lNonvanishingAtOne_iff_apply_one_ne_zero hF hFW, (hF.analyticAt 1).analyticOrderAt_eq_zero]

/-- Nonvanishing at one is equivalent to the existence of an entire continuation of analytic
rank zero. Although `analyticOrderNatAt` also returns zero at points of infinite order, an
entire continuation of this `L`-series cannot have infinite order at `1`. -/
theorem lNonvanishingAtOne_iff_exists_analyticOrderNatAt_eq_zero :
    W.LNonvanishingAtOne ↔ ∃ F : ℂ → ℂ,
      LSeries.IsContinuationOn ((↑) ∘ W.LFunction) F Set.univ ∧ analyticOrderNatAt F 1 = 0 := by
  constructor
  · intro h
    obtain ⟨F, hF⟩ := h.hasEntireExtension.exists_isContinuationOn_univ
    refine ⟨F, hF, ((hF.analyticOnNhd 1 (Set.mem_univ _)).analyticOrderNatAt_eq_zero).mpr ?_⟩
    exact Or.inl (h.apply_one_ne_zero_of_isContinuationOn hF (Set.mem_univ _))
  · rintro ⟨F, hF, h₀⟩
    have hdiff := Complex.analyticOnNhd_univ_iff_differentiable.mp hF.analyticOnNhd
    have hseries (s : ℂ) (hs : 3 / 2 < s.re) : F s = W.LSeries s :=
      hF.eq_LSeries (Set.mem_univ _) (W.abscissaOfAbsConv_LFunction_le.trans_lt
        (EReal.coe_lt_coe_iff.mpr hs))
    rw [lNonvanishingAtOne_iff_analyticOrderAt_eq_zero hdiff hseries]
    rw [analyticOrderNatAt, ENat.toNat_eq_zero] at h₀
    exact h₀.resolve_right (W.analyticOrderAt_ne_top_of_isContinuationOn hF (Set.mem_univ _))

/-- Weierstrass curves with the same `L`-function, possibly over different number fields, have
`L`-functions that vanish or not at `s = 1` together. -/
theorem lNonvanishingAtOne_congr {K' : Type*} [Field K'] [NumberField K']
    {W' : WeierstrassCurve K'} (h : W.LFunction = W'.LFunction) :
    W.LNonvanishingAtOne ↔ W'.LNonvanishingAtOne := by
  simp only [lNonvanishingAtOne_def, WeierstrassCurve.LSeries, h]

end WeierstrassCurve
