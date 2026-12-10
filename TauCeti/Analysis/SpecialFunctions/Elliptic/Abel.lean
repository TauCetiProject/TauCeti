/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.Order
import Mathlib.Analysis.Meromorphic.IsolatedZeros
import Mathlib.Analysis.Meromorphic.RCLike
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Analysis.Calculus.LogDeriv
import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair
import TauCeti.Analysis.Contour.LogDerivFTC
import TauCeti.Analysis.Contour.Residue.LogDeriv
import TauCeti.Analysis.Contour.Winding.Integer
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Basic

/-!
# Abel's condition for elliptic functions

The zeros of an elliptic function `f` in a period parallelogram, minus its poles, counted with
multiplicity, add up to a vector of the period lattice:
`∑_{z ∈ P(a)} ord_z(f) · z ∈ Λ` for every corner `a`
(`PeriodPair.IsEllipticFunction.finsum_divisor_mul_mem_lattice`; Whittaker–Watson §20.14). For a
function vanishing identically off a discrete set the divisor is `0` and the sum is `0`.

The proof integrates `z f′(z) / f(z)` along the boundary of a period parallelogram whose frontier
avoids the zeros and poles of `f`. The residue of `z f′ / f` at `z` is `ord_z(f) · z`. Along a pair
of opposite edges the integrand changes by `ω f′ / f`, and the integral of `f′ / f` along an edge
from `b` to `b + ω` is `2πi` times the winding number about `0` of the closed curve that `f` traces
along it, an integer. So the boundary integral is `2πi (n₂ ω₁ - n₁ ω₂)` with integers `n₁, n₂`.
Changing the corner moves each point of the parallelogram by a lattice vector, which changes the
sum by a lattice vector (`PeriodPair.finsum_mem_periodParallelogram_intCast_mul_sub_mem_lattice`).

## Main statements

* `TauCeti.Contour.exists_int_mul_integral_logDeriv_segment`: along a segment from `b` to `b + ω`
  on which `f` is analytic and nonzero, with `f (b + ω) = f b`, the integral of `ω f′ / f` is `2πi`
  times an integer.
* `PeriodPair.finsum_mem_periodParallelogram_intCast_mul_sub_mem_lattice`: for an integer weight
  periodic under the lattice, the weighted sums of the points of two period parallelograms differ
  by a lattice vector.
* `PeriodPair.IsEllipticFunction.finsum_divisor_mul_mem_lattice`: **Abel's condition**.

## References

* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, §20.14, p. 433.
* S. Lang, *Elliptic Functions*, 2nd ed., Springer GTM 112, Chapter 1, §1, Theorem 3, p. 7.
* D. F. Lawden, *Elliptic Functions and Applications*, Springer, (8.2.9)–(8.2.11), p. 211.
-/

public section

open Filter Set Complex MeromorphicOn TauCeti.Contour
open scoped Real

namespace TauCeti.Contour

/-- **The logarithmic derivative along a segment with equal end values.** If `f` takes the same
value at `b` and `b + ω` and is analytic and nonzero along the segment `t ↦ b + t ω`,
`t ∈ [0, 1]`, then `ω ∫₀¹ (f′ / f)(b + t ω) dt` is `2πi` times an integer: the winding number about
`0` of the closed curve that `f` traces along the segment. -/
theorem exists_int_mul_integral_logDeriv_segment {f : ℂ → ℂ} {b ω : ℂ} (hper : f (b + ω) = f b)
    (hfe : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ f (b + t * ω))
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, f (b + t * ω) ≠ 0) :
    ∃ n : ℤ, ω * ∫ t in (0 : ℝ)..1, logDeriv f (b + t * ω) = 2 * π * I * n := by
  let γ : ℝ → ℂ := fun t ↦ b + t * ω
  have hγd (t : ℝ) : HasDerivAt γ ω t := by
    simpa [γ] using ((hasDerivAt_id (t : ℝ)).ofReal_comp.mul_const ω).const_add b
  have hγ : AbsolutelyContinuousOnInterval γ 0 1 :=
    (ContDiff.locallyLipschitz (contDiff_const.add (ofRealCLM.contDiff.mul contDiff_const) :
      ContDiff ℝ 1 γ)).absolutelyContinuousOnInterval 0 1
  have hw := hγ.windingNumber_comp_eq_integral_logDeriv (h := f)
    (fun t ht ↦ hfe t (by simpa using ht)) (fun t ht ↦ hne t (by simpa using ht))
  simp only [(hγd _).deriv, smul_eq_mul] at hw
  obtain ⟨n, hn⟩ := exists_int_windingNumber_of_closed (γ := f ∘ γ) (w := 0) (a := 0) (b := 1)
    (P := ∅) (by simp [γ, hper]) countable_empty
    (fun t ht ↦ (ContinuousAt.comp (g := f) (f := γ) (hfe t (by simpa using ht)).continuousAt
      (hγd t).continuousAt).continuousWithinAt)
    (fun t ht ↦ ((hfe t ⟨by simpa using ht.1.1.le, by simpa using ht.1.2.le⟩).differentiableAt
      |>.restrictScalars ℝ).comp t (hγd t).differentiableAt)
    (fun t ht ↦ hne t (by simpa using ht))
  refine ⟨n, ?_⟩
  rw [hn] at hw
  have h2πI : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [← intervalIntegral.integral_const_mul, hw, ← mul_assoc, mul_inv_cancel₀ h2πI, one_mul]

end TauCeti.Contour

namespace PeriodPair

variable {L : PeriodPair}

/-- **Changing the corner of a period parallelogram.** If an integer weight `D` is periodic under
the lattice, then the weighted sums `∑ D(z) z` over the period parallelograms with corners `a`
and `b` differ by a lattice vector. If `D` has infinitely many nonzero values in a period
parallelogram, both sums are `0` by the convention for infinite sums `finsum`. -/
theorem finsum_mem_periodParallelogram_intCast_mul_sub_mem_lattice {D : ℂ → ℤ}
    (hD : ∀ l ∈ L.lattice, Function.Periodic D l) (a b : ℂ) :
    (∑ᶠ z ∈ L.periodParallelogram a, (D z : ℂ) * z) -
      ∑ᶠ z ∈ L.periodParallelogram b, (D z : ℂ) * z ∈ L.lattice := by
  -- `φ z = b + fract (z - b)` maps `P(a)` bijectively onto `P(b)`, moving `z` by a lattice vector.
  set φ : ℂ → ℂ := fun z ↦ b + ZSpan.fract L.basis (z - b)
  have hφ (z : ℂ) : φ z - z ∈ L.lattice := L.add_fract_sub_sub_mem_lattice b z
  rw [← finsum_mem_eq_of_bijOn φ (L.bijOn_add_fract_sub_periodParallelogram a b)
    (g := fun z ↦ (D z : ℂ) * z) fun z _ ↦ by
      rw [← sub_add_cancel (φ z) z, add_comm (φ z - z), hD _ (hφ z)]]
  simp only [add_sub_cancel]
  by_cases hfin : (Function.support D ∩ L.periodParallelogram a).Finite
  swap
  · -- Both sums have infinite support, since `h = id` and `h = φ` vanish at most once on `P(a)`.
    have hinf {h : ℂ → ℂ} (hh : (h ⁻¹' {0} ∩ L.periodParallelogram a).Subsingleton) :
        (L.periodParallelogram a ∩ Function.support (fun z ↦ (D z : ℂ) * h z)).Infinite := by
      refine Set.Infinite.mono ?_ (Set.Infinite.sdiff hfin hh.finite)
      rintro z ⟨⟨hDz, hz⟩, h0⟩
      exact ⟨hz, mul_ne_zero (by exact_mod_cast hDz) fun h0' ↦ h0 ⟨h0', hz⟩⟩
    rw [finsum_mem_eq_zero_of_infinite (hinf (h := fun z ↦ z) fun z hz w hw ↦ hz.1.trans hw.1.symm),
      finsum_mem_eq_zero_of_infinite (hinf (h := φ) fun z hz w hw ↦
        (L.bijOn_add_fract_sub_periodParallelogram a b).injOn hz.2 hw.2 (hz.1.trans hw.1.symm)),
      sub_zero]
    exact zero_mem _
  rw [TauCeti.finsum_mem_eq_sum_of_support_inter_finite (fun _ _ h ↦ by simp [h]) hfin,
    TauCeti.finsum_mem_eq_sum_of_support_inter_finite (fun _ _ h ↦ by simp [h]) hfin,
    ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun z _ ↦ ?_
  have := Submodule.smul_mem _ (D z) (Submodule.neg_mem _ (hφ z))
  rw [zsmul_eq_mul, neg_sub] at this
  simpa only [mul_sub] using this

/-- If `ω₁ (2πi n₂) - ω₂ (2πi n₁) = 2πi σ S` for integers `n₁, n₂`, where `σ = ±1` is the sign of
`Im(ω₂ / ω₁)`, then `S` is a lattice vector. -/
private theorem mem_lattice_of_mul_two_pi_I_sub_eq {S : ℂ} {n₁ n₂ : ℤ}
    (h : L.ω₁ * (2 * π * I * n₂) - L.ω₂ * (2 * π * I * n₁) =
      2 * π * I * (SignType.sign (L.ω₂ / L.ω₁).im : ℂ) * S) :
    S ∈ L.lattice := by
  have h2πI : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have key := mul_left_cancel₀ h2πI (show (2 * π * I : ℂ) * (n₂ * L.ω₁ - n₁ * L.ω₂) =
    2 * π * I * ((SignType.sign (L.ω₂ / L.ω₁).im : ℂ) * S) by linear_combination h)
  have hmem (n : ℤ) {ω : ℂ} (hω : ω ∈ L.lattice) : (n : ℂ) * ω ∈ L.lattice := by
    simpa only [zsmul_eq_mul] using L.lattice.smul_mem n hω
  have hlat := sub_mem (hmem n₂ L.ω₁_mem_lattice) (hmem n₁ L.ω₂_mem_lattice)
  rcases L.im_ω₂_div_ω₁_ne_zero.lt_or_gt with h' | h'
  · rw [sign_neg h'] at key
    simpa [key] using hlat
  · rw [sign_pos h'] at key
    simpa [key] using hlat

namespace IsEllipticFunction

variable {f : ℂ → ℂ}

/-- **Abel's condition.** The zeros of an elliptic function in a period parallelogram, minus its
poles, counted with multiplicity, add up to a lattice vector:
`∑_{z ∈ P(a)} ord_z(f) · z ∈ Λ`. -/
theorem finsum_divisor_mul_mem_lattice (hf : L.IsEllipticFunction f) (a : ℂ) :
    ∑ᶠ z ∈ L.periodParallelogram a, (divisor f univ z : ℂ) * z ∈ L.lattice := by
  have hmo : MeromorphicOn f univ := meromorphicOn_univ.2 hf.meromorphic
  -- If `f` vanishes near some point, it does so near every point and its divisor is `0`.
  by_cases htop : ∃ u, meromorphicOrderAt f u = ⊤
  · have h := hf.meromorphic.exists_meromorphicOrderAt_eq_top_iff_forall.1 htop
    rw [finsum_mem_eq_zero_of_forall_eq_zero fun z _ ↦ by simp [hmo, h z]]
    exact zero_mem _
  simp only [not_exists] at htop
  -- The sum changes by a lattice vector with the corner: choose a corner `b` whose frontier
  -- avoids the zeros and poles of `f`.
  have han : ∀ᶠ z in codiscrete ℂ, AnalyticAt ℂ f z := hmo.analyticAt_mem_codiscreteWithin
  have hs : ∀ᶠ z in codiscrete ℂ, AnalyticAt ℂ f z ∧ f z ≠ 0 :=
    han.and (hmo.codiscreteWithin_setOfPred_ne_zero fun z _ ↦ htop z)
  obtain ⟨b, hb⟩ := L.exists_frontier_periodParallelogram_subset hs
  have hab := finsum_mem_periodParallelogram_intCast_mul_sub_mem_lattice
    (fun l hl z ↦ (hf.periodic l hl).divisor z) a b
  suffices hsb : ∑ᶠ z ∈ L.periodParallelogram b, (divisor f univ z : ℂ) * z ∈ L.lattice by
    simpa using add_mem hab hsb
  -- The residue theorem for `g z = z f′(z) / f(z)`, whose residue at `z` is `ord_z(f) · z`.
  set g : ℂ → ℂ := fun z ↦ logDeriv f z * z
  have hga (z : ℂ) (hz : AnalyticAt ℂ f z ∧ f z ≠ 0) : AnalyticAt ℂ g z :=
    (hz.1.logDeriv hz.2).mul analyticAt_id
  have hres := L.integral_parallelogramPolygon_eq_finsum_residue (hs.mono hga)
    fun z hz ↦ hga z (hb hz)
  have hresz (z : ℂ) : residue g z = (divisor f univ z : ℂ) * z :=
    (residue_mul_of_neg_one_le (w := fun z : ℂ ↦ z) (hf.meromorphic z).logDeriv
      (neg_one_le_meromorphicOrderAt_logDeriv (hf.meromorphic z)) analyticAt_id).trans <| by
      rw [residue_logDeriv_eq_meromorphicOrderAt (hf.meromorphic z)
        (hmo.coe_divisor_eq_meromorphicOrderAt (mem_univ z) (htop z)).symm]
  simp only [hresz] at hres
  -- Along opposite edges `g` changes by `ω f′ / f`, whose edge integrals are `2πi` times integers.
  have hshift {ω : ℂ} (hω : ω ∈ L.lattice) (z : ℂ) : g (z + ω) - g z = ω * logDeriv f z := by
    simp only [g, hf.logDeriv.periodic ω hω z]
    ring
  rw [L.integral_parallelogramPolygon_eq_sub fun z hz ↦
      (hga z (hb hz)).continuousAt.continuousWithinAt] at hres
  simp only [hshift L.ω₁_mem_lattice, hshift L.ω₂_mem_lattice, intervalIntegral.integral_const_mul,
    smul_eq_mul] at hres
  obtain ⟨n₁, hn₁⟩ := exists_int_mul_integral_logDeriv_segment (hf.periodic _ L.ω₁_mem_lattice b)
    (fun t ht ↦ (hb (L.add_ofReal_mul_ω₁_mem_frontier_periodParallelogram b ht)).1)
    (fun t ht ↦ (hb (L.add_ofReal_mul_ω₁_mem_frontier_periodParallelogram b ht)).2)
  obtain ⟨n₂, hn₂⟩ := exists_int_mul_integral_logDeriv_segment (hf.periodic _ L.ω₂_mem_lattice b)
    (fun t ht ↦ (hb (L.add_ofReal_mul_ω₂_mem_frontier_periodParallelogram b ht)).1)
    (fun t ht ↦ (hb (L.add_ofReal_mul_ω₂_mem_frontier_periodParallelogram b ht)).2)
  rw [mul_left_comm L.ω₂ L.ω₁, hn₂, mul_left_comm L.ω₁ L.ω₂, hn₁] at hres
  exact mem_lattice_of_mul_two_pi_I_sub_eq hres

end IsEllipticFunction

end PeriodPair
