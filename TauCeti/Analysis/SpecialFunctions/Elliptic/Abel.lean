/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.Order
import Mathlib.Analysis.Meromorphic.IsolatedZeros
import Mathlib.Analysis.Meromorphic.RCLike
import TauCeti.Analysis.Calculus.LogDeriv
import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair
import TauCeti.Analysis.Contour.LogDerivSegment
import TauCeti.Analysis.Contour.Residue.LogDeriv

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
along it, an integer (`TauCeti.Contour.exists_int_mul_integral_logDeriv_segment`). So the boundary
integral is `2πi (n₂ ω₁ - n₁ ω₂)` with integers `n₁, n₂`.
Changing the corner moves each point of the parallelogram by a lattice vector, which changes the
sum by a lattice vector (`PeriodPair.finsum_mem_periodParallelogram_intCast_mul_sub_mem_lattice`).

## Main statements

* `PeriodPair.IsEllipticFunction.finsum_divisor_mul_mem_lattice`: **Abel's condition**.

## References

* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, §20.14, p. 433.
* S. Lang, *Elliptic Functions*, 2nd ed., Springer GTM 112, Chapter 1, §1, Theorem 3, p. 7.
* D. F. Lawden, *Elliptic Functions and Applications*, Springer, (8.2.9)–(8.2.11), p. 211.
-/

public section

open Filter Set Complex MeromorphicOn TauCeti.Contour
open scoped Real

namespace PeriodPair

variable {L : PeriodPair}

/-- If `ω₁ (2πi n₂) - ω₂ (2πi n₁) = 2πi σ S` for integers `n₁, n₂`, where `σ = ±1` is the sign of
`Im(ω₂ / ω₁)`, then `S` is a lattice vector. -/
private theorem mem_lattice_of_mul_two_pi_I_sub_eq {S : ℂ} {n₁ n₂ : ℤ}
    (h : L.ω₁ * (2 * π * I * n₂) - L.ω₂ * (2 * π * I * n₁) =
      2 * π * I * (SignType.sign (L.ω₂ / L.ω₁).im : ℂ) * S) :
    S ∈ L.lattice := by
  have key := mul_left_cancel₀ two_pi_I_ne_zero (show (2 * π * I : ℂ) * (n₂ * L.ω₁ - n₁ * L.ω₂) =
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
  exact mem_lattice_of_mul_two_pi_I_sub_eq (n₁ := n₁) (n₂ := n₂)
    (by linear_combination hres - L.ω₁ * hn₂ + L.ω₂ * hn₁)

end IsEllipticFunction

end PeriodPair
