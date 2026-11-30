/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Order
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.PrimeDensity
import TauCeti.NumberTheory.LSeries.ThreeFourOne

/-!
# Prime densities and Euler products at `s = 1`

A real-analytic continuation of an Euler product to `1` gives prime density equal to the
negative of its order of vanishing. For bounded prime coefficients, the `3-4-1` inequality
on the densities of `1`, `a` and `a²` forces the first Euler product not to vanish at `1`
if that of the squared coefficients also continues analytically there. The coefficients
can be zero at omitted primes, as in a partial Hecke L-function.

The prime-density argument is that of `New.IsHeckeOfType.exists_hasPrimeDensity_neg_natCast`
and `New.IsHeckeOfType.eulerProd_ne_zero` in [lsernau/grh-lean, `ContinuationAtOne.lean`][1],
using the classical nonvanishing inequality (Lang, *Algebraic Number Theory*).

[1]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/ClassField/HeckeL/ContinuationAtOne.lean
-/

public section

open Filter IsDedekindDomain NumberField
open scoped Topology

namespace TauCeti

variable {K : Type*} [Field K] [NumberField K]
variable {a : HeightOneSpectrum (𝓞 K) → ℂ} {F G : ℝ → ℂ}

private theorem analyticOrderAt_ne_top_of_eventuallyEq_primeEulerProduct
    (ha : ∀ 𝔭, ‖a 𝔭‖ ≤ 1)
    (hF : F =ᶠ[𝓝[>] 1] fun s : ℝ ↦ primeEulerProduct a s) :
    analyticOrderAt F 1 ≠ ⊤ := by
  intro h
  have hzero : ∀ᶠ s in 𝓝[>] 1, F s = 0 := nhdsWithin_le_nhds (analyticOrderAt_eq_top.mp h)
  have hgt : ∀ᶠ s : ℝ in 𝓝[>] 1, 1 < s := self_mem_nhdsWithin
  obtain ⟨s, hs, hFs, hzero⟩ := (hgt.and (hF.and hzero)).exists
  exact primeEulerProduct_ne_zero ha (by simpa using hs) (hFs.symm.trans hzero)

/-- The prime density of the coefficients of an Euler product is minus the order at `1`
of a real-analytic continuation from the right. -/
theorem hasPrimeDensity_neg_analyticOrderNatAt_of_eventuallyEq_primeEulerProduct
    (ha : ∀ 𝔭, ‖a 𝔭‖ ≤ 1) (hFan : AnalyticAt ℝ F 1)
    (hF : F =ᶠ[𝓝[>] 1] fun s : ℝ ↦ primeEulerProduct a s) :
    HasPrimeDensity a (-(analyticOrderNatAt F 1 : ℂ)) := by
  obtain ⟨g, hg, hg₀, hFg⟩ := hFan.analyticOrderAt_ne_top.mp
    (analyticOrderAt_ne_top_of_eventuallyEq_primeEulerProduct ha hF)
  have hlim : Tendsto g (𝓝[>] 1) (𝓝 (g 1)) := hg.continuousAt.continuousWithinAt
  refine hasPrimeDensity_of_tendsto ha (l := analyticOrderNatAt F 1) hg₀ (hlim.congr' ?_)
  filter_upwards [self_mem_nhdsWithin, hF, hFg.filter_mono nhdsWithin_le_nhds]
    with s (hs : 1 < s) hFs hgs
  rw [← hFs, hgs, Real.rpow_neg (sub_nonneg.mpr hs.le), Real.rpow_natCast,
    Complex.real_smul, Complex.ofReal_inv]
  have hne : (((s - 1) ^ analyticOrderNatAt F 1 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (sub_ne_zero.mpr hs.ne'))
  rw [mul_comm _ (g s), mul_inv_cancel_right₀ hne]

/-- The real parts of the prime densities of `a` and its pointwise square satisfy the
`3-4-1` inequality if `a` lies in the unit disc at all but finitely many degree-one primes. -/
theorem HasPrimeDensity.threeFourOne_re_nonneg {l m : ℂ} (hl : HasPrimeDensity a l)
    (hm : HasPrimeDensity (a ^ 2) m)
    (ha : ∀ᶠ 𝔭 in cofinite, (Ideal.absNorm 𝔭.asIdeal).Prime → ‖a 𝔭‖ ≤ 1) :
    0 ≤ 3 + 4 * l.re + m.re := by
  have hd := ((hasPrimeDensity_const (K := K) 3).add (hl.const_mul 4)).add hm
  have h := (hasPrimeDensity_const (K := K) 0).re_le_re hd (ha.mono fun 𝔭 h𝔭 hp ↦ by
    simpa [LSeries.threeFourOneCombination_def, Complex.add_re, Complex.mul_re] using
      LSeries.threeFourOneCombination_nonneg (h𝔭 hp))
  simpa [Complex.add_re, Complex.mul_re] using h

/-- If the Euler products with coefficients `a` and `a²` both continue real-analytically
from the right to `1`, then the continuation of the first is nonzero at `1`, and `a` has
prime density zero. The two products may omit any common set of primes. -/
theorem hasPrimeDensity_zero_and_ne_zero_of_eventuallyEq_primeEulerProduct_sq
    (ha : ∀ 𝔭, ‖a 𝔭‖ ≤ 1) (hFan : AnalyticAt ℝ F 1) (hGan : AnalyticAt ℝ G 1)
    (hF : F =ᶠ[𝓝[>] 1] fun s : ℝ ↦ primeEulerProduct a s)
    (hG : G =ᶠ[𝓝[>] 1] fun s : ℝ ↦ primeEulerProduct (a ^ 2) s) :
    HasPrimeDensity a 0 ∧ F 1 ≠ 0 := by
  have hd := hasPrimeDensity_neg_analyticOrderNatAt_of_eventuallyEq_primeEulerProduct ha hFan hF
  have hsq (𝔭 : HeightOneSpectrum (𝓞 K)) : ‖(a ^ 2) 𝔭‖ ≤ 1 := by
    rw [Pi.pow_apply, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (ha 𝔭)
  have hd₂ := hasPrimeDensity_neg_analyticOrderNatAt_of_eventuallyEq_primeEulerProduct hsq hGan hG
  have h := hd.threeFourOne_re_nonneg hd₂ (.of_forall fun 𝔭 _ ↦ ha 𝔭)
  simp only [Complex.neg_re, Complex.natCast_re] at h
  have hn : analyticOrderNatAt F 1 = 0 := by
    by_contra hn
    have hm : (1 : ℝ) ≤ analyticOrderNatAt F 1 := by exact_mod_cast Nat.pos_of_ne_zero hn
    linarith [Nat.cast_nonneg (α := ℝ) (analyticOrderNatAt G 1)]
  refine ⟨by simpa [hn] using hd, hFan.analyticOrderAt_eq_zero.mp ?_⟩
  have htop := analyticOrderAt_ne_top_of_eventuallyEq_primeEulerProduct ha hF
  rw [← Nat.cast_analyticOrderNatAt htop, hn, Nat.cast_zero]

end TauCeti
