/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.Function
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Parallelogram.Basic
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.Sigma
public import Mathlib.Analysis.Meromorphic.Divisor
import Mathlib.Analysis.Meromorphic.RCLike
import TauCeti.Analysis.SpecialFunctions.Elliptic.Abel
import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.Legendre

/-!
# Abel's theorem for elliptic functions

Let `Λ` be the lattice of a period pair `L`, with Weierstrass sigma function `σ` and quasi-period
map `η`. For a divisor `D`, a finitely supported function `ℂ → ℤ`, the **sigma product**

  `σ_D(z) = ∏_w σ(z - w) ^ D(w)`

(`PeriodPair.sigmaProduct`) is meromorphic, with order `∑_{w, z - w ∈ Λ} D(w)` at `z`: it has the
divisor of `D` repeated periodically. If `D` has degree `∑ D(w) = 0`, the quasi-periodicity of `σ`
gives `σ_D(z + l) = exp(-η(l) S) σ_D(z)` for `l ∈ Λ`, where `S = ∑ D(w) w`; if moreover `S` is a
lattice vector `s`, Legendre's relation makes `exp(η(s) z) σ_D(z)` an elliptic function.

**Abel's theorem** (`PeriodPair.exists_isEllipticFunction_divisor_eq_iff`): a finitely supported
divisor `D` on a period parallelogram `P(a)` is the divisor there of an elliptic function not
vanishing off a discrete set if and only if its degree `∑ D(w)` is `0` and its weighted sum
`∑ D(w) w` is a lattice vector. The necessity is Liouville's third theorem
(`PeriodPair.IsEllipticFunction.finsum_divisor_eq_zero`) and Abel's condition
(`PeriodPair.IsEllipticFunction.finsum_divisor_mul_mem_lattice`); the sufficiency is the elliptic
function `exp(η(s) z) σ_D(z)`, since two points of `P(a)` congruent modulo `Λ` are equal. The
weighted sum must be allowed to be any lattice vector, not only `0`: the divisor of `℘ - ℘(b)` on
`P(0)` can have weighted sum `ω₁ + ω₂`.

## Main definitions

* `PeriodPair.sigmaProduct`: the sigma product `∏_w σ(z - w) ^ D(w)` of a divisor `D`.

## Main results

* `PeriodPair.meromorphicOrderAt_sigmaProduct`: its order at `z` is `∑_{z - w ∈ Λ} D(w)`.
* `PeriodPair.sigmaProduct_add_coe`: for `D` of degree `0` and `l ∈ Λ`,
  `σ_D(z + l) = exp(-η(l) ∑ D(w) w) σ_D(z)`.
* `PeriodPair.isEllipticFunction_exp_mul_sigmaProduct`: for `D` of degree `0` with
  `∑ D(w) w = s ∈ Λ`, `exp(η(s) z) σ_D(z)` is elliptic.
* `PeriodPair.divisor_exp_mul_sigmaProduct_apply`: on a period parallelogram containing the support
  of `D`, the divisor of `exp(s z) σ_D(z)` is `D`.
* `PeriodPair.exists_isEllipticFunction_divisor_eq_iff`: Abel's theorem.

## References

* E. Freitag and R. Busam, *Complex Analysis*, 2nd ed., Springer, 2009, Theorem V.6.1, p. 292.
* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 4th ed., Cambridge University
  Press, 1927, §20.53.
-/

public section

noncomputable section

open Filter Set Complex MeromorphicOn
open scoped Real

namespace PeriodPair

variable (L : PeriodPair)

/-- The **sigma product** `σ_D(z) = ∏_w σ(z - w) ^ D(w)` of a divisor `D`, the product over the
support of `D`. For `D = 0` it is `1`. Its order at `z` is the sum of multiplicities modulo `Λ`
(`PeriodPair.meromorphicOrderAt_sigmaProduct`). At a point `z` with `z - w ∈ Λ` for some `w` with
`D(w) < 0` its value is `0` by the convention `0⁻¹ = 0`. Such a point is a pole only when the
sum of multiplicities is negative. -/
def sigmaProduct (D : ℂ →₀ ℤ) (z : ℂ) : ℂ :=
  D.prod fun w n ↦ L.weierstrassSigma (z - w) ^ n

theorem sigmaProduct_def (D : ℂ →₀ ℤ) (z : ℂ) :
    L.sigmaProduct D z = D.prod fun w n ↦ L.weierstrassSigma (z - w) ^ n :=
  (rfl)

@[simp]
theorem sigmaProduct_zero : L.sigmaProduct 0 = 1 := by
  funext z
  simp [sigmaProduct_def]

@[simp]
theorem sigmaProduct_single (w : ℂ) (n : ℤ) (z : ℂ) :
    L.sigmaProduct (Finsupp.single w n) z = L.weierstrassSigma (z - w) ^ n := by
  rw [sigmaProduct_def, Finsupp.prod_single_index (by simp)]

/-- Addition of divisors multiplies sigma products away from zeros of the factors.
At a zero, opposite nonzero exponents can cancel on the left while both factors vanish. -/
theorem sigmaProduct_add (D E : ℂ →₀ ℤ) (z : ℂ)
    (h : ∀ w ∈ D.support ∪ E.support, L.weierstrassSigma (z - w) ≠ 0) :
    L.sigmaProduct (D + E) z = L.sigmaProduct D z * L.sigmaProduct E z := by
  simp only [sigmaProduct_def]
  exact Finsupp.prod_add_index (by simp) fun w hw _ _ ↦ zpow_add₀ (h w hw) _ _

theorem sigmaProduct_neg (D : ℂ →₀ ℤ) :
    L.sigmaProduct (-D) = (L.sigmaProduct D)⁻¹ := by
  funext z
  simp [sigmaProduct_def, Finsupp.prod, zpow_neg, Finset.prod_inv_distrib]

/-- The sigma product is the product of the functions `z ↦ σ(z - w) ^ D(w)`. -/
theorem sigmaProduct_eq_prod (D : ℂ →₀ ℤ) :
    L.sigmaProduct D = ∏ w ∈ D.support, (fun z ↦ L.weierstrassSigma (z - w)) ^ D w := by
  ext z
  simp [sigmaProduct_def, Finsupp.prod]

/-- The sigma product is meromorphic on `ℂ`. -/
theorem meromorphic_sigmaProduct (D : ℂ →₀ ℤ) : Meromorphic (L.sigmaProduct D) := by
  intro z
  rw [sigmaProduct_eq_prod]
  exact MeromorphicAt.prod fun w _ ↦ (L.analyticAt_weierstrassSigma_sub w z).meromorphicAt.zpow _

open scoped Classical in
/-- **The order of the sigma product** at `z` is `∑_{z - w ∈ Λ} D(w)`. -/
theorem meromorphicOrderAt_sigmaProduct (D : ℂ →₀ ℤ) (z : ℂ) :
    meromorphicOrderAt (L.sigmaProduct D) z =
      ((∑ w ∈ D.support, if z - w ∈ L.lattice then D w else 0 : ℤ) : WithTop ℤ) := by
  have h (w : ℂ) : meromorphicOrderAt ((fun u ↦ L.weierstrassSigma (u - w)) ^ D w) z =
      ((if z - w ∈ L.lattice then D w else 0 : ℤ) : WithTop ℤ) := by
    have ha := L.analyticAt_weierstrassSigma_sub w z
    have hord : analyticOrderAt (fun u ↦ L.weierstrassSigma (u - w)) z =
        if z - w ∈ L.lattice then 1 else 0 := by
      simpa [sub_eq_add_neg] using L.analyticOrderAt_weierstrassSigma_mul_add one_ne_zero (-w) z
    rw [meromorphicOrderAt_zpow ha.meromorphicAt, ha.meromorphicOrderAt_eq, hord]
    split_ifs <;> simp
  rw [sigmaProduct_eq_prod, meromorphicOrderAt_prod fun w _ ↦
    (L.analyticAt_weierstrassSigma_sub w z).meromorphicAt.zpow _,
    Finset.sum_congr rfl fun w _ ↦ h w, WithTop.coe_sum]

/-- **Quasi-periodicity of the sigma product.** For a divisor `D` of degree `0` and `l ∈ Λ`,
`σ_D(z + l) = exp(-η(l) ∑ D(w) w) σ_D(z)`. -/
theorem sigmaProduct_add_coe {D : ℂ →₀ ℤ} (hD : (D.sum fun _ n ↦ n) = 0) (z : ℂ)
    (l : L.lattice) :
    L.sigmaProduct D (z + l) =
      cexp (-(L.quasiPeriod l * D.sum fun w n ↦ (n : ℂ) * w)) * L.sigmaProduct D z := by
  -- `σ(u + l) = exp(B + η(l) u) σ(u)`, with the sign `(-1) ^ k = exp(π i k)` absorbed into `B`.
  obtain ⟨a, b, hl⟩ := mem_lattice.mp l.property
  set η := L.quasiPeriod l
  set B : ℂ := ((a + b + a * b : ℤ) : ℂ) * (π * I) + η * (l / 2)
  have hσ (u : ℂ) : L.weierstrassSigma (u + l) = cexp (B + η * u) * L.weierstrassSigma u := by
    rw [L.weierstrassSigma_add_coe u l hl, ← exp_pi_mul_I, ← exp_intCast_mul, ← exp_add]
    congr 2
    ring
  have hterm (w : ℂ) (n : ℤ) : L.weierstrassSigma (z + l - w) ^ n =
      cexp (n * (B + η * (z - w))) * L.weierstrassSigma (z - w) ^ n := by
    rw [show z + l - w = z - w + l by ring, hσ, mul_zpow, ← exp_intCast_mul]
  have hD' : ∑ w ∈ D.support, (D w : ℂ) = 0 := by
    simpa [Finsupp.sum] using congrArg (fun n : ℤ ↦ (n : ℂ)) hD
  have hsum : ∑ w ∈ D.support, (D w : ℂ) * (B + η * (z - w)) =
      -(η * ∑ w ∈ D.support, (D w : ℂ) * w) := by
    simp only [mul_sub, ← add_sub_assoc, mul_left_comm (D _ : ℂ) η,
      Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hD', zero_mul, zero_sub]
  simp only [sigmaProduct_def, Finsupp.prod, Finsupp.sum, hterm, Finset.prod_mul_distrib,
    ← exp_sum, hsum]

/-- An exponential factor times a sigma product is meromorphic on `ℂ`. -/
theorem meromorphic_exp_mul_sigmaProduct (s : ℂ) (D : ℂ →₀ ℤ) :
    Meromorphic fun z ↦ cexp (s * z) * L.sigmaProduct D z :=
  fun z ↦ (analyticAt_cexp.comp (by fun_prop)).meromorphicAt.mul (L.meromorphic_sigmaProduct D z)

/-- An exponential factor does not change the order of a sigma product. -/
theorem meromorphicOrderAt_exp_mul_sigmaProduct (s : ℂ) (D : ℂ →₀ ℤ) (z : ℂ) :
    meromorphicOrderAt (fun w ↦ cexp (s * w) * L.sigmaProduct D w) z =
      meromorphicOrderAt (L.sigmaProduct D) z := by
  have hexp : AnalyticAt ℂ (fun w ↦ cexp (s * w)) z := analyticAt_cexp.comp (by fun_prop)
  rw [fun_meromorphicOrderAt_mul hexp.meromorphicAt (L.meromorphic_sigmaProduct D z),
    hexp.meromorphicOrderAt_eq, hexp.analyticOrderAt_eq_zero.2 (exp_ne_zero _)]
  simp

/-- **The elliptic function of a divisor.** For a divisor `D` of degree `0` whose weighted sum
`∑ D(w) w` is the lattice vector `s`, the function `exp(η(s) z) σ_D(z)` is elliptic. -/
theorem isEllipticFunction_exp_mul_sigmaProduct {D : ℂ →₀ ℤ} (hD : (D.sum fun _ n ↦ n) = 0)
    {s : L.lattice} (hs : (D.sum fun w n ↦ (n : ℂ) * w) = s) :
    L.IsEllipticFunction fun z ↦ cexp (L.quasiPeriod s * z) * L.sigmaProduct D z := by
  refine ⟨L.meromorphic_exp_mul_sigmaProduct _ D, fun l hl z ↦ ?_⟩
  -- The multiplier is `exp(η(s) l - η(l) s) = 1`, by Legendre's relation.
  have h := L.exp_quasiPeriod_mul_sub_quasiPeriod_mul s ⟨l, hl⟩
  -- Reduce the coercion of the lattice element ⟨l, hl⟩ to l.
  simp only at h
  rw [L.sigmaProduct_add_coe hD z ⟨l, hl⟩, hs, ← mul_assoc, ← exp_add,
    show L.quasiPeriod s * (z + l) + -(L.quasiPeriod ⟨l, hl⟩ * s) =
      (L.quasiPeriod s * l - L.quasiPeriod ⟨l, hl⟩ * s) + L.quasiPeriod s * z by ring,
    exp_add, h, one_mul]

open scoped Classical in
/-- On a period parallelogram containing the support of `D`, the sum `∑_{z - w ∈ Λ} D(w)` is
`D(z)`: two points of the parallelogram congruent modulo `Λ` are equal. -/
theorem sum_ite_sub_mem_lattice_eq {a : ℂ} {D : ℂ →₀ ℤ}
    (hD : (D.support : Set ℂ) ⊆ L.periodParallelogram a) {z : ℂ}
    (hz : z ∈ L.periodParallelogram a) :
    (∑ w ∈ D.support, if z - w ∈ L.lattice then D w else 0) = D z := by
  rw [Finset.sum_congr rfl fun w hw ↦ if_congr
    ⟨fun h ↦ L.eq_of_mem_periodParallelogram_of_sub_mem_lattice hz (hD hw) h,
      fun h ↦ h ▸ by simp⟩ rfl rfl, Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · exact (Finsupp.notMem_support_iff.1 h).symm

/-- An exponential factor times a sigma product does not vanish off a discrete set. -/
theorem not_exp_mul_sigmaProduct_eventuallyEq_zero (s : ℂ) (D : ℂ →₀ ℤ) :
    ¬ (fun z ↦ cexp (s * z) * L.sigmaProduct D z) =ᶠ[codiscrete ℂ] 0 := by
  intro h0
  obtain ⟨z, hz⟩ :=
    (L.meromorphic_exp_mul_sigmaProduct s D).exists_meromorphicOrderAt_eq_top_iff_eventually_zero.2
      h0
  classical
  simp [L.meromorphicOrderAt_exp_mul_sigmaProduct, L.meromorphicOrderAt_sigmaProduct] at hz

/-- On a period parallelogram `P(a)` that contains the support of `D`, the function
`exp(s z) σ_D(z)` has the divisor `D`. -/
theorem divisor_exp_mul_sigmaProduct_apply (s : ℂ) {a : ℂ} {D : ℂ →₀ ℤ}
    (hD : (D.support : Set ℂ) ⊆ L.periodParallelogram a) {z : ℂ}
    (hz : z ∈ L.periodParallelogram a) :
    divisor (fun z ↦ cexp (s * z) * L.sigmaProduct D z) univ z = D z := by
  classical
  rw [divisor_apply (meromorphicOn_univ.2 (L.meromorphic_exp_mul_sigmaProduct s D)) (mem_univ z),
    L.meromorphicOrderAt_exp_mul_sigmaProduct, L.meromorphicOrderAt_sigmaProduct,
    WithTop.untop₀_coe, L.sum_ite_sub_mem_lattice_eq hD hz]

/-- **Abel's theorem** (Freitag–Busam, Theorem V.6.1). A finitely supported divisor `D` on the
period parallelogram `P(a)` is the divisor there of an elliptic function not vanishing off a
discrete set exactly when its degree `∑ D(z)` is `0` and its weighted sum `∑ D(z) z` is a
lattice vector. -/
theorem exists_isEllipticFunction_divisor_eq_iff (a : ℂ) (D : ℂ →₀ ℤ)
    (hD : (D.support : Set ℂ) ⊆ L.periodParallelogram a) :
    (∃ f : ℂ → ℂ, L.IsEllipticFunction f ∧ ¬ f =ᶠ[codiscrete ℂ] 0 ∧
      ∀ z ∈ L.periodParallelogram a, divisor f univ z = D z) ↔
      (D.sum fun _ n ↦ n) = 0 ∧ (D.sum fun z n ↦ (n : ℂ) * z) ∈ L.lattice := by
  constructor
  · -- Necessity: Liouville's third theorem and Abel's condition.
    rintro ⟨f, hf, -, hfD⟩
    have hsum {M : Type} [AddCommMonoid M] (g : ℂ → ℤ → M) (hg : ∀ z, g z 0 = 0) :
        ∑ᶠ z ∈ L.periodParallelogram a, g z (divisor f univ z) = D.sum g := by
      rw [finsum_mem_congr rfl fun z hz ↦ by rw [hfD z hz]]
      refine finsum_mem_eq_sum_of_subset _ (fun z hz ↦ ?_) hD
      rw [Finset.mem_coe, Finsupp.mem_support_iff]
      rintro h
      exact hz.2 (by simp [h, hg])
    refine ⟨?_, ?_⟩
    · rw [← hsum (M := ℤ) (fun _ n ↦ n) fun _ ↦ rfl]
      exact hf.finsum_divisor_eq_zero a
    · rw [← hsum (M := ℂ) (fun z n ↦ (n : ℂ) * z) fun _ ↦ by simp]
      exact hf.finsum_divisor_mul_mem_lattice a
  · -- Sufficiency: `exp(η(s) z) σ_D(z)` has the divisor `D` on `P(a)`.
    rintro ⟨hdeg, hS⟩
    exact ⟨_, L.isEllipticFunction_exp_mul_sigmaProduct hdeg (s := ⟨_, hS⟩) rfl,
      L.not_exp_mul_sigmaProduct_eventuallyEq_zero _ D,
      fun z hz ↦ L.divisor_exp_mul_sigmaProduct_apply _ hD hz⟩

end PeriodPair
