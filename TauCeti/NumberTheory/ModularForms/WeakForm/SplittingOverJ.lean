/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Meromorphic.BivariatePolynomial
public import TauCeti.NumberTheory.ModularForms.LevelOne.WeaklyHolomorphic
import TauCeti.Algebra.Polynomial.Bivariate.Evaluation
import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Sphere
import TauCeti.Analysis.Complex.UpperHalfPlane.Meromorphic

/-!
# Polynomials over `ℂ[j]` that split over the functions on the upper half-plane

Let `P` be a polynomial over `ℂ[j]` that is a product of linear factors `Y - g` for finitely many
holomorphic functions `g` on the upper half-plane, such as the polynomial of a weak form of weight
`0` (`TauCeti.IsWeakForm.exists_monic_map_aeval_j_eq_prod`). This file transports the splitting
along `j`.

At `z` in the upper half-plane, `P (j, Y)` splits over the meromorphic germs. A function `F`
analytic at a point `w` of the plane is, near `w`, of the form `j ∘ φ` for an analytic `φ` with
values in the upper half-plane, provided that its ramification at `w` is divisible by that of `j`
over `F w`. The map `j` has ramification index `3` over `0`, index `2` over `1728`, and is
unramified over the other values. So if `F` vanishes at `w` to an order divisible by `3` when
`F w = 0`, and `F - 1728` to an order divisible by `2` when `F w = 1728`, then `P (F, Y)` splits
over the meromorphic germs at `w` (`TauCeti.ModularForm.splits_map_aeval_mk_of_dvd`). The
splitting at the points of the upper half-plane and at the cusp holds for any function in place of
`j`: `TauCeti.UpperHalfPlane.splits_map_aeval_mk_comp_ofComplex` and
`TauCeti.UpperHalfPlane.splits_map_aeval_mk_cuspFunction`.

## Main results

* `TauCeti.ModularForm.splits_map_aeval_mk_of_dvd`: `P (F, Y)` splits where the ramification of `F`
  is divisible by that of `j`.

## References

* F. Calegari, V. Dimitrov and Y. Tang, *The unbounded denominators conjecture*,
  J. Amer. Math. Soc. 38 (2025), 627–702, proof of Proposition 3.0.1, pp. 650–651.
-/

public section

open Filter Function Polynomial Topology UpperHalfPlane
open TauCeti.RiemannSurface (localMultiplicity)
open scoped Manifold Polynomial.Bivariate

namespace TauCeti.ModularForm

variable {P : ℂ[X][Y]} {S : Finset (ℍ → ℂ)}

/-- **Splitting along a function with the ramification of `j`.** Let `P (j, Y)` be a product of
linear factors `Y - g` with `g` holomorphic on the upper half-plane. Let `F` be analytic at `w`,
and suppose that the order of vanishing of `F` at `w` is divisible by `3` if `F w = 0`, and that of
`F - 1728` by `2` if `F w = 1728`. Then `P (F, Y)` splits over the meromorphic germs at `w`. -/
theorem splits_map_aeval_mk_of_dvd (hS : ∀ g ∈ S, MDiff g)
    (hP : P.map (aeval j).toRingHom = ∏ g ∈ S, (X - C g)) {F : ℂ → ℂ} {w : ℂ}
    (hF : AnalyticAt ℂ F w) (h₀ : F w = 0 → 3 ∣ analyticOrderAt F w)
    (h₁ : F w = 1728 → 2 ∣ analyticOrderAt (fun z ↦ F z - 1728) w) :
    (P.map (aeval (meromorphicGerms.mk F hF.meromorphicAt)).toRingHom).Splits := by
  cases hord : analyticOrderAt (fun z ↦ F z - F w) w with
  | top =>
    -- `F` is constant near `w`, and `ℂ` is algebraically closed
    have hmk : meromorphicGerms.mk F hF.meromorphicAt = algebraMap ℂ _ (F w) := by
      refine (meromorphicGerms.mk_eq_mk_iff.mpr ?_).trans (meromorphicGerms.mk_const _)
      filter_upwards [(analyticOrderAt_eq_top.mp hord).filter_mono nhdsWithin_le_nhds] with z hz
        using sub_eq_zero.mp hz
    exact hmk ▸ splits_map_aeval_algebraMap P _
  | coe m =>
    obtain ⟨z, hz⟩ := j_surjective (F w)
    have hdvd {n : ℕ} (h : (n : ℕ∞) ∣ analyticOrderAt (fun z ↦ F z - F w) w) : n ∣ m := by
      obtain ⟨c, hc⟩ := hord ▸ h
      exact ⟨c.toNat, by simpa using congrArg ENat.toNat hc⟩
    have hm : localMultiplicity j z ∣ m := by
      by_cases hz₀ : j z = 0
      · rw [ModularGroup.localMultiplicity_j_eq_of_j_eq (hz₀.trans j_ρ.symm), localMultiplicity_j_ρ]
        rw [hz] at hz₀
        exact hdvd (by simpa [hz₀] using h₀ hz₀)
      by_cases hz₁ : j z = 1728
      · rw [ModularGroup.localMultiplicity_j_eq_of_j_eq (hz₁.trans j_I.symm), localMultiplicity_j_I]
        rw [hz] at hz₁
        exact hdvd (by simpa [hz₁] using h₁ hz₁)
      rw [ModularGroup.localMultiplicity_j_eq_one hz₀ hz₁]
      exact one_dvd _
    simpa using meromorphicGerms.splits_map_mapRingHom_of_dvd (.id ℂ)
      (analyticAt_j_comp_ofComplex z) hF (by simpa using hz) hm
      (ModularGroup.analyticOrderAt_j_comp_ofComplex_sub z) hord
      (UpperHalfPlane.splits_map_aeval_mk_comp_ofComplex j_mdifferentiable hS hP z)

end TauCeti.ModularForm
