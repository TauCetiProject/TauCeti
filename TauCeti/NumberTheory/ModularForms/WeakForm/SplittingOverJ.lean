/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.LocalMultiplicity
public import TauCeti.Analysis.Meromorphic.BivariatePolynomial
public import TauCeti.NumberTheory.ModularForms.LevelOne.WeaklyHolomorphic
import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Sphere
import TauCeti.NumberTheory.ModularForms.QExpansion.PolynomialRelation

/-!
# Polynomials over `ℂ[j]` that split over the functions on the upper half-plane

Let `P` be a polynomial over `ℂ[j]` that is a product of linear factors `Y - g` for finitely many
holomorphic functions `g` on the upper half-plane, such as the polynomial of a weak form of weight
`0` (`TauCeti.IsWeakForm.exists_monic_map_aeval_j_eq_prod`). This file transports the splitting
along `j`.

At `z` in the upper half-plane, `P (j, Y)` splits over the meromorphic germs. A function `F`
analytic at a point `w` of the plane is, near `w`, of the form `j ∘ φ` for an analytic `φ` with
values in the upper half-plane, provided that its ramification at `w` is divisible by that of `j`
over `F w`. The
map `j` has ramification index `3` over `0`, index `2` over `1728`, and is unramified over the other
values. So if `F` vanishes at `w` to an order divisible by `3` when `F w = 0`, and `F - 1728` to an
order divisible by `2` when `F w = 1728`, then `P (F, Y)` splits over the meromorphic germs at `w`
(`TauCeti.ModularForm.splits_map_aeval_mk_of_dvd`). At the cusp, `P (j, Y)` splits over the Laurent
series in `exp (2 π i τ / h)` if every `g` is meromorphic at `i∞` in this variable
(`TauCeti.ModularForm.splits_map_aeval_laurentQExpansion_j`).

## Main results

* `TauCeti.ModularForm.splits_map_aeval_mk_j`: `P (j, Y)` splits at the points of `ℍ`.
* `TauCeti.ModularForm.splits_map_aeval_mk_of_dvd`: `P (F, Y)` splits where the ramification of `F`
  is divisible by that of `j`.
* `TauCeti.ModularForm.splits_map_aeval_laurentQExpansion_j`: `P (j, Y)` splits at the cusp.

## References

* F. Calegari, V. Dimitrov and Y. Tang, *The unbounded denominators conjecture*,
  J. Amer. Math. Soc. 38 (2025), 627–702, proof of Proposition 3.0.1, pp. 650–651.
-/

public section

open Filter Function Polynomial Topology UpperHalfPlane
open TauCeti.RiemannSurface (localMultiplicity)
open scoped LaurentSeries Manifold Polynomial.Bivariate

namespace TauCeti.ModularForm

/-- The order of `j - j z` at `z` is the ramification index of `j` at `z`. -/
theorem analyticOrderAt_j_comp_ofComplex_sub (z : ℍ) :
    analyticOrderAt (fun w ↦ (j ∘ ofComplex) w - (j ∘ ofComplex) z) z = localMultiplicity j z := by
  simpa using UpperHalfPlane.analyticOrderAt_comp_ofComplex_sub
    (ModularGroup.localMultiplicity_j_ne_zero z)

variable {P : ℂ[X][Y]} {S : Finset (ℍ → ℂ)}

/-- After specializing the first variable at a constant, a polynomial splits. -/
private theorem splits_map_aeval_algebraMap {K : Type*} [Field K] [Algebra ℂ K] (P : ℂ[X][Y])
    (c : ℂ) : (P.map (aeval (algebraMap ℂ K c)).toRingHom).Splits := by
  have h := map_map_aeval_algHom (Algebra.ofId ℂ K) c P
  exact h ▸ (IsAlgClosed.splits _).map _

/-- If `P (j, Y)` is a product of linear factors `Y - g` over the functions on `ℍ`, then
`P (j τ, Y)` is the product of the factors `Y - g τ`. -/
private theorem map_evalRingHom_j_eq_prod
    (hP : P.map (aeval j).toRingHom = ∏ g ∈ S, (X - C g)) (τ : ℍ) :
    P.map (evalRingHom (j τ)) = ∏ g ∈ S, (X - C (g τ)) := by
  have h := congrArg (Polynomial.map (Pi.evalRingHom (fun _ ↦ ℂ) τ)) hP
  rw [Polynomial.map_evalRingHom_map_aeval] at h
  simpa [Polynomial.map_prod] using h

/-- If `P (j, Y)` is a product of linear factors `Y - g` with `g` holomorphic, then it splits over
the meromorphic germs at every point of the upper half-plane. -/
theorem splits_map_aeval_mk_j (hS : ∀ g ∈ S, MDiff g)
    (hP : P.map (aeval j).toRingHom = ∏ g ∈ S, (X - C g)) (z : ℍ) :
    (P.map (aeval (meromorphicGerms.mk _
      (analyticAt_j_comp_ofComplex z).meromorphicAt)).toRingHom).Splits :=
  meromorphicGerms.splits_map_aeval_mk_of_eventually _ (v := fun g ↦ g ∘ ofComplex)
    (fun g hg ↦ (UpperHalfPlane.analyticAt_comp_ofComplex (hS g hg) z.im_pos).meromorphicAt)
    (.of_forall fun w ↦ map_evalRingHom_j_eq_prod hP (ofComplex w))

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
      obtain ⟨c, hc⟩ := h
      rw [hord] at hc
      induction c with
      | top => rcases eq_or_ne n 0 with rfl | hn <;> simp_all
      | coe c => exact ⟨c, by exact_mod_cast hc⟩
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
      (analyticOrderAt_j_comp_ofComplex_sub z) hord (splits_map_aeval_mk_j hS hP z)

/-- If `P (j, Y)` is a product of linear factors `Y - g` over functions `g` that are meromorphic
at `i∞` in `exp (2 π i τ / n)`, for an integral period `n`, then it splits over the Laurent series
in this variable. -/
theorem splits_map_aeval_laurentQExpansion_j {n : ℕ}
    (hS : ∀ g ∈ S, MeromorphicAt (cuspFunction n g) 0)
    (hP : P.map (aeval j).toRingHom = ∏ g ∈ S, (X - C g)) :
    (P.map (aeval (UpperHalfPlane.laurentQExpansion n j)).toRingHom).Splits := by
  rcases n.eq_zero_or_pos with rfl | hn
  · -- at period `0` the expansion of `j` is a constant, and `ℂ` is algebraically closed
    rw [UpperHalfPlane.laurentQExpansion_of_nonpos Nat.cast_zero.le]
    simpa only [LaurentSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] using
      splits_map_aeval_algebraMap (K := ℂ⸨X⸩) P (j (Classical.choice inferInstance))
  have hj : MeromorphicAt (cuspFunction n j) 0 :=
    isWeakForm_j.meromorphicAt_cuspFunction (isWeakForm_j.periodic_of_strictLevel_dvd (by simp))
  have hsplit := meromorphicGerms.splits_map_aeval_mk_of_eventually (P := P)
    (v := fun g ↦ cuspFunction n g) hj hS <| by
    filter_upwards [self_mem_nhdsWithin] with q hq
    simp only [UpperHalfPlane.cuspFunction_of_ne_zero (Set.mem_compl_singleton_iff.mp hq)]
    exact map_evalRingHom_j_eq_prod hP _
  rw [UpperHalfPlane.laurentQExpansion_eq_laurentSeries_mk (Nat.cast_pos.mpr hn) hj,
    ← map_map_aeval_algHom]
  exact hsplit.map _

/-- If `P (j, Y)` is a product of linear factors `Y - g` over the functions on `ℍ`, then the
expansion in `exp (2 π i τ / h)` of each `g` that is meromorphic at `i∞` in this variable is a root
of `P (j, Y)` among the Laurent series. -/
theorem aevalAeval_laurentQExpansion_j_eq_zero {h : ℝ}
    (hj : MeromorphicAt (cuspFunction h j) 0)
    {f : ℍ → ℂ} (hf : MeromorphicAt (cuspFunction h f) 0) (hfS : f ∈ S)
    (hP : P.map (aeval j).toRingHom = ∏ g ∈ S, (X - C g)) :
    aevalAeval (UpperHalfPlane.laurentQExpansion h j)
      (UpperHalfPlane.laurentQExpansion h f) P = 0 := by
  refine UpperHalfPlane.aevalAeval_laurentQExpansion_eq_zero_of_forall hj hf P fun τ ↦ ?_
  have := congrArg (Polynomial.eval f) hP
  rw [eval_map, ← aevalAeval_eq_eval₂, eval_prod, Finset.prod_eq_zero hfS (by simp)] at this
  simpa only [this, map_zero, Pi.evalAlgHom_apply] using
    aevalAeval_algHom_apply (Pi.evalAlgHom ℂ (fun _ : ℍ ↦ ℂ) τ) j f P

end TauCeti.ModularForm
