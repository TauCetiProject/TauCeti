/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.CompactCore
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Exchange.CapClass
import TauCeti.Geometry.Symplectic.Floer.Manifold.Pullback

/-!
# The energy of the input-exchange family with core perturbations at cap classes

Graded commutativity of the pair-of-pants product counts the members of the input-exchange family
`K_c = TauCeti.Floer.exchangePerturbation H c`, `0 ≤ c ≤ 1`, on `S = ℂ ∖ {0, 1}`. Its moduli
spaces are made regular by perturbing the datum on the core of `S`, where it is free
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.Transversality`): the counted maps solve
`(du - X_{K_c + δ_p})^{0,1} = 0` for Hamiltonian one-forms `δ_p = δ_{s,p} ds + δ_{t,p} dt`, for
parameters `p` in a compact set `A`, supported in a common compact set `D`. The counts are
indexed by the class `(κ₀ ⊔_u κ₁) -ᵥ κ` of `u` relative to cap classes of its asymptotic orbits,
and the support of the commutativity homotopy needs a lower bound on the areas of these classes,
and the compactness of its moduli spaces an energy cutoff, with one constant for the whole family.
This file proves both, as
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.CompactCore.CapClass` does for the pair of
pants and `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Exchange.CapClass` for the
unperturbed family.

The support `D` lies in an open set `U` of the disc `|w| < 3` on which the signed longitudinal
coordinate of every end is at most `1`. On the disc `|w| ≤ 3` every member `K_c` is the
pair-of-pants datum (`TauCeti.Floer.exchangePerturbation_of_norm_le`), so every member vanishes on
`U`, and the diffeomorphism `Φ_c` (`TauCeti.Floer.exchangeMap`), which carries the pair-of-pants
datum to `K_c`, is the identity near `U`.

* **The datum.** The pullback of `K_c + δ` along `Φ_c` is the pair-of-pants datum plus `δ`
  (`TauCeti.Floer.perturbationPullback_exchangeMap_exchangePerturbation_add`): near the disc
  `|w| < 3` the map `Φ_c` is the identity, and off it `Φ_c` sends no point into `D`, since it
  fixes the points of `D` and is injective.
* **The curvature.** Since `K_c` vanishes near `D`, the curvature of `K_c + δ` is that of `K_c`
  plus that of `δ`, and its integral along any map is at most `B₀ + B₁ + B_∞` plus that of `δ`
  when `|H_q| ≤ B_q`
  (`TauCeti.SmoothTwoForm.lintegral_enorm_hamiltonianCurvature_exchangePerturbation_add_le`). For a
  compact family `δ_p` on a compact manifold this is at most `B₀ + B₁ + B_∞ + C` for one constant
  `C ≥ 0`, uniformly in `p ∈ A` and `c ∈ [0, 1]`
  (`IsNondegenerate.exists_lintegral_enorm_hamiltonianCurvature_exchangePerturbation_add_le`, in
  the namespace `TauCeti.SmoothTwoForm`).
* **The energy identity at cap classes.** For a smooth map `u` of `S` into a closed symplectic
  manifold whose loops along the input ends and the output end recentred at `c` converge in `C¹`
  through charts, and with integrable energy and area densities,
  `E(u) = A_{H₀}(γ₀, κ₀) + A_{H₁}(γ₁, κ₁) - A_{H_∞}(γ, κ) + ω(A) - ∫_S R_{K_c + δ}(u)` for the
  class `A = (κ₀ ⊔_u κ₁) -ᵥ κ` of `u`
  (`integral_floerEnergyDensity_exchangePerturbation_add_eq_action_add_action_sub_action`, in the
  namespace `TauCeti.SmoothTwoForm.IsNondegenerate`, like the results below). It is the cap-class
  identity of the pair of pants for `u ∘ Φ_c` and the pair-of-pants datum plus `δ`
  (`integral_floerEnergyDensity_eq_action_add_action_sub_action`), transported along `Φ_c`.
* **The energy cutoff and the action bound.** Let `u` solve the Floer equation of `K_c + δ` for
  almost complex structures tamed by `ω`, with integrated curvature at least `-C`. Its energy
  density is then integrable
  (`integrableOn_floerEnergyDensity_exchangePerturbation_add_of_isComplexLinearMap`), its energy
  over every region of `S` is at most
  `A_{H₀}(γ₀, κ₀) + A_{H₁}(γ₁, κ₁) - A_{H_∞}(γ, κ) + ω(A) + C`
  (`setIntegral_floerEnergyDensity_exchangePerturbation_add_le_action_add_action_sub_action_add`),
  and this combination is at least `-C`
  (`neg_le_action_add_action_sub_action_of_isComplexLinearMap_exchangePerturbation_add`). With the
  uniform curvature bound, `C` may be taken to be `B₀ + B₁ + B_∞ + C'` for one `C'` serving every
  parameter of the family, every member `c` and every solution.

The map `Φ_c` is not holomorphic, so `u ∘ Φ_c` need not solve a Floer equation; the bounds come
from the nonnegativity of the energy density of `u` itself, and the integrability of the energy
density of `u ∘ Φ_c` from that of `u` through the change of variables along `Φ_c`.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the graded commutativity of the pair-of-pants product and its energy
  estimate.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, Section 8.1, on
  Hamiltonian perturbations, their curvature and the energy identity.
-/

public section

open Set Real Function MeasureTheory Filter TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture CategoryTheory AlgebraicTopology HomotopyGroup
open scoped Topology _root_.Manifold

namespace TauCeti

namespace Floer

variable {M : Type*} {H : Puncture → ℝ → M → ℝ} {c : ℝ}

/-- **The pullback of a core-perturbed member of the input-exchange family.** For `0 ≤ c ≤ 1` and
a perturbation `δ = δ_s ds + δ_t dt` vanishing off a set `D` of the disc `|w| < 3`, the pullback
along `Φ_c` (`TauCeti.Floer.exchangeMap`) of the member `c` of the input-exchange family plus `δ`
is the pair-of-pants datum plus `δ`. -/
theorem perturbationPullback_exchangeMap_exchangePerturbation_add (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {δs δt : ℝ × ℝ → M → ℝ} {D : Set (ℝ × ℝ)}
    (hD : ∀ z ∈ D, ‖Complex.equivRealProdCLM.symm z‖ < 3)
    (hs : ∀ z ∉ D, δs z = 0) (ht : ∀ z ∉ D, δt z = 0) (v y : ℝ × ℝ) (x : M) :
    perturbationPullback (exchangeMap c)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1 + δs z x)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I +
          δt z x) v y x =
      pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm y) x
          (Complex.equivRealProdCLM.symm v) + (v.1 * δs y x + v.2 * δt y x) := by
  have hc : |c| ≤ 1 := abs_le.2 ⟨by linarith, hc₁⟩
  have hsplit : perturbationPullback (exchangeMap c)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1 + δs z x)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I +
        δt z x) v y x =
      perturbationPullback (exchangeMap c)
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
          v y x +
        perturbationPullback (exchangeMap c) δs δt v y x := by
    simp only [perturbationPullback_apply]
    ring
  rw [hsplit, perturbationPullback_exchangeMap_exchangePerturbation hc₀ hc₁]
  congr 1
  by_cases hy : ‖Complex.equivRealProdCLM.symm y‖ < 3
  · -- Near the disc `|w| < 3` the map `Φ_c` is the identity.
    have hφ := exchangeMap_eventuallyEq_id (c := c) hy
    rw [perturbationPullback_apply, hφ.fderiv_eq, hφ.eq_of_nhds, fderiv_id]
    simp
  · -- Off it, neither `y` nor `Φ_c y` lies in `D`: a point of `D` is fixed by `Φ_c`.
    have hy' : y ∉ D := fun h ↦ hy (hD y h)
    have hφy : exchangeMap c y ∉ D := fun h ↦ by
      have h3 := hD _ h
      have hy'' : exchangeMap c y = y :=
        injective_exchangeMap hc (exchangeMap_of_norm_le h3.le)
      exact hy (hy'' ▸ h3)
    simp [perturbationPullback_apply, hs _ hφy, ht _ hφy, hs _ hy', ht _ hy']

end Floer

namespace SmoothTwoForm

open Floer

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ⊤ M]
  {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ} {B : Puncture → ℝ} {c : ℝ}

/-- **The curvature of a core-perturbed member of the input-exchange family.** Let `δ` be a
perturbation supported in a closed set `D`, contained in an open set `U` of the disc `|w| < 3` on
which the signed longitudinal coordinate of every end is at most `1`, and let `0 ≤ c ≤ 1`. Then
along every map `u` into a manifold, the integral of `|R_{K_c + δ}(u)|` is at most
`B₀ + B₁ + B_∞` plus the integral of `|R_δ(u)|`, where `|H_q| ≤ B_q`. -/
theorem lintegral_enorm_hamiltonianCurvature_exchangePerturbation_add_le (ω : SmoothTwoForm I M)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    (hB : ∀ q t x, |H q t x| ≤ B q) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {δs δt : ℝ × ℝ → M → ℝ}
    {D U : Set (ℝ × ℝ)} (hD : IsClosed D) (hU : IsOpen U) (hDU : D ⊆ U)
    (hcore : ∀ z ∈ U, ∀ q : Puncture, (positiveEndCoord q z).1 ≤ 1)
    (hU3 : ∀ z ∈ U, ‖Complex.equivRealProdCLM.symm z‖ < 3)
    (hs : ∀ z ∉ D, δs z = 0) (ht : ∀ z ∉ D, δt z = 0) (u : ℝ × ℝ → M) :
    ∫⁻ z, ‖ω.hamiltonianCurvature
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1 + δs z x)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I +
          δt z x) z (u z)‖ₑ ≤
      ENNReal.ofReal (∑ q, B q) + ∫⁻ z, ‖ω.hamiltonianCurvature δs δt z (u z)‖ₑ := by
  have hB₀ (q : Puncture) : 0 ≤ B q := (abs_nonneg _).trans (hB q 0 (u 0))
  -- Every member vanishes on `U`, so the curvature of the sum splits.
  have hzero (v : ℂ) (z : ℝ × ℝ) (hz : z ∈ U) :
      (fun x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x v) = 0 := by
    funext x
    simp [exchangePerturbation_of_norm_le hc₀ hc₁ (hU3 z hz).le,
      pairOfPantsPerturbation_eq_zero_of_forall_le
        (fun q ↦ (fst_positiveEndCoord q z).symm.trans_le (hcore z hz q)) x]
  rw [ω.lintegral_enorm_hamiltonianCurvature_add_of_eq_zero_on hD hU hDU
    (hzero 1) (hzero Complex.I) hs ht u,
    ENNReal.ofReal_sum_of_nonneg fun q _ ↦ hB₀ q]
  exact add_le_add_left
    (lintegral_enorm_hamiltonianCurvature_exchangePerturbation_le ω hH hHs hB hc₀ hc₁ u) _

variable [FiniteDimensional ℝ E]
  {E' G' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace G']
  {J : ModelWithCorners ℝ E' G'} [TopologicalSpace N] [ChartedSpace G' N] [IsManifold J 1 N]

/-- **The curvature allowance of the core-perturbed input-exchange family, uniformly.** Let
`δ_p` be a jointly `C¹` family of perturbations, for parameters `p` in a compact set `A`,
vanishing off a common compact set `D`, contained in an open set `U` of the disc `|w| < 3` on which
the signed longitudinal coordinate of every end is at most `1`. Then there is a constant `C ≥ 0`
such that, along every map sending `D` into the compact target window `Q`, the integrated
curvature of `K_c + δ_p` is at most `B₀ + B₁ + B_∞ + C` for every `p ∈ A` and every `c ∈ [0, 1]`,
where `|H_q| ≤ B_q`. -/
theorem IsNondegenerate.exists_lintegral_enorm_hamiltonianCurvature_exchangePerturbation_add_le
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    (hB : ∀ q t x, |H q t x| ≤ B q) {δs δt : N → ℝ × ℝ → M → ℝ}
    (hδs : ContMDiff ((J.prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 1
      (fun q : (N × (ℝ × ℝ)) × M ↦ δs q.1.1 q.1.2 q.2))
    (hδt : ContMDiff ((J.prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 1
      (fun q : (N × (ℝ × ℝ)) × M ↦ δt q.1.1 q.1.2 q.2))
    {A : Set N} {D U : Set (ℝ × ℝ)} {Q : Set M}
    (hA : IsCompact A) (hD : IsCompact D) (hQ : IsCompact Q) (hU : IsOpen U) (hDU : D ⊆ U)
    (hcore : ∀ z ∈ U, ∀ q : Puncture, (positiveEndCoord q z).1 ≤ 1)
    (hU3 : ∀ z ∈ U, ‖Complex.equivRealProdCLM.symm z‖ < 3)
    (hs : ∀ p ∈ A, ∀ z ∉ D, δs p z = 0) (ht : ∀ p ∈ A, ∀ z ∉ D, δt p z = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ A, ∀ c ∈ Icc (0 : ℝ) 1, ∀ u : ℝ × ℝ → M, (∀ z ∈ D, u z ∈ Q) →
      ∫⁻ z, ‖ω.hamiltonianCurvature
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1 + δs p z x)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I +
          δt p z x) z (u z)‖ₑ ≤ ENNReal.ofReal ((∑ q, B q) + C) := by
  obtain ⟨C, hC, hbound⟩ :=
    hω.exists_lintegral_enorm_hamiltonianCurvature_le_of_isCompact hδs hδt hA hD hQ hs ht
  refine ⟨C, hC, fun p hp c hc u hu ↦ ?_⟩
  rw [ENNReal.ofReal_add (Finset.sum_nonneg fun q _ ↦ (abs_nonneg _).trans (hB q 0 (u 0))) hC]
  exact (ω.lintegral_enorm_hamiltonianCurvature_exchangePerturbation_add_le hH hHs hB hc.1 hc.2
    hD.isClosed hU hDU hcore hU3 (hs p hp) (ht p hp) u).trans
      (add_le_add le_rfl (hbound p hp u hu))

end SmoothTwoForm

namespace SmoothTwoForm.IsNondegenerate

open Floer

variable {E G V₀ V₁ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [FiniteDimensional ℝ E] [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ⊤ M] [CompactSpace M]
  [T2Space M]
  [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] [FiniteDimensional ℝ V₀]
  [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ} {u : ℝ × ℝ → M} {c : ℝ}
  {δs δt : ℝ × ℝ → M → ℝ} {D U : Set (ℝ × ℝ)}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {hσ : IsSmoothForm I 1 ω.val} {hdσ : mextDeriv ω.val = 0}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {ch : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {Φ : PartialDiffeomorph I 𝓘(ℝ, V) M V ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ : ℝ → V}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ⊤ M] [CompactSpace M] [T2Space M] in
/-- The core-perturbed member `K_c + δ` and the pair-of-pants datum plus `δ` as one-forms `K₁` and
`K₀` on `ℂ`: their components in the real coordinates of `S`, the smoothness of both, the pullback
of `K₁` along `Φ_c`, which is `K₀`, and the ends of `K₀`, where it is `H_q(t) dt`. -/
private theorem exists_exchangePerturbation_add_data (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1) (hδs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry δs))
    (hδt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry δt)) (hDU : D ⊆ U)
    (hcore : ∀ z ∈ U, ∀ q : Puncture, (positiveEndCoord q z).1 ≤ 1)
    (hU3 : ∀ z ∈ U, ‖Complex.equivRealProdCLM.symm z‖ < 3) (hs : ∀ z ∉ D, δs z = 0)
    (ht : ∀ z ∉ D, δt z = 0) :
    ∃ K₁ K₀ : ℂ → M → ℂ →L[ℝ] ℝ,
      ((fun z x ↦ K₁ (Complex.equivRealProdCLM.symm z) x 1) =
        fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1 + δs z x) ∧
      ((fun z x ↦ K₁ (Complex.equivRealProdCLM.symm z) x Complex.I) =
        fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I +
          δt z x) ∧
      ((fun z x ↦ K₀ (Complex.equivRealProdCLM.symm z) x 1) =
        fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1 + δs z x) ∧
      ((fun z x ↦ K₀ (Complex.equivRealProdCLM.symm z) x Complex.I) =
        fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I +
          δt z x) ∧
      (∀ z ∈ thricePuncturedSphereReal, ∀ x, ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) 1
        (fun p : ℂ × M ↦ K₁ p.1 p.2) (Complex.equivRealProdCLM.symm z, x)) ∧
      (∀ v y x, perturbationPullback (exchangeMap c)
        (fun z x ↦ K₁ (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K₁ (Complex.equivRealProdCLM.symm z) x Complex.I) v y x =
          K₀ (Complex.equivRealProdCLM.symm y) x (Complex.equivRealProdCLM.symm v)) ∧
      (∀ (w : ThricePuncturedSphere) x, ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) 1
        (fun p : ℂ × M ↦ K₀ p.1 p.2) ((w : ℂ), x)) ∧
      ∀ q w x, 2 ≤ q.endSign * (q.endCoord w).re →
        K₀ w x = H q (q.endCoord w).im x • q.endAngularForm w := by
  have he : ContMDiff (𝓘(ℝ, ℂ).prod I) (𝓘(ℝ, ℝ × ℝ).prod I) 1
      (fun p : ℂ × M ↦ (Complex.equivRealProdCLM p.1, p.2)) :=
    (Complex.equivRealProdCLM.contDiff.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  refine ⟨fun w x ↦ exchangePerturbation H c w x +
      (δs (Complex.equivRealProdCLM w) x • Complex.reCLM +
        δt (Complex.equivRealProdCLM w) x • Complex.imCLM),
    fun w x ↦ pairOfPantsPerturbation H w x +
      (δs (Complex.equivRealProdCLM w) x • Complex.reCLM +
        δt (Complex.equivRealProdCLM w) x • Complex.imCLM),
    by funext z x; simp, by funext z x; simp, by funext z x; simp, by funext z x; simp,
    fun z hz x ↦ (contMDiffAt_exchangePerturbation_apply hH hHs c z hz x).add
      (((hδs.comp he).contMDiffAt.smul contMDiffAt_const).add
        ((hδt.comp he).contMDiffAt.smul contMDiffAt_const)), fun v y x ↦ ?_,
    contMDiffAt_pairOfPantsPerturbation_add hH hHs hδs hδt,
    fun q _ x hw ↦ pairOfPantsPerturbation_add_eq_smul_endAngularForm
      (fun z hz ↦ hcore z (hDU hz) q) hs ht hw x⟩
  -- The pullback of `K_c + δ` along `Φ_c`, in the components of both sides.
  have h := perturbationPullback_exchangeMap_exchangePerturbation_add (H := H) hc₀ hc₁
    (fun z hz ↦ hU3 z (hDU hz)) hs ht v y x
  simp only [add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, Complex.one_re,
    Complex.one_im, Complex.I_re, Complex.I_im, smul_eq_mul, mul_one, mul_zero, add_zero,
    zero_add, ContinuousLinearEquiv.apply_symm_apply]
  rw [h]
  simp only [Complex.equivRealProdCLM_symm_apply_re, Complex.equivRealProdCLM_symm_apply_im]
  ring

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- The symplectic area density of `u ∘ Φ_c` is integrable over `S` when that of `u` is, by the
change of variables along `Φ_c`. -/
private theorem integrableOn_area_comp_exchangeMap (hc : |c| ≤ 1)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal)
    (hA : IntegrableOn (fun z ↦ ω.val (u z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
      thricePuncturedSphereReal) :
    IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω ((u ∘ exchangeMap c) z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ exchangeMap c) z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ exchangeMap c) z stdComplexLineImag) : ℝ))
      thricePuncturedSphereReal := by
  have hA' : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ))
      (exchangeMap c '' thricePuncturedSphereReal) := by
    simpa only [eval₂_mfderiv_stdComplexLine ω, image_exchangeMap_thricePuncturedSphereReal hc]
      using hA
  exact integrableOn_of_integrableOn_image_exchangeMap hc
    isOpen_thricePuncturedSphereReal.measurableSet hA' fun w hw ↦
      ω.eval₂_mfderiv_comp_stdComplexLine ((contDiff_exchangeMap c).differentiable two_ne_zero w)
        (mdifferentiableAt_exchangeMap hc hu hw)

/-- **The energy identity of the core-perturbed input-exchange family at cap classes.** Let `ω`
be a closed nondegenerate two-form on a compact manifold `M`, and `a` a homomorphism on
`H₂(M; ℤ)` which is the integral of `ω` on spherical classes based at the base points of the
loops `γ₀`, `γ₁` and `γ` below. Let `K_c` be the member `c ∈ [0, 1]` of the input-exchange family
of `C¹` period-one Hamiltonians `H_q`, and let `δ = δ_s ds + δ_t dt` be a `C¹` perturbation
vanishing off a compact set `D`, contained in an open set `U` of the disc `|w| < 3` on which the
signed longitudinal coordinate of every end is at most `1`. Let `u` be a smooth map of `S` whose
energy density for `K_c + δ` and symplectic area density are integrable over `S`, and whose loops
along the input ends `0`, `1` and along the output end recentred at `c` converge, in `C¹` through
charts as for a Floer solution at nondegenerate orbits, to loops `γ₀`, `γ₁` and `γ`. Then for cap
classes `κ₀`, `κ₁`, `κ` of these loops

`∫_S E = A_{H₀}(γ₀, κ₀) + A_{H₁}(γ₁, κ₁) - A_{H_∞}(γ, κ) + a(A) - ∫_S R_{K_c + δ}(u)`

for the class `A = (κ₀ ⊔_u κ₁) -ᵥ κ` of `u`, where `κ₀ ⊔_u κ₁` is the cap class of `γ` glued from
`κ₀` and `κ₁` along the seamed pair of pants of `u ∘ Φ_c`, as in
`integral_floerEnergyDensity_exchangePerturbation_eq_action_add_action_sub_action`. -/
theorem integral_floerEnergyDensity_exchangePerturbation_add_eq_action_add_action_sub_action
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1) (hδs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry δs))
    (hδt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry δt)) (hD : IsCompact D)
    (hU : IsOpen U) (hDU : D ⊆ U) (hcore : ∀ z ∈ U, ∀ q : Puncture, (positiveEndCoord q z).1 ≤ 1)
    (hU3 : ∀ z ∈ U, ‖Complex.equivRealProdCLM.symm z‖ < 3) (hs : ∀ z ∉ D, δs z = 0)
    (ht : ∀ z ∉ D, δt z = 0)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u thricePuncturedSphereReal)
    (hE : IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1 + δs z x)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I +
        δt z x) u) thricePuncturedSphereReal)
    (hA : IntegrableOn (fun z ↦ ω.val (u z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
      thricePuncturedSphereReal)
    {y₀ y₁ y : M} {γ₀ : Path y₀ y₀} {γ₁ : Path y₁ y₁} {γ : Path y y}
    (hγ₀ : ∀ t : unitInterval, Tendsto (u ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (hγ₁ : ∀ t : unitInterval, Tendsto (u ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ : ∀ t : unitInterval, Tendsto (fun z ↦ u (endChart .inf z + (c, 0)))
      (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    {Φ₀ : PartialDiffeomorph I 𝓘(ℝ, V₀) M V₀ ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ₀ : ℝ → V₀}
    (hξ₀ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₀) (hξp₀ : Periodic ξ₀ 1)
    (hξΦ₀ : ∀ t, ξ₀ t ∈ Φ₀.target)
    (hsrc₀ : ∀ᶠ s in atTop, ∀ t, u (endChart .zero (s, t)) ∈ Φ₀.source)
    (hconv₀ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ₀ (u (endChart .zero (s, t))) - ξ₀ t‖ +
      ‖fderiv ℝ (Φ₀ ∘ u ∘ endChart .zero) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₀ t)‖ ≤ ε)
    {Φ₁ : PartialDiffeomorph I 𝓘(ℝ, V₁) M V₁ ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ₁ : ℝ → V₁}
    (hξ₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₁) (hξp₁ : Periodic ξ₁ 1)
    (hξΦ₁ : ∀ t, ξ₁ t ∈ Φ₁.target)
    (hsrc₁ : ∀ᶠ s in atTop, ∀ t, u (endChart .one (s, t)) ∈ Φ₁.source)
    (hconv₁ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ₁ (u (endChart .one (s, t))) - ξ₁ t‖ +
      ‖fderiv ℝ (Φ₁ ∘ u ∘ endChart .one) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₁ t)‖ ≤ ε)
    (hξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ) (hξp : Periodic ξ 1) (hξΦ : ∀ t, ξ t ∈ Φ.target)
    (hsrc : ∀ᶠ s in atTop, ∀ t, u (endChart .inf (-s, t) + (c, 0)) ∈ Φ.source)
    (hconv : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (u (endChart .inf (-s, t) + (c, 0))) - ξ t‖ +
      ‖fderiv ℝ (fun z : ℝ × ℝ ↦ Φ (u (endChart .inf (-z.1, z.2) + (c, 0)))) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε)
    (ha₀ : ∀ b, a (hurewiczIntHom M y₀ 1 b) = sphereIntegralHom y₀ hσ hdσ b)
    (ha₁ : ∀ b, a (hurewiczIntHom M y₁ 1 b) = sphereIntegralHom y₁ hσ hdσ b)
    (ha : ∀ b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ hdσ b)
    (hc₀' : ∃ v, IsSmoothBasedCap I γ₀ v) (hc₁' : ∃ v, IsSmoothBasedCap I γ₁ v)
    (h₀₁ : ∃ v, IsSmoothBasedCap I ((pairOfPantsInputLoop
      (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
      (q := .zero) (by decide)).collaredTrans (pairOfPantsInputLoop
      (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
      (q := .one) (by decide))) v)
    (h₀ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop
      (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
      (q := .zero) (by decide)) v)
    (h₁ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop
      (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
      (q := .one) (by decide)) v)
    (hc' : ∃ v, IsSmoothBasedCap I γ v) (κ₀ : SphericalCapClass a ch γ₀)
    (κ₁ : SphericalCapClass a ch γ₁) (κ : SphericalCapClass a ch γ) :
    ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1 + δs z x)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I +
          δt z x) u z =
      SphericalCapClass.action hσ hdσ ha₀ (H .zero) hc₀' κ₀ +
        SphericalCapClass.action hσ hdσ ha₁ (H .one) hc₁' κ₁ -
        SphericalCapClass.action hσ hdσ ha (H .inf) hc' κ +
        PeriodGroup.area _ _
          (SphericalCapClass.pantsGlue (pairOfPantsHom
            (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₀ t))
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₁ t))
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf (hγ t)))
          (SphericalCapClass.transport (pairOfPantsSeam
            (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
            (by decide) (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₀ t))
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf (hγ t))) κ₀)
          (SphericalCapClass.transport (pairOfPantsSeam
            (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
            (by decide) (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₁ t))
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf (hγ t))) κ₁)
          -ᵥ κ) -
        ∫ z in thricePuncturedSphereReal, ω.hamiltonianCurvature
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1 + δs z x)
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I +
            δt z x) z (u z) := by
  have hc : |c| ≤ 1 := (abs_of_nonneg hc₀).trans_le hc₁
  have hu₁ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal := hu.of_le (by simp)
  obtain ⟨K₁, K₀, hK₁s, hK₁t, hK₀s, hK₀t, hK, hpull, hK₀, hKH₀⟩ :=
    exists_exchangePerturbation_add_data hH hHs hc₀ hc₁ hδs hδt hDU hcore hU3 hs ht
  rw [← hK₁s, ← hK₁t] at hE ⊢
  -- Transport everything along `Φ_c`, which maps `S` onto itself, to the map `u ∘ Φ_c` and the
  -- pair-of-pants datum plus `δ`, where the cap-class identity of the pair of pants applies.
  have hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) (u ∘ exchangeMap c)
      thricePuncturedSphereReal :=
    hu.comp (contDiff_exchangeMap c).contMDiff.contMDiffOn
      fun w hw ↦ (exchangeMap_mem_thricePuncturedSphereReal_iff hc w).2 hw
  have hS := isOpen_thricePuncturedSphereReal.measurableSet
  have himage := image_exchangeMap_thricePuncturedSphereReal hc
  rw [← himage] at hE
  have hEv := integrableOn_of_integrableOn_image_exchangeMap hc hS hE
    fun w hw ↦ ω.floerEnergyDensity_comp_exchangeMap hK hpull hc hu₁ hw
  have hAv := integrableOn_area_comp_exchangeMap hc hu₁ hA
  simp only [eval₂_mfderiv_stdComplexLine ω] at hAv
  have hRv := hω.integrableOn_hamiltonianCurvature_pairOfPantsPerturbation_add hH hHs hδs hδt hD
    hU hDU hcore hs ht hv.continuousOn
  rw [← hK₀s, ← hK₀t] at hRv
  have key := hω.integral_floerEnergyDensity_eq_action_add_action_sub_action hK₀ hKH₀ hH
    (fun q ↦ (hHs q).continuous) hv hEv hAv hRv
    (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₀ t))
    (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₁ t))
    (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf (hγ t))
    hξ₀ hξp₀ hξΦ₀
    (eventually_forall_comp_exchangeMap_endChart_mem (by decide) hsrc₀)
    (fun ε hε ↦ eventually_forall_comp_exchangeMap_endChart_le (by decide) Φ₀ (hconv₀ ε hε))
    hξ₁ hξp₁ hξΦ₁ (eventually_forall_comp_exchangeMap_endChart_mem (by decide) hsrc₁)
    (fun ε hε ↦ eventually_forall_comp_exchangeMap_endChart_le (by decide) Φ₁ (hconv₁ ε hε))
    hξ hξp hξΦ (eventually_forall_comp_exchangeMap_endChart_inf_mem hsrc)
    (fun ε hε ↦ eventually_forall_comp_exchangeMap_endChart_inf_le Φ (hconv ε hε))
    ha₀ ha₁ ha hc₀' hc₁' h₀₁ h₀ h₁ hc' κ₀ κ₁ κ
  -- Energy and integrated curvature are invariant under `Φ_c`.
  have hEeq := ω.integral_floerEnergyDensity_image_exchangeMap hK hpull hc hu₁ hS subset_rfl
  have hReq := ω.integral_hamiltonianCurvature_image_exchangeMap hK hpull hc u hS subset_rfl
  rw [himage] at hEeq hReq
  rw [hEeq, hReq]
  exact key

omit [I.Boundaryless] [T2Space M] in
/-- **Finite energy along the core-perturbed input-exchange family.** Let `δ` be a `C¹`
perturbation vanishing off a compact set `D`, contained in an open set `U` of the disc `|w| < 3`
on which the signed longitudinal coordinate of every end is at most `1`, and let `0 ≤ c ≤ 1`. A
solution `u` of `(du - X_{K_c + δ})^{0,1} = 0` on `S` for almost complex structures tamed by `ω`,
with integrable symplectic area density and whose loops converge along the input ends and the
output end recentred at `c`, jointly in the height and the angle, has integrable energy density.
The energy density of `u ∘ Φ_c` for the pair-of-pants datum plus `δ` is `det dΦ_c ≥ 0` times that
of `u`, so it is nonnegative and, with converging Hamiltonian terms along the ends, integrable;
the change of variables along `Φ_c` carries this back to `u`. -/
theorem integrableOn_floerEnergyDensity_exchangePerturbation_add_of_isComplexLinearMap
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1) (hδs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry δs))
    (hδt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry δt)) (hD : IsCompact D)
    (hU : IsOpen U) (hDU : D ⊆ U) (hcore : ∀ z ∈ U, ∀ q : Puncture, (positiveEndCoord q z).1 ≤ 1)
    (hU3 : ∀ z ∈ U, ‖Complex.equivRealProdCLM.symm z‖ < 3) (hs : ∀ z ∉ D, δs z = 0)
    (ht : ∀ z ∉ D, δt z = 0) (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal)
    (hA : IntegrableOn (fun z ↦ ω.val (u z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
      thricePuncturedSphereReal)
    {y₀ y₁ y : M} {γ₀ : Path y₀ y₀} {γ₁ : Path y₁ y₁} {γ : Path y y}
    (hγ₀ : ∀ t : unitInterval, Tendsto (u ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (hγ₁ : ∀ t : unitInterval, Tendsto (u ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ : ∀ t : unitInterval, Tendsto (fun z ↦ u (endChart .inf z + (c, 0)))
      (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1 + δs z x)
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I +
            δt z x) u z).toLinearMap) :
    IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1 + δs z x)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I +
        δt z x) u) thricePuncturedSphereReal := by
  have hc : |c| ≤ 1 := (abs_of_nonneg hc₀).trans_le hc₁
  obtain ⟨K₁, K₀, hK₁s, hK₁t, hK₀s, hK₀t, hK, hpull, hK₀, hKH₀⟩ :=
    exists_exchangePerturbation_add_data hH hHs hc₀ hc₁ hδs hδt hDU hcore hU3 hs ht
  rw [← hK₁s, ← hK₁t] at hfloer ⊢
  have hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (u ∘ exchangeMap c) thricePuncturedSphereReal :=
    hu.comp (contDiff_exchangeMap c).contMDiff.contMDiffOn
      fun w hw ↦ (exchangeMap_mem_thricePuncturedSphereReal_iff hc w).2 hw
  have hcomp (w : ℝ × ℝ) (hw : w ∈ thricePuncturedSphereReal) :=
    ω.floerEnergyDensity_comp_exchangeMap hK hpull hc hu hw
  -- The energy density of `u ∘ Φ_c` is nonnegative, as `det dΦ_c ≥ 0` and that of `u` is.
  have he (w : ℝ × ℝ) (hw : w ∈ thricePuncturedSphereReal) : 0 ≤ ω.floerEnergyDensity
      (fun z x ↦ K₀ (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K₀ (Complex.equivRealProdCLM.symm z) x Complex.I) (u ∘ exchangeMap c) w := by
    have hw' := (exchangeMap_mem_thricePuncturedSphereReal_iff hc w).2 hw
    rw [hcomp w hw]
    exact mul_nonneg (det_fderiv_exchangeMap_nonneg hc w)
      (floerEnergyDensity_nonneg hω (hJ _ hw') (hfloer _ hw'))
  have hAv := integrableOn_area_comp_exchangeMap hc hu hA
  have hRv := hω.integrableOn_hamiltonianCurvature_pairOfPantsPerturbation_add hH hHs hδs hδt hD
    hU hDU hcore hs ht hv.continuousOn
  rw [← hK₀s, ← hK₀t] at hRv
  rw [IntegrableOn, Measure.restrict_eq_self_of_ae_mem ae_mem_thricePuncturedSphereReal]
    at hAv hRv
  -- The Hamiltonian terms along the ends of `u ∘ Φ_c` converge, so its energy is finite, and the
  -- change of variables along `Φ_c` carries this back to `u`.
  have hh := tendsto_intervalIntegral_endChart_puncture_rec hv.continuousOn
    (fun q ↦ (hHs q).continuous)
    (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₀ t))
    (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₁ t))
    (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf (hγ t))
  have hEv := (hω.integrable_floerEnergyDensity_of_eq_smul_endAngularForm hK₀ hKH₀ hH hv he hAv
    hRv hh).integrableOn (s := thricePuncturedSphereReal)
  rw [← image_exchangeMap_thricePuncturedSphereReal hc]
  exact (integrableOn_image_exchangeMap_iff hc isOpen_thricePuncturedSphereReal.measurableSet
    hcomp).2 hEv

/-- **The energy cutoff of the core-perturbed input-exchange family at cap classes.** Under the
hypotheses of
`integral_floerEnergyDensity_exchangePerturbation_add_eq_action_add_action_sub_action`, without
the integrability of the energy density, let `u` solve the Floer equation
`(du - X_{K_c + δ})^{0,1} = 0` on `S` for almost complex structures `J z` tamed by `ω`, with
integrated curvature at least `-C`. Then the energy of `u` over every region `Ω ⊆ S` is at most

`A_{H₀}(γ₀, κ₀) + A_{H₁}(γ₁, κ₁) - A_{H_∞}(γ, κ) + a((κ₀ ⊔_u κ₁) -ᵥ κ) + C`.

By `IsNondegenerate.exists_lintegral_enorm_hamiltonianCurvature_exchangePerturbation_add_le`, in
the namespace `TauCeti.SmoothTwoForm`, `C = B₀ + B₁ + B_∞ + C'` serves for one constant `C'`, every
parameter of a compact family of perturbations, every `c ∈ [0, 1]` and every solution. -/
theorem setIntegral_floerEnergyDensity_exchangePerturbation_add_le_action_add_action_sub_action_add
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1) (hδs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry δs))
    (hδt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry δt)) (hD : IsCompact D)
    (hU : IsOpen U) (hDU : D ⊆ U) (hcore : ∀ z ∈ U, ∀ q : Puncture, (positiveEndCoord q z).1 ≤ 1)
    (hU3 : ∀ z ∈ U, ‖Complex.equivRealProdCLM.symm z‖ < 3) (hs : ∀ z ∉ D, δs z = 0)
    (ht : ∀ z ∉ D, δt z = 0)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u thricePuncturedSphereReal)
    (hA : IntegrableOn (fun z ↦ ω.val (u z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
      thricePuncturedSphereReal)
    {y₀ y₁ y : M} {γ₀ : Path y₀ y₀} {γ₁ : Path y₁ y₁} {γ : Path y y}
    (hγ₀ : ∀ t : unitInterval, Tendsto (u ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (hγ₁ : ∀ t : unitInterval, Tendsto (u ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ : ∀ t : unitInterval, Tendsto (fun z ↦ u (endChart .inf z + (c, 0)))
      (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    {Φ₀ : PartialDiffeomorph I 𝓘(ℝ, V₀) M V₀ ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ₀ : ℝ → V₀}
    (hξ₀ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₀) (hξp₀ : Periodic ξ₀ 1)
    (hξΦ₀ : ∀ t, ξ₀ t ∈ Φ₀.target)
    (hsrc₀ : ∀ᶠ s in atTop, ∀ t, u (endChart .zero (s, t)) ∈ Φ₀.source)
    (hconv₀ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ₀ (u (endChart .zero (s, t))) - ξ₀ t‖ +
      ‖fderiv ℝ (Φ₀ ∘ u ∘ endChart .zero) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₀ t)‖ ≤ ε)
    {Φ₁ : PartialDiffeomorph I 𝓘(ℝ, V₁) M V₁ ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ₁ : ℝ → V₁}
    (hξ₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₁) (hξp₁ : Periodic ξ₁ 1)
    (hξΦ₁ : ∀ t, ξ₁ t ∈ Φ₁.target)
    (hsrc₁ : ∀ᶠ s in atTop, ∀ t, u (endChart .one (s, t)) ∈ Φ₁.source)
    (hconv₁ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ₁ (u (endChart .one (s, t))) - ξ₁ t‖ +
      ‖fderiv ℝ (Φ₁ ∘ u ∘ endChart .one) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₁ t)‖ ≤ ε)
    (hξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ) (hξp : Periodic ξ 1) (hξΦ : ∀ t, ξ t ∈ Φ.target)
    (hsrc : ∀ᶠ s in atTop, ∀ t, u (endChart .inf (-s, t) + (c, 0)) ∈ Φ.source)
    (hconv : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (u (endChart .inf (-s, t) + (c, 0))) - ξ t‖ +
      ‖fderiv ℝ (fun z : ℝ × ℝ ↦ Φ (u (endChart .inf (-z.1, z.2) + (c, 0)))) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε)
    (ha₀ : ∀ b, a (hurewiczIntHom M y₀ 1 b) = sphereIntegralHom y₀ hσ hdσ b)
    (ha₁ : ∀ b, a (hurewiczIntHom M y₁ 1 b) = sphereIntegralHom y₁ hσ hdσ b)
    (ha : ∀ b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ hdσ b)
    (hc₀' : ∃ v, IsSmoothBasedCap I γ₀ v) (hc₁' : ∃ v, IsSmoothBasedCap I γ₁ v)
    (h₀₁ : ∃ v, IsSmoothBasedCap I ((pairOfPantsInputLoop
      (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
      (q := .zero) (by decide)).collaredTrans (pairOfPantsInputLoop
      (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
      (q := .one) (by decide))) v)
    (h₀ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop
      (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
      (q := .zero) (by decide)) v)
    (h₁ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop
      (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
      (q := .one) (by decide)) v)
    (hc' : ∃ v, IsSmoothBasedCap I γ v) (κ₀ : SphericalCapClass a ch γ₀)
    (κ₁ : SphericalCapClass a ch γ₁) (κ : SphericalCapClass a ch γ)
    {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1 + δs z x)
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I +
            δt z x) u z).toLinearMap)
    {C : ℝ} (hC : -C ≤ ∫ z in thricePuncturedSphereReal, ω.hamiltonianCurvature
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1 + δs z x)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I +
        δt z x) z (u z))
    {Ω : Set (ℝ × ℝ)} (hΩ : Ω ⊆ thricePuncturedSphereReal) :
    ∫ z in Ω, ω.floerEnergyDensity
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1 + δs z x)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I +
          δt z x) u z ≤
      SphericalCapClass.action hσ hdσ ha₀ (H .zero) hc₀' κ₀ +
        SphericalCapClass.action hσ hdσ ha₁ (H .one) hc₁' κ₁ -
        SphericalCapClass.action hσ hdσ ha (H .inf) hc' κ +
        PeriodGroup.area _ _
          (SphericalCapClass.pantsGlue (pairOfPantsHom
            (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₀ t))
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₁ t))
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf (hγ t)))
          (SphericalCapClass.transport (pairOfPantsSeam
            (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
            (by decide) (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₀ t))
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf (hγ t))) κ₀)
          (SphericalCapClass.transport (pairOfPantsSeam
            (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
            (by decide) (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₁ t))
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf (hγ t))) κ₁)
          -ᵥ κ) + C := by
  have hE := integrableOn_floerEnergyDensity_exchangePerturbation_add_of_isComplexLinearMap hω hH
    hHs hc₀ hc₁ hδs hδt hD hU hDU hcore hU3 hs ht (hu.of_le (by simp)) hA hγ₀ hγ₁ hγ hJ hfloer
  have hid := integral_floerEnergyDensity_exchangePerturbation_add_eq_action_add_action_sub_action
    hω hH hHs hc₀ hc₁ hδs hδt hD hU hDU hcore hU3 hs ht hu hE hA hγ₀ hγ₁ hγ hξ₀ hξp₀ hξΦ₀ hsrc₀
    hconv₀ hξ₁ hξp₁ hξΦ₁ hsrc₁ hconv₁ hξ hξp hξΦ hsrc hconv ha₀ ha₁ ha hc₀' hc₁' h₀₁ h₀ h₁ hc' κ₀ κ₁
    κ
  have hmono := setIntegral_mono_set hE (ae_restrict_of_forall_mem
    isOpen_thricePuncturedSphereReal.measurableSet fun z hz ↦
      floerEnergyDensity_nonneg hω (hJ z hz) (hfloer z hz))
    (Eventually.of_forall fun _ hz ↦ hΩ hz)
  linarith

/-- **The capped actions of the core-perturbed input-exchange family are bounded below.** Under the
hypotheses of
`setIntegral_floerEnergyDensity_exchangePerturbation_add_le_action_add_action_sub_action_add`,

`-C ≤ A_{H₀}(γ₀, κ₀) + A_{H₁}(γ₁, κ₁) - A_{H_∞}(γ, κ) + a((κ₀ ⊔_u κ₁) -ᵥ κ)`.

For fixed cap classes of the asymptotic orbits this bounds below the area of the class of every
solution between them; with `C = B₀ + B₁ + B_∞ + C'` as there, one bound serves the whole family
of perturbations and every member of the input-exchange family: the lower support bound of the
coefficients of the perturbed commutativity homotopy. -/
theorem neg_le_action_add_action_sub_action_of_isComplexLinearMap_exchangePerturbation_add
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1) (hδs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry δs))
    (hδt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry δt)) (hD : IsCompact D)
    (hU : IsOpen U) (hDU : D ⊆ U) (hcore : ∀ z ∈ U, ∀ q : Puncture, (positiveEndCoord q z).1 ≤ 1)
    (hU3 : ∀ z ∈ U, ‖Complex.equivRealProdCLM.symm z‖ < 3) (hs : ∀ z ∉ D, δs z = 0)
    (ht : ∀ z ∉ D, δt z = 0)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u thricePuncturedSphereReal)
    (hA : IntegrableOn (fun z ↦ ω.val (u z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
      thricePuncturedSphereReal)
    {y₀ y₁ y : M} {γ₀ : Path y₀ y₀} {γ₁ : Path y₁ y₁} {γ : Path y y}
    (hγ₀ : ∀ t : unitInterval, Tendsto (u ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (hγ₁ : ∀ t : unitInterval, Tendsto (u ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ : ∀ t : unitInterval, Tendsto (fun z ↦ u (endChart .inf z + (c, 0)))
      (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    {Φ₀ : PartialDiffeomorph I 𝓘(ℝ, V₀) M V₀ ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ₀ : ℝ → V₀}
    (hξ₀ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₀) (hξp₀ : Periodic ξ₀ 1)
    (hξΦ₀ : ∀ t, ξ₀ t ∈ Φ₀.target)
    (hsrc₀ : ∀ᶠ s in atTop, ∀ t, u (endChart .zero (s, t)) ∈ Φ₀.source)
    (hconv₀ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ₀ (u (endChart .zero (s, t))) - ξ₀ t‖ +
      ‖fderiv ℝ (Φ₀ ∘ u ∘ endChart .zero) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₀ t)‖ ≤ ε)
    {Φ₁ : PartialDiffeomorph I 𝓘(ℝ, V₁) M V₁ ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ₁ : ℝ → V₁}
    (hξ₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₁) (hξp₁ : Periodic ξ₁ 1)
    (hξΦ₁ : ∀ t, ξ₁ t ∈ Φ₁.target)
    (hsrc₁ : ∀ᶠ s in atTop, ∀ t, u (endChart .one (s, t)) ∈ Φ₁.source)
    (hconv₁ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ₁ (u (endChart .one (s, t))) - ξ₁ t‖ +
      ‖fderiv ℝ (Φ₁ ∘ u ∘ endChart .one) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₁ t)‖ ≤ ε)
    (hξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ) (hξp : Periodic ξ 1) (hξΦ : ∀ t, ξ t ∈ Φ.target)
    (hsrc : ∀ᶠ s in atTop, ∀ t, u (endChart .inf (-s, t) + (c, 0)) ∈ Φ.source)
    (hconv : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (u (endChart .inf (-s, t) + (c, 0))) - ξ t‖ +
      ‖fderiv ℝ (fun z : ℝ × ℝ ↦ Φ (u (endChart .inf (-z.1, z.2) + (c, 0)))) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε)
    (ha₀ : ∀ b, a (hurewiczIntHom M y₀ 1 b) = sphereIntegralHom y₀ hσ hdσ b)
    (ha₁ : ∀ b, a (hurewiczIntHom M y₁ 1 b) = sphereIntegralHom y₁ hσ hdσ b)
    (ha : ∀ b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ hdσ b)
    (hc₀' : ∃ v, IsSmoothBasedCap I γ₀ v) (hc₁' : ∃ v, IsSmoothBasedCap I γ₁ v)
    (h₀₁ : ∃ v, IsSmoothBasedCap I ((pairOfPantsInputLoop
      (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
      (q := .zero) (by decide)).collaredTrans (pairOfPantsInputLoop
      (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
      (q := .one) (by decide))) v)
    (h₀ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop
      (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
      (q := .zero) (by decide)) v)
    (h₁ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop
      (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
      (q := .one) (by decide)) v)
    (hc' : ∃ v, IsSmoothBasedCap I γ v) (κ₀ : SphericalCapClass a ch γ₀)
    (κ₁ : SphericalCapClass a ch γ₁) (κ : SphericalCapClass a ch γ)
    {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1 + δs z x)
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I +
            δt z x) u z).toLinearMap)
    {C : ℝ} (hC : -C ≤ ∫ z in thricePuncturedSphereReal, ω.hamiltonianCurvature
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1 + δs z x)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I +
        δt z x) z (u z)) :
    -C ≤
      SphericalCapClass.action hσ hdσ ha₀ (H .zero) hc₀' κ₀ +
        SphericalCapClass.action hσ hdσ ha₁ (H .one) hc₁' κ₁ -
        SphericalCapClass.action hσ hdσ ha (H .inf) hc' κ +
        PeriodGroup.area _ _
          (SphericalCapClass.pantsGlue (pairOfPantsHom
            (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₀ t))
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₁ t))
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf (hγ t)))
          (SphericalCapClass.transport (pairOfPantsSeam
            (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
            (by decide) (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₀ t))
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf (hγ t))) κ₀)
          (SphericalCapClass.transport (pairOfPantsSeam
            (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
            (by decide) (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₁ t))
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf (hγ t))) κ₁)
          -ᵥ κ) := by
  have hcut :=
    setIntegral_floerEnergyDensity_exchangePerturbation_add_le_action_add_action_sub_action_add hω
      hH hHs hc₀ hc₁ hδs hδt hD hU hDU hcore hU3 hs ht hu hA hγ₀ hγ₁ hγ hξ₀ hξp₀ hξΦ₀ hsrc₀
      hconv₀ hξ₁ hξp₁ hξΦ₁ hsrc₁ hconv₁ hξ hξp hξΦ hsrc hconv ha₀ ha₁ ha hc₀' hc₁' h₀₁ h₀ h₁ hc' κ₀
      κ₁ κ hJ hfloer hC
      (empty_subset _)
  rw [Measure.restrict_empty, integral_zero_measure] at hcut
  linarith

end SmoothTwoForm.IsNondegenerate

end TauCeti
