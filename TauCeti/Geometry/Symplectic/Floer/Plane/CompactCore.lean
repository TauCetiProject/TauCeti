/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Curvature
import TauCeti.Geometry.Symplectic.Floer.Curvature.CompactSupport

/-!
# Curvature control for core perturbations of PSS planes

The perturbation `K = TauCeti.Floer.PSSPlane.perturbation H` of a PSS plane, `β(ε s - 1) H(t) dt`
in the end coordinates `(s, t)` of the plane, vanishes on the closed pole disc
`‖w‖ ≤ exp (2π)`, where `ε s ≤ 1` (`TauCeti.Floer.PSSPlane.perturbation_eq_zero_of_norm_le`). The
moduli spaces of PSS planes are made regular by adding Hamiltonian one-forms
`δ = δ_s ds + δ_t dt` supported in that disc: such variations, supported over any open set of the
plane, detect the cokernel of the linearized operator of a plane
(`TauCeti.Geometry.Symplectic.Floer.Plane.Transversality`). Such a
core perturbation leaves the datum `H(t) dt` on the end untouched, and since the two one-forms
have disjoint supports, the curvature of `K + δ` is the sum of their curvatures, with no mixed
Poisson-bracket term (`TauCeti.SmoothTwoForm.hamiltonianCurvature_add_of_eq_zero_on`).

This file bounds the integrated curvature of `K + δ`, which is the term by which the energy of a
perturbed plane differs from its topological energy.

* For a single perturbation supported in a closed set `D` inside an open set `U` of the pole disc,
  and `|H| ≤ B`, the integral of `|R_{K + δ}(u)|` along every map `u` is at most `B` plus the
  integral of `|R_δ(u)|`
  (`TauCeti.SmoothTwoForm.lintegral_enorm_hamiltonianCurvature_pssPlanePerturbation_add_le`).
* For a jointly `C¹` family `δ_q`, `q` in a compact parameter set, supported in a common compact
  set `D` of the pole disc, there is one constant `C ≥ 0` such that the integral of
  `|R_{K + δ_q}(u)|` is at most `B + C` for every member and every map `u` sending `D` into a
  given compact target window
  (`IsNondegenerate.exists_lintegral_enorm_hamiltonianCurvature_pssPlanePerturbation_add_le`, in
  the namespace `TauCeti.SmoothTwoForm`). On a compact target the window is the whole target, so
  the bound holds along every map.

These are the pair-of-pants statements of
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.CompactCore` for the planes of the
Piunikhin–Salamon–Schwarz maps.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  perturbed planes of the PSS maps and their transversality.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, Section 8.1, for
  localized Hamiltonian variations and curvature in the inhomogeneous equation.
-/

public section

open Function MeasureTheory Set Real
open scoped Manifold

namespace TauCeti.SmoothTwoForm

open Floer Floer.PSSPlane

/-- The components of the perturbation of a PSS plane vanish on a set `U` of the pole disc. -/
private theorem perturbation_eq_zero_of_forall_norm_le {M : Type*} {p : PSSPlane}
    {H : ℝ → M → ℝ} {U : Set (ℝ × ℝ)}
    (hcore : ∀ z ∈ U, ‖Complex.equivRealProdCLM.symm z‖ ≤ Real.exp (2 * π)) (v : ℂ) {z : ℝ × ℝ}
    (hz : z ∈ U) : (fun x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x v) = 0 := by
  funext x
  simp [perturbation_eq_zero_of_norm_le (hcore z hz) x]

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ⊤ M]
  {ω : SmoothTwoForm I M} {p : PSSPlane} {H : ℝ → M → ℝ} {B : ℝ}

/-- **Adding a core perturbation to a PSS plane adds its curvature allowance.** Let `K` be the
perturbation of a PSS plane given by a period-one `C¹` Hamiltonian `H` with `|H| ≤ B`, and let
`δ = δ_s ds + δ_t dt` vanish off a closed set `D` contained in an open set `U` of the pole disc
`‖w‖ ≤ exp (2π)`, where `K` vanishes. Then along every map `u` the integral of `|R_{K + δ}(u)|` is
at most `B` plus the integral of `|R_δ(u)|`. -/
theorem lintegral_enorm_hamiltonianCurvature_pssPlanePerturbation_add_le (ω : SmoothTwoForm I M)
    (hH : Periodic H 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry H))
    (hB : ∀ t x, |H t x| ≤ B) {δs δt : ℝ × ℝ → M → ℝ} {D U : Set (ℝ × ℝ)} (hD : IsClosed D)
    (hU : IsOpen U) (hDU : D ⊆ U)
    (hcore : ∀ z ∈ U, ‖Complex.equivRealProdCLM.symm z‖ ≤ Real.exp (2 * π))
    (hs : ∀ z ∉ D, δs z = 0) (ht : ∀ z ∉ D, δt z = 0) (u : ℝ × ℝ → M) :
    ∫⁻ z, ‖ω.hamiltonianCurvature
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1 + δs z x)
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I + δt z x)
        z (u z)‖ₑ ≤
      ENNReal.ofReal B + ∫⁻ z, ‖ω.hamiltonianCurvature δs δt z (u z)‖ₑ := by
  rw [ω.lintegral_enorm_hamiltonianCurvature_add_of_eq_zero_on hD hU hDU
    (fun _ hz ↦ perturbation_eq_zero_of_forall_norm_le hcore 1 hz)
    (fun _ hz ↦ perturbation_eq_zero_of_forall_norm_le hcore Complex.I hz) hs ht u]
  exact add_le_add_left
    (ω.lintegral_enorm_hamiltonianCurvature_pssPlanePerturbation_le hH hHs hB u) _

variable [FiniteDimensional ℝ E]
  {E' G' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace G']
  {J : ModelWithCorners ℝ E' G'} [TopologicalSpace N] [ChartedSpace G' N] [IsManifold J 1 N]

/-- **Core perturbations of a PSS plane have a uniform curvature allowance.** Let `ω` be a
nondegenerate two-form on a finite-dimensional manifold `M`, `K` the perturbation of a PSS plane
given by a period-one `C¹` Hamiltonian `H` with `|H| ≤ B`, and `δ_q`, `q ∈ A`, a jointly `C¹`
family of perturbations over a compact parameter set `A`, vanishing off a common compact set `D`
contained in an open set `U` of the pole disc `‖w‖ ≤ exp (2π)`. Then there is a constant `C ≥ 0`
such that for every `q ∈ A` and every map `u` sending `D` into the compact set `Q`, the integral of
`|R_{K + δ_q}(u)|` over the plane is at most `B + C`. -/
theorem IsNondegenerate.exists_lintegral_enorm_hamiltonianCurvature_pssPlanePerturbation_add_le
    (hω : ω.IsNondegenerate) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry H)) (hB : ∀ t x, |H t x| ≤ B)
    {δs δt : N → ℝ × ℝ → M → ℝ}
    (hδs : ContMDiff ((J.prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 1
      (fun r : (N × (ℝ × ℝ)) × M ↦ δs r.1.1 r.1.2 r.2))
    (hδt : ContMDiff ((J.prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 1
      (fun r : (N × (ℝ × ℝ)) × M ↦ δt r.1.1 r.1.2 r.2))
    {A : Set N} {D U : Set (ℝ × ℝ)} {Q : Set M} (hA : IsCompact A) (hD : IsCompact D)
    (hQ : IsCompact Q) (hU : IsOpen U) (hDU : D ⊆ U)
    (hcore : ∀ z ∈ U, ‖Complex.equivRealProdCLM.symm z‖ ≤ Real.exp (2 * π))
    (hs : ∀ q ∈ A, ∀ z ∉ D, δs q z = 0) (ht : ∀ q ∈ A, ∀ z ∉ D, δt q z = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ A, ∀ u : ℝ × ℝ → M, (∀ z ∈ D, u z ∈ Q) →
      ∫⁻ z, ‖ω.hamiltonianCurvature
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1 + δs q z x)
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I + δt q z x)
        z (u z)‖ₑ ≤ ENNReal.ofReal (B + C) := by
  obtain ⟨C, hC, hbound⟩ :=
    hω.exists_lintegral_enorm_hamiltonianCurvature_le_of_isCompact hδs hδt hA hD hQ hs ht
  refine ⟨C, hC, fun q hq u hu ↦ ?_⟩
  rw [ENNReal.ofReal_add ((abs_nonneg _).trans (hB 0 (u 0))) hC]
  exact (ω.lintegral_enorm_hamiltonianCurvature_pssPlanePerturbation_add_le hH hHs hB
    hD.isClosed hU hDU hcore (hs q hq) (ht q hq) u).trans (add_le_add le_rfl (hbound q hq u hu))

end TauCeti.SmoothTwoForm
