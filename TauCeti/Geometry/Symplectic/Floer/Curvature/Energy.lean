/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Manifold.Integral
import TauCeti.Geometry.Symplectic.Floer.Curvature.CompactSupport

/-!
# The energy of a perturbation supported in the zero region of a one-form

Transversality for Floer problems on punctured surfaces perturbs a given Hamiltonian one-form
`K = K_s ds + K_t dt` by a jointly `C¹` one-form `δ = δ_s ds + δ_t dt` supported in a compact set
`D` of the domain, inside an open set `U` on which `K` vanishes, such as the core of a pair of
pants or of a sphere with moving input ends. This file computes how such a perturbation changes
the energy of a map `u` which is `C¹` on `U`:

`∫_S E_{K + δ}(u) = ∫_S E_K(u) - ∫ R_δ(u)`

for every set `S ⊇ D` over which the energy density for `K` is integrable
(`TauCeti.SmoothTwoForm.IsNondegenerate.setIntegral_floerEnergyDensity_add_of_eq_zero_on`), where
`E` is the Floer energy density and `R_δ` the curvature of `δ`. The energy density for `K + δ` is
integrable over `S` exactly when the one for `K` is
(`TauCeti.SmoothTwoForm.IsNondegenerate.integrableOn_floerEnergyDensity_add_iff_of_eq_zero_on`).

Off `D` the two densities agree, since the energy density at a point only depends on the values of
the one-form there. Over `U` the one-form `K` is zero and `K + δ` is `δ`, so both are `C¹` there,
and since they agree near the boundary of `D`, the energy plus the integrated curvature over `D` is
the same for both
(`IsNondegenerate.setIntegral_floerEnergyDensity_add_hamiltonianCurvature_eq_of_eqOn`, in the
namespace `TauCeti.SmoothTwoForm`). The curvature of `K` vanishes on `U`, and the curvature of
`K + δ` is the sum of the curvatures of `K` and `δ`
(`TauCeti.SmoothTwoForm.hamiltonianCurvature_add_of_eq_zero_on`), so the energy over `D` changes by
minus the integrated curvature of `δ`. So the energy identity of `K` passes to `K + δ` with the
curvature of `K + δ` in place of that of `K`. The uniform curvature bound of compactly supported
families (`IsNondegenerate.exists_lintegral_enorm_hamiltonianCurvature_le_of_isCompact`, in the
namespace `TauCeti.SmoothTwoForm`) then makes the energy bounds of `K` uniform over a compact family
of such perturbations.

## Main results

* `TauCeti.SmoothTwoForm.IsNondegenerate.integrableOn_floerEnergyDensity_add_iff_of_eq_zero_on`:
  the energy density for `K + δ` is integrable over a set exactly when the one for `K` is.
* `TauCeti.SmoothTwoForm.IsNondegenerate.setIntegral_floerEnergyDensity_add_of_eq_zero_on`: the
  energy for `K + δ` is the energy for `K` minus the integrated curvature of `δ`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, Section 8.1, on
  Hamiltonian perturbations, their curvature and the energy identity.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M}
  {Ks Kt δs δt : ℝ × ℝ → M → ℝ} {D U : Set (ℝ × ℝ)} {u : ℝ × ℝ → M}

/-- The change `E_{K + δ}(u) - E_K(u)` of the energy density, for `δ` supported in a compact set
`D` inside an open set `U` on which `K` vanishes and `u` is `C¹`, vanishes off `D`, is integrable,
and has integral `-∫ R_δ(u)`. Over `D` both data are `C¹`, and the comparison of energies of data
agreeing near the boundary of `D`
(`IsNondegenerate.setIntegral_floerEnergyDensity_add_hamiltonianCurvature_eq_of_eqOn`) turns the
change of energy into the change of curvature, which is the curvature of `δ`. -/
private theorem IsNondegenerate.integrable_floerEnergyDensity_add_sub_of_eq_zero_on
    (hω : ω.IsNondegenerate) (hδs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry δs))
    (hδt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry δt)) (hD : IsCompact D) (hU : IsOpen U)
    (hDU : D ⊆ U) (hKs : ∀ z ∈ U, Ks z = 0) (hKt : ∀ z ∈ U, Kt z = 0)
    (hs : ∀ z ∉ D, δs z = 0) (ht : ∀ z ∉ D, δt z = 0) (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u U) :
    (∀ z ∉ D,
      ω.floerEnergyDensity (fun w y ↦ Ks w y + δs w y) (fun w y ↦ Kt w y + δt w y) u z -
        ω.floerEnergyDensity Ks Kt u z = 0) ∧
    Integrable (fun z ↦
      ω.floerEnergyDensity (fun w y ↦ Ks w y + δs w y) (fun w y ↦ Kt w y + δt w y) u z -
        ω.floerEnergyDensity Ks Kt u z) ∧
    (∫ z, (ω.floerEnergyDensity (fun w y ↦ Ks w y + δs w y) (fun w y ↦ Kt w y + δt w y) u z -
        ω.floerEnergyDensity Ks Kt u z)) = -∫ z, ω.hamiltonianCurvature δs δt z (u z) := by
  have hDm : MeasurableSet D := hD.isClosed.measurableSet
  -- Over `U` the datum `K` is zero and `K + δ` is `δ`, so both are `C¹` there.
  have hzero {Kc : ℝ × ℝ → M → ℝ} (hK : ∀ z ∈ U, Kc z = 0) :
      ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Kc) (U ×ˢ univ) :=
    (contMDiffOn_const (c := (0 : ℝ))).congr fun q hq ↦ by simp [uncurry, hK q.1 hq.1]
  have hadd {Kc δc : ℝ × ℝ → M → ℝ} (hK : ∀ z ∈ U, Kc z = 0)
      (hδ : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry δc)) :
      ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry fun w y ↦ Kc w y + δc w y)
        (U ×ˢ univ) :=
    hδ.contMDiffOn.congr fun q hq ↦ by simp [uncurry, hK q.1 hq.1]
  -- The curvature of `K` vanishes on `U`, and that of `K + δ` is the sum of the curvatures.
  have hRK : ∀ z ∈ U, ω.hamiltonianCurvature Ks Kt z (u z) = 0 := fun z hz ↦
    ω.hamiltonianCurvature_eq_zero_of_eventuallyEq_zero
      (eventually_of_mem (hU.mem_nhds hz) hKs) (eventually_of_mem (hU.mem_nhds hz) hKt) (u z)
  have hRadd (z : ℝ × ℝ) := ω.hamiltonianCurvature_add_of_eq_zero_on hD.isClosed hU hDU hKs hKt
    hs ht z (u z)
  have hRδ := hω.integrable_hamiltonianCurvature_of_isCompact hδs hδt hD hs ht
    (hu.continuousOn.mono hDU)
  have hRKD : IntegrableOn (fun z ↦ ω.hamiltonianCurvature Ks Kt z (u z)) D :=
    integrableOn_zero.congr_fun (fun z hz ↦ (hRK z (hDU hz)).symm) hDm
  have hRKδD : IntegrableOn (fun z ↦ ω.hamiltonianCurvature (fun w y ↦ Ks w y + δs w y)
      (fun w y ↦ Kt w y + δt w y) z (u z)) D :=
    (hRKD.add hRδ.integrableOn).congr_fun (fun z _ ↦ (hRadd z).symm) hDm
  have hEKD := hω.integrableOn_floerEnergyDensity hU hu (hzero hKs) (hzero hKt) hD hDU hRKD
  have hEKδD := hω.integrableOn_floerEnergyDensity hU hu (hadd hKs hδs) (hadd hKt hδt) hD hDU
    hRKδD
  -- Off `D` the two data agree, so the energy densities agree there.
  have hoff : ∀ z ∉ D,
      ω.floerEnergyDensity (fun w y ↦ Ks w y + δs w y) (fun w y ↦ Kt w y + δt w y) u z -
        ω.floerEnergyDensity Ks Kt u z = 0 := fun z hz ↦ by
    rw [ω.floerEnergyDensity_congr_perturbation (Ks' := Ks) (Kt' := Kt) u
      (by funext y; simp [hs z hz]) (by funext y; simp [ht z hz]), sub_self]
  -- Over `D`, the energy plus the integrated curvature is the same for `K` and `K + δ`.
  have hcomp := hω.setIntegral_floerEnergyDensity_add_hamiltonianCurvature_eq_of_eqOn hU hu
    (hzero hKs) (hzero hKt) (hadd hKs hδs) (hadd hKt hδt) hD hDU
    (fun z hz ↦ by funext y; simp [hs z hz.2]) (fun z hz ↦ by funext y; simp [ht z hz.2])
    hEKD hRKD hEKδD hRKδD
  have hRδD : ∫ z in D, ω.hamiltonianCurvature δs δt z (u z) =
      ∫ z, ω.hamiltonianCurvature δs δt z (u z) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦
      ω.hamiltonianCurvature_eq_zero_of_notMem hD.isClosed hs ht hz (u z)
  have hRsum : ∫ z in D, ω.hamiltonianCurvature (fun w y ↦ Ks w y + δs w y)
      (fun w y ↦ Kt w y + δt w y) z (u z) =
      (∫ z in D, ω.hamiltonianCurvature Ks Kt z (u z)) +
        ∫ z in D, ω.hamiltonianCurvature δs δt z (u z) := by
    simp only [hRadd]
    exact integral_add hRKD hRδ.integrableOn
  -- The change of the energy density vanishes off `D`, where it is integrable.
  refine ⟨hoff, (hEKδD.sub hEKD).integrable_of_forall_notMem_eq_zero hoff, ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hoff, integral_sub hEKδD hEKD]
  linarith

/-- **A perturbation supported in the zero region of a one-form preserves finite energy.** For a
nondegenerate two-form on a finite-dimensional manifold, let `δ = δ_s ds + δ_t dt` be a jointly
`C¹` Hamiltonian one-form supported in a compact set `D`, inside an open set `U` on which the
one-form `K = K_s ds + K_t dt` vanishes, and let `u` be `C¹` on `U`. Then the Floer energy density
of `u` for `K + δ` is integrable over a set `S` exactly when the one for `K` is: the two differ by
an integrable function. -/
theorem IsNondegenerate.integrableOn_floerEnergyDensity_add_iff_of_eq_zero_on
    (hω : ω.IsNondegenerate) (hδs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry δs))
    (hδt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry δt)) (hD : IsCompact D) (hU : IsOpen U)
    (hDU : D ⊆ U) (hKs : ∀ z ∈ U, Ks z = 0) (hKt : ∀ z ∈ U, Kt z = 0)
    (hs : ∀ z ∉ D, δs z = 0) (ht : ∀ z ∉ D, δt z = 0) (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u U)
    (S : Set (ℝ × ℝ)) :
    IntegrableOn
        (ω.floerEnergyDensity (fun w y ↦ Ks w y + δs w y) (fun w y ↦ Kt w y + δt w y) u) S ↔
      IntegrableOn (ω.floerEnergyDensity Ks Kt u) S := by
  have hd := (hω.integrable_floerEnergyDensity_add_sub_of_eq_zero_on hδs hδt hD hU hDU hKs hKt hs
    ht hu).2.1.integrableOn (s := S)
  refine ⟨fun h ↦ (h.sub hd).congr (ae_of_all _ fun z ↦ ?_),
    fun h ↦ (h.add hd).congr (ae_of_all _ fun z ↦ ?_)⟩ <;>
  simp only [Pi.sub_apply, Pi.add_apply] <;> ring

/-- **A perturbation supported in the zero region of a one-form changes the energy by minus its
integrated curvature.** For a nondegenerate two-form on a finite-dimensional manifold, let
`δ = δ_s ds + δ_t dt` be a jointly `C¹` Hamiltonian one-form supported in a compact set `D`,
inside an open set `U` on which the one-form `K = K_s ds + K_t dt` vanishes, and let `u` be `C¹`
on `U`. For a set `S ⊇ D` over which the Floer energy density of `u` for `K` is integrable,

`∫_S E_{K + δ}(u) = ∫_S E_K(u) - ∫ R_δ(u)`.

So any energy identity for `K` over `S` holds for `K + δ`, with the curvature of `δ` added to the
curvature term. -/
theorem IsNondegenerate.setIntegral_floerEnergyDensity_add_of_eq_zero_on
    (hω : ω.IsNondegenerate) (hδs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry δs))
    (hδt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry δt)) (hD : IsCompact D) (hU : IsOpen U)
    (hDU : D ⊆ U) (hKs : ∀ z ∈ U, Ks z = 0) (hKt : ∀ z ∈ U, Kt z = 0)
    (hs : ∀ z ∉ D, δs z = 0) (ht : ∀ z ∉ D, δt z = 0) (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u U)
    {S : Set (ℝ × ℝ)} (hDS : D ⊆ S) (hE : IntegrableOn (ω.floerEnergyDensity Ks Kt u) S) :
    ∫ z in S, ω.floerEnergyDensity (fun w y ↦ Ks w y + δs w y) (fun w y ↦ Kt w y + δt w y) u z =
      (∫ z in S, ω.floerEnergyDensity Ks Kt u z) - ∫ z, ω.hamiltonianCurvature δs δt z (u z) := by
  obtain ⟨hzero, -, hint⟩ :=
    hω.integrable_floerEnergyDensity_add_sub_of_eq_zero_on hδs hδt hD hU hDU hKs hKt hs ht hu
  -- The change of the energy density vanishes off `D ⊆ S`, so its integral over `S` is its
  -- integral over the plane.
  have hS : ∫ z in S, (ω.floerEnergyDensity (fun w y ↦ Ks w y + δs w y)
      (fun w y ↦ Kt w y + δt w y) u z - ω.floerEnergyDensity Ks Kt u z) =
      -∫ z, ω.hamiltonianCurvature δs δt z (u z) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ hzero z fun h ↦ hz (hDS h),
      hint]
  rw [integral_sub ((integrableOn_floerEnergyDensity_add_iff_of_eq_zero_on hω hδs hδt hD hU hDU
    hKs hKt hs ht hu S).2 hE) hE] at hS
  linarith

end TauCeti.SmoothTwoForm
