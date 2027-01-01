/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Stationary
public import TauCeti.Geometry.Symplectic.Floer.UniqueContinuation.Manifold

/-!
# Floer cylinders with zero energy over a band

Let `ω` be a nondegenerate two-form on a Hausdorff boundaryless manifold `M` modelled on a
finite-dimensional space, `H` a `C¹` time-dependent Hamiltonian and `u : ℝ × ℝ → M` a `C¹` solution
of the Floer equation `∂_s u + J_t (∂_t u - X_{H_t}(u)) = 0`, for almost complex structures `J_t`
tamed by `ω` that, like the Hamiltonian vector fields of `H`, are `C¹` in the charts of `M`. If the
energy of `u` over a band `[a, b] × [0, 1]` with `a < b` vanishes, then `u` does not depend on `s`
at all (`IsNondegenerate.forall_apply_eq_of_setIntegral_floerEnergyDensity_eq_zero`, in the
namespace `TauCeti.SmoothTwoForm`).

Indeed, `u` does not depend on `s` on the band
(`TauCeti.SmoothTwoForm.IsNondegenerate.apply_eq_of_setIntegral_floerEnergyDensity_eq_zero`), so by
unique continuation it does not depend on `s` at all
(`TauCeti.SmoothTwoForm.forall_apply_eq_of_isComplexLinearMap_perturbedMFDeriv_of_apply_eq`).

No action functional is involved, so `ω` need not be exact or weakly exact. For a weakly exact form
the energy over the band is the drop of the action, which gives
`TauCeti.SmoothTwoForm.IsNondegenerate.forall_apply_eq_of_contractibleLoopAction_eq`; for an exact
form it gives `TauCeti.SmoothTwoForm.IsFloerCylinder.strictAnti_exactLoopAction`.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), §1.4 (the action decreases along Floer cylinders).
-/

public section

open Function Set MeasureTheory
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E HM M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace HM M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] {ω : SmoothTwoForm I M}
  {H : ℝ → M → ℝ} {u : ℝ × ℝ → M}

/-- **A Floer cylinder whose energy vanishes over a band is stationary.** Let `ω` be a nondegenerate
two-form, `H` a jointly `C¹` Hamiltonian and `u` a `C¹` solution of the Floer equation
`∂_s u + J_t (∂_t u - X_{H_t}(u)) = 0` for almost complex structures `J_t` tamed by `ω`. Suppose
moreover that `J` and the Hamiltonian vector fields of `H`, read in every chart of `M`, are `C¹`. If
the energy of `u` over `[a, b] × [0, 1]` vanishes for some `a < b`, then `u` does not depend on `s`
at all: it agrees with its translates by small `c > 0` on an open rectangle, hence everywhere by
unique continuation. -/
theorem IsNondegenerate.forall_apply_eq_of_setIntegral_floerEnergyDensity_eq_zero
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hJ : ∀ α, ContDiffOn ℝ 1 (Floer.almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J z.2)
      (univ ×ˢ (extChartAt I α).target))
    (hX : ∀ α, ContDiffOn ℝ 1 (ω.hamiltonianVectorFieldInChartAt α fun z : ℝ × ℝ ↦ H z.2)
      (univ ×ˢ (extChartAt I α).target))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
    (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap) {a b : ℝ} (hab : a < b)
    (hE : ∫ z in Icc a b ×ˢ Icc 0 1,
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z = 0) :
    ∀ s t, u (s, t) = u (0, t) :=
  forall_apply_eq_of_isComplexLinearMap_perturbedMFDeriv_of_apply_eq hJ hX hu hfl hab zero_lt_one
    fun _ hs _ hs' _ ht ↦
      hω.apply_eq_of_setIntegral_floerEnergyDensity_eq_zero hH hu (fun z ↦ J z.2 (u z))
        (fun _ _ ↦ hJt _ _)
        (fun z _ ↦ isComplexLinearMap_perturbedMFDeriv_zero_left_iff.1 (hfl z)) hE
        (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self hs') (Ioo_subset_Icc_self ht)

end TauCeti.SmoothTwoForm
