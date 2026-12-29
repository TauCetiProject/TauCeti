/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Manifold
import TauCeti.Analysis.Calculus.DifferentialForm.Stokes
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth

/-!
# Integrated Floer energy identities for manifold targets

Integrating the pointwise Floer energy identity
`ω(du - X_K) = ω(du) + d(K(u)) - R_K(u)`
(`SmoothTwoForm.IsNondegenerate.floerEnergyDensity_eq`) over a rectangle `[a₁, b₁] × [a₂, b₂]` of
the domain gives

`∫ ω(du - X_K) = ∫ u^* ω + ∮ K(u) - ∫ R_K(u)`

(`SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity`). The exterior derivative `d(K(u))`
is a function on the domain alone, so the divergence theorem applies to it whatever the target.
The integrability of the energy density and of `R_K(u)` is assumed, and that of the area density
follows. If `K(u)` has compact support in the plane, the boundary term disappears and the energy
over the whole plane is `∫ u^* ω - ∫ R_K(u)`
(`SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_of_hasCompactSupport`). More generally,
when the perturbation data themselves vanish outside a compact set and `u` is only `C¹` near that
set, the energy over every region containing it is `∫ u^* ω - ∫ R_K(u)`
(`SmoothTwoForm.IsNondegenerate.setIntegral_floerEnergyDensity_of_forall_notMem_eq_zero`). Since
`d(K(u))` is linear in `K`, the energy plus the integrated curvature over a compact region only
depends on the data near its boundary: two data that agree outside the region give the same value
(`IsNondegenerate.setIntegral_floerEnergyDensity_add_hamiltonianCurvature_eq_of_eqOn`).

This file also records the integrability of the area and energy densities over compact sets,
monotonicity of the energy in the domain for Floer solutions under tamed structures, shrinking an
integration region to the support of the perturbation, and the constant-form specializations to
symplectic vector spaces.

## Main results

* `SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity`: the energy identity on a rectangle.
* `SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_of_hasCompactSupport`: the energy
  identity on the plane for a compactly supported perturbation.
* `SmoothTwoForm.IsNondegenerate.setIntegral_floerEnergyDensity_of_forall_notMem_eq_zero`: for
  perturbation data vanishing outside a compact set, the energy over any region containing that
  set is `∫ u^* ω - ∫ R_K(u)`, with no boundary term; the vector-space case is
  `SymplecticForm.setIntegral_floerEnergyDensity_of_forall_notMem_eq_zero`.
* `SmoothTwoForm.integrableOn_eval₂_mfderiv`: the symplectic area density of a `C¹` map is
  integrable over compact subsets of its domain.
* `SmoothTwoForm.IsNondegenerate.integrableOn_floerEnergyDensity`: over a compact set where `u`
  and `K` are `C¹`, the energy density is integrable whenever the curvature is.
* `SmoothTwoForm.IsNondegenerate.setIntegral_floerEnergyDensity_mono_set`: on a solution for
  tamed structures the energy over a region is at most the energy over any larger region.
* `SmoothTwoForm.IsNondegenerate.setIntegral_floerEnergyDensity_le_sub`: on a solution for tamed
  structures the energy over a region inside `T \ U` is at most the energy over `T` minus that
  over `U`.
* `IsNondegenerate.setIntegral_floerEnergyDensity_add_hamiltonianCurvature_eq_of_eqOn`:
  changing the perturbation data inside a compact region `D` does not change the energy plus the
  integrated curvature over `D`; the vector-space case is
  `SymplecticForm.setIntegral_floerEnergyDensity_add_hamiltonianCurvature_eq_of_eqOn`.
  Over the whole plane, when the curvatures and one of the energy densities are integrable, the
  other energy density is integrable
  (`IsNondegenerate.integrable_floerEnergyDensity_of_eqOn`), and the same holds for the energy plus
  the integrated curvature over the plane
  (`IsNondegenerate.integral_floerEnergyDensity_add_hamiltonianCurvature_eq_of_eqOn`).
* `SmoothTwoForm.integral_floerEnergyDensity_sub_add_eq_of_eventuallyEq_zero`: where the
  perturbation data vanish the energy is the area, so energy minus area plus integrated curvature
  does not change when a region is shrunk to the part where the data live.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, Section 8.1,
  on Hamiltonian perturbations, curvature, and the energy identity.
* P. Seidel, *Fukaya categories and Picard–Lefschetz theory*, Section 8.
-/

public noncomputable section

open Function MeasureTheory Set
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {Ks Kt : ℝ × ℝ → M → ℝ} {u : ℝ × ℝ → M}

/-- **The energy identity on a rectangle, for a manifold target.** Let `u` and the perturbation
data `K = K_s ds + K_t dt` be `C¹` over an open neighbourhood `U` of a rectangle
`[a₁, b₁] × [a₂, b₂]`, for a nondegenerate two-form on a finite-dimensional manifold. If the
energy density and the curvature `R_K(u)` are integrable over the rectangle, then the energy over
the rectangle is the symplectic area `∫ u^* ω`, plus the integral of the pulled-back one-form
`K(u) = K_s(u) ds + K_t(u) dt` over the positively oriented boundary, minus the integral of
`R_K(u)`. Closedness of the two-form is not used. -/
theorem IsNondegenerate.integral_floerEnergyDensity [FiniteDimensional ℝ E]
    (hω : ω.IsNondegenerate) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u U)
    (hKs : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Ks) (U ×ˢ univ))
    (hKt : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Kt) (U ×ˢ univ))
    {a b : ℝ × ℝ} (hab : a ≤ b) (habU : Icc a b ⊆ U)
    (hE : IntegrableOn (ω.floerEnergyDensity Ks Kt u) (Icc a b))
    (hR : IntegrableOn (fun z ↦ ω.hamiltonianCurvature Ks Kt z (u z)) (Icc a b)) :
    ∫ z in Icc a b, ω.floerEnergyDensity Ks Kt u z =
      (∫ z in Icc a b, (SmoothBundleForm.eval₂ ω (u z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) +
        ((∫ s in a.1..b.1, Ks (s, a.2) (u (s, a.2))) + (∫ t in a.2..b.2, Kt (b.1, t) (u (b.1, t))) -
          (∫ s in a.1..b.1, Ks (s, b.2) (u (s, b.2))) -
          ∫ t in a.2..b.2, Kt (a.1, t) (u (a.1, t))) -
        ∫ z in Icc a b, ω.hamiltonianCurvature Ks Kt z (u z) := by
  -- The pulled-back components `K_s(u)` and `K_t(u)` are `C¹` functions on the domain, to which
  -- Green's theorem applies.
  have hgraph : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod I) 1 (fun w ↦ (w, u w)) U :=
    contMDiffOn_id.prodMk hu
  have hmem : MapsTo (fun w ↦ (w, u w)) U (U ×ˢ univ) := fun _ hz ↦ ⟨hz, mem_univ _⟩
  have hf : ContDiffOn ℝ 1 (fun w ↦ Kt w (u w)) U :=
    contMDiffOn_iff_contDiffOn.mp (hKt.comp hgraph hmem)
  have hg : ContDiffOn ℝ 1 (fun w ↦ Ks w (u w)) U :=
    contMDiffOn_iff_contDiffOn.mp (hKs.comp hgraph hmem)
  have hderiv : IntegrableOn (fun z ↦ fderiv ℝ (fun w ↦ Kt w (u w)) z stdComplexLineReal -
      fderiv ℝ (fun w ↦ Ks w (u w)) z stdComplexLineImag) (Icc a b) :=
    integrableOn_fderiv_sub_fderiv_Icc hU hg hf habU
  -- The pointwise energy identity on the rectangle.
  have hpt : ∀ z ∈ Icc a b, ω.floerEnergyDensity Ks Kt u z =
      (SmoothBundleForm.eval₂ ω (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ) +
        (fderiv ℝ (fun w ↦ Kt w (u w)) z stdComplexLineReal -
          fderiv ℝ (fun w ↦ Ks w (u w)) z stdComplexLineImag) -
        ω.hamiltonianCurvature Ks Kt z (u z) := by
    intro z hz
    have hzU := habU hz
    have hzU' : (z, u z) ∈ U ×ˢ (univ : Set M) := hmem hzU
    exact hω.floerEnergyDensity_eq
      ((hu.contMDiffAt (hU.mem_nhds hzU)).mdifferentiableAt one_ne_zero)
      ((hKs.contMDiffAt ((hU.prod isOpen_univ).mem_nhds hzU')).mdifferentiableAt one_ne_zero)
      ((hKt.contMDiffAt ((hU.prod isOpen_univ).mem_nhds hzU')).mdifferentiableAt one_ne_zero)
  -- The symplectic area density is integrable, as the difference of integrable functions.
  have harea : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) (Icc a b) := by
    refine ((hE.sub hderiv).add hR).congr_fun (fun z hz ↦ ?_) measurableSet_Icc
    simp only [Pi.add_apply, Pi.sub_apply, hpt z hz]
    ring
  have hsum : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ) +
        (fderiv ℝ (fun w ↦ Kt w (u w)) z stdComplexLineReal -
          fderiv ℝ (fun w ↦ Ks w (u w)) z stdComplexLineImag)) (Icc a b) :=
    harea.add hderiv
  rw [setIntegral_congr_fun measurableSet_Icc hpt, integral_sub hsum hR,
    integral_add harea hderiv, stdComplexLineReal_eq, stdComplexLineImag_eq,
    integral_fderiv_sub_fderiv_Icc hU hg hf hab habU]

/-- **The energy identity on the plane, for a compactly supported perturbation.** Let `u` and the
perturbation data `K = K_s ds + K_t dt` be `C¹` on the whole plane, for a nondegenerate two-form
on a finite-dimensional manifold, and suppose that the pulled-back one-form
`K(u) = K_s(u) ds + K_t(u) dt` has compact support. If the energy density and the curvature
`R_K(u)` are integrable over the plane, then the energy is the symplectic area `∫ u^* ω` minus the
integral of `R_K(u)`: the exterior derivative `d(K(u))` integrates to zero. This applies to
perturbation data on a closed surface that vanish near a point, written in the plane chart of the
complement of that point. -/
theorem IsNondegenerate.integral_floerEnergyDensity_of_hasCompactSupport
    [FiniteDimensional ℝ E] (hω : ω.IsNondegenerate) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
    (hKs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Ks))
    (hKt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Kt))
    (hKs₀ : HasCompactSupport fun w ↦ Ks w (u w)) (hKt₀ : HasCompactSupport fun w ↦ Kt w (u w))
    (hE : Integrable (ω.floerEnergyDensity Ks Kt u))
    (hR : Integrable fun z ↦ ω.hamiltonianCurvature Ks Kt z (u z)) :
    ∫ z, ω.floerEnergyDensity Ks Kt u z =
      (∫ z, (SmoothBundleForm.eval₂ ω (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) -
        ∫ z, ω.hamiltonianCurvature Ks Kt z (u z) := by
  -- The pulled-back components `K_s(u)` and `K_t(u)` are compactly supported `C¹` functions on
  -- the plane, so the integrals of their partial derivatives vanish.
  have hgraph : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod I) 1 (fun w ↦ (w, u w)) :=
    contMDiff_id.prodMk hu
  have hf : ContDiff ℝ 1 (fun w ↦ Kt w (u w)) := contMDiff_iff_contDiff.mp (hKt.comp hgraph)
  have hg : ContDiff ℝ 1 (fun w ↦ Ks w (u w)) := contMDiff_iff_contDiff.mp (hKs.comp hgraph)
  have hdK : Integrable fun z ↦ fderiv ℝ (fun w ↦ Kt w (u w)) z stdComplexLineReal -
      fderiv ℝ (fun w ↦ Ks w (u w)) z stdComplexLineImag :=
    (integrable_fderiv_apply_of_hasCompactSupport hf hKt₀ _).sub
      (integrable_fderiv_apply_of_hasCompactSupport hg hKs₀ _)
  have hderiv : ∫ z, (fderiv ℝ (fun w ↦ Kt w (u w)) z stdComplexLineReal -
      fderiv ℝ (fun w ↦ Ks w (u w)) z stdComplexLineImag) = 0 := by
    simpa using setIntegral_fderiv_apply_sub_fderiv_apply_eq_zero hf hKt₀ (subset_univ _) hg hKs₀
      (subset_univ _) stdComplexLineReal stdComplexLineImag
  -- The pointwise energy identity.
  have hpt (z : ℝ × ℝ) : ω.floerEnergyDensity Ks Kt u z =
      (SmoothBundleForm.eval₂ ω (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ) +
        (fderiv ℝ (fun w ↦ Kt w (u w)) z stdComplexLineReal -
          fderiv ℝ (fun w ↦ Ks w (u w)) z stdComplexLineImag) -
        ω.hamiltonianCurvature Ks Kt z (u z) :=
    hω.floerEnergyDensity_eq ((hu z).mdifferentiableAt one_ne_zero)
      ((hKs _).mdifferentiableAt one_ne_zero) ((hKt _).mdifferentiableAt one_ne_zero)
  -- The symplectic area density is integrable, as a combination of integrable functions.
  have harea : Integrable fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ) :=
    ((hE.sub hdK).add hR).congr (Filter.Eventually.of_forall fun z ↦ by
      simp only [Pi.add_apply, Pi.sub_apply, hpt z]
      ring)
  have hsum : Integrable fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ) +
        (fderiv ℝ (fun w ↦ Kt w (u w)) z stdComplexLineReal -
          fderiv ℝ (fun w ↦ Ks w (u w)) z stdComplexLineImag) := harea.add hdK
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_sub hsum hR,
    integral_add harea hdK, hderiv, add_zero]

open Filter Topology

/-- The pointwise energy identity `E = u^* ω + d(K(u)) - R_K(u)` holds at every point of the
domain, if the data vanish outside a closed set `C` and `u` and `K` are `C¹` over an open
neighbourhood of `C`: off `C` every perturbation term vanishes. -/
private theorem IsNondegenerate.floerEnergyDensity_eq_of_forall_notMem_eq_zero
    [FiniteDimensional ℝ E] (hω : ω.IsNondegenerate) {U C : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u U)
    (hKs : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Ks) (U ×ˢ univ))
    (hKt : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Kt) (U ×ˢ univ))
    (hC : IsClosed C) (hCU : C ⊆ U) (hKsC : ∀ z ∉ C, Ks z = 0) (hKtC : ∀ z ∉ C, Kt z = 0)
    (z : ℝ × ℝ) : ω.floerEnergyDensity Ks Kt u z =
      (SmoothBundleForm.eval₂ ω (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ) +
        (fderiv ℝ (fun w ↦ Kt w (u w)) z stdComplexLineReal -
          fderiv ℝ (fun w ↦ Ks w (u w)) z stdComplexLineImag) -
        ω.hamiltonianCurvature Ks Kt z (u z) := by
  by_cases hz : z ∈ C
  · have hzU := hCU hz
    have hzU' : (z, u z) ∈ U ×ˢ (univ : Set M) := ⟨hzU, mem_univ _⟩
    exact hω.floerEnergyDensity_eq
      ((hu.contMDiffAt (hU.mem_nhds hzU)).mdifferentiableAt one_ne_zero)
      ((hKs.contMDiffAt ((hU.prod isOpen_univ).mem_nhds hzU')).mdifferentiableAt one_ne_zero)
      ((hKt.contMDiffAt ((hU.prod isOpen_univ).mem_nhds hzU')).mdifferentiableAt one_ne_zero)
  · -- Off `C`, the data and their pullbacks along `u` vanish near `z`.
    have hev {K : ℝ × ℝ → M → ℝ} (hK : ∀ z ∉ C, K z = 0) : K =ᶠ[𝓝 z] fun _ _ ↦ 0 :=
      notMem_tsupport_iff_eventuallyEq.1 fun h ↦
        hz (closure_minimal (support_subset_iff'.2 hK) hC h)
    have hd {K : ℝ × ℝ → M → ℝ} (hK : ∀ z ∉ C, K z = 0) :
        fderiv ℝ (fun w ↦ K w (u w)) z = 0 :=
      fderiv_of_notMem_tsupport ℝ fun h ↦ hz
        (closure_minimal (support_subset_iff'.2 fun w hw ↦ by simp [hK w hw]) hC h)
    rw [ω.hamiltonianCurvature_congr_of_eventuallyEq (hev hKsC) (hev hKtC),
      hamiltonianCurvature_zero, hd hKsC, hd hKtC]
    simp [floerEnergyDensity_def, hKsC z hz, hKtC z hz, Pi.zero_def, hamiltonianVectorField_const]

/-- **The energy identity for compactly supported perturbation data, for a manifold target.**
Let the perturbation data `K = K_s ds + K_t dt` vanish outside a compact set `C` of the domain,
and let `u` and `K` be `C¹` over an open neighbourhood `U` of `C`, for a nondegenerate two-form on
a finite-dimensional manifold. Then for every set `D ⊇ C` over which the energy density
and the curvature `R_K(u)` are integrable, the energy over `D` is the symplectic area `∫_D u^* ω`
minus the integral of `R_K(u)`: the exterior derivative `d(K(u))` is compactly supported, so the
boundary term of the energy identity vanishes. Closedness of the two-form is not used. -/
theorem IsNondegenerate.setIntegral_floerEnergyDensity_of_forall_notMem_eq_zero
    [FiniteDimensional ℝ E] (hω : ω.IsNondegenerate) {U C D : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u U)
    (hKs : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Ks) (U ×ˢ univ))
    (hKt : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Kt) (U ×ˢ univ))
    (hC : IsCompact C) (hCU : C ⊆ U) (hKsC : ∀ z ∉ C, Ks z = 0) (hKtC : ∀ z ∉ C, Kt z = 0)
    (hCD : C ⊆ D) (hE : IntegrableOn (ω.floerEnergyDensity Ks Kt u) D)
    (hR : IntegrableOn (fun z ↦ ω.hamiltonianCurvature Ks Kt z (u z)) D) :
    ∫ z in D, ω.floerEnergyDensity Ks Kt u z =
      (∫ z in D, (SmoothBundleForm.eval₂ ω (u z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) -
        ∫ z in D, ω.hamiltonianCurvature Ks Kt z (u z) := by
  -- Each pulled-back component `K(u)` is `C¹` on the whole domain, with support in `C`.
  have hcomp {K : ℝ × ℝ → M → ℝ}
      (hK : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry K) (U ×ˢ univ))
      (hKC : ∀ z ∉ C, K z = 0) :
      ContDiff ℝ 1 (fun w ↦ K w (u w)) ∧ HasCompactSupport (fun w ↦ K w (u w)) ∧
        tsupport (fun w ↦ K w (u w)) ⊆ C := by
    have hsupp : tsupport (fun w ↦ K w (u w)) ⊆ C :=
      closure_minimal (support_subset_iff'.2 fun w hw ↦ by simp [hKC w hw]) hC.isClosed
    have hKU : ContDiffOn ℝ 1 (fun w ↦ K w (u w)) U :=
      contMDiffOn_iff_contDiffOn.mp (hK.comp (contMDiffOn_id.prodMk hu)
        fun _ hz ↦ ⟨hz, mem_univ _⟩)
    refine ⟨contDiff_iff_contDiffAt.2 fun z ↦ ?_,
      HasCompactSupport.intro hC fun w hw ↦ by simp [hKC w hw], hsupp⟩
    by_cases hz : z ∈ U
    · exact hKU.contDiffAt (hU.mem_nhds hz)
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hz (hCU (hsupp h)))
  obtain ⟨hs, hsc, hss⟩ := hcomp hKs hKsC
  obtain ⟨ht, htc, hts⟩ := hcomp hKt hKtC
  have hpt := hω.floerEnergyDensity_eq_of_forall_notMem_eq_zero hU hu hKs hKt hC.isClosed hCU
    hKsC hKtC
  -- The exterior derivative `d(K(u))` is integrable, vanishes off `C`, and has integral zero.
  set d : ℝ × ℝ → ℝ := fun z ↦ fderiv ℝ (fun w ↦ Kt w (u w)) z stdComplexLineReal -
    fderiv ℝ (fun w ↦ Ks w (u w)) z stdComplexLineImag with hd
  have hdi : Integrable d := (integrable_fderiv_apply_of_hasCompactSupport ht htc _).sub
    (integrable_fderiv_apply_of_hasCompactSupport hs hsc _)
  have hdD : ∫ z in D, d z = 0 :=
    setIntegral_fderiv_apply_sub_fderiv_apply_eq_zero ht htc (hts.trans hCD) hs hsc
      (hss.trans hCD) _ _
  -- The area density is integrable, as a combination of integrable functions.
  have harea : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) D := by
    refine ((hE.sub hdi.integrableOn).add hR).congr (Filter.Eventually.of_forall fun z ↦ ?_)
    simp only [Pi.add_apply, Pi.sub_apply, hpt z, hd]
    ring
  have hsum : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ) + d z) D :=
    harea.add hdi.integrableOn
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_sub hsum hR,
    integral_add harea hdi.integrableOn, hdD, add_zero]

/-- **The area density is integrable over compact sets.** If `u` is `C¹` on an open set `U`, then
over a compact set `C ⊆ U` the two-form evaluated on the derivatives of `u` along two fixed
vectors, `z ↦ ω_{u(z)}(du_z a, du_z b)`, is integrable. -/
theorem integrableOn_eval₂_mfderiv (ω : SmoothTwoForm I M) {U C : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u U) (hC : IsCompact C) (hCU : C ⊆ U) (a b : ℝ × ℝ) :
    IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z a)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z b) : ℝ)) C := by
  have h := (ω.isSmoothForm.of_le (by simp)).continuousOn_apply_mfderiv hU hu a b
  simp only [← SmoothBundleForm.eval₂_apply] at h
  exact (h.mono hCU).integrableOn_compact hC

/-- **Integrability of the energy density, for a manifold target.** Let `u` and the perturbation
datum `K = K_s ds + K_t dt` be `C¹` over an open set `U` of the domain, for a nondegenerate
two-form on a finite-dimensional manifold, and let `T ⊆ U` be compact. If the curvature `R_K(u)` is
integrable over `T`, so is the Floer energy density: by the pointwise energy identity it differs
from `R_K(u)` by the symplectic area density and the exterior derivative `d(K(u))`, both continuous
on `U`. -/
theorem IsNondegenerate.integrableOn_floerEnergyDensity [FiniteDimensional ℝ E]
    (hω : ω.IsNondegenerate) {U T : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u U)
    (hKs : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Ks) (U ×ˢ univ))
    (hKt : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Kt) (U ×ˢ univ))
    (hT : IsCompact T) (hTU : T ⊆ U)
    (hR : IntegrableOn (fun z ↦ ω.hamiltonianCurvature Ks Kt z (u z)) T) :
    IntegrableOn (ω.floerEnergyDensity Ks Kt u) T := by
  have hmem : MapsTo (fun w ↦ (w, u w)) U (U ×ˢ univ) := fun _ hz ↦ ⟨hz, mem_univ _⟩
  have harea := ω.integrableOn_eval₂_mfderiv hU hu hT hTU stdComplexLineReal stdComplexLineImag
  -- Each pulled-back component `K(u)` is `C¹` on `U`, so its derivative is continuous on `U`.
  have hd {K : ℝ × ℝ → M → ℝ}
      (hK : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry K) (U ×ˢ univ)) (e : ℝ × ℝ) :
      IntegrableOn (fun z ↦ fderiv ℝ (fun w ↦ K w (u w)) z e) T := by
    have hKu : ContDiffOn ℝ 1 (fun w ↦ K w (u w)) U :=
      contMDiffOn_iff_contDiffOn.mp (hK.comp (contMDiffOn_id.prodMk hu) hmem)
    exact (((hKu.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const).mono
      hTU).integrableOn_compact hT
  refine ((harea.add ((hd hKt stdComplexLineReal).sub (hd hKs stdComplexLineImag))).sub
    hR).congr_fun (fun z hz ↦ ?_) hT.isClosed.measurableSet
  have hzU := hTU hz
  have hmd {K : ℝ × ℝ → M → ℝ}
      (hK : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry K) (U ×ˢ univ)) :
      MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (uncurry K) (z, u z) :=
    (hK.contMDiffAt ((hU.prod isOpen_univ).mem_nhds (hmem hzU))).mdifferentiableAt one_ne_zero
  rw [hω.floerEnergyDensity_eq ((hu.contMDiffAt (hU.mem_nhds hzU)).mdifferentiableAt
    one_ne_zero) (hmd hKs) (hmd hKt)]
  rfl

/-- **Monotonicity of the energy in the domain, for a manifold target.** If `u` solves the Floer
equation on a set `t` for structures `J z` on `T_{u z} M` tamed by `ω`, with integrable
energy density on `t`, then the energy over every `s ⊆ t` is at most the energy over `t`. The
vector-space case is `SymplecticForm.setIntegral_floerEnergyDensity_mono_set`. -/
theorem IsNondegenerate.setIntegral_floerEnergyDensity_mono_set (hω : ω.IsNondegenerate)
    {s t : Set (ℝ × ℝ)} (hst : s ⊆ t)
    (hint : IntegrableOn (ω.floerEnergyDensity Ks Kt u) t)
    {J : (z : ℝ × ℝ) → AlmostComplexStructure (TangentSpace I (u z))}
    (hJ : ∀ z ∈ t, (hω.symplecticFormAt (u z)).Tames (J z))
    (h : ∀ z ∈ t, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
      (ω.perturbedMFDeriv Ks Kt u z).toLinearMap) :
    ∫ z in s, ω.floerEnergyDensity Ks Kt u z ≤ ∫ z in t, ω.floerEnergyDensity Ks Kt u z :=
  setIntegral_mono_set hint
    ((ae_restrict_iff₀ (aestronglyMeasurable_const.nullMeasurableSet_le hint.1)).2
      (ae_of_all _ fun z hz ↦ floerEnergyDensity_nonneg hω (hJ z hz) (h z hz)))
    (Filter.Eventually.of_forall hst)

/-- **The energy of a region inside a difference, for a manifold target.** If `u` solves the
Floer equation on a set `T` for structures `J z` on `T_{u z} M` tamed by `ω`, with integrable
energy density on `T`, then for a measurable `U ⊆ T` the energy over every `S ⊆ T \ U` is at most
the energy over `T` minus the energy over `U`. -/
theorem IsNondegenerate.setIntegral_floerEnergyDensity_le_sub (hω : ω.IsNondegenerate)
    {S T U : Set (ℝ × ℝ)} {J : (z : ℝ × ℝ) → AlmostComplexStructure (TangentSpace I (u z))}
    (hJ : ∀ z ∈ T, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfl : ∀ z ∈ T, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
      (ω.perturbedMFDeriv Ks Kt u z).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity Ks Kt u) T) (hUT : U ⊆ T) (hU : MeasurableSet U)
    (hS : S ⊆ T \ U) :
    ∫ z in S, ω.floerEnergyDensity Ks Kt u z ≤
      (∫ z in T, ω.floerEnergyDensity Ks Kt u z) - ∫ z in U, ω.floerEnergyDensity Ks Kt u z := by
  rw [← setIntegral_sdiff hU hint hUT]
  exact hω.setIntegral_floerEnergyDensity_mono_set hS (hint.mono_set sdiff_subset)
    (fun z hz ↦ hJ z hz.1) (fun z hz ↦ hfl z hz.1)

/-- **Changing the perturbation inside a compact region, for a manifold target.** Let `u` and two
perturbation data `K = K_s ds + K_t dt` and `K' = K'_s ds + K'_t dt` be `C¹` over an open set `U`
of the domain, for a nondegenerate two-form on a finite-dimensional manifold, and let `D ⊆ U` be
compact. If `K` and `K'` agree at every point of `U` outside `D`, and the energy densities and the
curvatures along `u` are integrable over `D`, then the energy plus the integrated curvature over
`D` is the same for both data:

`∫_D E_K(u) + ∫_D R_K(u) = ∫_D E_{K'}(u) + ∫_D R_{K'}(u)`.

By the pointwise energy identity the difference of the two sides is the integral of the exterior
derivative `d((K - K')(u))`, and `(K - K')(u)` is supported in `D`. In particular the boundary
term of the energy identity over `D` only sees the datum near the boundary of `D`. -/
theorem IsNondegenerate.setIntegral_floerEnergyDensity_add_hamiltonianCurvature_eq_of_eqOn
    [FiniteDimensional ℝ E] (hω : ω.IsNondegenerate) {Ks' Kt' : ℝ × ℝ → M → ℝ}
    {U D : Set (ℝ × ℝ)} (hU : IsOpen U) (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u U)
    (hKs : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Ks) (U ×ˢ univ))
    (hKt : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Kt) (U ×ˢ univ))
    (hKs' : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Ks') (U ×ˢ univ))
    (hKt' : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Kt') (U ×ˢ univ))
    (hD : IsCompact D) (hDU : D ⊆ U) (hs : EqOn Ks Ks' (U \ D)) (ht : EqOn Kt Kt' (U \ D))
    (hE : IntegrableOn (ω.floerEnergyDensity Ks Kt u) D)
    (hR : IntegrableOn (fun z ↦ ω.hamiltonianCurvature Ks Kt z (u z)) D)
    (hE' : IntegrableOn (ω.floerEnergyDensity Ks' Kt' u) D)
    (hR' : IntegrableOn (fun z ↦ ω.hamiltonianCurvature Ks' Kt' z (u z)) D) :
    (∫ z in D, ω.floerEnergyDensity Ks Kt u z) +
        ∫ z in D, ω.hamiltonianCurvature Ks Kt z (u z) =
      (∫ z in D, ω.floerEnergyDensity Ks' Kt' u z) +
        ∫ z in D, ω.hamiltonianCurvature Ks' Kt' z (u z) := by
  have hmem : MapsTo (fun w ↦ (w, u w)) U (U ×ˢ univ) := fun _ hz ↦ ⟨hz, mem_univ _⟩
  have hpull {K : ℝ × ℝ → M → ℝ}
      (hK : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry K) (U ×ˢ univ)) :
      ContDiffOn ℝ 1 (fun w ↦ K w (u w)) U :=
    contMDiffOn_iff_contDiffOn.mp (hK.comp (contMDiffOn_id.prodMk hu) hmem)
  -- The difference `(K - K')(u)` of each component, cut off outside `D`, is a compactly
  -- supported `C¹` function on the plane which agrees with the difference near every point of `U`.
  have hdiff {K K' : ℝ × ℝ → M → ℝ}
      (hK : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry K) (U ×ˢ univ))
      (hK' : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry K') (U ×ˢ univ))
      (hKK' : EqOn K K' (U \ D)) :
      ContDiff ℝ 1 (D.indicator fun w ↦ K w (u w) - K' w (u w)) ∧
        HasCompactSupport (D.indicator fun w ↦ K w (u w) - K' w (u w)) ∧
        tsupport (D.indicator fun w ↦ K w (u w) - K' w (u w)) ⊆ D ∧
        ∀ z ∈ U, D.indicator (fun w ↦ K w (u w) - K' w (u w)) =ᶠ[𝓝 z]
          fun w ↦ K w (u w) - K' w (u w) := by
    have hsupp : tsupport (D.indicator fun w ↦ K w (u w) - K' w (u w)) ⊆ D :=
      closure_minimal (support_indicator_subset) hD.isClosed
    have hloc : ∀ z ∈ U, D.indicator (fun w ↦ K w (u w) - K' w (u w)) =ᶠ[𝓝 z]
        fun w ↦ K w (u w) - K' w (u w) := fun z hz ↦ by
      filter_upwards [hU.mem_nhds hz] with w hw
      by_cases hwD : w ∈ D
      · rw [indicator_of_mem hwD]
      · rw [indicator_of_notMem hwD, hKK' ⟨hw, hwD⟩, sub_self]
    refine ⟨contDiff_iff_contDiffAt.2 fun z ↦ ?_, HasCompactSupport.intro hD fun w hw ↦
      indicator_of_notMem hw _, hsupp, hloc⟩
    by_cases hz : z ∈ U
    · exact (((hpull hK).sub (hpull hK')).contDiffAt (hU.mem_nhds hz)).congr_of_eventuallyEq
        (hloc z hz)
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hz (hDU (hsupp h)))
  obtain ⟨hfs, hfsc, hfss, hfsl⟩ := hdiff hKs hKs' hs
  obtain ⟨hft, hftc, hfts, hftl⟩ := hdiff hKt hKt' ht
  -- The exterior derivative of the cut-off difference integrates to zero over `D`.
  set d : ℝ × ℝ → ℝ := fun z ↦
    fderiv ℝ (D.indicator fun w ↦ Kt w (u w) - Kt' w (u w)) z stdComplexLineReal -
      fderiv ℝ (D.indicator fun w ↦ Ks w (u w) - Ks' w (u w)) z stdComplexLineImag with hd
  have hdi : Integrable d := (integrable_fderiv_apply_of_hasCompactSupport hft hftc _).sub
    (integrable_fderiv_apply_of_hasCompactSupport hfs hfsc _)
  have hdD : ∫ z in D, d z = 0 :=
    setIntegral_fderiv_apply_sub_fderiv_apply_eq_zero hft hftc hfts hfs hfsc hfss _ _
  -- On `D`, by the pointwise energy identity for both data, the energy plus the curvature
  -- changes by this exterior derivative.
  have hpt : ∀ z ∈ D, ω.floerEnergyDensity Ks Kt u z + ω.hamiltonianCurvature Ks Kt z (u z) =
      ω.floerEnergyDensity Ks' Kt' u z + ω.hamiltonianCurvature Ks' Kt' z (u z) + d z := by
    intro z hz
    have hzU := hDU hz
    have hzU' : (z, u z) ∈ U ×ˢ (univ : Set M) := hmem hzU
    have hmd {K : ℝ × ℝ → M → ℝ}
        (hK : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry K) (U ×ˢ univ)) :
        MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (uncurry K) (z, u z) :=
      (hK.contMDiffAt ((hU.prod isOpen_univ).mem_nhds hzU')).mdifferentiableAt one_ne_zero
    have hud : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u z :=
      (hu.contMDiffAt (hU.mem_nhds hzU)).mdifferentiableAt one_ne_zero
    have hda {K : ℝ × ℝ → M → ℝ}
        (hK : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry K) (U ×ˢ univ)) :
        DifferentiableAt ℝ (fun w ↦ K w (u w)) z :=
      ((hpull hK).contDiffAt (hU.mem_nhds hzU)).differentiableAt one_ne_zero
    have hfd (K K' : ℝ × ℝ → M → ℝ)
        (hK : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry K) (U ×ˢ univ))
        (hK' : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry K') (U ×ˢ univ))
        (hloc : D.indicator (fun w ↦ K w (u w) - K' w (u w)) =ᶠ[𝓝 z]
          fun w ↦ K w (u w) - K' w (u w)) (v : ℝ × ℝ) :
        fderiv ℝ (D.indicator fun w ↦ K w (u w) - K' w (u w)) z v =
          fderiv ℝ (fun w ↦ K w (u w)) z v - fderiv ℝ (fun w ↦ K' w (u w)) z v := by
      rw [hloc.fderiv_eq, fderiv_fun_sub (hda hK) (hda hK'), sub_apply]
    rw [hω.floerEnergyDensity_eq hud (hmd hKs) (hmd hKt),
      hω.floerEnergyDensity_eq hud (hmd hKs') (hmd hKt'), hd]
    beta_reduce
    rw [hfd Kt Kt' hKt hKt' (hftl z hzU), hfd Ks Ks' hKs hKs' (hfsl z hzU)]
    ring
  rw [← integral_add hE hR, ← integral_add hE' hR', setIntegral_congr_fun hD.measurableSet hpt,
    integral_add (f := fun z ↦ ω.floerEnergyDensity Ks' Kt' u z +
      ω.hamiltonianCurvature Ks' Kt' z (u z)) (hE'.add hR') hdi.integrableOn, hdD, add_zero]

/-- **Changing the perturbation inside a compact region preserves finite energy.** Let `u` and the
perturbation data `K' = K'_s ds + K'_t dt` be `C¹` over an open set `U` of the domain, for a
nondegenerate two-form on a finite-dimensional manifold, and let `D ⊆ U` be compact. If `K'` agrees
with `K` at every point outside `D`, the energy density of `u` for `K` is integrable over the plane,
and the curvature of `K'` along `u` is integrable over `D`, then the energy density of `u` for `K'`
is integrable over the plane. -/
theorem IsNondegenerate.integrable_floerEnergyDensity_of_eqOn
    [FiniteDimensional ℝ E] (hω : ω.IsNondegenerate) {Ks' Kt' : ℝ × ℝ → M → ℝ}
    {U D : Set (ℝ × ℝ)} (hU : IsOpen U) (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u U)
    (hKs' : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Ks') (U ×ˢ univ))
    (hKt' : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Kt') (U ×ˢ univ))
    (hD : IsCompact D) (hDU : D ⊆ U) (hs : EqOn Ks Ks' Dᶜ) (ht : EqOn Kt Kt' Dᶜ)
    (hE : Integrable (ω.floerEnergyDensity Ks Kt u))
    (hR' : IntegrableOn (fun z ↦ ω.hamiltonianCurvature Ks' Kt' z (u z)) D) :
    Integrable (ω.floerEnergyDensity Ks' Kt' u) := by
  rw [← integrableOn_univ, ← union_compl_self D]
  exact .union (hω.integrableOn_floerEnergyDensity hU hu hKs' hKt' hD hDU hR')
    (hE.integrableOn.congr_fun (fun z hz ↦
      ω.floerEnergyDensity_congr_perturbation u (hs hz) (ht hz)) hD.measurableSet.compl)

/-- **Changing the perturbation inside a compact region, over the whole plane, for a manifold
target.** Let `u` and two perturbation data `K = K_s ds + K_t dt` and `K' = K'_s ds + K'_t dt` be
`C¹` over an open set `U` of the domain, for a nondegenerate two-form on a finite-dimensional
manifold, and let `D ⊆ U` be compact. If `K` and `K'` agree at every point outside `D`, and the
energy density for `K` and the curvatures of both along `u` are integrable, then the energy plus the
integrated curvature over the plane is the same for both data:

`∫ E_K(u) + ∫ R_K(u) = ∫ E_{K'}(u) + ∫ R_{K'}(u)`.

The energy density for `K'` is then integrable as well
(`IsNondegenerate.integrable_floerEnergyDensity_of_eqOn`). Off `D` both densities agree pointwise,
and over `D` this is
`IsNondegenerate.setIntegral_floerEnergyDensity_add_hamiltonianCurvature_eq_of_eqOn`. -/
theorem IsNondegenerate.integral_floerEnergyDensity_add_hamiltonianCurvature_eq_of_eqOn
    [FiniteDimensional ℝ E] (hω : ω.IsNondegenerate) {Ks' Kt' : ℝ × ℝ → M → ℝ}
    {U D : Set (ℝ × ℝ)} (hU : IsOpen U) (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u U)
    (hKs : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Ks) (U ×ˢ univ))
    (hKt : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Kt) (U ×ˢ univ))
    (hKs' : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Ks') (U ×ˢ univ))
    (hKt' : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Kt') (U ×ˢ univ))
    (hD : IsCompact D) (hDU : D ⊆ U) (hs : EqOn Ks Ks' Dᶜ) (ht : EqOn Kt Kt' Dᶜ)
    (hE : Integrable (ω.floerEnergyDensity Ks Kt u))
    (hR : Integrable fun z ↦ ω.hamiltonianCurvature Ks Kt z (u z))
    (hR' : Integrable fun z ↦ ω.hamiltonianCurvature Ks' Kt' z (u z)) :
    (∫ z, ω.floerEnergyDensity Ks Kt u z) + ∫ z, ω.hamiltonianCurvature Ks Kt z (u z) =
      (∫ z, ω.floerEnergyDensity Ks' Kt' u z) + ∫ z, ω.hamiltonianCurvature Ks' Kt' z (u z) := by
  have hDc : IsOpen Dᶜ := hD.isClosed.isOpen_compl
  have hE' := hω.integrable_floerEnergyDensity_of_eqOn hU hu hKs' hKt' hD hDU hs ht hE
    hR'.integrableOn
  -- Off `D` the data agree near every point, so the energy densities and the curvatures agree.
  have hEc : ∫ z in Dᶜ, ω.floerEnergyDensity Ks Kt u z =
      ∫ z in Dᶜ, ω.floerEnergyDensity Ks' Kt' u z :=
    setIntegral_congr_fun hD.measurableSet.compl fun z hz ↦
      ω.floerEnergyDensity_congr_perturbation u (hs hz) (ht hz)
  have hRc : ∫ z in Dᶜ, ω.hamiltonianCurvature Ks Kt z (u z) =
      ∫ z in Dᶜ, ω.hamiltonianCurvature Ks' Kt' z (u z) :=
    setIntegral_congr_fun hD.measurableSet.compl fun z hz ↦ by
      rw [ω.hamiltonianCurvature_congr_of_eventuallyEq (eventually_of_mem (hDc.mem_nhds hz) hs)
        (eventually_of_mem (hDc.mem_nhds hz) ht)]
  linarith [integral_add_compl hD.measurableSet hE, integral_add_compl hD.measurableSet hR,
    integral_add_compl hD.measurableSet hE', integral_add_compl hD.measurableSet hR',
    hω.setIntegral_floerEnergyDensity_add_hamiltonianCurvature_eq_of_eqOn hU hu hKs hKt hKs' hKt'
      hD hDU (hs.mono fun _ hz ↦ hz.2) (ht.mono fun _ hz ↦ hz.2) hE.integrableOn hR.integrableOn
      hE'.integrableOn hR'.integrableOn]

/-- **Shrinking to where the datum lives, for a manifold target.** Let `T ⊆ D` with `D`
measurable, and let `K_s` and `K_t` vanish near every point of `D \ T`. If the energy density, the
symplectic area density and the curvature `R_K(u)` are integrable over `D`, then the Floer energy
minus the symplectic area plus the integrated curvature is the same over `D` as over `T`. -/
theorem integral_floerEnergyDensity_sub_add_eq_of_eventuallyEq_zero {D T : Set (ℝ × ℝ)}
    (hD : MeasurableSet D) (hTD : T ⊆ D) (hKsD : ∀ z ∈ D \ T, Ks =ᶠ[𝓝 z] 0)
    (hKtD : ∀ z ∈ D \ T, Kt =ᶠ[𝓝 z] 0) (hE : IntegrableOn (ω.floerEnergyDensity Ks Kt u) D)
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) D)
    (hR : IntegrableOn (fun z ↦ ω.hamiltonianCurvature Ks Kt z (u z)) D) :
    (∫ z in D, ω.floerEnergyDensity Ks Kt u z) -
      (∫ z in D, (SmoothBundleForm.eval₂ ω (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) +
      (∫ z in D, ω.hamiltonianCurvature Ks Kt z (u z)) =
    (∫ z in T, ω.floerEnergyDensity Ks Kt u z) -
      (∫ z in T, (SmoothBundleForm.eval₂ ω (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) +
      ∫ z in T, ω.hamiltonianCurvature Ks Kt z (u z) := by
  -- Off `T` the datum vanishes, so the energy is the area and the curvature vanishes.
  have hzero (z : ℝ × ℝ) (hz : z ∈ D \ T) :
      ω.floerEnergyDensity Ks Kt u z -
        (SmoothBundleForm.eval₂ ω (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ) +
        ω.hamiltonianCurvature Ks Kt z (u z) = 0 := by
    have hKs' : Ks =ᶠ[𝓝 z] fun _ _ ↦ 0 := hKsD z hz
    have hKt' : Kt =ᶠ[𝓝 z] fun _ _ ↦ 0 := hKtD z hz
    rw [ω.hamiltonianCurvature_congr_of_eventuallyEq hKs' hKt', hamiltonianCurvature_zero]
    simp [floerEnergyDensity_def, hKs'.self_of_nhds, hKt'.self_of_nhds,
      hamiltonianVectorField_const]
  have h := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume) hD hTD hzero
  have e₁ := integral_add (hE.sub hA) hR
  have e₂ := integral_sub hE hA
  have e₃ := integral_add ((hE.mono_set hTD).sub (hA.mono_set hTD)) (hR.mono_set hTD)
  have e₄ := integral_sub (hE.mono_set hTD) (hA.mono_set hTD)
  simp only [Pi.sub_apply] at e₁ e₃
  linarith

end TauCeti.SmoothTwoForm

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

open Filter Topology in
/-- **The energy identity for compactly supported perturbation data.** Let the perturbation data
`K = K_s ds + K_t dt` vanish outside a compact set `C` of the domain, and let `u` and `K` be `C¹`
over an open neighbourhood `U` of `C`. Then for every measurable set `D ⊇ C` over which the energy
density is integrable, the energy over `D` is the symplectic area `∫_D u^* ω` minus the integral of
the curvature `R_K(u)`. This is the constant-form case of
`TauCeti.SmoothTwoForm.IsNondegenerate.setIntegral_floerEnergyDensity_of_forall_notMem_eq_zero`; the
curvature is continuous here, so its integrability is automatic. -/
theorem setIntegral_floerEnergyDensity_of_forall_notMem_eq_zero (ω : SymplecticForm V)
    {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V} {U C D : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 1 u U) (hKs : ContDiffOn ℝ 1 (uncurry Ks) (U ×ˢ univ))
    (hKt : ContDiffOn ℝ 1 (uncurry Kt) (U ×ˢ univ)) (hC : IsCompact C) (hCU : C ⊆ U)
    (hKsC : ∀ z ∉ C, Ks z = 0) (hKtC : ∀ z ∉ C, Kt z = 0) (hD : MeasurableSet D) (hCD : C ⊆ D)
    (hE : IntegrableOn (ω.floerEnergyDensity Ks Kt u) D) :
    ∫ z in D, ω.floerEnergyDensity Ks Kt u z =
      (∫ z in D, ω (fderiv ℝ u z stdComplexLineReal) (fderiv ℝ u z stdComplexLineImag)) -
        ∫ z in D, ω.hamiltonianCurvature Ks Kt z (u z) := by
  -- The curvature is continuous on `U` and vanishes off the compact set `C ⊆ U`.
  have hR : IntegrableOn (fun z ↦ ω.hamiltonianCurvature Ks Kt z (u z)) D := by
    refine (((ω.continuousOn_hamiltonianCurvature_comp hU hu.continuousOn hKs hKt).mono
      hCU).integrableOn_compact hC).of_forall_sdiff_eq_zero hD fun z hz ↦ ?_
    have hev {K : ℝ × ℝ → V → ℝ} (hK : ∀ z ∉ C, K z = 0) : K =ᶠ[𝓝 z] fun _ _ ↦ 0 :=
      Filter.eventually_of_mem (hC.isClosed.isOpen_compl.mem_nhds hz.2) fun w hw ↦ hK w hw
    rw [ω.hamiltonianCurvature_congr_of_eventuallyEq (hev hKsC) (hev hKtC),
      hamiltonianCurvature_zero_left]
    simp
  have hE' : ω.constSmooth.floerEnergyDensity Ks Kt u = ω.floerEnergyDensity Ks Kt u :=
    funext (floerEnergyDensity_constSmooth ω Ks Kt u)
  have hR' : (fun z ↦ ω.constSmooth.hamiltonianCurvature Ks Kt z (u z)) =
      fun z ↦ ω.hamiltonianCurvature Ks Kt z (u z) :=
    funext fun z ↦ hamiltonianCurvature_constSmooth ω Ks Kt z (u z)
  have h :=
    (isNondegenerate_constSmooth ω).setIntegral_floerEnergyDensity_of_forall_notMem_eq_zero hU
    (contMDiffOn_iff_contDiffOn.mpr hu)
    (contMDiffOn_prod_modelWithCornersSelf_iff.mpr (contMDiffOn_iff_contDiffOn.mpr hKs))
    (contMDiffOn_prod_modelWithCornersSelf_iff.mpr (contMDiffOn_iff_contDiffOn.mpr hKt))
    hC hCU hKsC hKtC hCD
    (hE' ▸ hE) (hR' ▸ hR)
  simpa only [hE', hR', eval₂_constSmooth_mfderiv_stdComplexLine] using h

open SmoothTwoForm in
/-- **Changing the perturbation inside a compact region.** Let `u` and two perturbation data `K`
and `K'` be `C¹` over an open set `U` of the domain, and let `D ⊆ U` be compact. If `K` and `K'`
agree at every point of `U` outside `D`, then the energy plus the integrated curvature over `D` is
the same for both data:

`∫_D E_K(u) + ∫_D R_K(u) = ∫_D E_{K'}(u) + ∫_D R_{K'}(u)`.

This is the constant-form case of
`SmoothTwoForm.IsNondegenerate.setIntegral_floerEnergyDensity_add_hamiltonianCurvature_eq_of_eqOn`;
all four integrands are continuous on `U`, so their integrability over `D` is automatic. -/
theorem setIntegral_floerEnergyDensity_add_hamiltonianCurvature_eq_of_eqOn (ω : SymplecticForm V)
    {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V} {U D : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 1 u U) (hKs : ContDiffOn ℝ 1 (uncurry Ks) (U ×ˢ univ))
    (hKt : ContDiffOn ℝ 1 (uncurry Kt) (U ×ˢ univ))
    (hKs' : ContDiffOn ℝ 1 (uncurry Ks') (U ×ˢ univ))
    (hKt' : ContDiffOn ℝ 1 (uncurry Kt') (U ×ˢ univ)) (hD : IsCompact D) (hDU : D ⊆ U)
    (hs : EqOn Ks Ks' (U \ D)) (ht : EqOn Kt Kt' (U \ D)) :
    (∫ z in D, ω.floerEnergyDensity Ks Kt u z) +
        ∫ z in D, ω.hamiltonianCurvature Ks Kt z (u z) =
      (∫ z in D, ω.floerEnergyDensity Ks' Kt' u z) +
        ∫ z in D, ω.hamiltonianCurvature Ks' Kt' z (u z) := by
  -- The energy densities and the curvatures are continuous on `U`, hence integrable over `D`.
  have hint {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f U) : IntegrableOn f D :=
    (hf.mono hDU).integrableOn_compact hD
  have h := IsNondegenerate.setIntegral_floerEnergyDensity_add_hamiltonianCurvature_eq_of_eqOn
    (isNondegenerate_constSmooth ω) hU (contMDiffOn_iff_contDiffOn.mpr hu)
    (contMDiffOn_prod_modelWithCornersSelf_iff.mpr (contMDiffOn_iff_contDiffOn.mpr hKs))
    (contMDiffOn_prod_modelWithCornersSelf_iff.mpr (contMDiffOn_iff_contDiffOn.mpr hKt))
    (contMDiffOn_prod_modelWithCornersSelf_iff.mpr (contMDiffOn_iff_contDiffOn.mpr hKs'))
    (contMDiffOn_prod_modelWithCornersSelf_iff.mpr (contMDiffOn_iff_contDiffOn.mpr hKt'))
    hD hDU hs ht
    (funext (floerEnergyDensity_constSmooth ω Ks Kt u) ▸
      hint (ω.continuousOn_floerEnergyDensity hU hu hKs hKt))
    (by simpa only [hamiltonianCurvature_constSmooth] using
      hint (ω.continuousOn_hamiltonianCurvature_comp hU hu.continuousOn hKs hKt))
    (funext (floerEnergyDensity_constSmooth ω Ks' Kt' u) ▸
      hint (ω.continuousOn_floerEnergyDensity hU hu hKs' hKt'))
    (by simpa only [hamiltonianCurvature_constSmooth] using
      hint (ω.continuousOn_hamiltonianCurvature_comp hU hu.continuousOn hKs' hKt'))
  simpa only [floerEnergyDensity_constSmooth, hamiltonianCurvature_constSmooth] using h

end TauCeti.SymplecticForm
