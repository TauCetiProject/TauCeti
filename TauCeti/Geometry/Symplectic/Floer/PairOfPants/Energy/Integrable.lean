/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Identity
import TauCeti.Topology.Instances.Real.Periodic

/-!
# Integrability and finiteness of Floer energy on a compact target

Let `ω` be a nondegenerate two-form on a finite-dimensional manifold `M`, let `K` be jointly `C¹`
on `S × M` and equal to `H_q(t) dt` beyond some height `T₀` on each end `q` for period-one
continuous Hamiltonians `H_q`, and let `u : ℝ × ℝ → M` be a `C¹` map on `S` with image in a
compact set `B ⊆ M`, nonnegative Floer energy density, and integrable symplectic area density and
curvature over `S`.

Because `[0, 1] × B` is compact, each `|H_q(t, u(φ_q(±σ, t)))|` is uniformly bounded on the
ends without any global bound on `H_q` or pointwise end limits. By the measurability lemma
`SmoothTwoForm.IsNondegenerate.aestronglyMeasurable_floerEnergyDensity` and the upper bound
`SmoothTwoForm.IsNondegenerate.lintegral_floerEnergyDensity_le_of_eq_smul_endAngularForm`
of `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Identity`, the Floer energy density of
`u` is integrable over `S`
(`IsNondegenerate.integrableOn_floerEnergyDensity_of_eq_smul_endAngularForm_of_isCompact`), and its
Lebesgue integral over `ℝ × ℝ` is finite
(`IsNondegenerate.lintegral_floerEnergyDensity_ne_top_of_isCompact`).
-/

public section

open Set Filter Topology MeasureTheory Function TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal Manifold

namespace TauCeti.SmoothTwoForm

open Floer

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M]
  [FiniteDimensional ℝ E] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ}

/-- **Automatic integrability of a nonnegative Floer energy density on a compact set.** Let `K` be
jointly `C¹` on `S × M` and equal to `H_q(t) dt` beyond `T₀` on each end `q`, where each `H_q` is
continuous and period one, and let `u` be `C¹` on `S` mapping `S` into a compact set `B` with
nonnegative Floer energy density and integrable symplectic area density and curvature over `S`.
Then compactness of `[0, 1] × B` uniformly bounds `H_q` along `B` and `∫₀¹ H_q(t, u(φ_q(±σ, t))) dt`
for `σ > 0`, making the Floer energy density integrable over `S` without global bounds on `H_q` or
end convergence. -/
theorem IsNondegenerate.integrableOn_floerEnergyDensity_of_eq_smul_endAngularForm_of_isCompact
    {K : ℂ → M → ℂ →L[ℝ] ℝ} {T₀ : ℝ} {B : Set M} {u : ℝ × ℝ → M}
    (hω : ω.IsNondegenerate)
    (hK : ∀ (w : ThricePuncturedSphere) x, ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) 1
      (fun p : ℂ × M ↦ K p.1 p.2) ((w : ℂ), x))
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hHc : ∀ q, Continuous (uncurry (H q))) (hB : IsCompact B)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal)
    (huB : ∀ z ∈ thricePuncturedSphereReal, u z ∈ B)
    (he : ∀ z ∈ thricePuncturedSphereReal, 0 ≤ ω.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z)
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal)
    (hR : IntegrableOn (fun z ↦ ω.hamiltonianCurvature
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z))
      thricePuncturedSphereReal) :
    IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u)
      thricePuncturedSphereReal := by
  rw [IntegrableOn, volume_restrict_thricePuncturedSphereReal] at hA hR ⊢
  have : CompactSpace B := isCompact_iff_compactSpace.1 hB
  have hbound (q : Puncture) : ∃ C : ℝ, ∀ t, ∀ x : B, ‖H q t x‖ ≤ C :=
    Periodic.exists_bound_of_continuous_uncurry (f := fun t (x : B) ↦ H q t x)
      (fun t ↦ funext fun x ↦ congrFun (hH q t) x) one_ne_zero
      ((hHc q).comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)))
  choose C hC using hbound
  refine ⟨hω.aestronglyMeasurable_floerEnergyDensity hK hu, ?_⟩
  rw [HasFiniteIntegral, lintegral_congr_ae (ae_mem_thricePuncturedSphereReal.mono fun z hz ↦
    Real.eNorm_eq_ofReal (he z hz))]
  refine lt_of_le_of_lt
    (hω.lintegral_floerEnergyDensity_le_of_eq_smul_endAngularForm hK hKH hH hu he hA hR
      (C := C) fun q s hs ↦ ?_) ENNReal.ofReal_lt_top
  have hmem (t : ℝ) : endChart q (s, t) ∈ thricePuncturedSphereReal :=
    endChart_mem_thricePuncturedSphereReal (lt_of_lt_of_le two_pos ((le_max_left 2 T₀).trans hs)).le
  simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) fun t _ ↦
      hC q t ⟨u (endChart q (s, t)), huB _ (hmem t)⟩

/-- **Finite Floer energy on a compact target set, without asymptotic convergence.** Let `ω` be a
nondegenerate two-form on a finite-dimensional manifold `M`, and let `K` be jointly `C¹` on `S × M`
and equal to `H_q(t) dt` beyond `T₀` on each end `q`, for period-one Hamiltonians `H_q` that are
jointly continuous on `ℝ × M`. Let `u` be `C¹` on `S`, mapping `S` into a compact set `B ⊆ M`,
with nonnegative Floer energy density on `S` and integrable symplectic area density and curvature
term `R_K(u)`. Then the Lebesgue integral of the Floer energy density of `u` is finite, without
assuming beforehand that the end-loop integrals of `H_q` converge. -/
theorem IsNondegenerate.lintegral_floerEnergyDensity_ne_top_of_isCompact
    {K : ℂ → M → ℂ →L[ℝ] ℝ} {u : ℝ × ℝ → M} {T₀ : ℝ}
    (hω : ω.IsNondegenerate)
    (hK : ∀ (w : ThricePuncturedSphere) x, ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) 1
      (fun p : ℂ × M ↦ K p.1 p.2) ((w : ℂ), x))
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hHc : ∀ q, Continuous (uncurry (H q)))
    {B : Set M} (hB : IsCompact B)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal)
    (huB : ∀ z ∈ thricePuncturedSphereReal, u z ∈ B)
    (he : ∀ z ∈ thricePuncturedSphereReal, 0 ≤ ω.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z)
    (hA : Integrable fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ))
    (hR : Integrable fun z ↦ ω.hamiltonianCurvature
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z)) :
    ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) ≠ ⊤ := by
  have hE := (hω.integrableOn_floerEnergyDensity_of_eq_smul_endAngularForm_of_isCompact hK hKH hH
    hHc hB hu huB he hA.integrableOn hR.integrableOn).lintegral_lt_top.ne
  rw [volume_restrict_thricePuncturedSphereReal] at hE
  exact hE

end TauCeti.SmoothTwoForm
