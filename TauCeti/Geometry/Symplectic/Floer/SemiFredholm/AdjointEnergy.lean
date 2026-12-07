/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Linearization.Adjoint
public import TauCeti.Geometry.Symplectic.Floer.Linearization.Pullback
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Density
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Geometry.Symplectic.Floer.SemiFredholm.Patching

/-!
# The energy of a covector field on a domain with cylindrical ends

The injectivity estimate for the formal adjoint `D^*_w` of the linearized Floer operator
(`TauCeti.SymplecticForm.floerLinearizationAdjoint`) on a punctured domain `S` with cylindrical
ends measures a covector field `η` by its energy: on each end `i`, the `W^{1,2}` energy beyond a
height `T` of `η` read in a chart `φ i` of that end as a `(0, 1)`-form
(`TauCeti.Floer.covectorPullback`), plus the `W^{1,2}` energy of `η` on a compact core `K`. When a
map `w` is pre-glued at an end, this estimate is patched together from an estimate on the far part
of that end and one on the rest of `S`, by cutting `η` along a cutoff that rises on a long neck of
the end. This file records the steps of that patching that do not depend on the domain, its ends
or its weight; the domain enters only through the openness of `S`, the compactness of `K` and the
integrability of the energy densities on the ends.

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `adjointEnergy`: the energy of a covector field read in a finite family `φ` of end charts, with a
  core `K`.
* `adjointEnergy_le_add`: the energy splits along a cutoff, up to a factor `2`.
* `setIntegral_norm_covectorPullback_sq_le_adjointEnergy`: the energy controls the square norm on
  a neck of one end.
* `adjointEnergy_le_mul_integral_floerLinearizationAdjoint_of_cutoff`: for a cutoff that rises
  along the neck of a holomorphic chart `ψ` with `ρ ≤ det dψ` for the weight `ρ`, estimates for the
  two cut pieces with constants `C₁` and `C₀` and a long neck give the estimate with constant
  `8 (C₀ + C₁)`.
* `adjointEnergy_le_mul_integral_floerLinearizationAdjoint_of_eventuallyEq`: an estimate along `u`
  is the same estimate along a map `w` that agrees with `u` near the support.

The domain-specific instances are the pair of pants
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Patching`) and the capped surface
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Pregluing.Adjoint`).

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on the uniformly bounded right inverses of glued Cauchy–Riemann operators.
-/

public section

open Function Set MeasureTheory
open scoped Topology ENNReal

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : Type*} [Fintype ι]

/-- The energy of a covector field `η` along `w`, read in a family `φ` of end charts with the core
`K`: the `W^{1,2}` energy beyond the height `T` of `η` read in the chart `φ i` of each end `i`
(`TauCeti.Floer.covectorPullback`), plus that of `η` on `K`. -/
noncomputable def adjointEnergy (φ : ι → ℝ × ℝ → ℝ × ℝ) (K : Set (ℝ × ℝ))
    (J : ℝ × ℝ → V → V →L[ℝ] V) (w : ℝ × ℝ → V) (T : ℝ) (η : ℝ × ℝ → V →L[ℝ] ℝ) : ℝ :=
  (∑ i, ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback (φ i) J w η) ζ) +
    ∫ z in K, sobolevDensity η z

/-- The defining equation of `TauCeti.SymplecticForm.adjointEnergy`: the energies of `η` beyond
the height `T` in the end charts `φ i`, plus its energy on the core `K`. -/
theorem adjointEnergy_def (φ : ι → ℝ × ℝ → ℝ × ℝ) (K : Set (ℝ × ℝ)) (J : ℝ × ℝ → V → V →L[ℝ] V)
    (w : ℝ × ℝ → V) (T : ℝ) (η : ℝ × ℝ → V →L[ℝ] ℝ) :
    adjointEnergy φ K J w T η =
      (∑ i, ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback (φ i) J w η) ζ) +
        ∫ z in K, sobolevDensity η z :=
  (rfl)

theorem adjointEnergy_nonneg (φ : ι → ℝ × ℝ → ℝ × ℝ) (K : Set (ℝ × ℝ))
    (J : ℝ × ℝ → V → V →L[ℝ] V) (w : ℝ × ℝ → V) (T : ℝ) (η : ℝ × ℝ → V →L[ℝ] ℝ) :
    0 ≤ adjointEnergy φ K J w T η :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sobolevDensity_nonneg _ _)
    (integral_nonneg fun _ ↦ sobolevDensity_nonneg _ _)

/-- **Splitting the energy.** Let `S` be open, `K` compact and `φ` a family of `C²` end charts
along which the energy densities beyond the height `T` of `C¹` covector fields with compact support
in `S` are integrable. For a `C¹` function `f` on `S`, the energy of a `C¹` covector field `η` with
compact support in `S` is at most twice the sum of the energies of `f η` and `(1 - f) η`. -/
theorem adjointEnergy_le_add {S : Set (ℝ × ℝ)} (hS : IsOpen S) {φ : ι → ℝ × ℝ → ℝ × ℝ}
    (hφ : ∀ i, ContDiff ℝ 2 (φ i)) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    {J : ℝ × ℝ → V → V →L[ℝ] V} {w : ℝ × ℝ → V}
    (hJ : ∀ z ∈ S, ContDiffAt ℝ 1 (uncurry J) (z, w z)) (hw : ∀ z ∈ S, ContDiffAt ℝ 1 w z)
    {T : ℝ} (hI : ∀ (i : ι) ⦃θ : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 1 θ → HasCompactSupport θ →
      tsupport θ ⊆ S →
        IntegrableOn (sobolevDensity (covectorPullback (φ i) J w θ)) (Ioi T ×ˢ Icc 0 1))
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f S) {η : ℝ × ℝ → V →L[ℝ] ℝ}
    (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) (hηS : tsupport η ⊆ S) :
    adjointEnergy φ K J w T η ≤ 2 * adjointEnergy φ K J w T (fun z ↦ f z • η z) +
      2 * adjointEnergy φ K J w T (fun z ↦ (1 - f z) • η z) := by
  have hpiece {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 1 g S) :
      ContDiff ℝ 1 (fun z ↦ g z • η z) ∧ HasCompactSupport (fun z ↦ g z • η z) ∧
        tsupport (fun z ↦ g z • η z) ⊆ S :=
    ⟨(ContinuousLinearMap.lsmul ℝ ℝ).contDiff_of_tsupport_subset_right hg hη.contDiffOn hS hηS,
      hηc.mono' ((subset_tsupport _).trans (tsupport_smul_subset_right _ _)),
      (tsupport_smul_subset_right _ _).trans hηS⟩
  obtain ⟨h₁, h₁c, h₁S⟩ := hpiece hf
  obtain ⟨h₂, h₂c, h₂S⟩ := hpiece (contDiffOn_const.sub hf)
  have hsum : η = (fun z ↦ f z • η z) + fun z ↦ (1 - f z) • η z :=
    funext fun z ↦ by rw [Pi.add_apply]; module
  have hpb (i : ι) : covectorPullback (φ i) J w η =
      covectorPullback (φ i) J w (fun z ↦ f z • η z) +
        covectorPullback (φ i) J w (fun z ↦ (1 - f z) • η z) :=
    funext fun ζ ↦ by
      rw [Pi.add_apply, covectorPullback_fun_smul, covectorPullback_fun_smul]; module
  have hK' (θ : ℝ × ℝ → V →L[ℝ] ℝ) (hθ : ContDiff ℝ 1 θ) : IntegrableOn (sobolevDensity θ) K :=
    (continuous_sobolevDensity hθ).continuousOn.integrableOn_compact hK
  have hends : ∀ i ∈ Finset.univ, ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1,
      sobolevDensity (covectorPullback (φ i) J w η) ζ ≤
      2 * (∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1,
        sobolevDensity (covectorPullback (φ i) J w (fun z ↦ f z • η z)) ζ) +
      2 * ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1,
        sobolevDensity (covectorPullback (φ i) J w (fun z ↦ (1 - f z) • η z)) ζ :=
    fun i _ ↦ hpb i ▸ setIntegral_sobolevDensity_add_le (measurableSet_Ioi.prod measurableSet_Icc)
      (fun ζ _ ↦ (contDiff_covectorPullback (n := 1) (hφ i) hJ hw h₁ h₁S).differentiable
        one_ne_zero ζ)
      (hI i h₁ h₁c h₁S) (hI i h₂ h₂c h₂S)
  have hcore := setIntegral_sobolevDensity_add_le hK.isClosed.measurableSet
    (fun z _ ↦ h₁.differentiable one_ne_zero z) (hK' _ h₁) (hK' _ h₂)
  rw [← hsum] at hcore
  have := add_le_add (Finset.sum_le_sum hends) hcore
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at this
  simp only [adjointEnergy_def]
  linarith

/-- **The neck is part of the energy.** If the energy density of `η` read in the chart `φ i` is
integrable beyond the height `T < a`, the square norm of `η` read in `φ i` over the neck
`[a, b] × [0, 1)` is at most the energy of `η`. -/
theorem setIntegral_norm_covectorPullback_sq_le_adjointEnergy (φ : ι → ℝ × ℝ → ℝ × ℝ) (i : ι)
    (K : Set (ℝ × ℝ)) (J : ℝ × ℝ → V → V →L[ℝ] V) (w : ℝ × ℝ → V) {T a b : ℝ} (hTa : T < a)
    {η : ℝ × ℝ → V →L[ℝ] ℝ}
    (hI : IntegrableOn (sobolevDensity (covectorPullback (φ i) J w η)) (Ioi T ×ˢ Icc 0 1)) :
    ∫ ζ in Icc a b ×ˢ Ico (0 : ℝ) 1, ‖covectorPullback (φ i) J w η ζ‖ ^ 2 ≤
      adjointEnergy φ K J w T η := by
  have hsub : Icc a b ×ˢ Ico (0 : ℝ) 1 ⊆ Ioi T ×ˢ Icc (0 : ℝ) 1 :=
    prod_mono (fun _ hx ↦ hTa.trans_le hx.1) Ico_subset_Icc_self
  calc _ ≤ ∫ ζ in Icc a b ×ˢ Ico (0 : ℝ) 1, sobolevDensity (covectorPullback (φ i) J w η) ζ :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) (hI.mono_set hsub)
          (ae_of_all _ fun _ ↦ norm_sq_le_sobolevDensity _ _)
    _ ≤ ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback (φ i) J w η) ζ :=
        setIntegral_mono_set hI (ae_of_all _ fun _ ↦ sobolevDensity_nonneg _ _)
          (ae_of_all _ fun _ hx ↦ hsub hx)
    _ ≤ adjointEnergy φ K J w T η :=
        (Finset.single_le_sum (f := fun i ↦ ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1,
          sobolevDensity (covectorPullback (φ i) J w η) ζ)
          (fun _ _ ↦ integral_nonneg fun _ ↦ sobolevDensity_nonneg _ _)
          (Finset.mem_univ i)).trans
        (le_add_of_nonneg_right (integral_nonneg fun _ ↦ sobolevDensity_nonneg _ _))

/-- **Patching the estimate of the formal adjoint along a cutoff at a long neck.** Let `S` be open,
`K` compact, and `(J, K_s, K_t)` data on `S` with `J` `C¹` and `K_s`, `K_t` `C²` along a map `w`
that is `C¹` on `S`. Let `ρ ≥ 0` be a weight continuous on `S`, and `φ` a family of `C²` end charts
along which the energy densities beyond the height `T` of `C¹` covector fields with compact support
in `S` are integrable, whose chart `ψ = φ i` of the end `i` satisfies the hypotheses of
`lintegral_mul_norm_floerLinearizationAdjoint_fun_smul_sub_sq_le` for `ρ` on the neck
`[a, b] × [0, 1)`, together with a `C¹` cutoff `f` on `S` with values in `[0, 1]`. If the neck is
long, `8 (C₀ + C₁) M² ≤ (b - a)²` for the supremum `M` of the derivative of the smooth transition
function, `T < a`, and the energies of the pieces `f η` and `(1 - f) η` of a `C¹` covector field
`η` with compact support in `S` are at most `C₁` and `C₀` times `∫ ρ ‖D^*_w ·‖²`, then
`E(η) ≤ 8 (C₀ + C₁) ∫ ρ ‖D^*_w η‖²`. -/
theorem adjointEnergy_le_mul_integral_floerLinearizationAdjoint_of_cutoff [FiniteDimensional ℝ V]
    (ω : SymplecticForm V) {S : Set (ℝ × ℝ)} (hS : IsOpen S) {J : ℝ × ℝ → V → V →L[ℝ] V}
    {Ks Kt : ℝ × ℝ → V → ℝ} {w : ℝ × ℝ → V}
    (hJ : ∀ z ∈ S, ContDiffAt ℝ 1 (uncurry J) (z, w z))
    (hKs : ∀ z ∈ S, ContDiffAt ℝ 2 (uncurry Ks) (z, w z))
    (hKt : ∀ z ∈ S, ContDiffAt ℝ 2 (uncurry Kt) (z, w z)) (hw : ∀ z ∈ S, ContDiffAt ℝ 1 w z)
    {ρ : ℝ × ℝ → ℝ} (hρc : ContinuousOn ρ S) (hρ : ∀ z, 0 ≤ ρ z)
    {φ : ι → ℝ × ℝ → ℝ × ℝ} (hφ : ∀ i, ContDiff ℝ 2 (φ i)) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    {T : ℝ} (hI : ∀ (i : ι) ⦃θ : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 1 θ → HasCompactSupport θ →
      tsupport θ ⊆ S →
        IntegrableOn (sobolevDensity (covectorPullback (φ i) J w θ)) (Ioi T ×ˢ Icc 0 1))
    {i : ι} {ψ : ℝ × ℝ → ℝ × ℝ} (hφψ : φ i = ψ) {a b C₀ C₁ : ℝ} (hTa : T < a) (hab : a < b)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hneck : 8 * (C₀ + C₁) * (⨆ s, deriv Real.smoothTransition s) ^ 2 ≤ (b - a) ^ 2)
    (hψi : InjOn ψ (Icc a b ×ˢ Ico 0 1)) (hψS : ∀ ζ ∈ Icc a b ×ˢ Ico (0 : ℝ) 1, ψ ζ ∈ S)
    (hψJ : ∀ ζ ∈ Icc a b ×ˢ Ico (0 : ℝ) 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.product ℝ) (fderiv ℝ ψ ζ : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))
    (hρψ : ∀ ζ ∈ Icc a b ×ˢ Ico (0 : ℝ) 1, 0 < ρ (ψ ζ))
    (hψρ : ∀ ζ ∈ Icc a b ×ˢ Ico (0 : ℝ) 1, ρ (ψ ζ) ≤ (fderiv ℝ ψ ζ).det)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f S) (hf01 : ∀ z ∈ S, f z ∈ Icc 0 1)
    (hfψ : f ∘ ψ = fun ζ ↦ Real.smoothTransition ((ζ.1 - a) / (b - a)))
    (hf0 : ∀ z ∈ S, z ∉ ψ '' (Icc a b ×ˢ Ico 0 1) → fderiv ℝ f z = 0)
    {η : ℝ × ℝ → V →L[ℝ] ℝ} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (hηS : tsupport η ⊆ S)
    (hfar : adjointEnergy φ K J w T (fun z ↦ f z • η z) ≤ C₁ * ∫ z, ρ z *
      ‖ω.floerLinearizationAdjoint J Ks Kt w (fun z ↦ f z • η z) z‖ ^ 2)
    (hnear : adjointEnergy φ K J w T (fun z ↦ (1 - f z) • η z) ≤ C₀ * ∫ z, ρ z *
      ‖ω.floerLinearizationAdjoint J Ks Kt w (fun z ↦ (1 - f z) • η z) z‖ ^ 2) :
    adjointEnergy φ K J w T η ≤ 8 * (C₀ + C₁) *
      ∫ z, ρ z * ‖ω.floerLinearizationAdjoint J Ks Kt w η z‖ ^ 2 := by
  subst hφψ
  -- The adjoint on each cut piece, up to the error of the cutoff on the neck.
  have hX (g : ℝ × ℝ → ℝ) (hg : g = f ∨ g = fun z ↦ 1 - f z) :=
    ω.integral_mul_norm_floerLinearizationAdjoint_fun_smul_sq_le_of_lintegral_le hS hJ hKs hKt hw
      hρc hρ hf hf01 hg hη hηc hηS
      (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))
      (ω.lintegral_mul_norm_floerLinearizationAdjoint_fun_smul_sub_sq_le hJ hw hab (hφ i) hψi hψS
        hψJ hρψ hψρ
        (fun z hz ↦ (hf.contDiffAt (hS.mem_nhds hz)).differentiableAt one_ne_zero) hfψ hf0 hη hηS)
  -- The neck term is part of the energy of `η`, and the long neck absorbs it.
  exact le_mul_of_le_two_mul_add_two_mul hab hC₀ hC₁ hneck
    (adjointEnergy_le_add hS hφ hK hJ hw hI hf hη hηc hηS)
    (hfar.trans (mul_le_mul_of_nonneg_left (hX f (Or.inl rfl)) hC₁))
    (hnear.trans (mul_le_mul_of_nonneg_left (hX _ (Or.inr rfl)) hC₀))
    (setIntegral_norm_covectorPullback_sq_le_adjointEnergy φ i K J w hTa (hI i hη hηc hηS))
    (adjointEnergy_nonneg φ K J w T η)

/-- **Moving an estimate to a map that agrees near the support.** If `w = u` near every point of
the support of a covector field `θ`, an estimate of the energy of `θ` along `u` by
`∫ ρ ‖D^*_u θ‖²` is the same estimate along `w`. -/
theorem adjointEnergy_le_mul_integral_floerLinearizationAdjoint_of_eventuallyEq
    [FiniteDimensional ℝ V] (ω : SymplecticForm V) (φ : ι → ℝ × ℝ → ℝ × ℝ) (K : Set (ℝ × ℝ))
    (ρ : ℝ × ℝ → ℝ)
    (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) {u w : ℝ × ℝ → V} (T C : ℝ)
    {θ : ℝ × ℝ → V →L[ℝ] ℝ} (hwu : ∀ z ∈ tsupport θ, w =ᶠ[𝓝 z] u)
    (hu : adjointEnergy φ K J u T θ ≤
      C * ∫ z, ρ z * ‖ω.floerLinearizationAdjoint J Ks Kt u θ z‖ ^ 2) :
    adjointEnergy φ K J w T θ ≤
      C * ∫ z, ρ z * ‖ω.floerLinearizationAdjoint J Ks Kt w θ z‖ ^ 2 := by
  have hpb (i : ι) : covectorPullback (φ i) J w θ = covectorPullback (φ i) J u θ :=
    covectorPullback_congr_map_of_support _ J θ fun z hz ↦ (hwu z (subset_tsupport _ hz)).eq_of_nhds
  rw [ω.floerLinearizationAdjoint_congr_map_of_tsupport J Ks Kt θ hwu]
  simpa only [adjointEnergy_def, hpb] using hu

end TauCeti.SymplecticForm
