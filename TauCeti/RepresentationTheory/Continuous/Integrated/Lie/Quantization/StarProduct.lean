/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.Integrated.Lie.Quantization.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import TauCeti.Geometry.Lie.Exponential.LocalInverse
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import TauCeti.Analysis.Calculus.ContDiff.Indicator
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Distribution.TestFunction.FiberIntegral
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Geometry.Lie.Exponential.LocalInverse.ContMDiff
import TauCeti.Geometry.Lie.Exponential.Smoothness

/-!
# The cutoff star product and the composition of quantizations

Let `G` be a Lie group modeled on its Lie algebra `E`, a finite-dimensional real inner-product
space, and write `x ∗ y = log (exp x * exp y)` for the local group law in exponential coordinates,
with `log` the local logarithm `mulInvariantLog`. For a cutoff `χ` and symbols `a`, `b` on the
imaginary dual, written in the coordinate `η` of `ContRepresentation.quantize`, the **cutoff star
product** is

`(a ⋆ b)(η) = ∫∫ χ(x) 𝓕 a(x) χ(y) 𝓕 b(y) 𝐞 ⟪x ∗ y, η⟫ dx dy`

(`TauCeti.starProduct`): the inverse Fourier transform of the image under `(x, y) ↦ x ∗ y` of the
product of the densities `χ 𝓕 a` and `χ 𝓕 b`. It replaces the pointwise product of symbols: for a
vector group, where `x ∗ y = x + y`, and `χ = 1` on the supports of `𝓕 a` and `𝓕 b`, the double
integral factors as `𝓕⁻ (𝓕 a) · 𝓕⁻ (𝓕 b) = a b`.

The main result is the composition law of Nelson–Venkatesh, Lemma 2.1: there is a neighbourhood
`𝒢` of `0`, depending only on `G`, such that for every strongly continuous representation `π`,
every smooth `χ` supported in `𝒢`, every continuous `χ'` equal to `1` at the
points `x ∗ y` with `x, y ∈ supp χ`, and all Schwartz symbols `a`, `b`,

`Op(a, χ) Op(b, χ) = Op(a ⋆ b, χ')`

(`TauCeti.exists_mem_nhds_quantize_quantize_eq_quantize_starProduct`).

## Proof

Since `π` is multiplicative, Fubini's theorem writes `Op(a, χ) Op(b, χ) v` as the integral of
`χ 𝓕 a(x) χ 𝓕 b(y) π(exp x * exp y) v` over `E × E`. Near the origin `exp x * exp y = exp (x ∗ y)`,
and `(x, y) ↦ x ∗ y` is smooth with surjective derivative, because `0 ∗ y = y`. So the image of the
smooth compactly supported density `χ 𝓕 a ⊗ χ 𝓕 b` under this submersion has a smooth compactly
supported density `ρ` (`TestFunction.exists_integral_mul_eq_integral_mul_comp`). Integrating the
character `𝐞 ⟪·, η⟫` against `ρ` shows `a ⋆ b = 𝓕⁻ ρ`, hence `𝓕 (a ⋆ b) = ρ` by Fourier inversion,
and integrating `χ' π(exp ·) v` against `ρ` gives `Op(a ⋆ b, χ') v`.

## Main definitions

* `TauCeti.starProduct G χ a b`: the cutoff star product `a ⋆ b`.

## Main statements

* `TauCeti.exists_mem_nhds_quantize_quantize_eq_quantize_starProduct`: the composition law
  `Op(a, χ) Op(b, χ) = Op(a ⋆ b, χ')`.

## References

* P. D. Nelson, A. Venkatesh, *The orbit method and analysis of automorphic forms*, Acta Math.
  226 (2021), §2.5, (2.4) and Lemma 2.1.
-/

public section

noncomputable section

open MeasureTheory Filter Set TopologicalSpace
open scoped ContDiff FourierTransform InnerProductSpace Manifold Topology Distributions SchwartzMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  (G : Type*) [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [T2Space G]

/-- The **cutoff star product** of two symbols `a`, `b : E → ℂ` against the cutoff `χ`
(Nelson–Venkatesh (2.4)):
`starProduct G χ a b η = ∫∫ χ(x) 𝓕 a(x) χ(y) 𝓕 b(y) 𝐞 ⟪x ∗ y, η⟫ dx dy`, where
`x ∗ y = log (exp x * exp y)` is the local group law of `G` in exponential coordinates. The
symbols are written in the coordinate of `ContRepresentation.quantize`, in which the inverse
Fourier transform of a symbol is Mathlib's Fourier transform `𝓕`. -/
def starProduct (χ : E → ℝ) (a b : E → ℂ) (η : E) : ℂ :=
  ∫ p : E × E, (χ p.1 : ℂ) * 𝓕 a p.1 * ((χ p.2 : ℂ) * 𝓕 b p.2) *
    (𝐞 ⟪(show E from mulInvariantLog (I := 𝓘(ℝ, E)) (G := G)
      (mulInvariantExp (I := 𝓘(ℝ, E)) (G := G) p.1 *
        mulInvariantExp (I := 𝓘(ℝ, E)) (G := G) p.2)), η⟫_ℝ : ℂ)

/-- Unfolding the cutoff star product into its defining integral. -/
theorem starProduct_def (χ : E → ℝ) (a b : E → ℂ) (η : E) :
    starProduct G χ a b η =
      ∫ p : E × E, (χ p.1 : ℂ) * 𝓕 a p.1 * ((χ p.2 : ℂ) * 𝓕 b p.2) *
        (𝐞 ⟪(show E from mulInvariantLog (I := 𝓘(ℝ, E)) (G := G)
          (mulInvariantExp (I := 𝓘(ℝ, E)) (G := G) p.1 *
            mulInvariantExp (I := 𝓘(ℝ, E)) (G := G) p.2)), η⟫_ℝ : ℂ) :=
  (rfl)

/-- The star product with the zero symbol on the left vanishes. -/
@[simp]
theorem starProduct_zero_left (χ : E → ℝ) (b : E → ℂ) : starProduct G χ 0 b = 0 := by
  ext η
  simp [starProduct_def, Real.fourier_eq]

/-- The star product with the zero symbol on the right vanishes. -/
@[simp]
theorem starProduct_zero_right (χ : E → ℝ) (a : E → ℂ) : starProduct G χ a 0 = 0 := by
  ext η
  simp [starProduct_def, Real.fourier_eq]

/-- The local group law `(x, y) ↦ log (exp x * exp y)` in exponential coordinates. -/
private def localMul (p : E × E) : E :=
  mulInvariantLog (I := 𝓘(ℝ, E)) (G := G)
    (mulInvariantExp (I := 𝓘(ℝ, E)) (G := G) p.1 * mulInvariantExp (I := 𝓘(ℝ, E)) (G := G) p.2)

omit [MeasurableSpace E] [BorelSpace E] in
/-- Near the origin the local group law is smooth, has surjective derivative, and exponentiates
to the product of the exponentials. -/
private theorem exists_isOpen_localMul :
    ∃ Ω : Set (E × E), IsOpen Ω ∧ ((0 : E), (0 : E)) ∈ Ω ∧ ContDiffOn ℝ ∞ (localMul G) Ω ∧
      (∀ p ∈ Ω, Function.Surjective (fderiv ℝ (localMul G) p)) ∧
      ∀ p ∈ Ω, mulInvariantExp (I := 𝓘(ℝ, E)) (G := G) (localMul G p : E) =
        mulInvariantExp (I := 𝓘(ℝ, E)) (G := G) p.1 *
          mulInvariantExp (I := 𝓘(ℝ, E)) (G := G) p.2 := by
  set m : E × E → G := fun p ↦ mulInvariantExp (I := 𝓘(ℝ, E)) (G := G) p.1 *
    mulInvariantExp (I := 𝓘(ℝ, E)) (G := G) p.2
  have hexp := contMDiff_mulInvariantExp (I := 𝓘(ℝ, E)) (G := G)
  have hexp0 : mulInvariantExp (I := 𝓘(ℝ, E)) (G := G) (0 : E) = 1 := mulInvariantExp_zero
  have hm : ContMDiff 𝓘(ℝ, E × E) 𝓘(ℝ, E) ∞ m :=
    (hexp.comp contDiff_fst.contMDiff).mul (hexp.comp contDiff_snd.contMDiff)
  obtain ⟨N, hN, hNopen, h1N⟩ := eventually_nhds_iff.1
    ((eventually_contMDiffAt_mulInvariantLog (I := 𝓘(ℝ, E)) (G := G)).and
      (eventually_mulInvariantExp_log (I := 𝓘(ℝ, E)) (G := G)))
  set S := m ⁻¹' N
  have hSopen : IsOpen S := hNopen.preimage hm.continuous
  have h0S : ((0 : E), (0 : E)) ∈ S := by
    simpa [S, m, hexp0] using h1N
  have hsmooth : ContDiffOn ℝ ∞ (localMul G) S := fun p hp ↦
    (contMDiffAt_iff_contDiffAt.1 ((hN _ hp).1.comp p hm.contMDiffAt)).contDiffWithinAt
  -- The partial derivative in the second variable is the identity at the origin, since
  -- `0 ∗ y = y` near `0`, so it stays invertible near the origin.
  set D : E × E → E →L[ℝ] E := fun p ↦
    (fderiv ℝ (localMul G) p).comp (ContinuousLinearMap.inr ℝ E E)
  have hD : ContinuousOn D S :=
    (hsmooth.continuousOn_fderiv_of_isOpen hSopen (by simp)).clm_comp continuousOn_const
  have hD0 : D (0, 0) = ContinuousLinearMap.id ℝ E := by
    have hslice : (fun y : E ↦ localMul G (0, y)) =ᶠ[𝓝 0] id := by
      filter_upwards [eventually_mulInvariantLog_exp (I := 𝓘(ℝ, E)) (G := G)] with y hy
      simp only [localMul, hexp0, one_mul]
      exact hy
    have hdiff : DifferentiableAt ℝ (localMul G) ((0 : E), (0 : E)) :=
      (hsmooth.contDiffAt (hSopen.mem_nhds h0S)).differentiableAt (by simp)
    change (fderiv ℝ (localMul G) (0, 0)).comp (ContinuousLinearMap.inr ℝ E E) = _
    rw [← TauCeti.fderiv_slice_right hdiff, hslice.fderiv_eq, fderiv_id]
  refine ⟨S ∩ D ⁻¹' {A | IsUnit A}, hD.isOpen_inter_preimage hSopen Units.isOpen,
    ⟨h0S, ?_⟩, hsmooth.mono inter_subset_left, fun p hp z ↦ ?_, fun p hp ↦ (hN _ hp.1).2⟩
  · rw [mem_preimage, hD0]
    exact (ContinuousLinearEquiv.toUnit (ContinuousLinearEquiv.refl ℝ E)).isUnit
  · obtain ⟨u, hu⟩ := hp.2
    refine ⟨(0, (↑u⁻¹ : E →L[ℝ] E) z), ?_⟩
    have h : D p ((↑u⁻¹ : E →L[ℝ] E) z) = z := by
      rw [← hu]
      exact congrArg (fun f : E →L[ℝ] E ↦ f z) u.mul_inv
    simpa [D] using h

/-- **The density of the image measure.** On an open set where the local group law is smooth with
surjective derivative, the image under `(x, y) ↦ x ∗ y` of a smooth compactly supported density
`F` has a smooth compactly supported density `ρ`: `∫ ρ(z) h(z) dz = ∫ F(p) h(p.1 ∗ p.2) dp` for
every continuous `h`. -/
private theorem exists_density {Ω : Set (E × E)} (hΩ : IsOpen Ω)
    (hsmooth : ContDiffOn ℝ ∞ (localMul G) Ω)
    (hsurj : ∀ p ∈ Ω, Function.Surjective (fderiv ℝ (localMul G) p))
    {F : E × E → ℂ} (hF : ContDiff ℝ ∞ F) (hFc : HasCompactSupport F) (hFΩ : tsupport F ⊆ Ω) :
    ∃ ρ : E → ℂ, ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧ ∀ h : E → ℂ, Continuous h →
      ∫ z, ρ z * h z = ∫ p, F p * h (localMul G p) := by
  have : (volume : Measure (E × E)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  let U : Opens (E × E) := ⟨Ω, hΩ⟩
  let φ : 𝓓(U, ℂ) := ⟨F, hF, hFc, hFΩ⟩
  obtain ⟨ψ, -, hψ⟩ := TestFunction.exists_integral_mul_eq_integral_mul_comp (Ω' := ⊤)
    volume volume hsmooth (fun _ _ ↦ by simp) hsurj φ
  exact ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, fun h hh ↦ hψ h hh.continuousOn⟩

/-- The scalar identity `∫ ρ h = ∫ F (h ∘ ∗)` of `exists_density` extends to vector-valued
continuous functions, by testing against continuous linear functionals. -/
private theorem integral_smul_eq_integral_smul_localMul {Ω : Set (E × E)} (hΩ : IsOpen Ω)
    (hsmooth : ContDiffOn ℝ ∞ (localMul G) Ω) {F : E × E → ℂ} (hF : Continuous F)
    (hFc : HasCompactSupport F) (hFΩ : tsupport F ⊆ Ω) {ρ : E → ℂ} (hρ : Continuous ρ)
    (hρc : HasCompactSupport ρ)
    (hρF : ∀ h : E → ℂ, Continuous h → ∫ z, ρ z * h z = ∫ p, F p * h (localMul G p))
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] {g : E → W} (hg : Continuous g) :
    ∫ z, ρ z • g z = ∫ p, F p • g (localMul G p) := by
  by_cases hW : CompleteSpace W
  swap
  · simp [integral_of_not_completeSpace hW]
  have hint₁ : Integrable fun z ↦ ρ z • g z :=
    (hρ.smul hg).integrable_of_hasCompactSupport hρc.smul_right
  -- The integrand on `E × E` vanishes off `tsupport F ⊆ Ω`, so it is continuous everywhere.
  have hint₂ : Integrable fun p ↦ F p • g (localMul G p) := by
    have hcont : Continuous fun p ↦ F p • g (localMul G p) :=
      (((contDiffOn_zero (𝕜 := ℝ)).2 (hF.continuousOn.smul
        (hg.comp_continuousOn hsmooth.continuousOn))).contDiff_of_tsupport_subset hΩ
        ((tsupport_smul_subset_left _ _).trans hFΩ)).continuous
    exact hcont.integrable_of_hasCompactSupport hFc.smul_right
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).2 fun L ↦ ?_
  rw [← L.integral_comp_comm hint₁, ← L.integral_comp_comm hint₂]
  simp only [map_smul, smul_eq_mul]
  exact hρF _ (L.continuous.comp hg)

/-- **The transform of the star product.** If `ρ` is a smooth compactly supported density of the
image of `χ 𝓕 a ⊗ χ 𝓕 b` under the local group law, then the star product is the inverse Fourier
transform of `ρ`, so `𝓕 (a ⋆ b) = ρ`. -/
private theorem fourier_starProduct_eq {χ : E → ℝ} {a b ρ : E → ℂ} (hρ : ContDiff ℝ ∞ ρ)
    (hρc : HasCompactSupport ρ)
    (hρF : ∀ h : E → ℂ, Continuous h → ∫ z, ρ z * h z =
      ∫ p, (χ p.1 : ℂ) * 𝓕 a p.1 * ((χ p.2 : ℂ) * 𝓕 b p.2) * h (localMul G p)) :
    𝓕 (starProduct G χ a b) = ρ := by
  -- Integrating characters against `ρ` identifies the star product with `𝓕⁻ ρ`.
  have hstar : starProduct G χ a b = 𝓕⁻ ρ := by
    ext η
    rw [starProduct_def, Real.fourierInv_eq]
    have h := hρF (fun z ↦ (𝐞 ⟪z, η⟫_ℝ : ℂ))
      (continuous_subtypeVal.comp (Real.continuous_fourierChar_inner_right η))
    refine Eq.trans ?_ (h.symm.trans (integral_congr_ae (.of_forall fun z ↦ ?_)))
    · -- The integrand of `starProduct_def` is that of `hρF` with `localMul` unfolded.
      rfl
    · simp [Circle.smul_def, mul_comm]
  rw [hstar]
  set S := hρc.toSchwartzMap hρ
  have hS : (S : E → ℂ) = ρ := by ext; simp [S]
  rw [← hS, ← SchwartzMap.fourierInv_coe, ← SchwartzMap.fourier_coe,
    FourierTransform.fourier_fourierInv_eq]

/-- **Composition as a double integral.** For a strongly continuous representation, a continuous
compactly supported cutoff and integrable symbols, `Op(a, χ) Op(b, χ) v` is the integral of
`χ 𝓕 a(x) χ 𝓕 b(y) π(exp x * exp y) v` over `E × E`. -/
private theorem quantize_quantize_eq_integral {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] (π : ContRepresentation ℂ G V)
    (hπ : ∀ v, Continuous fun g ↦ π g v) {χ : E → ℝ} (hχ : Continuous χ)
    (hχc : HasCompactSupport χ) {a b : E → ℂ} (ha : Integrable a) (hb : Integrable b) (v : V) :
    π.quantize χ a (π.quantize χ b v) =
      ∫ p : E × E, ((χ p.1 : ℂ) * 𝓕 a p.1 * ((χ p.2 : ℂ) * 𝓕 b p.2)) •
        π (mulInvariantExp (I := 𝓘(ℝ, E)) (G := G) p.1 *
          mulInvariantExp (I := 𝓘(ℝ, E)) (G := G) p.2) v := by
  by_cases hV : CompleteSpace V
  swap
  · simp [ContRepresentation.quantize_def, integral_of_not_completeSpace hV]
  have _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have hexp := (contMDiff_mulInvariantExp (I := 𝓘(ℝ, E)) (G := G)).continuous
  have hca : Continuous fun x ↦ (χ x : ℂ) * 𝓕 a x :=
    (Complex.continuous_ofReal.comp hχ).mul ha.continuous_fourier
  have hcb : Continuous fun x ↦ (χ x : ℂ) * 𝓕 b x :=
    (Complex.continuous_ofReal.comp hχ).mul hb.continuous_fourier
  have hint : Integrable (fun p : E × E ↦ ((χ p.1 : ℂ) * 𝓕 a p.1 * ((χ p.2 : ℂ) * 𝓕 b p.2)) •
      π (mulInvariantExp (I := 𝓘(ℝ, E)) (G := G) p.1 *
        mulInvariantExp (I := 𝓘(ℝ, E)) (G := G) p.2) v) (volume.prod volume) := by
    refine Continuous.integrable_of_hasCompactSupport
      (((hca.comp continuous_fst).mul (hcb.comp continuous_snd)).smul
        ((hπ v).comp ((hexp.comp continuous_fst).mul (hexp.comp continuous_snd))))
      (HasCompactSupport.intro (hχc.isCompact.prod hχc.isCompact) fun p hp ↦ ?_)
    rcases not_and_or.1 (mem_prod.not.1 hp) with h | h <;>
      simp [image_eq_zero_of_notMem_tsupport h]
  rw [ContRepresentation.quantize_def, ContRepresentation.quantize_def, Measure.volume_eq_prod,
    integral_prod _ hint]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only
  rw [← (π _).integral_comp_comm (π.integrable_quantize_integrand χ hπ hχ hχc hb v),
    ← integral_smul]
  congr 1
  ext y
  simp [map_mul, smul_smul]

/-- **The composition law for quantizations** (Nelson–Venkatesh, Lemma 2.1). There is a
neighbourhood `𝒢` of `0` in the Lie algebra, depending only on `G`, with the following property.
Let `π` be a strongly continuous representation of `G`, `χ` a smooth cutoff supported in `𝒢`
(hence compactly supported, as `𝒢` is bounded), and `χ'` a continuous function equal to `1` at
every point `log (exp x * exp y)` with `x, y ∈ supp χ`. Then for all Schwartz symbols `a`, `b`,
`Op(a, χ) Op(b, χ) = Op(a ⋆ b, χ')`, where `a ⋆ b = starProduct G χ a b`. -/
theorem exists_mem_nhds_quantize_quantize_eq_quantize_starProduct :
    ∃ 𝒢 ∈ 𝓝 (0 : E), ∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
      (π : ContRepresentation ℂ G V), (∀ v, Continuous fun g ↦ π g v) →
      ∀ {χ χ' : E → ℝ}, ContDiff ℝ ∞ χ → tsupport χ ⊆ 𝒢 →
      Continuous χ' →
      (∀ x ∈ tsupport χ, ∀ y ∈ tsupport χ,
        χ' (show E from mulInvariantLog (I := 𝓘(ℝ, E)) (G := G)
          (mulInvariantExp (I := 𝓘(ℝ, E)) (G := G) x *
            mulInvariantExp (I := 𝓘(ℝ, E)) (G := G) y)) = 1) →
      ∀ (a b : 𝓢(E, ℂ)) (v : V),
        π.quantize χ a (π.quantize χ b v) = π.quantize χ' (starProduct G χ a b) v := by
  obtain ⟨Ω, hΩ, h0, hsmooth, hsurj, hexpΩ⟩ := exists_isOpen_localMul (E := E) G
  obtain ⟨u, hu, w, hw, huw⟩ := mem_nhds_prod_iff.1 (hΩ.mem_nhds h0)
  refine ⟨u ∩ w ∩ Metric.closedBall 0 1, inter_mem (inter_mem hu hw) (Metric.closedBall_mem_nhds 0
    one_pos), fun {V} _ _ π hπ χ χ' hχ hχ𝒢 hχ' hχχ' a b v ↦ ?_⟩
  have hχc : HasCompactSupport χ := (isCompact_closedBall 0 1).of_isClosed_subset
    (isClosed_tsupport _) (hχ𝒢.trans inter_subset_right)
  have hexp := (contMDiff_mulInvariantExp (I := 𝓘(ℝ, E)) (G := G)).continuous
  -- The density `F = χ 𝓕 a ⊗ χ 𝓕 b` is smooth and supported in `supp χ × supp χ ⊆ Ω`.
  have hc (c : 𝓢(E, ℂ)) : ContDiff ℝ ∞ fun x ↦ (χ x : ℂ) * 𝓕 (⇑c) x := by
    rw [← SchwartzMap.fourier_coe]
    exact (Complex.ofRealCLM.contDiff.comp hχ).mul ((𝓕 c).smooth ⊤)
  set F : E × E → ℂ := fun p ↦ (χ p.1 : ℂ) * 𝓕 (⇑a) p.1 * ((χ p.2 : ℂ) * 𝓕 (⇑b) p.2)
  have hF : ContDiff ℝ ∞ F := ((hc a).comp contDiff_fst).mul ((hc b).comp contDiff_snd)
  have hFsupp : tsupport F ⊆ tsupport χ ×ˢ tsupport χ := by
    refine closure_minimal (fun p hp ↦ ⟨subset_tsupport _ fun h ↦ hp ?_,
      subset_tsupport _ fun h ↦ hp ?_⟩) ((isClosed_tsupport _).prod (isClosed_tsupport _)) <;>
      simp [F, h]
  have hFc : HasCompactSupport F :=
    (hχc.isCompact.prod hχc.isCompact).of_isClosed_subset (isClosed_tsupport _) hFsupp
  have hχuw : tsupport χ ⊆ u ∩ w := hχ𝒢.trans inter_subset_left
  have hFΩ : tsupport F ⊆ Ω := hFsupp.trans ((prod_mono (hχuw.trans inter_subset_left)
    (hχuw.trans inter_subset_right)).trans huw)
  obtain ⟨ρ, hρ, hρc, hρF⟩ := exists_density G hΩ hsmooth hsurj hF hFc hFΩ
  have hg : Continuous fun z ↦ (χ' z : ℂ) • π (mulInvariantExp (I := 𝓘(ℝ, E)) (G := G) z) v :=
    (Complex.continuous_ofReal.comp hχ').smul ((hπ v).comp hexp)
  rw [quantize_quantize_eq_integral G π hπ hχ.continuous hχc a.integrable b.integrable,
    ContRepresentation.quantize_def, fourier_starProduct_eq G hρ hρc hρF]
  calc _ = ∫ p, F p • ((χ' (localMul G p) : ℂ) •
          π (mulInvariantExp (I := 𝓘(ℝ, E)) (G := G) (localMul G p : E)) v) := by
        refine integral_congr_ae (.of_forall fun p ↦ ?_)
        dsimp only
        by_cases hp : p ∈ tsupport F
        · have h1 : χ' (localMul G p) = 1 := hχχ' p.1 (hFsupp hp).1 p.2 (hFsupp hp).2
          rw [hexpΩ p (hFΩ hp), h1]
          simp [F]
        · simp [F, image_eq_zero_of_notMem_tsupport hp]
    _ = ∫ z, ρ z • ((χ' z : ℂ) • π (mulInvariantExp (I := 𝓘(ℝ, E)) (G := G) z) v) :=
        (integral_smul_eq_integral_smul_localMul G hΩ hsmooth hF.continuous hFc hFΩ hρ.continuous
          hρc hρF hg).symm
    _ = _ := by simp only [smul_smul, mul_comm]

end TauCeti
