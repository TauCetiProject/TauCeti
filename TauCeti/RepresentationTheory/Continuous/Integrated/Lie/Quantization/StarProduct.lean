/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.Integrated.Lie.Quantization.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import TauCeti.Geometry.Lie.Exponential.BCH.ModelSpace
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Distribution.SchwartzSpace.Dilation
import TauCeti.Analysis.Distribution.SchwartzSpace.Prod
import TauCeti.Analysis.Distribution.TestFunction.Schwartz
import TauCeti.Analysis.Distribution.TestFunction.FiberIntegral
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.LocalMul
import TauCeti.Geometry.Lie.Exponential.Smoothness
import TauCeti.Topology.Algebra.Support

/-!
# The cutoff star product and the composition of quantizations

Let `G` be a Lie group modeled on its Lie algebra `E`, a finite-dimensional real inner-product
space, and write `x ∗ y = log (exp x * exp y)` for the local group law in exponential coordinates
(`TauCeti.mulInvariantLocalMul`), with `log` the local logarithm `mulInvariantLog`. For a cutoff
`χ` and symbols `a`, `b` on the imaginary dual, written in the coordinate `η` of
`ContRepresentation.quantize`, the **cutoff star product** is

`(a ⋆ b)(η) = ∫∫ χ(x) 𝓕 a(x) χ(y) 𝓕 b(y) 𝐞 ⟪x ∗ y, η⟫ dx dy`

(`TauCeti.starProduct`): the inverse Fourier transform of the image under `(x, y) ↦ x ∗ y` of the
product of the densities `χ 𝓕 a` and `χ 𝓕 b`. It replaces the pointwise product of symbols: for a
commutative group, `x ∗ y = x + y` for `x` and `y` near `0`, so if the supports of `𝓕 a` and
`𝓕 b` lie in such a neighbourhood and `χ = 1` on them, the double integral factors as
`𝓕⁻ (𝓕 a) · 𝓕⁻ (𝓕 b) = a b` (`TauCeti.exists_mem_nhds_starProduct_eq_mul`). Since the logarithm
inverts the exponential only near the identity, the definition has this meaning only for cutoffs
`χ` supported near `0`. For such cutoffs the star product is a jointly continuous bilinear map on
Schwartz symbols (`TauCeti.exists_mem_nhds_continuous_starProduct`).

The main result is the composition law of Nelson–Venkatesh, Lemma 2.1: there is a neighbourhood
`𝒢` of `0`, depending only on `G`, such that for every strongly continuous representation `π`,
every smooth `χ` supported in `𝒢`, every continuous `χ'` equal to `1` at the
points `x ∗ y` with `x, y ∈ supp χ`, and all Schwartz symbols `a`, `b`,

`Op(a, χ) Op(b, χ) = Op(a ⋆ b, χ')`

(`TauCeti.exists_mem_nhds_quantize_quantize_eq_quantize_starProduct`).

The semiclassical calculus rescales symbols: for real `h` write `c_h(η) = c (h • η)`, so that the
rescaled quantization is `Op_h(c, χ) = Op(c_h, χ)`. The **rescaled star product** `a ⋆_h b` is
defined by `(a ⋆_h b)_h = a_h ⋆ b_h` (`TauCeti.rescaledStarProduct`). Changing variables in the
double integral gives

`(a ⋆_h b)(η) = ∫∫ χ(h x) 𝓕 a(x) χ(h y) 𝓕 b(y) 𝐞 ⟪h x ∗ h y, h⁻¹ η⟫ dx dy`

(`TauCeti.rescaledStarProduct_eq_integral`), the form in which `h x ∗ h y = h (x + y) + O(h²)` is
expanded in powers of `h`. Applied to the dilated symbols, the composition law becomes
`Op_h(a, χ) Op_h(b, χ) = Op_h(a ⋆_h b, χ')` with the same neighbourhood `𝒢` for every `h` and every
`π` (`TauCeti.exists_mem_nhds_quantize_quantize_eq_quantize_rescaledStarProduct`).

## Proof

Since `π` is multiplicative, Fubini's theorem writes `Op(a, χ) Op(b, χ) v` as the integral of
`χ 𝓕 a(x) χ 𝓕 b(y) π(exp x * exp y) v` over `E × E`. Near the origin `exp x * exp y = exp (x ∗ y)`,
and `(x, y) ↦ x ∗ y` is smooth with surjective derivative, because `0 ∗ y = y`. So the image of the
smooth compactly supported density `χ 𝓕 a ⊗ χ 𝓕 b` under this submersion has a smooth compactly
supported density `ρ` (`TestFunction.complexFiberIntegralCLM`). Integrating the
character `𝐞 ⟪·, η⟫` against `ρ` shows `a ⋆ b = 𝓕⁻ ρ`, hence `𝓕 (a ⋆ b) = ρ` by Fourier inversion,
and integrating `χ' π(exp ·) v` against `ρ` gives `Op(a ⋆ b, χ') v`. In particular `𝓕 (a ⋆ b)` is
smooth and compactly supported (`TauCeti.exists_mem_nhds_fourier_starProduct`).

The same factorization `a ⋆ b = 𝓕⁻ (m_♯ ((χ ⊗ χ) (𝓕 a ⊗ 𝓕 b)))`, with `m_♯` integration over the
fibres of `m (x, y) = x ∗ y` (`TestFunction.complexFiberIntegralCLM`), gives continuity: the tensor
product of Schwartz functions is jointly continuous (`SchwartzMap.continuous_prodSMul`), and the
Fourier transforms, the cutoff, fibre integration and the inclusion of test functions into
Schwartz functions are continuous linear maps.

## Main definitions

* `TauCeti.starProduct G χ a b`: the cutoff star product `a ⋆ b`.
* `TauCeti.rescaledStarProduct G χ h a b`: the rescaled star product `a ⋆_h b`.

## Main statements

* `TauCeti.quantize_quantize_eq_integral`: `Op(a, χ) Op(b, χ) v` as a double integral.
* `TauCeti.starProduct_eq_fourierInv`, `TauCeti.fourier_starProduct_eq`: `a ⋆ b = 𝓕⁻ ρ` and
  `𝓕 (a ⋆ b) = ρ` for the density `ρ` of the image of `χ 𝓕 a ⊗ χ 𝓕 b` under the local group law.
* `TauCeti.exists_mem_nhds_fourier_starProduct`: for cutoffs supported near `0` and Schwartz
  symbols, `𝓕 (a ⋆ b)` is smooth and compactly supported.
* `TauCeti.exists_mem_nhds_quantize_quantize_eq_quantize_starProduct`: the composition law
  `Op(a, χ) Op(b, χ) = Op(a ⋆ b, χ')`.
* `TauCeti.starProduct_smul_left`, `TauCeti.starProduct_smul_right`: homogeneity in each factor.
* `TauCeti.exists_mem_nhds_continuous_starProduct`: for cutoffs supported near `0`, the star
  product is a jointly continuous bilinear map on Schwartz symbols.
* `TauCeti.rescaledStarProduct_comp_smul`: the defining identity `(a ⋆_h b)_h = a_h ⋆ b_h`.
* `TauCeti.rescaledStarProduct_eq_integral`: `a ⋆_h b` as a double integral.
* `TauCeti.exists_mem_nhds_quantize_quantize_eq_quantize_rescaledStarProduct`: the rescaled
  composition law `Op_h(a, χ) Op_h(b, χ) = Op_h(a ⋆_h b, χ')`.
* `TauCeti.exists_mem_nhds_rescaledStarProduct_eq_mul`,
  `TauCeti.exists_mem_nhds_starProduct_eq_mul`: for a commutative group and symbols whose
  transforms are supported where the cutoff is `1`, `a ⋆_h b = a b` and `a ⋆ b = a b`.

## References

* P. D. Nelson, A. Venkatesh, *The orbit method and analysis of automorphic forms*, Acta Math.
  226 (2021), §2.5, (2.4) and Lemma 2.1, and §4, p. 32.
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
`x ∗ y = log (exp x * exp y)` is the local group law `mulInvariantLocalMul` of `G` in exponential
coordinates. The symbols are written in the coordinate of `ContRepresentation.quantize`, in which
the inverse Fourier transform of a symbol is Mathlib's Fourier transform `𝓕`. The definition
accepts any `χ`, but it is the Nelson–Venkatesh star product only when `tsupport χ` is small
enough that the logarithm inverts the exponential at every `exp x * exp y` with `x`, `y` in it,
as for the `𝒢` of `TauCeti.exists_mem_nhds_quantize_quantize_eq_quantize_starProduct`; otherwise
the integrand carries no meaning. -/
def starProduct (χ : E → ℝ) (a b : E → ℂ) (η : E) : ℂ :=
  ∫ p : E × E, (χ p.1 : ℂ) * 𝓕 a p.1 * ((χ p.2 : ℂ) * 𝓕 b p.2) *
    (𝐞 ⟪mulInvariantLocalMul 𝓘(ℝ, E) G p, η⟫_ℝ : ℂ)

/-- Unfolding the cutoff star product into its defining integral. -/
theorem starProduct_def (χ : E → ℝ) (a b : E → ℂ) (η : E) :
    starProduct G χ a b η =
      ∫ p : E × E, (χ p.1 : ℂ) * 𝓕 a p.1 * ((χ p.2 : ℂ) * 𝓕 b p.2) *
        (𝐞 ⟪mulInvariantLocalMul 𝓘(ℝ, E) G p, η⟫_ℝ : ℂ) :=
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

/-- **The density of the image measure.** On an open set where the local group law is smooth with
surjective derivative, the image under `(x, y) ↦ x ∗ y` of a smooth compactly supported density
`F` has a smooth compactly supported density `ρ`: `∫ ρ(z) h(z) dz = ∫ F(p) h(p.1 ∗ p.2) dp` for
every continuous `h`. -/
private theorem exists_density {Ω : Set (E × E)} (hΩ : IsOpen Ω)
    (hsmooth : ContDiffOn ℝ ∞ (mulInvariantLocalMul 𝓘(ℝ, E) G) Ω)
    (hsurj : ∀ p ∈ Ω, Function.Surjective (fderiv ℝ (mulInvariantLocalMul 𝓘(ℝ, E) G) p))
    {F : E × E → ℂ} (hF : ContDiff ℝ ∞ F) (hFc : HasCompactSupport F) (hFΩ : tsupport F ⊆ Ω) :
    ∃ ρ : E → ℂ, ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧ ∀ h : E → ℂ, Continuous h →
      ∫ z, ρ z * h z = ∫ p, F p * h (mulInvariantLocalMul 𝓘(ℝ, E) G p) := by
  have : (volume : Measure (E × E)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  let U : Opens (E × E) := ⟨Ω, hΩ⟩
  let ψ := TestFunction.complexFiberIntegralCLM (Ω' := ⊤) volume volume _ hsmooth
    (fun _ _ ↦ trivial) hsurj (⟨F, hF, hFc, hFΩ⟩ : 𝓓(U, ℂ))
  exact ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, fun h hh ↦
    TestFunction.integral_complexFiberIntegralCLM_mul _ _ _ _ _ _ hh.continuousOn⟩

/-- The scalar identity `∫ ρ h = ∫ F (h ∘ ∗)` of `exists_density` extends to vector-valued
continuous functions, by testing against continuous linear functionals. -/
private theorem integral_smul_eq_integral_smul_mulInvariantLocalMul {Ω : Set (E × E)}
    (hΩ : IsOpen Ω) (hsmooth : ContDiffOn ℝ ∞ (mulInvariantLocalMul 𝓘(ℝ, E) G) Ω)
    {F : E × E → ℂ} (hF : Continuous F)
    (hFc : HasCompactSupport F) (hFΩ : tsupport F ⊆ Ω) {ρ : E → ℂ} (hρ : Continuous ρ)
    (hρc : HasCompactSupport ρ)
    (hρF : ∀ h : E → ℂ, Continuous h →
      ∫ z, ρ z * h z = ∫ p, F p * h (mulInvariantLocalMul 𝓘(ℝ, E) G p))
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] {g : E → W} (hg : Continuous g) :
    ∫ z, ρ z • g z = ∫ p, F p • g (mulInvariantLocalMul 𝓘(ℝ, E) G p) := by
  by_cases hW : CompleteSpace W
  swap
  · simp [integral_of_not_completeSpace hW]
  have hint₁ : Integrable fun z ↦ ρ z • g z :=
    (hρ.smul hg).integrable_of_hasCompactSupport hρc.smul_right
  -- The integrand on `E × E` vanishes off `tsupport F ⊆ Ω`, so it is continuous everywhere.
  have hint₂ : Integrable fun p ↦ F p • g (mulInvariantLocalMul 𝓘(ℝ, E) G p) := by
    have hcont : Continuous fun p ↦ F p • g (mulInvariantLocalMul 𝓘(ℝ, E) G p) :=
      (hF.continuousOn.smul
        (hg.comp_continuousOn hsmooth.continuousOn)).continuous_of_tsupport_subset hΩ
        ((tsupport_smul_subset_left _ _).trans hFΩ)
    exact hcont.integrable_of_hasCompactSupport hFc.smul_right
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).2 fun L ↦ ?_
  rw [← L.integral_comp_comm hint₁, ← L.integral_comp_comm hint₂]
  simp only [map_smul, smul_eq_mul]
  exact hρF _ (L.continuous.comp hg)

/-- **The star product as an inverse Fourier transform.** If `ρ` is a density of the image of
`χ 𝓕 a ⊗ χ 𝓕 b` under the local group law, in the sense that the two integrate every continuous
function alike, then the star product is its inverse Fourier transform, `a ⋆ b = 𝓕⁻ ρ`. -/
theorem starProduct_eq_fourierInv {χ : E → ℝ} {a b ρ : E → ℂ}
    (hρF : ∀ h : E → ℂ, Continuous h → ∫ z, ρ z * h z =
      ∫ p, (χ p.1 : ℂ) * 𝓕 a p.1 * ((χ p.2 : ℂ) * 𝓕 b p.2) * h (mulInvariantLocalMul 𝓘(ℝ, E) G p)) :
    starProduct G χ a b = 𝓕⁻ ρ := by
  -- Integrating characters against `ρ` identifies the star product with `𝓕⁻ ρ`.
  ext η
  rw [starProduct_def, Real.fourierInv_eq]
  have h := hρF (fun z ↦ (𝐞 ⟪z, η⟫_ℝ : ℂ))
    (continuous_subtypeVal.comp (Real.continuous_fourierChar_inner_right η))
  refine Eq.trans ?_ (h.symm.trans (integral_congr_ae (.of_forall fun z ↦ ?_)))
  · -- The integrand of `starProduct_def` is that of `hρF`.
    rfl
  · simp [Circle.smul_def, mul_comm]

/-- **The transform of the star product.** If `ρ` is a smooth compactly supported density of the
image of `χ 𝓕 a ⊗ χ 𝓕 b` under the local group law, then the star product is the inverse Fourier
transform of `ρ`, so `𝓕 (a ⋆ b) = ρ`. -/
theorem fourier_starProduct_eq {χ : E → ℝ} {a b ρ : E → ℂ} (hρ : ContDiff ℝ ∞ ρ)
    (hρc : HasCompactSupport ρ)
    (hρF : ∀ h : E → ℂ, Continuous h → ∫ z, ρ z * h z =
      ∫ p, (χ p.1 : ℂ) * 𝓕 a p.1 * ((χ p.2 : ℂ) * 𝓕 b p.2) * h (mulInvariantLocalMul 𝓘(ℝ, E) G p)) :
    𝓕 (starProduct G χ a b) = ρ := by
  rw [starProduct_eq_fourierInv G hρF]
  set S := hρc.toSchwartzMap hρ
  have hS : (S : E → ℂ) = ρ := by ext; simp [S]
  rw [← hS, ← SchwartzMap.fourierInv_coe, ← SchwartzMap.fourier_coe,
    FourierTransform.fourier_fourierInv_eq]

/-- **Composition as a double integral.** For a strongly continuous representation, a continuous
compactly supported cutoff and integrable symbols, `Op(a, χ) Op(b, χ) v` is the integral of
`χ 𝓕 a(x) χ 𝓕 b(y) π(exp x * exp y) v` over `E × E`. -/
theorem quantize_quantize_eq_integral {V : Type*} [NormedAddCommGroup V]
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

omit [MeasurableSpace E] [BorelSpace E] in
/-- The open set `Ω` and the neighbourhood `𝒢` of the star-product calculus: on `Ω ⊆ E × E` the
local group law is smooth, has surjective derivative and exponentiates to the product of the
exponentials, and every `χ` supported in `𝒢` is compactly supported with `supp χ × supp χ ⊆ Ω`. -/
private theorem exists_isOpen_mem_nhds_tsupport_prod_subset :
    ∃ Ω : Set (E × E), IsOpen Ω ∧ ContDiffOn ℝ ∞ (mulInvariantLocalMul 𝓘(ℝ, E) G) Ω ∧
      (∀ p ∈ Ω, Function.Surjective (fderiv ℝ (mulInvariantLocalMul 𝓘(ℝ, E) G) p)) ∧
      (∀ p ∈ Ω, mulInvariantExp (I := 𝓘(ℝ, E)) (G := G) (mulInvariantLocalMul 𝓘(ℝ, E) G p : E) =
        mulInvariantExp (I := 𝓘(ℝ, E)) (G := G) p.1 *
          mulInvariantExp (I := 𝓘(ℝ, E)) (G := G) p.2) ∧
      ∃ 𝒢 ∈ 𝓝 (0 : E), ∀ {χ : E → ℝ}, tsupport χ ⊆ 𝒢 →
        HasCompactSupport χ ∧ tsupport χ ×ˢ tsupport χ ⊆ Ω := by
  obtain ⟨Ω, hΩ, h0, hsmooth, hsurj, hexpΩ⟩ :=
    exists_isOpen_mulInvariantLocalMul (I := 𝓘(ℝ, E)) (G := G)
  obtain ⟨u, hu, w, hw, huw⟩ := mem_nhds_prod_iff.1 (hΩ.mem_nhds h0)
  refine ⟨Ω, hΩ, hsmooth, hsurj, hexpΩ, u ∩ w ∩ Metric.closedBall 0 1,
    inter_mem (inter_mem hu hw) (Metric.closedBall_mem_nhds 0 one_pos), fun {χ} hχ𝒢 ↦
      ⟨(isCompact_closedBall 0 1).of_isClosed_subset (isClosed_tsupport _)
        (hχ𝒢.trans inter_subset_right), ?_⟩⟩
  have hχuw : tsupport χ ⊆ u ∩ w := hχ𝒢.trans inter_subset_left
  exact (prod_mono (hχuw.trans inter_subset_left) (hχuw.trans inter_subset_right)).trans huw

/-- The neighbourhood `𝒢` of the composition law: a cutoff `χ` supported in `𝒢` is compactly
supported, the exponential law `exp (x ∗ y) = exp x * exp y` holds on `supp χ × supp χ`, and for
Schwartz symbols the image of `χ 𝓕 a ⊗ χ 𝓕 b` under the local group law has a smooth compactly
supported density `ρ = 𝓕 (a ⋆ b)` against which vector-valued continuous functions integrate. -/
private theorem exists_mem_nhds_density :
    ∃ 𝒢 ∈ 𝓝 (0 : E), ∀ {χ : E → ℝ}, ContDiff ℝ ∞ χ → tsupport χ ⊆ 𝒢 →
      HasCompactSupport χ ∧
      (∀ x ∈ tsupport χ, ∀ y ∈ tsupport χ,
        mulInvariantExp (I := 𝓘(ℝ, E)) (G := G) (mulInvariantLocalMul 𝓘(ℝ, E) G (x, y) : E) =
          mulInvariantExp (I := 𝓘(ℝ, E)) (G := G) x * mulInvariantExp (I := 𝓘(ℝ, E)) (G := G) y) ∧
      ∀ a b : 𝓢(E, ℂ), ∃ ρ : E → ℂ, ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧
        𝓕 (starProduct G χ a b) = ρ ∧
        ∀ {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] {g : E → W}, Continuous g →
          ∫ z, ρ z • g z =
            ∫ p : E × E, ((χ p.1 : ℂ) * 𝓕 (⇑a) p.1 * ((χ p.2 : ℂ) * 𝓕 (⇑b) p.2)) •
              g (mulInvariantLocalMul 𝓘(ℝ, E) G p) := by
  obtain ⟨Ω, hΩ, hsmooth, hsurj, hexpΩ, 𝒢, h𝒢, H𝒢⟩ :=
    exists_isOpen_mem_nhds_tsupport_prod_subset (E := E) G
  refine ⟨𝒢, h𝒢, fun {χ} hχ hχ𝒢 ↦ ?_⟩
  obtain ⟨hχc, hχΩ⟩ := H𝒢 hχ𝒢
  refine ⟨hχc, fun x hx y hy ↦ hexpΩ (x, y) (hχΩ ⟨hx, hy⟩), fun a b ↦ ?_⟩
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
  have hFΩ : tsupport F ⊆ Ω := hFsupp.trans hχΩ
  obtain ⟨ρ, hρ, hρc, hρF⟩ := exists_density G hΩ hsmooth hsurj hF hFc hFΩ
  exact ⟨ρ, hρ, hρc, fourier_starProduct_eq G hρ hρc hρF, fun {_} _ _ {_} hg ↦
    integral_smul_eq_integral_smul_mulInvariantLocalMul G hΩ hsmooth hF.continuous hFc hFΩ
      hρ.continuous hρc hρF hg⟩

/-- **The transform of a star product is a test function.** There is a neighbourhood `𝒢` of `0`
in the Lie algebra, depending only on `G`, such that for every smooth cutoff `χ` supported in `𝒢`
and all Schwartz symbols `a`, `b`, the Fourier transform `𝓕 (a ⋆ b)` is smooth and compactly
supported. -/
theorem exists_mem_nhds_fourier_starProduct :
    ∃ 𝒢 ∈ 𝓝 (0 : E), ∀ {χ : E → ℝ}, ContDiff ℝ ∞ χ → tsupport χ ⊆ 𝒢 → ∀ a b : 𝓢(E, ℂ),
      ContDiff ℝ ∞ (𝓕 (starProduct G χ a b)) ∧ HasCompactSupport (𝓕 (starProduct G χ a b)) := by
  -- The integration identity for vector-valued functions is not used here, so its universe is
  -- fixed arbitrarily.
  obtain ⟨𝒢, h𝒢, H⟩ := exists_mem_nhds_density.{_, _, 0} (E := E) G
  refine ⟨𝒢, h𝒢, fun {χ} hχ hχ𝒢 a b ↦ ?_⟩
  obtain ⟨ρ, hρ, hρc, hρF, -⟩ := (H hχ hχ𝒢).2.2 a b
  exact hρF ▸ ⟨hρ, hρc⟩

/-- **The composition law for quantizations** (Nelson–Venkatesh, Lemma 2.1). There is a
neighbourhood `𝒢` of `0` in the Lie algebra, depending only on `G`, with the following property.
Let `π` be a strongly continuous representation of `G`, `χ` a smooth cutoff supported in `𝒢`, and
`χ'` a continuous function equal to `1` at every point `x ∗ y = log (exp x * exp y)` with
`x, y ∈ supp χ`. Then for all Schwartz symbols `a`, `b`, `Op(a, χ) Op(b, χ) = Op(a ⋆ b, χ')`,
where `a ⋆ b = starProduct G χ a b`. -/
theorem exists_mem_nhds_quantize_quantize_eq_quantize_starProduct :
    ∃ 𝒢 ∈ 𝓝 (0 : E), ∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
      (π : ContRepresentation ℂ G V), (∀ v, Continuous fun g ↦ π g v) →
      ∀ {χ χ' : E → ℝ}, ContDiff ℝ ∞ χ → tsupport χ ⊆ 𝒢 →
      Continuous χ' →
      (∀ x ∈ tsupport χ, ∀ y ∈ tsupport χ, χ' (mulInvariantLocalMul 𝓘(ℝ, E) G (x, y)) = 1) →
      ∀ (a b : 𝓢(E, ℂ)) (v : V),
        π.quantize χ a (π.quantize χ b v) = π.quantize χ' (starProduct G χ a b) v := by
  obtain ⟨𝒢, h𝒢, H⟩ := exists_mem_nhds_density (E := E) G
  refine ⟨𝒢, h𝒢, fun {V} _ _ π hπ χ χ' hχ hχ𝒢 hχ' hχχ' a b v ↦ ?_⟩
  obtain ⟨hχc, hexpχ, hρ⟩ := H hχ hχ𝒢
  obtain ⟨ρ, -, -, hρF, hρint⟩ := hρ a b
  have hexp := (contMDiff_mulInvariantExp (I := 𝓘(ℝ, E)) (G := G)).continuous
  have hg : Continuous fun z ↦ (χ' z : ℂ) • π (mulInvariantExp (I := 𝓘(ℝ, E)) (G := G) z) v :=
    (Complex.continuous_ofReal.comp hχ').smul ((hπ v).comp hexp)
  rw [quantize_quantize_eq_integral G π hπ hχ.continuous hχc a.integrable b.integrable,
    ContRepresentation.quantize_def, hρF]
  calc _ = ∫ p : E × E, ((χ p.1 : ℂ) * 𝓕 (⇑a) p.1 * ((χ p.2 : ℂ) * 𝓕 (⇑b) p.2)) •
          ((χ' (mulInvariantLocalMul 𝓘(ℝ, E) G p) : ℂ) •
            π (mulInvariantExp (I := 𝓘(ℝ, E)) (G := G)
              (mulInvariantLocalMul 𝓘(ℝ, E) G p : E)) v) := by
        refine integral_congr_ae (.of_forall fun ⟨x, y⟩ ↦ ?_)
        dsimp only
        by_cases hxy : x ∈ tsupport χ ∧ y ∈ tsupport χ
        · rw [hexpχ x hxy.1 y hxy.2, hχχ' x hxy.1 y hxy.2]
          simp
        · rcases not_and_or.1 hxy with h | h <;> simp [image_eq_zero_of_notMem_tsupport h]
    _ = ∫ z, ρ z • ((χ' z : ℂ) • π (mulInvariantExp (I := 𝓘(ℝ, E)) (G := G) z) v) :=
        (hρint hg).symm
    _ = _ := by simp only [smul_smul, mul_comm]

/-! ### Continuity of the star product -/

/-- The star product is homogeneous in its left factor: `(c • a) ⋆ b = c • (a ⋆ b)`. -/
theorem starProduct_smul_left (χ : E → ℝ) (c : ℂ) (a b : E → ℂ) :
    starProduct G χ (c • a) b = c • starProduct G χ a b := by
  ext η
  simp only [starProduct_def, Real.fourier_const_smul, Pi.smul_apply, smul_eq_mul,
    ← integral_const_mul]
  congr 1
  ext p
  ring

/-- The star product is homogeneous in its right factor: `a ⋆ (c • b) = c • (a ⋆ b)`. -/
theorem starProduct_smul_right (χ : E → ℝ) (c : ℂ) (a b : E → ℂ) :
    starProduct G χ a (c • b) = c • starProduct G χ a b := by
  ext η
  simp only [starProduct_def, Real.fourier_const_smul, Pi.smul_apply, smul_eq_mul,
    ← integral_const_mul]
  congr 1
  ext p
  ring

/-- **Continuity of the star product.** There is a neighbourhood `𝒢` of `0` in the Lie algebra,
depending only on `G`, such that for every smooth cutoff `χ` supported in `𝒢`, the star product
`(a, b) ↦ a ⋆ b` is a jointly continuous bilinear map on Schwartz symbols: it is a complex bilinear
map `B` on `𝓢(E, ℂ)` with `B a b = a ⋆ b`, continuous on `𝓢(E, ℂ) × 𝓢(E, ℂ)`. In particular the
star product of two Schwartz symbols is a Schwartz symbol.

The map factors as `(a, b) ↦ 𝓕⁻ (m_♯ ((χ ⊗ χ) (𝓕 a ⊗ 𝓕 b)))`, where `m_♯` integrates over the
fibres of the local group law `m (x, y) = x ∗ y` (`TestFunction.complexFiberIntegralCLM`): the
tensor product is jointly continuous (`SchwartzMap.continuous_prodSMul`), and every other step is
a continuous linear map. -/
theorem exists_mem_nhds_continuous_starProduct :
    ∃ 𝒢 ∈ 𝓝 (0 : E), ∀ {χ : E → ℝ}, ContDiff ℝ ∞ χ → tsupport χ ⊆ 𝒢 →
      ∃ B : 𝓢(E, ℂ) →ₗ[ℂ] 𝓢(E, ℂ) →ₗ[ℂ] 𝓢(E, ℂ),
        (∀ a b, ⇑(B a b) = starProduct G χ a b) ∧
          Continuous fun p : 𝓢(E, ℂ) × 𝓢(E, ℂ) ↦ B p.1 p.2 := by
  obtain ⟨Ω, hΩ, hsmooth, hsurj, -, 𝒢, h𝒢, H𝒢⟩ :=
    exists_isOpen_mem_nhds_tsupport_prod_subset (E := E) G
  refine ⟨𝒢, h𝒢, fun {χ} hχ hχ𝒢 ↦ ?_⟩
  obtain ⟨hχc, hχΩ⟩ := H𝒢 hχ𝒢
  have : (volume : Measure (E × E)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  -- The cutoff `χ ⊗ χ`, a real test function on `Ω`.
  let U : Opens (E × E) := ⟨Ω, hΩ⟩
  have hψsupp : tsupport (fun p : E × E ↦ χ p.1 * χ p.2) ⊆ tsupport χ ×ˢ tsupport χ := by
    simpa only [smul_eq_mul, mul_comm] using tsupport_snd_smul_fst_subset χ χ
  let ψ : 𝓓(U, ℝ) := ⟨fun p ↦ χ p.1 * χ p.2, (hχ.comp contDiff_fst).mul (hχ.comp contDiff_snd),
    (hχc.isCompact.prod hχc.isCompact).of_isClosed_subset (isClosed_tsupport _) hψsupp,
    hψsupp.trans hχΩ⟩
  have hψ (p : E × E) : ψ p = χ p.1 * χ p.2 := rfl
  -- `S F = 𝓕⁻ (m_♯ ((χ ⊗ χ) F))`, a continuous real-linear map.
  let S : 𝓢(E × E, ℂ) →L[ℝ] 𝓢(E, ℂ) :=
    FourierTransform.fourierInvCLM ℝ 𝓢(E, ℂ) ∘L TestFunction.toSchwartzMapCLM ℝ ∘L
      TestFunction.complexFiberIntegralCLM (Ω' := ⊤) volume volume
        (mulInvariantLocalMul 𝓘(ℝ, E) G) hsmooth (fun _ _ ↦ trivial) hsurj ∘L
      TestFunction.smulSchwartzMapCLM ψ
  have hS (a b : 𝓢(E, ℂ)) :
      ⇑(S (SchwartzMap.prodSMul (𝓕 a) (𝓕 b))) = starProduct G χ a b := by
    set ρ := TestFunction.complexFiberIntegralCLM (Ω' := ⊤) volume volume
      (mulInvariantLocalMul 𝓘(ℝ, E) G) hsmooth (fun _ _ ↦ trivial) hsurj
      (TestFunction.smulSchwartzMapCLM ψ (SchwartzMap.prodSMul (𝓕 a) (𝓕 b)))
    have hρ : ⇑(S (SchwartzMap.prodSMul (𝓕 a) (𝓕 b))) = 𝓕⁻ ⇑ρ := by
      simp only [S, ContinuousLinearMap.comp_apply, FourierTransform.fourierInvCLM_apply,
        SchwartzMap.fourierInv_coe, TestFunction.coe_toSchwartzMapCLM, ρ]
    rw [hρ, starProduct_eq_fourierInv G fun h hh ↦ ?_]
    refine (TestFunction.integral_complexFiberIntegralCLM_mul _ _ _ _ _ _ hh.continuousOn).trans
      (integral_congr_ae (.of_forall fun p ↦ ?_))
    simp only [TestFunction.smulSchwartzMapCLM_apply, SchwartzMap.prodSMul_apply,
      SchwartzMap.fourier_coe, smul_eq_mul, Complex.real_smul, hψ]
    push_cast
    ring
  refine ⟨LinearMap.mk₂ ℂ (fun a b ↦ S (SchwartzMap.prodSMul (𝓕 a) (𝓕 b)))
    (fun a a' b ↦ by simp [FourierTransform.fourier_add])
    (fun c a b ↦ DFunLike.coe_injective <| by
      simp only [hS, FunLike.coe_smul, starProduct_smul_left])
    (fun a b b' ↦ by simp [FourierTransform.fourier_add])
    (fun c a b ↦ DFunLike.coe_injective <| by
      simp only [hS, FunLike.coe_smul, starProduct_smul_right]), hS, ?_⟩
  have hF := (FourierTransform.fourierCLM ℂ 𝓢(E, ℂ)).continuous
  exact S.continuous.comp (SchwartzMap.continuous_prodSMul.comp
    ((hF.comp continuous_fst).prodMk (hF.comp continuous_snd)))

/-! ### The rescaled star product -/

/-- The **rescaled star product** `a ⋆_h b` of two symbols `a`, `b : E → ℂ` against the cutoff
`χ` (Nelson–Venkatesh, §4, p. 32), defined by `(a ⋆_h b)_h = a_h ⋆ b_h`, where
`c_h(η) = c (h • η)` is the dilated symbol of the rescaled quantization
`Op_h(c, χ) = π.quantize χ c_h`: `rescaledStarProduct G χ h a b η = (a_h ⋆ b_h)(h⁻¹ • η)`. For
`h ≠ 0` it is the double integral of `χ(h x) 𝓕 a(x) χ(h y) 𝓕 b(y) 𝐞 ⟪h x ∗ h y, h⁻¹ η⟫`
(`TauCeti.rescaledStarProduct_eq_integral`), and it composes rescaled quantizations
(`TauCeti.exists_mem_nhds_quantize_quantize_eq_quantize_rescaledStarProduct`). -/
def rescaledStarProduct (χ : E → ℝ) (h : ℝ) (a b : E → ℂ) (η : E) : ℂ :=
  starProduct G χ (fun ξ ↦ a (h • ξ)) (fun ξ ↦ b (h • ξ)) (h⁻¹ • η)

/-- Unfolding the rescaled star product into the star product of the dilated symbols. -/
theorem rescaledStarProduct_def (χ : E → ℝ) (h : ℝ) (a b : E → ℂ) (η : E) :
    rescaledStarProduct G χ h a b η =
      starProduct G χ (fun ξ ↦ a (h • ξ)) (fun ξ ↦ b (h • ξ)) (h⁻¹ • η) :=
  (rfl)

/-- On a nonzero space the star product with a constant symbol on the left vanishes. -/
private theorem starProduct_const_left [Nontrivial E] (χ : E → ℝ) (c : ℂ) (b : E → ℂ) :
    starProduct G χ (fun _ ↦ c) b = 0 := by
  ext η
  simp [starProduct_def]

/-- **The defining identity of the rescaled star product**: dilating `a ⋆_h b` by `h` gives the
star product of the dilated symbols, `(a ⋆_h b)_h = a_h ⋆ b_h`. -/
theorem rescaledStarProduct_comp_smul (χ : E → ℝ) (h : ℝ) (a b : E → ℂ) :
    (fun η ↦ rescaledStarProduct G χ h a b (h • η)) =
      starProduct G χ (fun ξ ↦ a (h • ξ)) (fun ξ ↦ b (h • ξ)) := by
  ext η
  rcases eq_or_ne h 0 with rfl | hh
  · -- At `h = 0` both sides vanish, unless `E = 0`, where every point is `η`.
    rcases subsingleton_or_nontrivial E with hE | hE
    · rw [rescaledStarProduct_def, Subsingleton.elim ((0 : ℝ)⁻¹ • (0 : ℝ) • η) η]
    · simp [rescaledStarProduct_def, starProduct_const_left]
  · rw [rescaledStarProduct_def, inv_smul_smul₀ hh]

/-- At `h = 1` the rescaled star product is the star product. -/
@[simp]
theorem rescaledStarProduct_one (χ : E → ℝ) (a b : E → ℂ) :
    rescaledStarProduct G χ 1 a b = starProduct G χ a b := by
  ext η
  simp [rescaledStarProduct_def]

/-- The rescaled star product with the zero symbol on the left vanishes. -/
@[simp]
theorem rescaledStarProduct_zero_left (χ : E → ℝ) (h : ℝ) (b : E → ℂ) :
    rescaledStarProduct G χ h 0 b = 0 := by
  ext η
  simp [rescaledStarProduct_def, ← Pi.zero_def]

/-- The rescaled star product with the zero symbol on the right vanishes. -/
@[simp]
theorem rescaledStarProduct_zero_right (χ : E → ℝ) (h : ℝ) (a : E → ℂ) :
    rescaledStarProduct G χ h a 0 = 0 := by
  ext η
  simp [rescaledStarProduct_def, ← Pi.zero_def]

/-- **The rescaled star product as a double integral**: for `h ≠ 0`,
`(a ⋆_h b)(η) = ∫∫ χ(h x) 𝓕 a(x) χ(h y) 𝓕 b(y) 𝐞 ⟪h x ∗ h y, h⁻¹ η⟫ dx dy`, where
`x ∗ y = log (exp x * exp y)` is the local group law `mulInvariantLocalMul`. -/
theorem rescaledStarProduct_eq_integral (χ : E → ℝ) {h : ℝ} (hh : h ≠ 0) (a b : E → ℂ) (η : E) :
    rescaledStarProduct G χ h a b η =
      ∫ p : E × E, (χ (h • p.1) : ℂ) * 𝓕 a p.1 * ((χ (h • p.2) : ℂ) * 𝓕 b p.2) *
        (𝐞 ⟪mulInvariantLocalMul 𝓘(ℝ, E) G (h • p), h⁻¹ • η⟫_ℝ : ℂ) := by
  have : (volume : Measure (E × E)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  -- Change variables `p = h • q` in the defining integral of `a_h ⋆ b_h`, whose Fourier
  -- transforms are `𝓕 (c_h) = |h ^ n|⁻¹ • 𝓕 c (h⁻¹ • ·)`.
  have hcv := Measure.integral_comp_smul (volume : Measure (E × E)) (fun p : E × E ↦
    (χ p.1 : ℂ) * 𝓕 a (h⁻¹ • p.1) * ((χ p.2 : ℂ) * 𝓕 b (h⁻¹ • p.2)) *
      (𝐞 ⟪mulInvariantLocalMul 𝓘(ℝ, E) G p, h⁻¹ • η⟫_ℝ : ℂ)) h
  simp only [Prod.smul_fst, Prod.smul_snd, inv_smul_smul₀ hh] at hcv
  rw [hcv, rescaledStarProduct_def, starProduct_def, ← integral_smul]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  simp only [fourier_comp_smul, Module.finrank_prod, Complex.real_smul]
  have hpow : ((|(h ^ (Module.finrank ℝ E + Module.finrank ℝ E))⁻¹| : ℝ) : ℂ) =
      (|h ^ Module.finrank ℝ E|⁻¹ : ℝ) * (|h ^ Module.finrank ℝ E|⁻¹ : ℝ) := by
    rw [pow_add, mul_inv, abs_mul, abs_inv]
    push_cast
    ring
  rw [hpow]
  ring

/-- **The composition law for rescaled quantizations.** There is a neighbourhood `𝒢` of `0` in
the Lie algebra, depending only on `G`, with the following property. Let `π` be a strongly
continuous representation of `G`, `χ` a smooth cutoff supported in `𝒢`, and `χ'` a continuous
function equal to `1` at every point `x ∗ y = log (exp x * exp y)` with `x, y ∈ supp χ`. Then for
every real `h` and all Schwartz symbols `a`, `b`, `Op_h(a, χ) Op_h(b, χ) = Op_h(a ⋆_h b, χ')`,
where `Op_h(c, χ) = π.quantize χ (fun η ↦ c (h • η))` and `a ⋆_h b = rescaledStarProduct G χ h a b`.
The neighbourhood `𝒢` depends neither on `h` nor on `π`. -/
theorem exists_mem_nhds_quantize_quantize_eq_quantize_rescaledStarProduct :
    ∃ 𝒢 ∈ 𝓝 (0 : E), ∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
      (π : ContRepresentation ℂ G V), (∀ v, Continuous fun g ↦ π g v) →
      ∀ {χ χ' : E → ℝ}, ContDiff ℝ ∞ χ → tsupport χ ⊆ 𝒢 →
      Continuous χ' →
      (∀ x ∈ tsupport χ, ∀ y ∈ tsupport χ, χ' (mulInvariantLocalMul 𝓘(ℝ, E) G (x, y)) = 1) →
      ∀ (h : ℝ) (a b : 𝓢(E, ℂ)) (v : V),
        π.quantize χ (fun η ↦ a (h • η)) (π.quantize χ (fun η ↦ b (h • η)) v) =
          π.quantize χ' (fun η ↦ rescaledStarProduct G χ h a b (h • η)) v := by
  obtain ⟨𝒢, h𝒢, H⟩ := exists_mem_nhds_quantize_quantize_eq_quantize_starProduct (E := E) G
  refine ⟨𝒢, h𝒢, fun {V} _ _ π hπ χ χ' hχ hχ𝒢 hχ' hχχ' h a b v ↦ ?_⟩
  rw [rescaledStarProduct_comp_smul]
  rcases eq_or_ne h 0 with rfl | hh
  · -- At `h = 0` both sides vanish, unless `E = 0`, where dilation does nothing.
    rcases subsingleton_or_nontrivial E with hE | hE
    · have hc (c : E → ℂ) : (fun η ↦ c ((0 : ℝ) • η)) = c :=
        funext fun η ↦ congrArg c (Subsingleton.elim _ _)
      simp only [hc]
      exact H π hπ hχ hχ𝒢 hχ' hχχ' a b v
    · simp only [zero_smul, starProduct_const_left, ContRepresentation.quantize_zero_left]
      simp [ContRepresentation.quantize_def]
  · rw [← SchwartzMap.coe_dilate a hh, ← SchwartzMap.coe_dilate b hh]
    exact H π hπ hχ hχ𝒢 hχ' hχχ' _ _ v

/-! ### Commutative groups -/

/-- **The rescaled star product of a commutative group is the product.** There is a neighbourhood
`𝒢` of `0` in the Lie algebra of a commutative Lie group `G` such that for every cutoff `χ`
supported in `𝒢`, every `h ≠ 0`, and all continuous integrable symbols `a`, `b` with
`χ (h • x) = 1` on the supports of `𝓕 a` and `𝓕 b`, the rescaled star product is the pointwise
product, `a ⋆_h b = a b`. -/
theorem exists_mem_nhds_rescaledStarProduct_eq_mul [IsMulCommutative G] :
    ∃ 𝒢 ∈ 𝓝 (0 : E), ∀ {χ : E → ℝ}, tsupport χ ⊆ 𝒢 → ∀ {h : ℝ}, h ≠ 0 →
      ∀ {a b : E → ℂ}, Continuous a → Integrable a → Continuous b → Integrable b →
      (∀ x ∈ tsupport (𝓕 a), χ (h • x) = 1) → (∀ y ∈ tsupport (𝓕 b), χ (h • y) = 1) →
      rescaledStarProduct G χ h a b = a * b := by
  obtain ⟨u, hu, w, hw, huw⟩ := mem_nhds_prod_iff.1
    (eventually_mulInvariantLocalMul_eq_add (I := 𝓘(ℝ, E)) (G := G))
  refine ⟨u ∩ w ∩ Metric.closedBall 0 1, inter_mem (inter_mem hu hw)
    (Metric.closedBall_mem_nhds 0 one_pos), fun {χ} hχ𝒢 {h} hh {a b} ha hai hb hbi hχa hχb ↦ ?_⟩
  -- A point where `χ (h • x) = 1` has `h • x` in `supp χ ⊆ 𝒢`.
  have hmem {x : E} (hx : χ (h • x) = 1) : h • x ∈ u ∩ w ∩ Metric.closedBall 0 1 :=
    hχ𝒢 (subset_tsupport _ (by simp [Function.mem_support, hx]))
  -- So `𝓕 c` is continuous and supported in the ball of radius `|h|⁻¹`, hence integrable, and
  -- Fourier inversion gives `∫ 𝓕 c (x) 𝐞 ⟪x, η⟫ dx = c η`.
  have hinv {c : E → ℂ} (hc : Continuous c) (hci : Integrable c)
      (hχc : ∀ x ∈ tsupport (𝓕 c), χ (h • x) = 1) (η : E) :
      ∫ x, 𝓕 c x * (𝐞 ⟪x, η⟫_ℝ : ℂ) = c η := by
    have hsupp : tsupport (𝓕 c) ⊆ Metric.closedBall 0 |h|⁻¹ := fun x hx ↦ by
      have hx1 := (hmem (hχc x hx)).2
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs] at hx1
      rw [Metric.mem_closedBall, dist_zero_right, ← one_div, le_div_iff₀ (abs_pos.2 hh), mul_comm]
      exact hx1
    have hFc : Integrable (𝓕 c) := hci.continuous_fourier.integrable_of_hasCompactSupport
      ((isCompact_closedBall 0 _).of_isClosed_subset (isClosed_tsupport _) hsupp)
    rw [← congrFun (hc.fourierInv_fourier_eq hci hFc) η, Real.fourierInv_eq]
    simp [Circle.smul_def, mul_comm]
  ext η
  rw [rescaledStarProduct_eq_integral G χ hh, Pi.mul_apply, ← hinv ha hai hχa η,
    ← hinv hb hbi hχb η, ← integral_prod_mul, ← Measure.volume_eq_prod]
  refine integral_congr_ae (.of_forall fun ⟨x, y⟩ ↦ ?_)
  dsimp only
  by_cases hx : x ∈ tsupport (𝓕 a)
  swap
  · simp [image_eq_zero_of_notMem_tsupport hx]
  by_cases hy : y ∈ tsupport (𝓕 b)
  swap
  · simp [image_eq_zero_of_notMem_tsupport hy]
  -- On the supports, `χ (h • ·) = 1` and `h x ∗ h y = h x + h y`.
  have hxy : mulInvariantLocalMul 𝓘(ℝ, E) G (h • (x, y)) = h • x + h • y :=
    huw ⟨(hmem (hχa x hx)).1.1, (hmem (hχb y hy)).1.2⟩
  have hinner : ⟪h • x + h • y, h⁻¹ • η⟫_ℝ = ⟪x, η⟫_ℝ + ⟪y, η⟫_ℝ := by
    simp only [inner_add_left, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    field_simp
  rw [hxy, hinner, hχa x hx, hχb y hy, AddChar.map_add_eq_mul, Circle.coe_mul]
  push_cast
  ring

/-- **The star product of a commutative group is the product** (the abelian case of
Nelson–Venkatesh (2.4)). There is a neighbourhood `𝒢` of `0` in the Lie algebra of a commutative
Lie group `G` such that for every cutoff `χ` supported in `𝒢` and all continuous integrable symbols
`a`, `b` with `χ = 1` on the supports of `𝓕 a` and `𝓕 b`, the star product is the pointwise
product, `a ⋆ b = a b`. -/
theorem exists_mem_nhds_starProduct_eq_mul [IsMulCommutative G] :
    ∃ 𝒢 ∈ 𝓝 (0 : E), ∀ {χ : E → ℝ}, tsupport χ ⊆ 𝒢 →
      ∀ {a b : E → ℂ}, Continuous a → Integrable a → Continuous b → Integrable b →
      (∀ x ∈ tsupport (𝓕 a), χ x = 1) → (∀ y ∈ tsupport (𝓕 b), χ y = 1) →
      starProduct G χ a b = a * b := by
  obtain ⟨𝒢, h𝒢, H⟩ := exists_mem_nhds_rescaledStarProduct_eq_mul (E := E) G
  refine ⟨𝒢, h𝒢, fun {χ} hχ𝒢 {a b} ha hai hb hbi hχa hχb ↦ ?_⟩
  rw [← rescaledStarProduct_one]
  exact H hχ𝒢 one_ne_zero ha hai hb hbi (by simpa using hχa) (by simpa using hχb)

end TauCeti
