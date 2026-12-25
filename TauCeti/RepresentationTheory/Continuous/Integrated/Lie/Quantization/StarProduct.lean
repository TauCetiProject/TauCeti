/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.Integrated.Lie.Quantization.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import TauCeti.Geometry.Lie.Exponential.LocalInverse.ContMDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import TauCeti.Analysis.Distribution.TestFunction.FiberIntegral
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Geometry.Lie.Exponential.Smoothness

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
vector group, `x ∗ y = x + y` for `x` and `y` near `0`, so if the supports of `𝓕 a` and `𝓕 b`
lie in such a neighbourhood and `χ = 1` on them, the double integral factors as
`𝓕⁻ (𝓕 a) · 𝓕⁻ (𝓕 b) = a b`. Since the logarithm inverts the exponential only near the identity,
the definition has this meaning only for cutoffs `χ` supported near `0`.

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
and integrating `χ' π(exp ·) v` against `ρ` gives `Op(a ⋆ b, χ') v`. In particular `𝓕 (a ⋆ b)` is
smooth and compactly supported (`TauCeti.exists_mem_nhds_fourier_starProduct`).

## Main definitions

* `TauCeti.starProduct G χ a b`: the cutoff star product `a ⋆ b`.

## Main statements

* `TauCeti.quantize_quantize_eq_integral`: `Op(a, χ) Op(b, χ) v` as a double integral.
* `TauCeti.fourier_starProduct_eq`: `𝓕 (a ⋆ b)` is the density of the image of `χ 𝓕 a ⊗ χ 𝓕 b`
  under the local group law.
* `TauCeti.exists_mem_nhds_fourier_starProduct`: for cutoffs supported near `0` and Schwartz
  symbols, `𝓕 (a ⋆ b)` is smooth and compactly supported.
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
  let φ : 𝓓(U, ℂ) := ⟨F, hF, hFc, hFΩ⟩
  obtain ⟨ψ, -, hψ⟩ := TestFunction.exists_integral_mul_eq_integral_mul_comp (Ω' := ⊤)
    volume volume hsmooth (fun _ _ ↦ by simp) hsurj φ
  exact ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, fun h hh ↦ hψ h hh.continuousOn⟩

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

/-- **The transform of the star product.** If `ρ` is a smooth compactly supported density of the
image of `χ 𝓕 a ⊗ χ 𝓕 b` under the local group law, then the star product is the inverse Fourier
transform of `ρ`, so `𝓕 (a ⋆ b) = ρ`. -/
theorem fourier_starProduct_eq {χ : E → ℝ} {a b ρ : E → ℂ} (hρ : ContDiff ℝ ∞ ρ)
    (hρc : HasCompactSupport ρ)
    (hρF : ∀ h : E → ℂ, Continuous h → ∫ z, ρ z * h z =
      ∫ p, (χ p.1 : ℂ) * 𝓕 a p.1 * ((χ p.2 : ℂ) * 𝓕 b p.2) * h (mulInvariantLocalMul 𝓘(ℝ, E) G p)) :
    𝓕 (starProduct G χ a b) = ρ := by
  -- Integrating characters against `ρ` identifies the star product with `𝓕⁻ ρ`.
  have hstar : starProduct G χ a b = 𝓕⁻ ρ := by
    ext η
    rw [starProduct_def, Real.fourierInv_eq]
    have h := hρF (fun z ↦ (𝐞 ⟪z, η⟫_ℝ : ℂ))
      (continuous_subtypeVal.comp (Real.continuous_fourierChar_inner_right η))
    refine Eq.trans ?_ (h.symm.trans (integral_congr_ae (.of_forall fun z ↦ ?_)))
    · -- The integrand of `starProduct_def` is that of `hρF`.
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
  obtain ⟨Ω, hΩ, h0, hsmooth, hsurj, hexpΩ⟩ :=
    exists_isOpen_mulInvariantLocalMul (I := 𝓘(ℝ, E)) (G := G)
  obtain ⟨u, hu, w, hw, huw⟩ := mem_nhds_prod_iff.1 (hΩ.mem_nhds h0)
  refine ⟨u ∩ w ∩ Metric.closedBall 0 1, inter_mem (inter_mem hu hw) (Metric.closedBall_mem_nhds 0
    one_pos), fun {χ} hχ hχ𝒢 ↦ ?_⟩
  have hχc : HasCompactSupport χ := (isCompact_closedBall 0 1).of_isClosed_subset
    (isClosed_tsupport _) (hχ𝒢.trans inter_subset_right)
  have hχuw : tsupport χ ⊆ u ∩ w := hχ𝒢.trans inter_subset_left
  have hχΩ : tsupport χ ×ˢ tsupport χ ⊆ Ω :=
    (prod_mono (hχuw.trans inter_subset_left) (hχuw.trans inter_subset_right)).trans huw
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

end TauCeti
