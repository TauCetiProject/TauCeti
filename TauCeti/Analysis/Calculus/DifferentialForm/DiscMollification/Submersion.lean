/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Alternating.Basic
public import TauCeti.Analysis.Distribution.TestFunction.FiberIntegral
public import TauCeti.Analysis.Distribution.TestFunction.Prod
public import TauCeti.Analysis.Distribution.TestFunction.SmulLeft
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.LinearAlgebra.Multilinear.Basis
import TauCeti.Topology.Discrete

/-!
# Mollified discs of a submersive family

Let `F : X × ℂ → E` be a family of discs `z ↦ F (p, z)` in a finite-dimensional real normed space
`E`, indexed by parameters `p` in a finite-dimensional real normed space `X`. A disc of the family
pairs with a continuous two-form `Θ` on `E` through its tangent vectors
`∂ₛF (p, z) = DF(p, z)(0, 1)` and `∂ₜF (p, z) = DF(p, z)(0, i)`. Suppose that `F` is smooth on an
open set `Ω ⊆ X × ℂ`, maps `Ω` into an open set `Ω' ⊆ E` and is a submersion there: its derivative
is surjective at every point of `Ω`. Then a smooth density `φ` on `Ω`, compactly supported there,
turns the averaged pairing of `Θ` with the discs into the pairing of `Θ` with a field of smooth
compactly supported tensors on `Ω'`, the **mollified disc** of the family. On a basis `b` of `E`
with coordinates `b*_j`, its coefficients are the fibre integrals along `F`
(`TestFunction.fiberIntegralCLM`)

`ξ_s = F_♯ (φ · b*_{s 0}(∂ₛF) b*_{s 1}(∂ₜF))`

(`TauCeti.discFamilyMollification`), test functions on `Ω'`, and the averaging identity reads

`∫ φ(x) Θ(F x)(∂ₛF x, ∂ₜF x) dμ(x) = ∑ s, ∫ ξ_s(y) Θ(y)(b (s 0), b (s 1)) dν(y)`

(`TauCeti.integral_mul_comp_eq_sum_integral_discFamilyMollification_mul`), for additive Haar
measures `μ` on `X × ℂ` and `ν` on `E` and every `Θ` continuous on `Ω'`.

For a product density `φ (p, z) = ρ(p) ψ(z)`, with a weight `ρ` on the parameters and a cutoff
`ψ` on the source plane, and `μ` a product measure, the integral against `φ` of any function `g`
continuous on `Ω` is the average against `ρ` of its slice integrals `∫ ψ(z) g(p, z) dz`
(`TauCeti.integral_prodSMulCLM_mul`), and it is `c` when these slice integrals take one value `c`
on the support of a weight of integral one (`TauCeti.integral_prodSMulCLM_mul_eq_of_forall_eq`).
So the left side is the average against `ρ` of the smoothed disc pairings
`c(p) = ∫ ψ(z) Θ(F (p, z))(∂ₛF, ∂ₜF) dz`
(`TauCeti.integral_mul_integral_comp_eq_sum_integral_discFamilyMollification_mul`), and when these
pairings take one value `c` on the support of a weight of integral one, `c` is the pairing of `Θ`
with the mollified disc (`TauCeti.eq_sum_integral_discFamilyMollification_mul_of_forall_eq`). Along
a family of forms `Θₖ` whose coefficients `Θₖ(y)(v, w)` converge as distributions on `Ω'`, the
values `cₖ` then converge (`TauCeti.tendsto_sum_discFamilyMollification_of_forall_eq`), and when
they are moreover integer multiples of a fixed `a`, as the charges `2π n` of discs with
boundary in a vacuum region are, they are eventually constant
(`TauCeti.exists_int_eventually_eq_mul_of_discFamily`).

For the translated discs `σ + p` of a single disc, over a closed disc of the source plane, the
corresponding identity is
`TauCeti.integral_mul_setIntegral_add_eq_sum_integral_discMollification_mul`, proved there by the
translation invariance of Haar measure. Here no group structure is used, only
the submersion, and the disc is cut off by the smooth density `ψ` rather than by the indicator of a
closed disc. This is the form needed on a manifold, where a disc is moved by the short flows of
finitely many vector fields spanning the tangent spaces along it, which are not translations in
any chart. Since `Ω` and `Ω'` are arbitrary open sets, the identity applies in each chart of a
cover of the target, to the part of a density supported in the preimage of that chart.

## Main definitions

* `TauCeti.discFamilyMollification`: the coefficients of the mollified disc of a submersive family.

## Main results

* `TauCeti.integral_mul_comp_eq_sum_integral_discFamilyMollification_mul`: the averaging identity.
* `TauCeti.integral_prodSMulCLM_mul`, `TauCeti.integral_prodSMulCLM_mul_eq_of_forall_eq`:
  integrating against a product density.
* `TauCeti.integral_mul_integral_comp_eq_sum_integral_discFamilyMollification_mul`: the averaging
  identity for a product density.
* `TauCeti.eq_sum_integral_discFamilyMollification_mul_of_forall_eq`: a pairing common to the discs
  of the family is a pairing with the mollified disc.
* `TauCeti.tendsto_sum_discFamilyMollification_of_forall_eq`: along a family of forms converging
  as distributions, the common pairings converge to the limit on the mollified disc.
* `TauCeti.exists_int_eventually_eq_mul_of_discFamily`: stabilization of quantized common pairings
  along a family of forms converging as distributions.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, §6.1 (pullback of
  distributions by submersions and integration over fibres).
* C. H. Taubes, *SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, §5 (Proposition 5.6).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set TopologicalSpace TestFunction
open scoped ContDiff Distributions Topology

namespace TauCeti

variable {X E κ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Ω : Opens (X × ℂ)} {Ω' : Opens E}

omit [FiniteDimensional ℝ X] in
/-- The coordinates `b*_{s 0}(∂ₛF x) b*_{s 1}(∂ₜF x)` of the tangent vectors
`∂ₛF x = DF(x)(0, 1)` and `∂ₜF x = DF(x)(0, i)` of a family of discs are smooth where the family
is. -/
private theorem contDiffOn_repr_fderiv_mul {F : X × ℂ → E} (b : Module.Basis κ ℝ E)
    (hF : ContDiffOn ℝ ∞ F Ω) (s : Fin 2 → κ) :
    ContDiffOn ℝ ∞ (fun x ↦ b.repr (fderiv ℝ F x (0, 1)) (s 0) *
      b.repr (fderiv ℝ F x (0, I)) (s 1)) Ω := by
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ F) Ω := hF.fderiv_of_isOpen Ω.isOpen (by simp)
  simp_rw [← Module.Basis.coord_apply]
  exact ((LinearMap.toContinuousLinearMap (b.coord (s 0))).contDiff.comp_contDiffOn
    (hD.clm_apply contDiffOn_const)).mul
    ((LinearMap.toContinuousLinearMap (b.coord (s 1))).contDiff.comp_contDiffOn
      (hD.clm_apply contDiffOn_const))

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure (X × ℂ)) [μ.IsAddHaarMeasure] (ν : Measure E) [ν.IsAddHaarMeasure]
  {F : X × ℂ → E}

variable (F) in
/-- The coefficients of the **mollified disc** of a family of discs `F : X × ℂ → E`, smooth and
submersive on `Ω ⊆ X × ℂ` with values in `Ω' ⊆ E`, with density `φ` on `Ω`, on the basis `b`:
the coefficient of `b (s 0) ⊗ b (s 1)` is the fibre integral along `F` of
`φ · b*_{s 0}(∂ₛF) b*_{s 1}(∂ₜF)`, where `∂ₛF x = DF(x)(0, 1)`, `∂ₜF x = DF(x)(0, i)` and `b*_j` is
the `j`-th coordinate of `b`. It is a test function on `Ω'`. -/
def discFamilyMollification (b : Module.Basis κ ℝ E) (hF : ContDiffOn ℝ ∞ F Ω)
    (hFΩ : MapsTo F Ω Ω') (hsurj : ∀ x ∈ Ω, Function.Surjective (fderiv ℝ F x)) (φ : 𝓓(Ω, ℝ))
    (s : Fin 2 → κ) : 𝓓(Ω', ℝ) :=
  fiberIntegralCLM μ ν F hF hFΩ hsurj
    (smulLeftCLMOfContDiffOn (contDiffOn_repr_fderiv_mul b hF s) φ)

/-- The defining formula of `TauCeti.discFamilyMollification`: the fibre integral along `F` of the
density multiplied by the coordinates of the tangent vectors, whose smoothness on `Ω` is `hb`. -/
theorem discFamilyMollification_def (b : Module.Basis κ ℝ E) (hF : ContDiffOn ℝ ∞ F Ω)
    (hFΩ : MapsTo F Ω Ω') (hsurj : ∀ x ∈ Ω, Function.Surjective (fderiv ℝ F x)) (φ : 𝓓(Ω, ℝ))
    (s : Fin 2 → κ) (hb : ContDiffOn ℝ ∞ (fun x ↦ b.repr (fderiv ℝ F x (0, 1)) (s 0) *
      b.repr (fderiv ℝ F x (0, I)) (s 1)) Ω) :
    discFamilyMollification μ ν F b hF hFΩ hsurj φ s =
      fiberIntegralCLM μ ν F hF hFΩ hsurj (smulLeftCLMOfContDiffOn hb φ) :=
  (rfl)

variable {μ ν} {hF : ContDiffOn ℝ ∞ F Ω} {hFΩ : MapsTo F Ω Ω'}
  {hsurj : ∀ x ∈ Ω, Function.Surjective (fderiv ℝ F x)}

/-- The mollified disc of the zero density vanishes. -/
@[simp]
theorem discFamilyMollification_zero (b : Module.Basis κ ℝ E) (s : Fin 2 → κ) :
    discFamilyMollification μ ν F b hF hFΩ hsurj 0 s = 0 := by
  simp only [discFamilyMollification, map_zero]

/-- The mollified disc is additive in the density, so the mollified disc of a density split into
pieces, for instance by a partition of unity subordinate to charts, is the sum of the mollified
discs of the pieces. -/
@[simp]
theorem discFamilyMollification_add (b : Module.Basis κ ℝ E) (φ φ' : 𝓓(Ω, ℝ)) (s : Fin 2 → κ) :
    discFamilyMollification μ ν F b hF hFΩ hsurj (φ + φ') s =
      discFamilyMollification μ ν F b hF hFΩ hsurj φ s +
        discFamilyMollification μ ν F b hF hFΩ hsurj φ' s := by
  simp only [discFamilyMollification, map_add]

/-- The mollified disc is homogeneous in the density. -/
@[simp]
theorem discFamilyMollification_smul (b : Module.Basis κ ℝ E) (c : ℝ) (φ : 𝓓(Ω, ℝ))
    (s : Fin 2 → κ) :
    discFamilyMollification μ ν F b hF hFΩ hsurj (c • φ) s =
      c • discFamilyMollification μ ν F b hF hFΩ hsurj φ s := by
  simp only [discFamilyMollification, map_smul]

/-- **The defining identity of the mollified disc**: integrating a function `g` continuous on `Ω'`
against the coefficient `ξ_s` is integrating `φ · b*_{s 0}(∂ₛF) b*_{s 1}(∂ₜF)` against `g ∘ F`. -/
theorem integral_discFamilyMollification_mul (b : Module.Basis κ ℝ E) (φ : 𝓓(Ω, ℝ))
    (s : Fin 2 → κ) {g : E → ℝ} (hg : ContinuousOn g Ω') :
    ∫ y, discFamilyMollification μ ν F b hF hFΩ hsurj φ s y * g y ∂ν =
      ∫ x, b.repr (fderiv ℝ F x (0, 1)) (s 0) * b.repr (fderiv ℝ F x (0, I)) (s 1) * φ x *
        g (F x) ∂μ := by
  have h := integral_fiberIntegralCLM_smul μ ν hF hFΩ hsurj
    (smulLeftCLMOfContDiffOn (contDiffOn_repr_fderiv_mul b hF s) φ) hg
  simpa only [discFamilyMollification, smulLeftCLMOfContDiffOn_apply, smul_eq_mul] using h

/-- The mollified disc is supported in the image under `F` of the support of the density. -/
theorem tsupport_discFamilyMollification_subset (b : Module.Basis κ ℝ E) (φ : 𝓓(Ω, ℝ))
    (s : Fin 2 → κ) :
    tsupport (discFamilyMollification μ ν F b hF hFΩ hsurj φ s) ⊆ F '' tsupport φ :=
  (tsupport_fiberIntegralCLM_subset μ ν hF hFΩ hsurj _).trans
    (image_mono ((tsupport_smulLeftCLMOfContDiffOn_subset _ φ).trans inter_subset_right))

variable [Fintype κ]

/-- **The averaging identity for a submersive family of discs.** For a family of discs `F`, smooth
and submersive on `Ω ⊆ X × ℂ` with values in `Ω' ⊆ E`, a density `φ` on `Ω`, a two-form `Θ`
continuous on `Ω'`, a basis `b` of `E` and additive Haar measures `μ` on `X × ℂ` and `ν` on `E`,
integrating the pairings of `Θ` with the tangent vectors `∂ₛF`, `∂ₜF` against `φ` gives the pairing
of `Θ` with the mollified disc:

`∫ φ(x) Θ(F x)(∂ₛF x, ∂ₜF x) dμ(x) = ∑ s, ∫ ξ_s(y) Θ(y)(b (s 0), b (s 1)) dν(y)`. -/
theorem integral_mul_comp_eq_sum_integral_discFamilyMollification_mul (b : Module.Basis κ ℝ E)
    {Θ : E → E [⋀^Fin 2]→L[ℝ] ℝ} (hΘ : ContinuousOn Θ Ω') (φ : 𝓓(Ω, ℝ)) :
    ∫ x, φ x * Θ (F x) ![fderiv ℝ F x (0, 1), fderiv ℝ F x (0, I)] ∂μ =
      ∑ s : Fin 2 → κ, ∫ y, discFamilyMollification μ ν F b hF hFΩ hsurj φ s y *
        Θ y (fun i ↦ b (s i)) ∂ν := by
  have hΘs (s : Fin 2 → κ) : ContinuousOn (fun y ↦ Θ y (fun i ↦ b (s i))) Ω' :=
    (continuous_eval_const _).comp_continuousOn hΘ
  simp_rw [integral_discFamilyMollification_mul b φ _ (hΘs _)]
  -- In coordinates, `Θ(F x)(∂ₛF x, ∂ₜF x)` is a finite sum of products.
  have hexp (x : X × ℂ) : φ x * Θ (F x) ![fderiv ℝ F x (0, 1), fderiv ℝ F x (0, I)] =
      ∑ s : Fin 2 → κ, b.repr (fderiv ℝ F x (0, 1)) (s 0) * b.repr (fderiv ℝ F x (0, I)) (s 1) *
        φ x * Θ (F x) (fun i ↦ b (s i)) := by
    -- Expand the underlying multilinear map of `Θ (F x)` in coordinates.
    have h := (Θ (F x)).toMultilinearMap.apply_eq_sum_prod_repr_smul (fun _ ↦ b)
      ![fderiv ℝ F x (0, 1), fderiv ℝ F x (0, I)]
    simp only [ContinuousMultilinearMap.coe_coe,
      ContinuousAlternatingMap.coe_toContinuousMultilinearMap] at h
    rw [h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    ring
  simp_rw [hexp]
  refine integral_finsetSum _ fun s _ ↦ ?_
  -- Each term is a test function on `Ω` times a function continuous on `Ω`.
  have h := (smulLeftCLMOfContDiffOn (contDiffOn_repr_fderiv_mul b hF s)
    φ).integrable_smul_of_continuousOn (μ := μ) ((hΘs s).comp hF.continuousOn hFΩ)
    (smulLeftCLMOfContDiffOn (contDiffOn_repr_fderiv_mul b hF s) φ).tsupport_subset
  simpa only [smulLeftCLMOfContDiffOn_apply, smul_eq_mul, Function.comp_apply] using h

/-- **Averaging against a product density.** For a function `g` continuous on `Ω` and a product
density `ρ ⊗ ψ`, with `ρ` a weight on an open set `U` of parameters, `ψ` a cutoff on an open set
`O ⊆ ℂ` and `U × O ⊆ Ω`, the integral of `(ρ ⊗ ψ) g` over `X × ℂ` is the average against `ρ` of
the slice integrals `∫ ψ(z) g(p, z) dz`. -/
theorem integral_prodSMulCLM_mul {μX : Measure X} [μX.IsAddHaarMeasure] {g : X × ℂ → ℝ}
    (hg : ContinuousOn g Ω) {U : Opens X} {O : Opens ℂ} (hUO : (U : Set X) ×ˢ (O : Set ℂ) ⊆ Ω)
    (ρ : 𝓓(U, ℝ)) (ψ : 𝓓(O, ℝ)) :
    ∫ x, prodSMulCLM ψ hUO ρ x * g x ∂(μX.prod volume) =
      ∫ p : X, ρ p * (∫ z : ℂ, ψ z * g (p, z)) ∂μX := by
  -- The integrand is a test function on `Ω` times a function continuous on `Ω`.
  have hint := (prodSMulCLM ψ hUO ρ).integrable_smul_of_continuousOn (μ := μX.prod volume) hg
    (prodSMulCLM ψ hUO ρ).tsupport_subset
  simp only [prodSMulCLM_apply, smul_eq_mul] at hint ⊢
  rw [integral_prod _ hint]
  refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
  simp only [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  simp only
  ring

/-- **A value common to the slices is the average against a product density.** Under the
hypotheses of `TauCeti.integral_prodSMulCLM_mul`, if the slice integrals `∫ ψ(z) g(p, z) dz` take
one value `c` for all `p` in the support of a weight `ρ` of integral one, then the integral of
`(ρ ⊗ ψ) g` over `X × ℂ` is `c`. -/
theorem integral_prodSMulCLM_mul_eq_of_forall_eq {μX : Measure X} [μX.IsAddHaarMeasure]
    {g : X × ℂ → ℝ} (hg : ContinuousOn g Ω) {U : Opens X} {O : Opens ℂ}
    (hUO : (U : Set X) ×ˢ (O : Set ℂ) ⊆ Ω) (ρ : 𝓓(U, ℝ)) (ψ : 𝓓(O, ℝ))
    (hρ₁ : ∫ p, ρ p ∂μX = 1) {c : ℝ} (hc : ∀ p ∈ tsupport ρ, ∫ z : ℂ, ψ z * g (p, z) = c) :
    ∫ x, prodSMulCLM ψ hUO ρ x * g x ∂(μX.prod volume) = c := by
  rw [integral_prodSMulCLM_mul hg]
  have h (p : X) : ρ p * ∫ z : ℂ, ψ z * g (p, z) = ρ p * c := by
    by_cases hp : p ∈ tsupport ρ
    · rw [hc p hp]
    · rw [image_eq_zero_of_notMem_tsupport hp, zero_mul, zero_mul]
  simp_rw [h, integral_mul_const, hρ₁, one_mul]

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ E] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace E] [BorelSpace E] in
/-- The pairing of a two-form `Θ` continuous on `Ω'` with the tangent vectors `∂ₛF`, `∂ₜF` of the
family is continuous on `Ω`. -/
private theorem continuousOn_apply_fderiv (hF : ContDiffOn ℝ ∞ F Ω) (hFΩ : MapsTo F Ω Ω')
    {Θ : E → E [⋀^Fin 2]→L[ℝ] ℝ} (hΘ : ContinuousOn Θ Ω') :
    ContinuousOn (fun x ↦ Θ (F x) ![fderiv ℝ F x (0, 1), fderiv ℝ F x (0, I)]) Ω := by
  have hD := (hF.fderiv_of_isOpen Ω.isOpen (m := 0) (by simp)).continuousOn
  exact continuous_eval.comp_continuousOn ((hΘ.comp hF.continuousOn hFΩ).prodMk
    ((hD.clm_apply continuousOn_const).matrixVecCons
      ((hD.clm_apply continuousOn_const).matrixVecCons continuousOn_const)))

/-- **The averaging identity for a product density.** Let `ρ` be a weight on an open set `U` of
parameters and `ψ` a cutoff on an open set `O ⊆ ℂ`, with `U × O ⊆ Ω`, and let `μ` be the product of
an additive Haar measure `μX` on `X` with the Lebesgue measure. Averaging against `ρ` the pairings
`∫ ψ(z) Θ(F (p, z))(∂ₛF, ∂ₜF) dz` of `Θ` with the discs of the family, smoothed by `ψ`, gives the
pairing of `Θ` with the mollified disc of the density `ρ ⊗ ψ`. -/
theorem integral_mul_integral_comp_eq_sum_integral_discFamilyMollification_mul
    {μX : Measure X} [μX.IsAddHaarMeasure] (b : Module.Basis κ ℝ E)
    {Θ : E → E [⋀^Fin 2]→L[ℝ] ℝ} (hΘ : ContinuousOn Θ Ω') {U : Opens X} {O : Opens ℂ}
    (hUO : (U : Set X) ×ˢ (O : Set ℂ) ⊆ Ω) (ρ : 𝓓(U, ℝ)) (ψ : 𝓓(O, ℝ)) :
    ∫ p : X, ρ p * (∫ z : ℂ, ψ z * Θ (F (p, z))
      ![fderiv ℝ F (p, z) (0, 1), fderiv ℝ F (p, z) (0, I)]) ∂μX =
      ∑ s : Fin 2 → κ, ∫ y, discFamilyMollification (μX.prod volume) ν F b hF hFΩ hsurj
        (prodSMulCLM ψ hUO ρ) s y * Θ y (fun i ↦ b (s i)) ∂ν := by
  rw [← integral_mul_comp_eq_sum_integral_discFamilyMollification_mul b hΘ]
  exact (integral_prodSMulCLM_mul (μX := μX) (continuousOn_apply_fderiv hF hFΩ hΘ) hUO ρ ψ).symm

/-- **A pairing common to the discs of the family is a pairing with the mollified disc.** If the
smoothed pairings `∫ ψ(z) Θ(F (p, z))(∂ₛF, ∂ₜF) dz` take one value `c` for all parameters `p` in
the support of a weight `ρ` of integral one, then `c` is the pairing of `Θ` with the mollified disc
of the density `ρ ⊗ ψ`. -/
theorem eq_sum_integral_discFamilyMollification_mul_of_forall_eq
    {μX : Measure X} [μX.IsAddHaarMeasure] (b : Module.Basis κ ℝ E)
    {Θ : E → E [⋀^Fin 2]→L[ℝ] ℝ} (hΘ : ContinuousOn Θ Ω') {U : Opens X} {O : Opens ℂ}
    (hUO : (U : Set X) ×ˢ (O : Set ℂ) ⊆ Ω) (ρ : 𝓓(U, ℝ)) (ψ : 𝓓(O, ℝ))
    (hρ₁ : ∫ p, ρ p ∂μX = 1) {c : ℝ}
    (hc : ∀ p ∈ tsupport ρ,
      ∫ z : ℂ, ψ z * Θ (F (p, z)) ![fderiv ℝ F (p, z) (0, 1), fderiv ℝ F (p, z) (0, I)] = c) :
    c = ∑ s : Fin 2 → κ, ∫ y, discFamilyMollification (μX.prod volume) ν F b hF hFΩ hsurj
        (prodSMulCLM ψ hUO ρ) s y * Θ y (fun i ↦ b (s i)) ∂ν := by
  rw [← integral_mul_comp_eq_sum_integral_discFamilyMollification_mul b hΘ]
  exact (integral_prodSMulCLM_mul_eq_of_forall_eq (continuousOn_apply_fderiv hF hFΩ hΘ) hUO ρ ψ
    hρ₁ hc).symm

/-- **Convergence of the pairings common to the discs of a family.** Let `Θₖ` be two-forms
continuous on `Ω'` whose coefficients converge as distributions on `Ω'` along `l`: for every test
function `φ` on `Ω'` and every pair of vectors `m`, `∫ φ(y) Θₖ(y)(m) dν(y)` tends to `L φ m`.
Suppose that eventually along `l` the smoothed pairings `∫ ψ(z) Θₖ(F (p, z))(∂ₛF, ∂ₜF) dz` take one
value `cₖ` for all `p` in the support of a weight `ρ` of integral one. Then `cₖ` tends to the value
of `L` on the mollified disc of the density `ρ ⊗ ψ`. -/
theorem tendsto_sum_discFamilyMollification_of_forall_eq {ι : Type*} {l : Filter ι}
    {μX : Measure X} [μX.IsAddHaarMeasure] (b : Module.Basis κ ℝ E)
    {Θ : ι → E → E [⋀^Fin 2]→L[ℝ] ℝ} (hΘ : ∀ k, ContinuousOn (Θ k) Ω')
    {L : 𝓓(Ω', ℝ) → (Fin 2 → E) → ℝ}
    (hlim : ∀ (φ : 𝓓(Ω', ℝ)) (m : Fin 2 → E),
      Tendsto (fun k ↦ ∫ y, φ y * Θ k y m ∂ν) l (𝓝 (L φ m)))
    {U : Opens X} {O : Opens ℂ} (hUO : (U : Set X) ×ˢ (O : Set ℂ) ⊆ Ω) (ρ : 𝓓(U, ℝ))
    (ψ : 𝓓(O, ℝ)) (hρ₁ : ∫ p, ρ p ∂μX = 1) {c : ι → ℝ}
    (hc : ∀ᶠ k in l, ∀ p ∈ tsupport ρ,
      ∫ z : ℂ, ψ z * Θ k (F (p, z)) ![fderiv ℝ F (p, z) (0, 1), fderiv ℝ F (p, z) (0, I)] = c k) :
    Tendsto c l (𝓝 (∑ s : Fin 2 → κ, L (discFamilyMollification (μX.prod volume) ν F b hF hFΩ hsurj
      (prodSMulCLM ψ hUO ρ) s) fun i ↦ b (s i))) :=
  (tendsto_finsetSum _ fun _ _ ↦ hlim _ _).congr' (hc.mono fun k hk ↦
    (eq_sum_integral_discFamilyMollification_mul_of_forall_eq b (hΘ k) hUO ρ ψ hρ₁ hk).symm)

/-- **Stabilization of quantized pairings of a submersive family.** Let `Θₖ` be two-forms
continuous on `Ω'` whose coefficients converge as distributions on `Ω'` along `l`: for every test
function `φ` on `Ω'` and every pair of vectors `m`, the pairings `∫ φ(y) Θₖ(y)(m) dν(y)` converge.
Suppose that eventually along `l` the smoothed pairings `∫ ψ(z) Θₖ(F (p, z))(∂ₛF, ∂ₜF) dz` take one
value `cₖ` for all `p` in the support of a weight `ρ` of integral one, and that `cₖ` is an integer
multiple of a fixed `a`. Then `cₖ` is eventually one fixed multiple of `a`. -/
theorem exists_int_eventually_eq_mul_of_discFamily {ι : Type*} {l : Filter ι}
    {μX : Measure X} [μX.IsAddHaarMeasure] (hF : ContDiffOn ℝ ∞ F Ω)
    (hFΩ : MapsTo F Ω Ω') (hsurj : ∀ x ∈ Ω, Function.Surjective (fderiv ℝ F x))
    {Θ : ι → E → E [⋀^Fin 2]→L[ℝ] ℝ} (hΘ : ∀ k, ContinuousOn (Θ k) Ω')
    (hlim : ∀ (φ : 𝓓(Ω', ℝ)) (m : Fin 2 → E),
      ∃ L, Tendsto (fun k ↦ ∫ y, φ y * Θ k y m ∂ν) l (𝓝 L))
    {U : Opens X} {O : Opens ℂ} (hUO : (U : Set X) ×ˢ (O : Set ℂ) ⊆ Ω) (ρ : 𝓓(U, ℝ))
    (ψ : 𝓓(O, ℝ)) (hρ₁ : ∫ p, ρ p ∂μX = 1) {c : ι → ℝ}
    (hc : ∀ᶠ k in l, ∀ p ∈ tsupport ρ,
      ∫ z : ℂ, ψ z * Θ k (F (p, z)) ![fderiv ℝ F (p, z) (0, 1), fderiv ℝ F (p, z) (0, I)] = c k)
    {a : ℝ} (hint : ∀ᶠ k in l, ∃ n : ℤ, c k = a * n) :
    ∃ n : ℤ, ∀ᶠ k in l, c k = a * n := by
  have hconv := tendsto_sum_discFamilyMollification_of_forall_eq (hF := hF) (hFΩ := hFΩ)
    (hsurj := hsurj) (Module.finBasis ℝ E) hΘ (fun φ m ↦ tendsto_nhds_limUnder (hlim φ m)) hUO ρ
    ψ hρ₁ hc
  exact hconv.exists_eventually_eq_mul_intCast hint

end TauCeti
