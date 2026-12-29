/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.ChangeOfVariables
public import TauCeti.Analysis.Distribution.TestFunction.FiberIntegral
public import TauCeti.Topology.Sets.Opens.Prod
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Pullback of distributions along submersions

Let `Ω ⊆ E` and `Ω' ⊆ E'` be open subsets of finite-dimensional real normed spaces with additive
Haar measures `μ` and `ν`, and let `f : E → E'` be smooth on `Ω`, map `Ω` into `Ω'`, and have
surjective derivative at every point of `Ω`. Every distribution `T` on `Ω'` pulls back along `f` to
the distribution on `Ω`

`(f^* T) φ = T (f_♯ φ)`,

where `f_♯ φ` is the integral of the test density `φ` over the fibres of `f`
(`TestFunction.fiberIntegralCLM`). No condition on the wave front set of `T` is needed: the normal
set `{(f x, η) | η ≠ 0, (Df x)ᵀ η = 0}` of a submersion is empty. On the distribution of a function
`g` continuous on `Ω'`, the pullback is the distribution of `g ∘ f`
(`Distribution.compCLMOfSubmersion_ofFun`); on `Ω`, the support of `f^* T` lies in the preimage
of the support of `T`; and when `f` is a change of variables and `μ = ν`, `f^*` is the pullback
`Distribution.compCLMOfOpenPartialHomeomorph`. The pullback is functorial, `(g ∘ f)^* = f^* ∘ g^*`,
and local: it only depends on `f` on `Ω`, and restricting `f^* T` to an open subset `U` of `Ω` gives
the pullback of `T` along `f` on `U`. It commutes with multiplication by smooth functions,
`f^* (g T) = (g ∘ f) f^* T`, by the projection formula for fibre integrals. Its complex-linear
extension to complex test functions pairs `f^* T` with `φ` as `T` with the fibre integral of `φ`.
Along a linear map `A`, the pullback satisfies the chain rule `∂_v (A^* T) = A^* (∂_{A v} T)`, so it
has vanishing derivatives along `ker A`. The tensor product
commutes with pullback along a product `k₁ × k₂` of submersions, by the identity
`(k₁ × k₂)_♯ (φ ⊗ ψ) = k₁_♯ φ ⊗ k₂_♯ ψ` of fibre integrals. Along the projections of a product,
the pullback is the tensor product with the constant function `1`, `fst^* S = S ⊗ 1` and
`snd^* T = 1 ⊗ T`; in particular the pullback of the point mass `δ_{x₀}` along `(x, y) ↦ x` is the
distribution `φ ↦ ∫ φ (x₀, y) dy` carried by the slice `{x₀} × D`.

Typical submersions are the surjective linear maps
(`ContinuousLinearMap.surjective_fderiv_of_surjective`), such as the projections of a product and
the maps `(x, y) ↦ x - y`, along which a distribution in one variable becomes a distribution
constant along parallel hyperplanes, and coordinate charts followed by projections.

## Main declarations

* `Distribution.compCLMOfSubmersion`: the pullback `T ↦ f^* T`, as a continuous linear map
  `𝓓'(Ω', F) →L[ℝ] 𝓓'(Ω, F)`.
* `Distribution.compCLMOfSubmersion_ofFun`: `f^*` sends the distribution of a function continuous
  on `Ω'` to that of its composition with `f`.
* `Distribution.dsupport_compCLMOfSubmersion_inter_subset`: on `Ω`, the support of `f^* T` lies in
  `f⁻¹ (supp T)`.
* `Distribution.compCLMOfSubmersion_eq_compCLMOfOpenPartialHomeomorph`: along a change of
  variables, `f^*` is the pullback by that change of variables.
* `Distribution.compCLMOfSubmersion_comp`: `(g ∘ f)^* = f^* ∘ g^*`.
* `Distribution.compCLMOfSubmersion_smulLeftCLMOfContDiffOn`: `f^* (g T) = (g ∘ f) f^* T` for `g`
  smooth on `Ω'`.
* `Distribution.compCLMOfSubmersion_congr`, `Distribution.restrictCLM_compCLMOfSubmersion`: the
  pullback only depends on `f` on `Ω`, and commutes with restriction to open subsets of `Ω`.
* `Distribution.compCLMOfSubmersion_id`: the pullback along the inclusion of an open subset is the
  restriction to it.
* `Distribution.complexPairing_compCLMOfSubmersion`: the pairing of `f^* T` with a complex test
  function `φ` is that of `T` with the fibre integral of `φ`.
* `TestFunction.fiberIntegralCLM_lineDerivOp`, `Distribution.lineDerivOp_compCLMOfSubmersion`: along
  a linear map `A`, fibre integration and pullback intertwine `∂_v` with `∂_{A v}`.
* `Distribution.lineDerivOp_compCLMOfSubmersion_eq_zero`: the pullback along a linear map `A` has
  vanishing derivatives along `ker A`.
* `Distribution.compCLMOfSubmersion_prodMap_tensorProduct`: the tensor product commutes with
  pullback along products of submersions, `(k₁ × k₂)^* (S ⊗ T) = k₁^* S ⊗ k₂^* T`.
* `Distribution.compCLMOfSubmersion_transportCLM_tensorProduct`: the same on the Euclidean
  products `WithLp 2 (E₀ × D₀)` and `WithLp 2 (E × D)`, the pullbacks being taken with Lebesgue
  measure.
* `Distribution.compCLMOfSubmersion_fst_eq_tensorProduct`,
  `Distribution.compCLMOfSubmersion_snd_eq_tensorProduct`: the pullbacks along the projections of
  a product, `fst^* S = S ⊗ 1` and `snd^* T = 1 ⊗ T`.
* `Distribution.compCLMOfSubmersion_fst_delta_apply`: the pullback of `δ_{x₀}` along the
  projection is `φ ↦ ∫ φ (x₀, y) dy`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, §6.1 (Theorem 6.1.2).
-/

public section

noncomputable section

open Set TopologicalSpace TestFunction MeasureTheory LineDeriv
open scoped Distributions ContDiff

namespace Distribution

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
  (μ : Measure E) [μ.IsAddHaarMeasure] (ν : Measure E') [ν.IsAddHaarMeasure]
  {Ω : Opens E} {Ω' : Opens E'} {f : E → E'} (hf : ContDiffOn ℝ ∞ f Ω) (hfΩ : MapsTo f Ω Ω')
  (hsurj : ∀ x ∈ Ω, Function.Surjective (fderiv ℝ f x))

section General

variable {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul ℝ F]

variable (f) in
/-- The **pullback of a distribution along a submersion** `f`, smooth on `Ω` with surjective
derivative at every point of `Ω` and mapping `Ω` into `Ω'`: a distribution `T` on `Ω'` pulls back to
the distribution `φ ↦ T (f_♯ φ)` on `Ω`, where `f_♯ φ` is the integral of the test density `φ` over
the fibres of `f`, computed with the Haar measures `μ` and `ν` (`TestFunction.fiberIntegralCLM`).
On a function `g` continuous on `Ω'` it gives `g ∘ f` (`Distribution.compCLMOfSubmersion_ofFun`). -/
def compCLMOfSubmersion : 𝓓'(Ω', F) →L[ℝ] 𝓓'(Ω, F) :=
  (fiberIntegralCLM μ ν f hf hfΩ hsurj).precompCompactConvergenceCLM F

/-- The pullback `f^* T` pairs a test function `φ` with `T` through `T (f_♯ φ)`. -/
@[simp]
theorem compCLMOfSubmersion_apply (T : 𝓓'(Ω', F)) (φ : 𝓓(Ω, ℝ)) :
    compCLMOfSubmersion μ ν f hf hfΩ hsurj T φ = T (fiberIntegralCLM μ ν f hf hfΩ hsurj φ) :=
  (rfl)

/-- On `Ω`, the support of the pullback `f^* T` lies in the preimage of the support of `T`. -/
theorem dsupport_compCLMOfSubmersion_inter_subset (T : 𝓓'(Ω', F)) :
    dsupport (compCLMOfSubmersion μ ν f hf hfΩ hsurj T) ∩ Ω ⊆ f ⁻¹' dsupport T := by
  rintro x ⟨hx, hxΩ⟩
  by_contra hxT
  obtain ⟨s, hT, hs, hxs⟩ := (notMem_dsupport_iff _).1 hxT
  -- `T` vanishes on `s`, so `f^* T` vanishes on `Ω ∩ f ⁻¹' s`, since `f_♯` maps test functions
  -- supported there to test functions supported in `s`.
  refine (notMem_dsupport_iff (f := compCLMOfSubmersion μ ν f hf hfΩ hsurj T) x).2
    ⟨Ω ∩ f ⁻¹' s, fun φ hφ ↦ ?_, hf.continuousOn.isOpen_inter_preimage Ω.isOpen hs, hxΩ, hxs⟩ hx
  rw [compCLMOfSubmersion_apply]
  refine hT _ ((tsupport_fiberIntegralCLM_subset μ ν hf hfΩ hsurj φ).trans ?_)
  rintro _ ⟨y, hy, rfl⟩
  exact (hφ hy).2

/-- Along a change of variables `e`, the pullback with respect to one Haar measure is
`Distribution.compCLMOfOpenPartialHomeomorph`. -/
theorem compCLMOfSubmersion_eq_compCLMOfOpenPartialHomeomorph {e : OpenPartialHomeomorph E E}
    (he : ContDiffOn ℝ (⊤ : ℕ∞) e e.source) (he' : ContDiffOn ℝ (⊤ : ℕ∞) e.symm e.target)
    {Ω₁ Ω₂ : Opens E} (hΩ₁ : (Ω₁ : Set E) ⊆ e.source) (hΩ₁₂ : MapsTo e Ω₁ Ω₂)
    {hsurj : ∀ x ∈ Ω₁, Function.Surjective (fderiv ℝ e x)} :
    (compCLMOfSubmersion μ μ e (he.mono hΩ₁) hΩ₁₂ hsurj : 𝓓'(Ω₂, F) →L[ℝ] 𝓓'(Ω₁, F)) =
      compCLMOfOpenPartialHomeomorph e he he' hΩ₁ hΩ₁₂ := by
  ext T φ
  rw [compCLMOfSubmersion_apply, compCLMOfOpenPartialHomeomorph_apply,
    fiberIntegralCLM_eq_pushforwardCLM]

/-- The pullback only depends on the values of the submersion on `Ω`. -/
theorem compCLMOfSubmersion_congr {f₂ : E → E'} (h : EqOn f f₂ Ω)
    {hf₂ : ContDiffOn ℝ ∞ f₂ Ω} {hf₂Ω : MapsTo f₂ Ω Ω'}
    {hsurj₂ : ∀ x ∈ Ω, Function.Surjective (fderiv ℝ f₂ x)} :
    (compCLMOfSubmersion μ ν f₂ hf₂ hf₂Ω hsurj₂ : 𝓓'(Ω', F) →L[ℝ] 𝓓'(Ω, F)) =
      compCLMOfSubmersion μ ν f hf hfΩ hsurj := by
  ext T φ
  rw [compCLMOfSubmersion_apply, compCLMOfSubmersion_apply,
    fiberIntegralCLM_congr μ ν hf hfΩ hsurj h]

/-- **Restriction of the pullback**: on an open set `U ≤ Ω`, the pullback `f^* T` restricts to
the pullback of `T` along `f` on `U`. -/
@[simp]
theorem restrictCLM_compCLMOfSubmersion {U : Opens E} (hU : U ≤ Ω) (T : 𝓓'(Ω', F)) :
    restrictCLM (compCLMOfSubmersion μ ν f hf hfΩ hsurj T) =
      compCLMOfSubmersion μ ν f (hf.mono hU) (hfΩ.mono_left hU)
        (fun x hx ↦ hsurj x (hU hx)) T := by
  ext φ
  rw [restrictCLM_apply, compCLMOfSubmersion_apply, compCLMOfSubmersion_apply,
    fiberIntegralCLM_monoCLM μ ν hf hfΩ hsurj hU]

/-- **Pullback along an open inclusion.** For an open set `U` mapped into `Ω₁` by the identity,
the pullback along the identity, with one Haar measure, is the restriction to `U`. -/
@[simp]
theorem compCLMOfSubmersion_id {U Ω₁ : Opens E} {hid : ContDiffOn ℝ ∞ (id : E → E) U}
    {hidΩ : MapsTo (id : E → E) U Ω₁}
    {hidsurj : ∀ x ∈ U, Function.Surjective (fderiv ℝ (id : E → E) x)} :
    (compCLMOfSubmersion μ μ id hid hidΩ hidsurj : 𝓓'(Ω₁, F) →L[ℝ] 𝓓'(U, F)) = restrictCLM := by
  have hU : U ≤ Ω₁ := fun x hx ↦ hidΩ hx
  ext T φ
  rw [compCLMOfSubmersion_apply, restrictCLM_apply]
  congr 1
  refine ((eq_fiberIntegralCLM_iff μ μ _ _ _).2 fun g _ _ _ ↦ ?_).symm
  simp [monoCLM_apply, hU]

/-- **The pullback is functorial**: pulling back along `g` and then along `f` is pulling back
along `g ∘ f`. -/
theorem compCLMOfSubmersion_comp {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    [FiniteDimensional ℝ E''] [MeasurableSpace E''] [BorelSpace E''] (ρ : Measure E'')
    [ρ.IsAddHaarMeasure] {Ω'' : Opens E''} {g : E' → E''} (hg : ContDiffOn ℝ ∞ g Ω')
    (hgΩ : MapsTo g Ω' Ω'') (hgsurj : ∀ y ∈ Ω', Function.Surjective (fderiv ℝ g y))
    {hgf : ContDiffOn ℝ ∞ (g ∘ f) Ω} {hgfΩ : MapsTo (g ∘ f) Ω Ω''}
    {hgfsurj : ∀ x ∈ Ω, Function.Surjective (fderiv ℝ (g ∘ f) x)} (T : 𝓓'(Ω'', F)) :
    compCLMOfSubmersion μ ρ (g ∘ f) hgf hgfΩ hgfsurj T =
      compCLMOfSubmersion μ ν f hf hfΩ hsurj (compCLMOfSubmersion ν ρ g hg hgΩ hgsurj T) := by
  ext φ
  rw [compCLMOfSubmersion_apply, compCLMOfSubmersion_apply, compCLMOfSubmersion_apply,
    fiberIntegralCLM_comp μ ν hf hfΩ hsurj ρ hg hgΩ hgsurj, ContinuousLinearMap.comp_apply]

/-- **The pullback commutes with multiplication by smooth functions**: for `g` smooth on `Ω'`,
`f^* (g T) = (g ∘ f) f^* T`. -/
theorem compCLMOfSubmersion_smulLeftCLMOfContDiffOn {g : E' → ℝ} (hg : ContDiffOn ℝ ∞ g Ω')
    (T : 𝓓'(Ω', F)) :
    compCLMOfSubmersion μ ν f hf hfΩ hsurj (smulLeftCLMOfContDiffOn hg T) =
      smulLeftCLMOfContDiffOn (hg.comp hf hfΩ) (compCLMOfSubmersion μ ν f hf hfΩ hsurj T) := by
  ext φ
  rw [compCLMOfSubmersion_apply, smulLeftCLMOfContDiffOn_apply, smulLeftCLMOfContDiffOn_apply,
    compCLMOfSubmersion_apply, fiberIntegralCLM_smulLeftCLMOfContDiffOn]

end General

section Linear

variable {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul ℝ F] {A : E →L[ℝ] E'} (hf : ContDiffOn ℝ ∞ A Ω) (hAΩ : MapsTo A Ω Ω')
  (hsurj : ∀ x ∈ Ω, Function.Surjective (fderiv ℝ A x))

/-- Integration by parts of a test function against a `C¹` function. -/
private theorem integral_lineDerivOp_smul_eq_neg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Ω : Opens E}
    (μ : Measure E) [μ.IsAddHaarMeasure] (φ : 𝓓(Ω, ℝ)) {g : E → ℝ} (hg : ContDiff ℝ 1 g) (v : E) :
    ∫ x, (∂_{v} φ : 𝓓(Ω, ℝ)) x • g x ∂μ = -∫ x, φ x • fderiv ℝ g x v ∂μ := by
  obtain ⟨C, hC⟩ := (φ.contDiff.of_le (m := 1) (by simp)).lipschitzWith_of_hasCompactSupport
    φ.hasCompactSupport one_ne_zero
  have h := TauCeti.integral_lineDeriv_mul_eq_neg_of_contDiffOn (μ := μ) isOpen_univ hg.contDiffOn
    hC φ.hasCompactSupport (subset_univ _) v
  have hφ (x : E) : (∂_{v} φ : 𝓓(Ω, ℝ)) x = lineDeriv ℝ φ x v := lineDerivCLM_apply_of_le (by simp)
  simpa only [hφ, smul_eq_mul] using h

/-- **Fibre integration along a linear map commutes with derivatives**: the fibre integral along `A`
of the derivative of `φ` in the direction `v` is the derivative in the direction `A v` of the fibre
integral of `φ`. -/
theorem _root_.TestFunction.fiberIntegralCLM_lineDerivOp (φ : 𝓓(Ω, ℝ)) (v : E) :
    fiberIntegralCLM μ ν A hf hAΩ hsurj (∂_{v} φ) =
      ∂_{A v} (fiberIntegralCLM μ ν A hf hAΩ hsurj φ) := by
  -- Integrate by parts against a smooth function `g` on `E'` and against `g ∘ A` on `E`.
  refine ((eq_fiberIntegralCLM_iff μ ν hf hAΩ hsurj).2 fun g hg _ _ ↦ ?_).symm
  have hgA : ContDiff ℝ ∞ fun x ↦ g (A x) := hg.comp A.contDiff
  have hg' : Continuous fun y ↦ fderiv ℝ g y (A v) :=
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  rw [integral_lineDerivOp_smul_eq_neg ν _ (hg.of_le (by simp)),
    integral_lineDerivOp_smul_eq_neg μ φ (hgA.of_le (by simp)),
    integral_fiberIntegralCLM_smul μ ν hf hAΩ hsurj φ hg'.continuousOn]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  have h : HasFDerivAt (fun x ↦ g (A x)) ((fderiv ℝ g (A x)).comp A) x :=
    ((hg.differentiable (by simp)) (A x)).hasFDerivAt.comp x A.hasFDerivAt
  simp [h.fderiv]

/-- Fibre integration along a linear map `A` commutes with iterated derivatives: directions `m i` on
the source become directions `A (m i)` on the target. -/
theorem _root_.TestFunction.fiberIntegralCLM_iteratedLineDerivOp (φ : 𝓓(Ω, ℝ)) {j : ℕ}
    (m : Fin j → E) :
    fiberIntegralCLM μ ν A hf hAΩ hsurj (∂^{m} φ) =
      ∂^{fun i ↦ A (m i)} (fiberIntegralCLM μ ν A hf hAΩ hsurj φ) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [LineDeriv.iteratedLineDerivOp_succ_left, LineDeriv.iteratedLineDerivOp_succ_left,
      fiberIntegralCLM_lineDerivOp, ih]
    simp only [Fin.tail_def]

/-- **The chain rule for the pullback along a linear map**: the derivative of `A^* T` in the
direction `v` is the pullback of the derivative of `T` in the direction `A v`. -/
theorem lineDerivOp_compCLMOfSubmersion (T : 𝓓'(Ω', F)) (v : E) :
    ∂_{v} (compCLMOfSubmersion μ ν A hf hAΩ hsurj T) =
      compCLMOfSubmersion μ ν A hf hAΩ hsurj (∂_{A v} T) := by
  ext φ
  simp [lineDerivOp_apply_apply, fiberIntegralCLM_lineDerivOp]

/-- **Vanishing derivatives along the kernel.** The derivative of the pullback along a linear map
`A` in the direction of every `k ∈ ker A` vanishes. -/
theorem lineDerivOp_compCLMOfSubmersion_eq_zero (T : 𝓓'(Ω', F)) {k : E} (hk : A k = 0) :
    ∂_{k} (compCLMOfSubmersion μ ν A hf hAΩ hsurj T) = 0 := by
  rw [lineDerivOp_compCLMOfSubmersion, hk, lineDerivOp_left_zero, map_zero]

end Linear

/-- **The pullback on complex test functions.** If the complex test function `ψ` on `Ω'`
integrates against every smooth real function `g` compactly supported in `Ω'` as the complex test
function `φ` on `Ω` against `g ∘ f`, that is, `ψ` is the fibre integral of `φ`, then `f^* T` pairs
with `φ` as `T` pairs with `ψ`. -/
theorem complexPairing_compCLMOfSubmersion (T : 𝓓'(Ω', ℂ)) {φ : 𝓓(Ω, ℂ)} {ψ : 𝓓(Ω', ℂ)}
    (h : ∀ g : E' → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Ω' →
      ∫ y, ψ y * g y ∂ν = ∫ x, φ x * g (f x) ∂μ) :
    (compCLMOfSubmersion μ ν f hf hfΩ hsurj T).complexPairing φ = T.complexPairing ψ := by
  -- The real and imaginary parts of `ψ` are the fibre integrals of those of `φ`.
  have hpart (L : ℂ →L[ℝ] ℝ) : postcompCLM (𝕜 := ℝ) L ψ =
      fiberIntegralCLM μ ν f hf hfΩ hsurj (postcompCLM (𝕜 := ℝ) L φ) := by
    refine (eq_fiberIntegralCLM_iff μ ν hf hfΩ hsurj).2 fun g hg hgc hgΩ ↦ ?_
    have hψ : Integrable (fun y ↦ ψ y * g y) ν :=
      (ψ.continuous.mul (Complex.continuous_ofReal.comp
        hg.continuous)).integrable_of_hasCompactSupport ψ.hasCompactSupport.mul_right
    -- `x ↦ φ x * g (f x)` is continuous on the compact support of `φ` and vanishes off it.
    have hφ : Integrable (fun x ↦ φ x * g (f x)) μ := by
      refine (integrableOn_iff_integrable_of_support_subset
        ((Function.support_mul_subset_left _ _).trans (subset_tsupport _))).1
        (ContinuousOn.integrableOn_compact φ.hasCompactSupport.isCompact ?_)
      exact φ.continuous.continuousOn.mul (Complex.continuous_ofReal.comp_continuousOn
        (hg.continuous.comp_continuousOn (hf.continuousOn.mono φ.tsupport_subset)))
    have hL (z : ℂ) (t : ℝ) : L z • t = L (z * t) := by
      rw [smul_eq_mul, mul_comm, ← smul_eq_mul, ← map_smul, Complex.real_smul, mul_comm]
    simp only [postcompCLM_apply, Function.comp_apply, hL]
    rw [L.integral_comp_comm hψ, L.integral_comp_comm hφ, h g hg hgc hgΩ]
  simp only [complexPairing_apply, compCLMOfSubmersion_apply, hpart]

/-- On the distribution of a function `g` continuous on `Ω'`, the pullback along `f` is the
distribution of `g ∘ f`. -/
theorem compCLMOfSubmersion_ofFun {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {g : E' → F} (hg : ContinuousOn g Ω') :
    compCLMOfSubmersion μ ν f hf hfΩ hsurj (ofFun Ω' g ν ⊤) =
      ofFun Ω (fun x ↦ g (f x)) μ ⊤ := by
  have hgf : ContinuousOn (fun x ↦ g (f x)) Ω := hg.comp hf.continuousOn hfΩ
  ext φ
  rw [compCLMOfSubmersion_apply, ofFun_apply (hg.locallyIntegrableOn Ω'.isOpen.measurableSet),
    ofFun_apply (hgf.locallyIntegrableOn Ω.isOpen.measurableSet),
    integral_fiberIntegralCLM_smul μ ν hf hfΩ hsurj φ hg]

/-! ### Tensor products -/

section Prod

variable {E₀ D₀ D : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [MeasurableSpace E₀] [BorelSpace E₀] [NormedAddCommGroup D₀] [NormedSpace ℝ D₀]
  [FiniteDimensional ℝ D₀] [MeasurableSpace D₀] [BorelSpace D₀] [NormedAddCommGroup D]
  [NormedSpace ℝ D] [FiniteDimensional ℝ D] [MeasurableSpace D] [BorelSpace D]
  {Ω₀ : Opens E₀} {O₀ : Opens D₀} {O : Opens D}
  {V₀ : Opens (E₀ × D₀)} {V : Opens (E × D)} {k₁ : E₀ → E} {k₂ : D₀ → D}

/-- **The tensor product commutes with pullback along submersions**:
`(k₁ × k₂)^* (S ⊗ T) = k₁^* S ⊗ k₂^* T`, the pullbacks being taken by integration over the fibres,
with the product measures on the products. -/
theorem compCLMOfSubmersion_prodMap_tensorProduct
    (μ₁ : Measure E₀) [μ₁.IsAddHaarMeasure] (μ₂ : Measure D₀) [μ₂.IsAddHaarMeasure]
    (ν₁ : Measure E) [ν₁.IsAddHaarMeasure] (ν₂ : Measure D) [ν₂.IsAddHaarMeasure]
    (hk₁ : ContDiffOn ℝ ∞ k₁ Ω₀) (hk₁Ω : MapsTo k₁ Ω₀ Ω)
    (hk₁s : ∀ x ∈ Ω₀, Function.Surjective (fderiv ℝ k₁ x))
    (hk₂ : ContDiffOn ℝ ∞ k₂ O₀) (hk₂O : MapsTo k₂ O₀ O)
    (hk₂s : ∀ x ∈ O₀, Function.Surjective (fderiv ℝ k₂ x))
    (hV₀ : (V₀ : Set (E₀ × D₀)) = (Ω₀ : Set E₀) ×ˢ (O₀ : Set D₀))
    (hV : (V : Set (E × D)) = (Ω : Set E) ×ˢ (O : Set D))
    {hk : ContDiffOn ℝ ∞ (Prod.map k₁ k₂) V₀} {hkV : MapsTo (Prod.map k₁ k₂) V₀ V}
    {hks : ∀ p ∈ V₀, Function.Surjective (fderiv ℝ (Prod.map k₁ k₂) p)}
    (S : 𝓓'(Ω, ℂ)) (T : 𝓓'(O, ℂ)) :
    compCLMOfSubmersion (μ₁.prod μ₂) (ν₁.prod ν₂) (Prod.map k₁ k₂) hk hkV hks
        (S.tensorProduct T hV.subset) =
      (compCLMOfSubmersion μ₁ ν₁ k₁ hk₁ hk₁Ω hk₁s S).tensorProduct
        (compCLMOfSubmersion μ₂ ν₂ k₂ hk₂ hk₂O hk₂s T) hV₀.subset := by
  refine (tensorProduct_eq _ _ hV₀ fun φ ψ ↦ ?_).symm
  rw [compCLMOfSubmersion_apply, compCLMOfSubmersion_apply, compCLMOfSubmersion_apply,
    fiberIntegralCLM_prodMap_prodSMulCLM μ₁ μ₂ ν₁ ν₂ hk₁ hk₁Ω hk₁s hk₂ hk₂O hk₂s hV₀.symm.subset
      hV.symm.subset,
    tensorProduct_prodSMulCLM]

/-- **Pullback along a projection**: pulling a distribution `T` on `Ω` back along the projection
`(x, y) ↦ x` of `V = Ω ×ˢ O`, with the product measure `μ.prod ν₂` on `E × D`, gives the tensor
product `T ⊗ 1` of `T` with the constant function `1` on `O`, integrated against `ν₂`. -/
theorem compCLMOfSubmersion_fst_eq_tensorProduct (ν₂ : Measure D) [ν₂.IsAddHaarMeasure]
    (hV : (V : Set (E × D)) = (Ω : Set E) ×ˢ (O : Set D))
    {hp : ContDiffOn ℝ ∞ (Prod.fst : E × D → E) V}
    {hpΩ : MapsTo Prod.fst (V : Set (E × D)) (Ω : Set E)}
    {hps : ∀ p ∈ V, Function.Surjective (fderiv ℝ (Prod.fst : E × D → E) p)} (T : 𝓓'(Ω, ℂ)) :
    compCLMOfSubmersion (μ.prod ν₂) μ Prod.fst hp hpΩ hps T =
      T.tensorProduct (ofFun O (fun _ ↦ (1 : ℂ)) ν₂ ⊤) hV.subset := by
  refine (tensorProduct_eq _ _ hV fun φ ψ ↦ ?_).symm
  -- The fibre integral of `φ ⊗ ψ` along the projection is `(∫ ψ) • φ`.
  have hφψ : fiberIntegralCLM (μ.prod ν₂) μ Prod.fst hp hpΩ hps
      (prodSMulCLM ψ hV.symm.subset φ) = (∫ y, ψ y ∂ν₂) • φ := by
    ext x
    simp [integral_mul_const]
  rw [compCLMOfSubmersion_apply, hφψ, map_smul,
    ofFun_apply (locallyIntegrableOn_const _ (μ := ν₂))]
  simp [integral_complex_ofReal, mul_comm]

/-- **Example: the pullback of a point mass along a projection.** Pulling `δ_{x₀}` back along the
projection `(x, y) ↦ x` gives the distribution `φ ↦ ∫ φ (x₀, y) dν₂(y)`, the integral over the
slice `{x₀} × D`. -/
theorem compCLMOfSubmersion_fst_delta_apply (ν₂ : Measure D) [ν₂.IsAddHaarMeasure]
    {hp : ContDiffOn ℝ ∞ (Prod.fst : E × D → E) V}
    {hpΩ : MapsTo Prod.fst (V : Set (E × D)) (Ω : Set E)}
    {hps : ∀ p ∈ V, Function.Surjective (fderiv ℝ (Prod.fst : E × D → E) p)} (x₀ : E)
    (φ : 𝓓(V, ℝ)) :
    compCLMOfSubmersion (μ.prod ν₂) μ Prod.fst hp hpΩ hps (delta x₀ : 𝓓'(Ω, ℝ)) φ =
      ∫ y, φ (x₀, y) ∂ν₂ := by
  rw [compCLMOfSubmersion_apply, delta_apply, fiberIntegralCLM_fst_apply]

/-- **Pullback along the second projection**: pulling a distribution `T` on `O` back along the
projection `(x, y) ↦ y` of `V = Ω ×ˢ O`, with the product measure `μ.prod ν₂` on `E × D`, gives the
tensor product `1 ⊗ T` of the constant function `1` on `Ω`, integrated against `μ`, with `T`. -/
theorem compCLMOfSubmersion_snd_eq_tensorProduct (ν₂ : Measure D) [ν₂.IsAddHaarMeasure]
    (hV : (V : Set (E × D)) = (Ω : Set E) ×ˢ (O : Set D))
    {hp : ContDiffOn ℝ ∞ (Prod.snd : E × D → D) V}
    {hpO : MapsTo Prod.snd (V : Set (E × D)) (O : Set D)}
    {hps : ∀ p ∈ V, Function.Surjective (fderiv ℝ (Prod.snd : E × D → D) p)} (T : 𝓓'(O, ℂ)) :
    compCLMOfSubmersion (μ.prod ν₂) ν₂ Prod.snd hp hpO hps T =
      (ofFun Ω (fun _ ↦ (1 : ℂ)) μ ⊤).tensorProduct T hV.subset := by
  refine (tensorProduct_eq _ _ hV fun φ ψ ↦ ?_).symm
  -- The fibre integral of `φ ⊗ ψ` along the second projection is `(∫ φ) • ψ`.
  have hφψ : fiberIntegralCLM (μ.prod ν₂) ν₂ Prod.snd hp hpO hps
      (prodSMulCLM ψ hV.symm.subset φ) = (∫ x, φ x ∂μ) • ψ := by
    ext y
    simp [integral_mul_const, mul_comm]
  rw [compCLMOfSubmersion_apply, hφψ, map_smul,
    ofFun_apply (locallyIntegrableOn_const _ (μ := μ))]
  simp [integral_complex_ofReal]

end Prod

end Distribution

/-! ### Tensor products on Euclidean products -/

namespace Distribution

open WithLp TauCeti

variable {E₀ D₀ E D : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀]
  [FiniteDimensional ℝ E₀] [MeasurableSpace E₀] [BorelSpace E₀] [NormedAddCommGroup D₀]
  [InnerProductSpace ℝ D₀] [FiniteDimensional ℝ D₀] [MeasurableSpace D₀] [BorelSpace D₀]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [MeasurableSpace D] [BorelSpace D]
  {Ω₀ : Opens E₀} {O₀ : Opens D₀} {Ω : Opens E} {O : Opens D} {k₁ : E₀ → E} {k₂ : D₀ → D}
  (hk₁ : ContDiffOn ℝ ∞ k₁ Ω₀) (hk₁Ω : MapsTo k₁ Ω₀ Ω)
  (hk₁s : ∀ x ∈ Ω₀, Function.Surjective (fderiv ℝ k₁ x)) (hk₂ : ContDiffOn ℝ ∞ k₂ O₀)
  (hk₂O : MapsTo k₂ O₀ O) (hk₂s : ∀ x ∈ O₀, Function.Surjective (fderiv ℝ k₂ x))
  {W₀ : Opens (WithLp 2 (E₀ × D₀))} {W : Opens (WithLp 2 (E × D))}

/-- **The tensor product commutes with pullback along products of submersions**, read on the
Euclidean products: for submersions `k₁ : Ω₀ → Ω` and `k₂ : O₀ → O`, the pullback of `S ⊗ T`, moved
to an open set `W` of `WithLp 2 (E × D)` lying over `Ω ×ˢ O`, along `k₁ × k₂` is `k₁^* S ⊗ k₂^* T`,
moved to any open set `W₀` of `WithLp 2 (E₀ × D₀)` lying over `Ω₀ ×ˢ O₀`. All pullbacks are taken
with Lebesgue measure, which on `WithLp 2 (E × D)` corresponds to the product of the Lebesgue
measures. -/
theorem compCLMOfSubmersion_transportCLM_tensorProduct
    (hW₀ : MapsTo (prodContinuousLinearEquiv 2 ℝ E₀ D₀) W₀ (Ω₀ ×ˢ O₀))
    (hW : MapsTo (prodContinuousLinearEquiv 2 ℝ E D) W (Ω ×ˢ O))
    {hk : ContDiffOn ℝ ∞ ((prodContinuousLinearEquiv 2 ℝ E D).symm ∘ Prod.map k₁ k₂ ∘
      prodContinuousLinearEquiv 2 ℝ E₀ D₀) W₀}
    {hkW : MapsTo ((prodContinuousLinearEquiv 2 ℝ E D).symm ∘ Prod.map k₁ k₂ ∘
      prodContinuousLinearEquiv 2 ℝ E₀ D₀) W₀ W}
    {hks : ∀ q ∈ W₀, Function.Surjective (fderiv ℝ ((prodContinuousLinearEquiv 2 ℝ E D).symm ∘
      Prod.map k₁ k₂ ∘ prodContinuousLinearEquiv 2 ℝ E₀ D₀) q)}
    (S : 𝓓'(Ω, ℂ)) (T : 𝓓'(O, ℂ)) :
    compCLMOfSubmersion volume volume ((prodContinuousLinearEquiv 2 ℝ E D).symm ∘
        Prod.map k₁ k₂ ∘ prodContinuousLinearEquiv 2 ℝ E₀ D₀) hk hkW hks
        (transportCLM (prodContinuousLinearEquiv 2 ℝ E D) hW
          (S.tensorProduct T (V := Ω ×ˢ O) (Opens.coe_prod Ω O).subset)) =
      transportCLM (prodContinuousLinearEquiv 2 ℝ E₀ D₀) hW₀
        ((compCLMOfSubmersion volume volume k₁ hk₁ hk₁Ω hk₁s S).tensorProduct
          (compCLMOfSubmersion volume volume k₂ hk₂ hk₂O hk₂s T) (V := Ω₀ ×ˢ O₀)
          (Opens.coe_prod Ω₀ O₀).subset) := by
  have hL : MeasurePreserving (prodContinuousLinearEquiv 2 ℝ E D) volume (volume.prod volume) :=
    WithLp.volume_preserving_symm_measurableEquiv_toLp_prod E D
  have hL₀ : MeasurePreserving (prodContinuousLinearEquiv 2 ℝ E₀ D₀) volume
      (volume.prod volume) :=
    WithLp.volume_preserving_symm_measurableEquiv_toLp_prod E₀ D₀
  ext φ
  rw [compCLMOfSubmersion_apply, transportCLM_apply, transportCLM_apply,
    ← compCLMOfSubmersion_prodMap_tensorProduct volume volume volume volume hk₁ hk₁Ω hk₁s hk₂ hk₂O
      hk₂s (V₀ := Ω₀ ×ˢ O₀) (Opens.coe_prod Ω₀ O₀) (V := Ω ×ˢ O) (Opens.coe_prod Ω O)
      (hk := by rw [Opens.coe_prod]; exact hk₁.prodMap hk₂)
      (hkV := by rw [Opens.coe_prod, Opens.coe_prod]; exact hk₁Ω.prodMap hk₂O)
      (hks := fun p hp ↦ surjective_fderiv_prodMap_of_differentiableOn Ω₀.isOpen O₀.isOpen
        (hk₁.differentiableOn (by simp)) (hk₂.differentiableOn (by simp)) hk₁s hk₂s p
        (Opens.mem_prod.1 hp)) S T,
    compCLMOfSubmersion_apply]
  congr 1
  -- Both sides are the fibre integral of `φ` along `k₁ × k₂`, moved between the two products.
  refine (eq_fiberIntegralCLM_iff _ _ _ _ _).2 fun g hg _ _ ↦ ?_
  simp only [ContinuousLinearEquiv.transportTestFunction_apply]
  rw [← hL.integral_comp (prodContinuousLinearEquiv 2 ℝ E D).toHomeomorph.measurableEmbedding,
    ← hL₀.integral_comp
      (prodContinuousLinearEquiv 2 ℝ E₀ D₀).toHomeomorph.measurableEmbedding]
  simp only [ContinuousLinearEquiv.symm_apply_apply]
  refine (integral_fiberIntegralCLM_smul volume volume _ _ _ φ
    (g := fun y ↦ g (prodContinuousLinearEquiv 2 ℝ E D y))
    (hg.continuous.comp (prodContinuousLinearEquiv 2 ℝ E D).continuous).continuousOn).trans ?_
  simp

end Distribution
