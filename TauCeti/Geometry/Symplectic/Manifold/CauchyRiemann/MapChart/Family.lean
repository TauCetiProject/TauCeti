/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.MapChart.ZeroOne

/-!
# The Cauchy–Riemann section for a smooth family of almost complex structures

Let `J_a`, `a ∈ P`, be a smooth family of almost complex structures on `N` with parameters in a
Banach space, and let `Φ (x, v) = (x, φ_x v)` be a fibrewise chart from a vector bundle `V → M` to
`M × N`. For each `a` the Cauchy–Riemann section of `J_a`, read in `Φ`, is a map
`ξ ↦ P_ξ (½ (df + J_a(f) ∘ df ∘ j))`, `f x = φ_x (ξ x)`, from `W^{1,p}(M, V)` to
`L^p(M, Hom(TM, V))` (`TauCeti.SobolevSection.cauchyRiemannMapChart`). It is a smooth function of
the pair `(ξ, a)` (`TauCeti.SobolevSection.contDiffAt_cauchyRiemannMapChart_freezeSmooth`): it is
the *universal* Cauchy–Riemann section, whose zeros are the pairs of a structure in the family and
a curve which is pseudoholomorphic for it.

This file computes the derivative of its coefficient in `a`, pointwise: if `J_{a₀ + s b}` has
velocity `Y` at `s = 0`, the derivative of the coefficient operator along `ξ` in the direction `b`
is `α ↦ ½ P_ξ Y L α j`, where `L` is the fibre derivative of `Φ` at `ξ x` and `P_ξ` is the vertical
part of the connection there.

On a Riemann surface, the zeros of the section near `(0, a₀)` are, by elliptic regularity, the pairs
`(ξ, a)` for which `x ↦ φ_x (ξ x)` is a smooth `J_a`-holomorphic curve.

## Main results

* `TauCeti.SobolevSection.represents_fderiv_cauchyRiemannMapChartCoeffL_freezeSmooth`: the
  derivative of the coefficient operator in the almost complex structure.
* The zeros of the section near `(0, a₀)` are the pseudoholomorphic curves of the structures of the
  family (`TauCeti.SobolevSection` namespace,
  `eventually_cauchyRiemannZeroOneMapChart_freezeSmooth_eq_zero_iff_isPseudoholomorphic`).

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52, 2012, Section 3.2 (the universal moduli space).
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Module Set TopologicalSpace
open scoped Manifold ContDiff ENNReal Topology

namespace TauCeti

namespace SobolevSection

open TauCeti.Manifold

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  (j : SmoothAlmostComplexStructure 𝓘(ℝ, E) M)
  (J : ContMDiffAlmostComplexStructureFamily I' N 𝓘(ℝ, P) P ⊤)
  (cov : CovariantDerivative 𝓘(ℝ, E) F V) [cov.ContMDiffCovariantDerivative ∞]
  {A : FiniteBundleAtlas E M F V} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (hp : (finrank ℝ E : ℝ≥0∞) < p)
  {Φ : PartialDiffeomorph (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (𝓘(ℝ, E).prod I') (TotalSpace F V) (M × N) ∞}
  (hproj : ∀ z ∈ Φ.source, (Φ z).1 = z.proj) {ξ₀ : SobolevSection A μ p 1}
  (hξ₀ : ∀ x, TotalSpace.mk' F x (toSection ξ₀ x) ∈ Φ.source) (a₀ : P)

/-- Multiplication by an element of `W^{1,p}` of the endomorphism bundle of `Hom(TM, V)`: the
operator through which the coefficients act on `L^p(M, Hom(TM, V))`. -/
private def coeffMulL :
    SobolevSection (A.tangentHom.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet) μ p 1 →L[ℝ]
      SobolevSection A.tangentHom μ p 0 →L[ℝ] SobolevSection A.tangentHom μ p 0 :=
  (homMulTopL (μ := μ) (p := p) (k := 0) A.tangentHom
    A.tangentHom.closure_dom_subset_baseSet).comp (toLinftyL (.of_finrank_lt hp))

omit [CompleteSpace P] [cov.ContMDiffCovariantDerivative ∞] in
/-- The coefficient operator along `ξ` is multiplication by the superposition of the coefficients
along `ξ`. -/
private theorem cauchyRiemannMapChartCoeffL_eq_coeffMulL (J' : SmoothAlmostComplexStructure I' N)
    (ξ : SobolevSection A μ p 1) :
    cauchyRiemannMapChartCoeffL j J' cov hp Φ ξ = coeffMulL (A := A) (μ := μ) hp (superposition _
      (fun x v ↦ cauchyRiemannMapChartCoeff j J' cov Φ ⟨x, v⟩) ξ) :=
  cauchyRiemannMapChartCoeffL_def j J' cov hp Φ ξ

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace P]
  [cov.ContMDiffCovariantDerivative ∞] in
/-- The derivative of the coefficient of the Cauchy–Riemann operator at a point of the total space,
applied to `α` and `v`, in the almost complex structure: if `J_{a₀ + s b}` has velocity `Y` at
`s = 0`, it is `½ P Y L (α (j v))`, where `L` is the fibre derivative of `Φ` at the point and `P` is
the vertical part of the connection there. -/
private theorem hasDerivAt_cauchyRiemannMapChartCoeff_freezeSmooth_apply {b : P} {x : M} {w : V x}
    {Y : TangentSpace I' (Φ ⟨x, w⟩).2 →L[ℝ] TangentSpace I' (Φ ⟨x, w⟩).2}
    (hY : ∀ v : TangentSpace I' (Φ ⟨x, w⟩).2,
      HasDerivAt (fun s : ℝ ↦ (J.tangentEndomorphism (a₀ + s • b, (Φ ⟨x, w⟩).2) v : E')) (Y v) 0)
    (α : TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x) (v : TangentSpace 𝓘(ℝ, E) x) :
    HasDerivAt (fun s : ℝ ↦
        cauchyRiemannMapChartCoeff j (J.freezeSmooth (a₀ + s • b)) cov Φ ⟨x, w⟩ α v)
      ((2⁻¹ : ℝ) • cov.fiberwiseChartVertical I' Φ ⟨x, w⟩
        (Y (fiberwiseDeriv 𝓘(ℝ, E) I' Φ ⟨x, w⟩ (α (j.toEndomorphism x v))))) 0 := by
  let Q : E' →L[ℝ] V x := (2⁻¹ : ℝ) • cov.fiberwiseChartVertical I' Φ ⟨x, w⟩
  -- The tangent spaces of `N` are `E'` by definition, so the curve `z` is differentiated in `E'`.
  let z (s : ℝ) : E' := J.tangentEndomorphism (a₀ + s • b, (Φ ⟨x, w⟩).2)
    (fiberwiseDeriv 𝓘(ℝ, E) I' Φ ⟨x, w⟩ (α (j.toEndomorphism x v)))
  let z' : E' := Y (fiberwiseDeriv 𝓘(ℝ, E) I' Φ ⟨x, w⟩ (α (j.toEndomorphism x v)))
  have hz : HasDerivAt z z' 0 := hY _
  have h := ((Q.hasFDerivAt.comp (0 : ℝ) hz.hasFDerivAt).const_add
    ((2⁻¹ : ℝ) • α v)).hasDerivAt
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul] at h
  have hfun : (fun s : ℝ ↦
      cauchyRiemannMapChartCoeff j (J.freezeSmooth (a₀ + s • b)) cov Φ ⟨x, w⟩ α v) =
        fun s ↦ (2⁻¹ : ℝ) • α v + Q (z s) := by
    funext s
    rw [cauchyRiemannMapChartCoeff_apply]
    simp only [ContinuousLinearMap.comp_apply, smul_apply, add_apply, smul_add]
    rw [J.freezeSmooth_toEndomorphism]
    exact congrArg (fun e : E' ↦ (2⁻¹ : ℝ) • α v + Q e) (J.freeze_apply _ _ _)
  rw [hfun]
  exact h

include hproj hξ₀

include hp in
omit [CompleteSpace P] in
/-- The derivative of the superposition of the coefficients, computed pointwise. If the
superposition along `ξ₀` of the coefficients for the structures `J_a` is differentiable in the
parameter at `a₀`, its derivative in the direction `b` is, at each point `x`,
`α ↦ ½ P_{ξ₀} Y L ∘ α ∘ j`. Here `Y` is the velocity of `s ↦ J_{a₀ + s b}` at `(Φ (x, ξ₀ x)).2`,
`L` is the fibre derivative of `Φ` at `(x, ξ₀ x)` and `P_{ξ₀}` is the vertical part of the
connection read through `Φ` there. -/
private theorem toSection_fderiv_superposition_cauchyRiemannMapChartCoeff {b : P}
    {Y : Π y : N, TangentSpace I' y →L[ℝ] TangentSpace I' y}
    (hY : ∀ (y : N) (v : TangentSpace I' y),
      HasDerivAt (fun s : ℝ ↦ (J.tangentEndomorphism (a₀ + s • b, y) v : E')) (Y y v) 0)
    {θ : P → SobolevSection (A.tangentHom.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet) μ
      p 1}
    (hθ : ∀ a, θ a = superposition _
      (fun x v ↦ cauchyRiemannMapChartCoeff j (J.freezeSmooth a) cov Φ ⟨x, v⟩) ξ₀)
    (hd : DifferentiableAt ℝ θ a₀) (x : M) (α : TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x) :
    toSection (fderiv ℝ θ a₀ b) x α = (2⁻¹ : ℝ) •
      (cov.fiberwiseChartVertical I' Φ ⟨x, toSection ξ₀ x⟩).comp
        ((Y (Φ ⟨x, toSection ξ₀ x⟩).2).comp
          ((fiberwiseDeriv 𝓘(ℝ, E) I' Φ ⟨x, toSection ξ₀ x⟩).comp
            (α.comp (j.toEndomorphism x)))) := by
  have := A.t2Space
  have : T2Space (V x) := FiberBundle.t2Space F V x
  have hB : HasContinuousRepresentatives (A.tangentHom.hom (𝕜 := ℝ)
    A.tangentHom.closure_dom_subset_baseSet) μ p 1 := .of_finrank_lt hp
  have hθs (a : P) (β : TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x) : toSection (θ a) x β =
      cauchyRiemannMapChartCoeff j (J.freezeSmooth a) cov Φ ⟨x, toSection ξ₀ x⟩ β := by
    rw [hθ, toSection_superposition _ (.of_finrank_lt hp) fun x ↦
      ((contMDiffOn_cauchyRiemannMapChartCoeff j (J.freezeSmooth a) cov hproj).contMDiffAt
        (Φ.open_source.mem_nhds (hξ₀ x))).of_le (by simp)]
  ext v
  -- Evaluation at `x`, `α` and `v`, as a continuous linear map.
  let ℓ₁ : ((TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x) →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x) →L[ℝ]
      TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x :=
    { toFun B := B α, map_add' _ _ := rfl, map_smul' _ _ := rfl, cont := continuous_eval_const α }
  let ℓ₂ : (TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x) →L[ℝ] V x :=
    { toFun B := B v, map_add' _ _ := rfl, map_smul' _ _ := rfl, cont := continuous_eval_const v }
  let ℓ := (ℓ₂.comp ℓ₁).comp (evalL hB x)
  have hℓ (w) : ℓ w = toSection w x α v :=
    congrArg (fun B ↦ B α v) (evalL_apply hB x w)
  have hline : HasDerivAt (fun s : ℝ ↦ a₀ + s • b) b 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add a₀
  have h₁ : HasDerivAt (fun s : ℝ ↦ ℓ (θ (a₀ + s • b))) (ℓ (fderiv ℝ θ a₀ b)) 0 := by
    have hd' : HasFDerivAt θ (fderiv ℝ θ a₀) (a₀ + (0 : ℝ) • b) := by simpa using hd.hasFDerivAt
    have h := (ℓ.hasFDerivAt.comp (0 : ℝ)
      (hd'.comp_hasDerivAt (0 : ℝ) hline).hasFDerivAt).hasDerivAt
    simpa [Function.comp_def] using h
  have h₂ : HasDerivAt (fun s : ℝ ↦ ℓ (θ (a₀ + s • b))) ((2⁻¹ : ℝ) •
      cov.fiberwiseChartVertical I' Φ ⟨x, toSection ξ₀ x⟩ (Y (Φ ⟨x, toSection ξ₀ x⟩).2
        (fiberwiseDeriv 𝓘(ℝ, E) I' Φ ⟨x, toSection ξ₀ x⟩ (α (j.toEndomorphism x v))))) 0 := by
    simp only [hℓ, hθs]
    exact hasDerivAt_cauchyRiemannMapChartCoeff_freezeSmooth_apply j J cov a₀ (hY _) α v
  rw [← hℓ, h₁.unique h₂]
  simp only [smul_apply, ContinuousLinearMap.comp_apply]

omit [CompleteSpace P] [cov.ContMDiffCovariantDerivative ∞] hproj hξ₀ in
/-- The derivative in the parameter of the coefficient operators is multiplication by the derivative
of the coefficients, as elements of `W^{1,p}` of the endomorphism bundle of `Hom(TM, V)`. -/
private theorem fderiv_cauchyRiemannMapChartCoeffL_apply {b : P}
    {θ : P → SobolevSection (A.tangentHom.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet) μ
      p 1}
    (hθ : ∀ a, θ a = superposition _
      (fun x v ↦ cauchyRiemannMapChartCoeff j (J.freezeSmooth a) cov Φ ⟨x, v⟩) ξ₀)
    (hd : DifferentiableAt ℝ θ a₀) (η : SobolevSection A.tangentHom μ p 0) :
    fderiv ℝ (fun a ↦ cauchyRiemannMapChartCoeffL j (J.freezeSmooth a) cov hp Φ ξ₀) a₀ b η =
      homMulTopL A.tangentHom A.tangentHom.closure_dom_subset_baseSet
        (toLinftyL (.of_finrank_lt hp) (fderiv ℝ θ a₀ b)) η := by
  have hR : (fun a ↦ cauchyRiemannMapChartCoeffL j (J.freezeSmooth a) cov hp Φ ξ₀) =
      fun a ↦ coeffMulL (A := A) (μ := μ) hp (θ a) :=
    funext fun a ↦ (cauchyRiemannMapChartCoeffL_eq_coeffMulL j cov hp (J.freezeSmooth a) ξ₀).trans
      (by rw [hθ])
  rw [hR]
  -- `coeffMulL` is by definition the composite of `toLinftyL` and `homMulTopL`.
  exact (coeffMulL (A := A) (μ := μ) hp).fderiv_comp_left_apply_apply hd b η

/-- **The derivative of the coefficient in the almost complex structure.** Let `Y y` be the
derivative at `s = 0` of the endomorphisms `J_{a₀ + s b} y`. The derivative in the direction `b` of
the coefficient operator along `ξ₀` acts on representatives by `α ↦ ½ P_{ξ₀} Y L ∘ α ∘ j`, where,
at each point `x`, `L` is the fibre derivative of `Φ` at `(x, ξ₀ x)` and `P_{ξ₀}` is the vertical
part of the connection read through `Φ` there. -/
theorem represents_fderiv_cauchyRiemannMapChartCoeffL_freezeSmooth {b : P}
    {Y : Π y : N, TangentSpace I' y →L[ℝ] TangentSpace I' y}
    (hY : ∀ (y : N) (v : TangentSpace I' y),
      HasDerivAt (fun s : ℝ ↦ (J.tangentEndomorphism (a₀ + s • b, y) v : E')) (Y y v) 0)
    {η : SobolevSection A.tangentHom μ p 0} {t : ∀ x, TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x}
    (ht : η.Represents t) :
    (fderiv ℝ (fun a ↦ cauchyRiemannMapChartCoeffL j (J.freezeSmooth a) cov hp Φ ξ₀) a₀ b
      η).Represents fun x ↦ (2⁻¹ : ℝ) •
        (cov.fiberwiseChartVertical I' Φ ⟨x, toSection ξ₀ x⟩).comp
          ((Y (Φ ⟨x, toSection ξ₀ x⟩).2).comp
            ((fiberwiseDeriv 𝓘(ℝ, E) I' Φ ⟨x, toSection ξ₀ x⟩).comp
              ((t x).comp (j.toEndomorphism x)))) := by
  have := A.t2Space
  let θ : P → SobolevSection (A.tangentHom.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet) μ
      p 1 := fun a ↦ superposition _
    (fun x v ↦ cauchyRiemannMapChartCoeff j (J.freezeSmooth a) cov Φ ⟨x, v⟩) ξ₀
  have hd : DifferentiableAt ℝ θ a₀ :=
    ((contDiffAt_superposition_cauchyRiemannMapChartCoeff_freezeSmooth j cov hp J hproj hξ₀
      a₀).comp a₀ (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
  rw [fderiv_cauchyRiemannMapChartCoeffL_apply j J cov hp a₀ (θ := θ) (fun _ ↦ rfl) hd]
  have h := represents_homMulTopL (μ := μ) (p := p) (k := 0) A.tangentHom
    A.tangentHom.closure_dom_subset_baseSet
    ((represents_toLinftyL_iff (.of_finrank_lt hp)).2
      (chartValueL_ae_eq_coord_toSection (.of_finrank_lt hp) (fderiv ℝ θ a₀ b))) ht
  rwa [funext fun x ↦ toSection_fderiv_superposition_cauchyRiemannMapChartCoeff j J cov hp hproj
    hξ₀ a₀ hY (θ := θ) (fun _ ↦ rfl) hd x (t x)] at h

end SobolevSection

section ZeroOne

open SmoothAlmostComplexStructure TauCeti.Manifold
open scoped TauCeti.ComplexManifold

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℝ F]
  {V : S → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℂ F V]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  (J : ContMDiffAlmostComplexStructureFamily I' N 𝓘(ℝ, P) P ⊤)

/-- `V` as a real vector bundle, by restriction of scalars. -/
local instance instVectorBundleRealCauchyRiemannMapChartFamily : VectorBundle ℝ F V :=
  VectorBundle.restrictScalars ℝ ℂ F V

variable [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ)]
  (cov : CovariantDerivative 𝓘(ℝ, ℂ) F V) [cov.ContMDiffCovariantDerivative ∞]
  {Φ : PartialDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) (𝓘(ℝ, ℂ).prod I') (TotalSpace F V) (S × N) ∞}
  {A : FiniteBundleAtlas ℂ S F V} {μ : Measure ℂ} [μ.IsAddHaarMeasure] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (hp : (finrank ℝ ℂ : ℝ≥0∞) < p) (hproj : ∀ z ∈ Φ.source, (Φ z).1 = z.proj)
  (h0 : ∀ x, TotalSpace.mk' F x (0 : V x) ∈ Φ.source) (a₀ : P)

namespace SobolevSection

include hproj h0 in
/-- **The zeros of the universal section near `(0, a₀)`.** Let `p > 2` and let the fibre derivative
of `Φ` along the zero section be complex linear for `J_{a₀}`. For `(ξ, a)` near `(0, a₀)`, the
Cauchy–Riemann section of `J_a` with values in the `(0,1)`-forms vanishes at `ξ` exactly when the
map `x ↦ (Φ (x, ξ x)).2` is a smooth `J_a`-holomorphic curve. -/
theorem eventually_cauchyRiemannZeroOneMapChart_freezeSmooth_eq_zero_iff_isPseudoholomorphic
    [FiniteDimensional ℝ E'] [I'.Boundaryless]
    (hL : ∀ x, ∀ v : V x, fiberwiseDeriv 𝓘(ℝ, ℂ) I' Φ (TotalSpace.mk' F x 0) (Complex.I • v) =
      (J.freezeSmooth a₀).toEndomorphism (Φ (TotalSpace.mk' F x 0)).2
        (fiberwiseDeriv 𝓘(ℝ, ℂ) I' Φ (TotalSpace.mk' F x 0) v)) :
    ∀ᶠ q : SobolevSection A volume p 1 × P in 𝓝 (0, a₀),
      cauchyRiemannZeroOneMapChart (J.freezeSmooth q.2) cov hp Φ q.1 = 0 ↔
        ContMDiff 𝓘(ℝ, ℂ) I' ∞ (fun x ↦ (Φ (TotalSpace.mk' F x (toSection q.1 x))).2) ∧
          IsPseudoholomorphic (ofComplexManifold ℂ S) (J.freezeSmooth q.2)
            fun x ↦ (Φ (TotalSpace.mk' F x (toSection q.1 x))).2 := by
  have hO := setOfPred_forall_mk_toSection_mem_mem_nhds_zero (A := A) (μ := volume)
    (.of_finrank_lt hp) Φ.open_source h0
  have hO' : ∀ᶠ q : SobolevSection A volume p 1 × P in 𝓝 (0, a₀),
      ∀ x, TotalSpace.mk' F x (toSection q.1 x) ∈ Φ.source :=
    (continuous_fst.tendsto ((0 : SobolevSection A volume p 1), a₀)).eventually hO
  filter_upwards [hO', eventually_cauchyRiemannZeroOneMapChart_eq_zero_iff_of_continuousAt
    (J.freezeSmooth a₀) cov hp hproj h0 hL (ξ := Prod.fst)
    (K := fun q : SobolevSection A volume p 1 × P ↦ J.freezeSmooth q.2) rfl rfl
    (contDiffAt_cauchyRiemannMapChartCoeffL_freezeSmooth (A := A) (μ := volume)
      (ofComplexManifold ℂ S) cov hp J hproj (mem_of_mem_nhds hO) a₀).continuousAt hO'] with q hq hz
  exact hz.trans
    (cauchyRiemannMapChart_eq_zero_iff_contMDiff_and_isPseudoholomorphic _ cov hp hproj hq)

end SobolevSection

end ZeroOne

end TauCeti
