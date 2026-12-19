/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Smooth
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleMap
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Atlas
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Fredholm
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.HigherOrder.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Complex
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ZeroOneForm.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Density

/-!
# Invariance of the index under bundle isomorphisms

Let `M` be a complex curve without boundary and let `Φ x : V x ≃L[ℂ] W x` be an isomorphism of
complex vector bundles over `M`, smooth as a section of the real hom bundle. A real Cauchy–Riemann
operator `D` on `V` is transported to the operator `σ ↦ Φ ∘ D (Φ⁻¹ σ)` on `W`
(`TauCeti.sectionTransport`), which is again a real Cauchy–Riemann operator, smooth when `D` is
(`TauCeti.contMDiffCovariantDerivativeOn_sectionTransport`).
This file proves that on a closed surface the realizations of `D` and of its transport,
`W^{k+1,p} → W^{k,p}` for every finite order `k` and finite exponent `p ≥ 1`, have the same
index (McDuff–Salamon, proof of Theorem C.1.10, step 1).

The Sobolev spaces of `W` use the charts of the finite bundle atlas `A` of `V`, via
`A.ofBaseSet h`. The isomorphism `Φ` induces `TauCeti.SobolevSection.bundleEquivL` at order
`k + 1` on sections and `TauCeti.zeroOneTransportEquivL` at order `k` on `(0,1)`-forms.
Complex linearity ensures that the latter sends `(0,1)`-forms to `(0,1)`-forms. These
isomorphisms intertwine the two realizations by
`TauCeti.IsRealCauchyRiemannOperator.zeroOneTransportEquivL_comp_sobolevSuccL`. They
intertwine on smooth sections by the smooth operator identity, and smooth sections are dense
in `W^{k+1,p}` (`TauCeti.SobolevSection.denseRange_ofContMDiffSection`). Conjugation by
isomorphisms preserves Fredholmness and the index. The `W^{1,p} → L^p` results are the case
`k = 0`.

Two smooth real Cauchy–Riemann operators on the same bundle that agree on `C¹` sections have the
same order-one realization for finite exponents. In particular, a transported operator may be
replaced by any operator with the same action on `C¹` sections
(`TauCeti.IsRealCauchyRiemannOperator.sobolevL_congr`).

Since `Φ` is complex linear, both isomorphisms commute with multiplication by `i`
(`TauCeti.SobolevSection.bundleEquivL_almostComplexStructure`,
`TauCeti.zeroOneTransportEquivL_almostComplexStructure`).

## Main definitions

* `TauCeti.zeroOneTransportEquivL`: the isomorphism of Sobolev `(0,1)`-forms induced by `Φ`.

## Main results

* `TauCeti.SobolevSection.bundleEquivL_almostComplexStructure`,
  `TauCeti.zeroOneTransportEquivL_almostComplexStructure`: the isomorphisms induced by `Φ` commute
  with multiplication by `i`.
* `TauCeti.IsRealCauchyRiemannOperator.sobolevL_congr`: operators agreeing on `C¹` sections have
  the same realization.
* `TauCeti.chartValueL_zeroOneTransportEquivL_symm_ae_coord`: the inverse isomorphism of
  `(0,1)`-forms sends `θ` to `Φ⁻¹ ∘ θ`.
* `TauCeti.IsRealCauchyRiemannOperator.zeroOneTransportEquivL_comp_sobolevL`: the induced
  isomorphisms intertwine the realizations of `D` and of its transport.
* `TauCeti.IsRealCauchyRiemannOperator.zeroOneTransportEquivL_comp_sobolevSuccL` and
  `TauCeti.IsRealCauchyRiemannOperator.index_sobolevSuccL_sectionTransport`: the corresponding
  intertwining and index equality at every finite Sobolev order.
* `TauCeti.IsRealCauchyRiemannOperator.index_sobolevL_sectionTransport`: the realization of the
  transport has the index of the realization of `D`; it is Fredholm for `1 < p < ∞` by
  `TauCeti.IsRealCauchyRiemannOperator.isFredholm_sobolevL` applied to
  `TauCeti.IsRealCauchyRiemannOperator.transport_of_contMDiff`.
* `TauCeti.IsRealCauchyRiemannOperator.index_sobolevL_sectionTransport_of_atlas`: the same with the
  realization of the transport built on any finite bundle atlas of `W`, since the index does not
  depend on the atlas (`TauCeti.IsRealCauchyRiemannOperator.index_sobolevL_eq_of_atlas`).

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Appendix C.1, proof of Theorem C.1.10, step 1.
-/

public section

noncomputable section

open Bundle MeasureTheory Set
open scoped Manifold ENNReal ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure FiniteBundleAtlas

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℂ F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G] [IsScalarTower ℝ ℂ G]
  [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module ℝ (W x)] [∀ x, Module ℂ (W x)] [∀ x, IsScalarTower ℝ ℂ (W x)]
  [∀ x, TopologicalSpace (W x)] [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
  [FiberBundle G W] [VectorBundle ℂ G W]

local instance instVectorBundleRealTransportV : VectorBundle ℝ F V :=
  VectorBundle.restrictScalars ℝ ℂ F V

local instance instVectorBundleRealTransportW : VectorBundle ℝ G W :=
  VectorBundle.restrictScalars ℝ ℂ G W

/-! ### Sobolev `(0,1)`-forms -/

variable (μ : Measure ℂ) [μ.IsAddHaarMeasure] (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ)

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] in
/-- **Complex linear maps preserve Sobolev `(0,1)`-forms.** An element of `W^{k,p}` of `W`-valued
one-forms whose chart data are the readings of `L ∘ θ`, for fibrewise complex linear maps `L` and a
one-form `θ` which is a `(0,1)`-form almost everywhere in every chart, is a Sobolev
`(0,1)`-form. -/
theorem mem_zeroOneSobolevSections_of_comp {B : FiniteBundleAtlas ℂ M G W}
    {w : SobolevSection B.tangentHom μ p k} (L : ∀ x, V x →L[ℂ] W x)
    {θ : ∀ x, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
    (hw : ∀ i, B.tangentHom.sectionChartData.chartValueL μ p k i w
      =ᵐ[μ.restrict (B.tangentHom.image i)]
        B.tangentHom.coord i fun x ↦ ((L x).restrictScalars ℝ).comp (θ x))
    (hθ : ∀ i, ∀ᵐ y ∂μ.restrict (B.image i),
      (ofComplexManifold ℂ M).IsZeroOneForm (θ ((B.chart i).symm y))) :
    w ∈ zeroOneSobolevSections B μ p k :=
  (mem_zeroOneSobolevSections_iff_isZeroOneForm hw).2 fun i ↦
    (ae_image_tangentHom_iff B μ i).2 <| (hθ i).mono fun _ hy ↦ hy.restrictScalars_comp _

variable [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ)] [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, ℂ)]
  {Φ : ∀ x, V x ≃L[ℂ] W x}
  (hΦ : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F →L[ℝ] G)) ∞ fun x ↦
    TotalSpace.mk' (F →L[ℝ] G) (E := fun x ↦ V x →L[ℝ] W x) x
      ((Φ x).restrictScalars' ℝ : V x →L[ℝ] W x))
  (A : FiniteBundleAtlas ℂ M F V)
  (h : ∀ i, closure (A.dom i) ⊆ (trivializationAt G W (A.center i)).baseSet)

include hΦ in
/-- A complex linear smooth bundle isomorphism sends Sobolev `(0,1)`-forms to `(0,1)`-forms. -/
theorem tangentHomEquivL_mem_zeroOneSobolevSections {w : SobolevSection A.tangentHom μ p k}
    (hw : w ∈ zeroOneSobolevSections A μ p k) :
    SobolevSection.tangentHomEquivL A h μ p k hΦ w ∈
      zeroOneSobolevSections (A.ofBaseSet h) μ p k := by
  obtain ⟨θ, hθ⟩ := SobolevSection.exists_ae_eq_coord w
  have h01 := (mem_zeroOneSobolevSections_iff_isZeroOneForm hθ).1 hw
  refine mem_zeroOneSobolevSections_of_comp μ p k (fun x ↦ (Φ x : V x →L[ℂ] W x))
    (θ := θ) (fun i ↦ ?_) fun (i : Fin A.n) ↦ ?_
  · rw [SobolevSection.tangentHomEquivL_apply]
    simpa [ContinuousLinearEquiv.toContinuousLinearMap_restrictScalars'] using
      SobolevSection.chartValueL_tangentHomMapL_ae_coord (h := h) (hΦ := hΦ) hθ i
  · have := (ae_image_tangentHom_iff A μ i).1 (h01 i)
    rwa [← image_ofBaseSet (h := h)] at this

include hΦ in
/-- The inverse of a complex linear smooth bundle isomorphism sends Sobolev `(0,1)`-forms to
`(0,1)`-forms. -/
theorem tangentHomEquivL_symm_mem_zeroOneSobolevSections
    {w : SobolevSection (A.ofBaseSet h).tangentHom μ p k}
    (hw : w ∈ zeroOneSobolevSections (A.ofBaseSet h) μ p k) :
    (SobolevSection.tangentHomEquivL A h μ p k hΦ).symm w ∈ zeroOneSobolevSections A μ p k := by
  obtain ⟨θ, hθ⟩ := SobolevSection.exists_ae_eq_coord w
  have h01 := (mem_zeroOneSobolevSections_iff_isZeroOneForm hθ).1 hw
  refine mem_zeroOneSobolevSections_of_comp μ p k (fun x ↦ ((Φ x).symm : W x →L[ℂ] V x))
    (θ := θ) (fun i ↦ ?_) fun i ↦ ?_
  · simpa [ContinuousLinearEquiv.restrictScalars'_symm,
      ContinuousLinearEquiv.toContinuousLinearMap_restrictScalars'] using
      SobolevSection.chartValueL_tangentHomEquivL_symm_ae_coord (hΦ := hΦ) hθ i
  · have := (ae_image_tangentHom_iff (A.ofBaseSet h) μ i).1 (h01 i)
    rwa [image_ofBaseSet] at this

/-- **Bundle isomorphisms act on Sobolev `(0,1)`-forms.** The isomorphism of Banach spaces
`W^{k,p}(Λ^{0,1} ⊗ V) ≃ W^{k,p}(Λ^{0,1} ⊗ W)` induced by a smooth complex bundle isomorphism `Φ`,
sending a `(0,1)`-form `θ` to `Φ ∘ θ`. It is the restriction of
`TauCeti.SobolevSection.tangentHomEquivL`. -/
def zeroOneTransportEquivL :
    zeroOneSobolevSections A μ p k ≃L[ℝ] zeroOneSobolevSections (A.ofBaseSet h) μ p k :=
  .ofContinuousLinearMap
    ((((SobolevSection.tangentHomEquivL A h μ p k hΦ :
        SobolevSection A.tangentHom μ p k →L[ℝ]
          SobolevSection (A.ofBaseSet h).tangentHom μ p k)).comp
      (zeroOneSobolevSections A μ p k).subtypeL).codRestrict _ fun w ↦
        tangentHomEquivL_mem_zeroOneSobolevSections μ p k hΦ A h w.property)
    ((((SobolevSection.tangentHomEquivL A h μ p k hΦ).symm :
        SobolevSection (A.ofBaseSet h).tangentHom μ p k →L[ℝ]
          SobolevSection A.tangentHom μ p k).comp
      (zeroOneSobolevSections (A.ofBaseSet h) μ p k).subtypeL).codRestrict _ fun w ↦
        tangentHomEquivL_symm_mem_zeroOneSobolevSections μ p k hΦ A h w.property)
    (ContinuousLinearMap.ext fun _ ↦ Subtype.ext <|
      (SobolevSection.tangentHomEquivL A h μ p k hΦ).apply_symm_apply _)
    (ContinuousLinearMap.ext fun _ ↦ Subtype.ext <|
      (SobolevSection.tangentHomEquivL A h μ p k hΦ).symm_apply_apply _)

/-- The underlying one-form of the image of a `(0,1)`-form under `zeroOneTransportEquivL`. -/
@[simp]
theorem coe_zeroOneTransportEquivL_apply (w : zeroOneSobolevSections A μ p k) :
    (zeroOneTransportEquivL μ p k hΦ A h w : SobolevSection (A.ofBaseSet h).tangentHom μ p k) =
      SobolevSection.tangentHomEquivL A h μ p k hΦ w :=
  (rfl)

/-- The underlying one-form of the image of a `(0,1)`-form under the inverse of
`zeroOneTransportEquivL`. -/
@[simp]
theorem coe_zeroOneTransportEquivL_symm_apply
    (w : zeroOneSobolevSections (A.ofBaseSet h) μ p k) :
    ((zeroOneTransportEquivL μ p k hΦ A h).symm w : SobolevSection A.tangentHom μ p k) =
      (SobolevSection.tangentHomEquivL A h μ p k hΦ).symm w :=
  (rfl)

variable {μ p k hΦ A h} in
/-- The image under the inverse of `zeroOneTransportEquivL` of a `(0,1)`-form with one-form `θ`
has one-form `Φ⁻¹ ∘ θ`. -/
theorem chartValueL_zeroOneTransportEquivL_symm_ae_coord
    {w : zeroOneSobolevSections (A.ofBaseSet h) μ p k}
    {θ : ∀ x, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] W x}
    (hθ : ∀ i, (A.ofBaseSet h).tangentHom.sectionChartData.chartValueL μ p k i
      (w : SobolevSection (A.ofBaseSet h).tangentHom μ p k)
        =ᵐ[μ.restrict ((A.ofBaseSet h).tangentHom.image i)] (A.ofBaseSet h).tangentHom.coord i θ)
    (i : Fin A.n) :
    A.tangentHom.sectionChartData.chartValueL μ p k i
      ((zeroOneTransportEquivL μ p k hΦ A h).symm w : SobolevSection A.tangentHom μ p k)
        =ᵐ[μ.restrict (A.tangentHom.image i)]
          A.tangentHom.coord i fun x ↦
            (((Φ x).symm : W x →L[ℂ] V x).restrictScalars ℝ).comp (θ x) := by
  rw [coe_zeroOneTransportEquivL_symm_apply]
  simpa [ContinuousLinearEquiv.restrictScalars'_symm,
    ContinuousLinearEquiv.toContinuousLinearMap_restrictScalars'] using
    SobolevSection.chartValueL_tangentHomEquivL_symm_ae_coord (hΦ := hΦ) hθ i

/-! ### Complex linearity -/

/-- **Complex bundle isomorphisms are complex linear on Sobolev sections.** The isomorphism
`W^{k,p}(V) ≃ W^{k,p}(W)` induced by a smooth complex bundle isomorphism `Φ`
(`TauCeti.SobolevSection.bundleEquivL`) commutes with multiplication by `i`. -/
theorem SobolevSection.bundleEquivL_almostComplexStructure (w : SobolevSection A μ p k) :
    bundleEquivL A h μ p k hΦ (almostComplexStructure A μ p k w) =
      almostComplexStructure (A.ofBaseSet h) μ p k (bundleEquivL A h μ p k hΦ w) := by
  obtain ⟨s, hs⟩ := exists_ae_eq_coord w
  refine eq_of_ae_eq_coord (s := fun x ↦ Complex.I • Φ x (s x)) (fun i ↦ ?_) fun i ↦ ?_
  · rw [bundleEquivL_apply]
    simpa using chartValueL_bundleMapL_ae_coord (h := h) (hΦ := hΦ)
      (fun j ↦ chartValueL_complexStructureL_ae_coord (hs j)) i
  · rw [almostComplexStructure_apply, bundleEquivL_apply]
    simpa using chartValueL_complexStructureL_ae_coord
      (chartValueL_bundleMapL_ae_coord (h := h) (hΦ := hΦ) hs i)

variable [∀ x, ContinuousSMul ℂ (V x)] [∀ x, ContinuousSMul ℂ (W x)] in
/-- **Complex bundle isomorphisms are complex linear on Sobolev `(0,1)`-forms.** The isomorphism
`W^{k,p}(Λ^{0,1} ⊗ V) ≃ W^{k,p}(Λ^{0,1} ⊗ W)` induced by a smooth complex bundle isomorphism `Φ`
(`TauCeti.zeroOneTransportEquivL`) commutes with multiplication by `i`. -/
theorem zeroOneTransportEquivL_almostComplexStructure (w : zeroOneSobolevSections A μ p k) :
    zeroOneTransportEquivL μ p k hΦ A h
        (zeroOneSobolevSections.almostComplexStructure A μ p k w) =
      zeroOneSobolevSections.almostComplexStructure (A.ofBaseSet h) μ p k
        (zeroOneTransportEquivL μ p k hΦ A h w) := by
  obtain ⟨θ, hθ⟩ := SobolevSection.exists_ae_eq_coord (w : SobolevSection A.tangentHom μ p k)
  refine Subtype.ext (SobolevSection.eq_of_ae_eq_coord
    (s := Complex.I • fun x ↦ ((Φ x).restrictScalars' ℝ : V x →L[ℝ] W x).comp (θ x))
    (fun i ↦ ?_) fun i ↦ ?_)
  · rw [coe_zeroOneTransportEquivL_apply, SobolevSection.tangentHomEquivL_apply,
      zeroOneSobolevSections.almostComplexStructure_apply]
    refine (SobolevSection.chartValueL_tangentHomMapL_ae_coord (h := h) (hΦ := hΦ)
      (fun j ↦ zeroOneSobolevSections.chartValueL_complexStructureL_ae_coord (hθ j)) i).trans
      (Filter.EventuallyEq.of_eq (congrArg _ (funext fun x ↦ ?_)))
    ext v
    simp
  · rw [zeroOneSobolevSections.almostComplexStructure_apply]
    refine zeroOneSobolevSections.chartValueL_complexStructureL_ae_coord ?_
    rw [coe_zeroOneTransportEquivL_apply, SobolevSection.tangentHomEquivL_apply]
    exact SobolevSection.chartValueL_tangentHomMapL_ae_coord (h := h) (hΦ := hΦ) hθ i

/-! ### Invariance of the index -/

namespace IsRealCauchyRiemannOperator

variable [T2Space M] {D : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
  (hD : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ M) D)
  (hDs : ContMDiffCovariantDerivativeOn F ∞ D univ)

omit [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, ℂ)] in
/-- **The realization only sees `C¹` sections.** Two smooth real Cauchy–Riemann operators on `V`
which agree on `C¹` sections have the same realization `W^{1,p} → L^p`, for `1 ≤ p < ∞`: `C¹`
sections are dense in `W^{1,p}`, and on them the realization is the operator. -/
theorem sobolevL_congr {D' : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
    (hD' : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ M) D')
    (hD's : ContMDiffCovariantDerivativeOn F ∞ D' univ)
    (hDD' : ∀ s : Cₛ^1⟮𝓘(ℝ, ℂ); F, V⟯, D' s = D s) (hp : p ≠ ⊤) :
    hD'.sobolevL A hD's μ p = hD.sobolevL A hDs μ p := by
  refine ContinuousLinearMap.ext fun w ↦
    (SobolevSection.denseRange_ofContMDiffSection A μ p 1 hp).induction_on w
      (isClosed_eq (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _))
      fun s ↦ Subtype.ext (SobolevSection.eq_of_ae_eq_coord (s := D s)
        (fun (i : Fin A.n) ↦ ?_) fun (i : Fin A.n) ↦ ?_)
  all_goals
    have hμ : μ.restrict (A.image i : Set ℂ) = μ.restrict (A.tangentHom.image i : Set ℂ) :=
      congrArg (fun U : TopologicalSpace.Opens ℂ ↦ μ.restrict (U : Set ℂ))
        (A.image_tangentHom i).symm
  · have key := chartValueL_sobolevL_ofContMDiffSection_ae A hD' hD's μ p s i
    simp only [hμ, hDD' s] at key
    exact key
  · have key := chartValueL_sobolevL_ofContMDiffSection_ae A hD hDs μ p s i
    simp only [hμ] at key
    exact key

/-- A smooth bundle isomorphism intertwines the realizations of a real Cauchy–Riemann
operator and of its transport on `W^{k+1,p}` sections and `W^{k,p}` forms, for finite `p ≥ 1`.
The source and target atlases use the same base charts. -/
theorem zeroOneTransportEquivL_comp_sobolevSuccL (hp : p ≠ ⊤) :
    (zeroOneTransportEquivL μ p k hΦ A h :
        zeroOneSobolevSections A μ p k →L[ℝ] zeroOneSobolevSections (A.ofBaseSet h) μ p k).comp
      (hD.sobolevSuccL A hDs μ p k) =
    ((hD.transport_of_contMDiff hΦ).sobolevSuccL
      (A.ofBaseSet h) (hDs.sectionTransport_of_contMDiff hΦ) μ p k).comp
      (SobolevSection.bundleEquivL A h μ p (k + 1) hΦ :
        SobolevSection A μ p (k + 1) →L[ℝ] SobolevSection (A.ofBaseSet h) μ p (k + 1)) := by
  refine ContinuousLinearMap.ext fun w ↦
    (SobolevSection.denseRange_ofContMDiffSection A μ p (k + 1) hp).induction_on w
      (isClosed_eq (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _))
      fun s ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    SobolevSection.coe_bundleEquivL, SobolevSection.bundleMapL_ofContMDiffSection]
  -- Both sides represent the same `(0,1)`-form `Φ ∘ D s`.
  have hDs' : sectionTransport Φ D (fun x ↦ ((Φ x).restrictScalars' ℝ : V x →L[ℝ] W x) (s x)) =
      fun x ↦ ((Φ x).restrictScalars' ℝ : V x →L[ℝ] W x).comp (D s x) := by
    funext x
    simp only [sectionTransport_apply, ContinuousLinearEquiv.toContinuousLinearMap_restrictScalars',
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply]
  refine Subtype.ext (SobolevSection.eq_of_ae_eq_coord
    (s := fun x ↦ ((Φ x).restrictScalars' ℝ : V x →L[ℝ] W x).comp (D s x))
    (fun (i : Fin A.n) ↦ ?_) fun (i : Fin A.n) ↦ ?_)
  · rw [ContinuousLinearEquiv.coe_coe, coe_zeroOneTransportEquivL_apply,
      SobolevSection.tangentHomEquivL_apply]
    refine SobolevSection.chartValueL_tangentHomMapL_ae_coord (fun (i : Fin A.n) ↦ ?_) i
    rw [image_tangentHom]
    exact chartValueL_sobolevSuccL_ofContMDiffSection_ae A hD hDs μ p k s i
  · have key := chartValueL_sobolevSuccL_ofContMDiffSection_ae (A.ofBaseSet h)
      (hD.transport_of_contMDiff hΦ)
      (hDs.sectionTransport_of_contMDiff hΦ) μ p k
      ⟨fun x ↦ ((Φ x).restrictScalars' ℝ : V x →L[ℝ] W x) (s x),
        ContMDiff.clm_bundle_apply (hΦ.of_le (by exact_mod_cast le_top)) s.contMDiff⟩ i
    have hμ : μ.restrict ((A.ofBaseSet h).image i : Set ℂ) =
        μ.restrict ((A.ofBaseSet h).tangentHom.image i : Set ℂ) :=
      congrArg (fun U : TopologicalSpace.Opens ℂ ↦ μ.restrict (U : Set ℂ))
        ((A.ofBaseSet h).image_tangentHom i).symm
    simp only [hμ, ContMDiffSection.coeFn_mk, hDs'] at key
    exact key

/-- At every finite Sobolev order over the same base charts and for finite `p ≥ 1`, the
realizations of a smooth operator and its transport along a smooth bundle isomorphism have the
same index. -/
theorem index_sobolevSuccL_sectionTransport (hp : p ≠ ⊤) :
    ((hD.transport_of_contMDiff hΦ).sobolevSuccL
      (A.ofBaseSet h) (hDs.sectionTransport_of_contMDiff hΦ) μ p k).index =
        (hD.sobolevSuccL A hDs μ p k).index := by
  have hindex := congrArg ContinuousLinearMap.index
    (zeroOneTransportEquivL_comp_sobolevSuccL μ p k hΦ A h hD hDs hp)
  rw [ContinuousLinearMap.index_equiv_comp, ContinuousLinearMap.index_comp_equiv] at hindex
  exact hindex.symm

/-- **The isomorphisms induced by `Φ` intertwine the realizations.** For `1 ≤ p < ∞`, the
realization `W^{1,p}(W) → L^p(Λ^{0,1} ⊗ W)` of the transport of `D` along `Φ`, composed with the
isomorphism `W^{1,p}(V) ≃ W^{1,p}(W)`, is the realization of `D` followed by the isomorphism
`L^p(Λ^{0,1} ⊗ V) ≃ L^p(Λ^{0,1} ⊗ W)`. -/
theorem zeroOneTransportEquivL_comp_sobolevL (hp : p ≠ ⊤) :
    (zeroOneTransportEquivL μ p 0 hΦ A h :
        zeroOneSobolevSections A μ p 0 →L[ℝ] zeroOneSobolevSections (A.ofBaseSet h) μ p 0).comp
      (hD.sobolevL A hDs μ p) =
    ((hD.transport_of_contMDiff hΦ).sobolevL
      (A.ofBaseSet h) (hDs.sectionTransport_of_contMDiff hΦ)
        μ p).comp
      (SobolevSection.bundleEquivL A h μ p 1 hΦ :
        SobolevSection A μ p 1 →L[ℝ] SobolevSection (A.ofBaseSet h) μ p 1) := by
  simpa only [sobolevSuccL_zero] using
    zeroOneTransportEquivL_comp_sobolevSuccL μ p 0 hΦ A h hD hDs hp

/-- **The index is invariant under bundle isomorphisms** (McDuff–Salamon, proof of Theorem C.1.10,
step 1). On a closed surface, the realizations `W^{1,p} → L^p` of a smooth real Cauchy–Riemann
operator `D` on `V` and of its transport `σ ↦ Φ ∘ D (Φ⁻¹ σ)` along a smooth bundle isomorphism
`Φ : V ≃ W` have the same index, for every finite `p ≥ 1` (they are Fredholm for `p > 1`). -/
theorem index_sobolevL_sectionTransport (hp_top : p ≠ ⊤) :
    ((hD.transport_of_contMDiff hΦ).sobolevL
      (A.ofBaseSet h) (hDs.sectionTransport_of_contMDiff hΦ)
        μ p).index = (hD.sobolevL A hDs μ p).index := by
  simpa only [sobolevSuccL_zero] using
    index_sobolevSuccL_sectionTransport μ p 0 hΦ A h hD hDs hp_top

/-- **The index is invariant under bundle isomorphisms, for any atlases.** On a closed surface, the
realization `W^{1,p} → L^p` of a smooth real Cauchy–Riemann operator `D` on `V`, built on a finite
bundle atlas `A` of `V`, and that of its transport along a smooth bundle isomorphism `Φ : V ≃ W`,
built on any finite bundle atlas `B` of `W`, have the same index, for every finite `p ≥ 1`. -/
theorem index_sobolevL_sectionTransport_of_atlas (B : FiniteBundleAtlas ℂ M G W)
    (hp_top : p ≠ ⊤) :
    ((hD.transport_of_contMDiff hΦ).sobolevL B (hDs.sectionTransport_of_contMDiff hΦ)
        μ p).index = (hD.sobolevL A hDs μ p).index := by
  have := A.compactSpace
  obtain ⟨A₀, h₀⟩ := FiniteBundleAtlas.exists_closure_dom_subset_baseSet G W (E := ℂ) (F := F)
    (V := V)
  rw [(hD.transport_of_contMDiff hΦ).index_sobolevL_eq_of_atlas (A₀.ofBaseSet h₀) B _ μ hp_top,
    index_sobolevL_sectionTransport μ p hΦ A₀ h₀ hD hDs hp_top,
    hD.index_sobolevL_eq_of_atlas A A₀ hDs μ hp_top]

end IsRealCauchyRiemannOperator

end TauCeti
