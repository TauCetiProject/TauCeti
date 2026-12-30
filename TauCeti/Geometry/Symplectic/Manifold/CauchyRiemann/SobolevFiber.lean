/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.SmoothCokernel
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.SectionMap
public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.Operator

/-!
# Sobolev sections of the pullback tangent bundle, real and complex

Let `u : S → N` be a smooth map from a closed Riemann surface to a manifold with an almost complex
structure `J`. The pullback of the tangent bundle occurs in two forms: as the real vector bundle
`u^* TN`, whose Sobolev sections are the model space of a space of maps near `u`, and as the complex
vector bundle `u^*(TN, J)` (`TauCeti.SmoothAlmostComplexStructure.pullbackComplexStructure`), on
which the linearized operator `D_u` acts. The fibres are the same, but the model fibres and the
trivializations are different. This file identifies the Sobolev sections of the two bundles, and
the `L^p` one-forms with values in them, by isomorphisms of Banach spaces.

## Main definitions

* `TauCeti.SobolevSection.pullbackFiberEquivL`: the isomorphism
  `W^{1,p}(u^* TN) ≃ W^{1,p}(u^*(TN, J))`.
* `TauCeti.SobolevSection.pullbackFiberOneFormEquivL`: the isomorphism
  `L^p(Hom(TS, u^* TN)) ≃ L^p(Hom(TS, u^*(TN, J)))`.

## Main results

* `TauCeti.SobolevSection.Represents.pullbackFiberEquivL`,
  `TauCeti.SobolevSection.Represents.pullbackFiberOneFormEquivL`: both isomorphisms act on
  representatives by the identity of the fibres, and so do their inverses
  (`TauCeti.SobolevSection.Represents.pullbackFiberEquivL_symm`,
  `TauCeti.SobolevSection.Represents.pullbackFiberOneFormEquivL_symm`).
* `TauCeti.SobolevSection.pullbackFiberEquivL_ofExponentLEL`,
  `TauCeti.SobolevSection.pullbackFiberOneFormEquivL_ofExponentLEL`: both isomorphisms commute with
  lowering the exponent `p`.
* `TauCeti.SobolevSection.represents_sobolevL_pullbackFiberEquivL`: the action of `D_u` on elements
  represented by smooth sections.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 3.1.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Module Set TopologicalSpace
open scoped Manifold ContDiff ENNReal Topology TauCeti.ComplexManifold

namespace TauCeti

namespace SobolevSection

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S] [T2Space S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E' = 2 * finrank ℂ G)]
  (u : C^∞⟮𝓘(ℝ, ℂ), S; I', N⟯) (J : SmoothAlmostComplexStructure I' N)

/-- The pullback `u^* TN`, as a real vector bundle. -/
local notation "V" => ((ContinuousMap.mk u u.contMDiff.continuous : S → N) *ᵖ
  (TangentSpace I' : N → Type _))

/-- The complex structure `x ↦ J (u x)` on `u^* TN`. -/
local notation "Ju" => (SmoothAlmostComplexStructure.pullbackComplexStructure J u)

/-- `u^*(TN, J)` as a real vector bundle, by restriction of scalars. -/
local instance instVectorBundleRealSobolevFiber : VectorBundle ℝ G (Ju).Fiber :=
  VectorBundle.restrictScalars ℝ ℂ G (Ju).Fiber

variable
  (A : FiniteBundleAtlas ℂ S E' ((ContinuousMap.mk u u.contMDiff.continuous : S → N) *ᵖ
    (TangentSpace I' : N → Type _)))
  (B : FiniteBundleAtlas ℂ S G (J.pullbackComplexStructure u).Fiber)
  (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- The identity of the fibres sends sections of `u^* TN` to sections of `u^*(TN, J)`. -/
private def fiberSectionEquiv : (∀ x, V x) ≃ₗ[ℝ] ∀ x, (Ju).Fiber x :=
  LinearEquiv.piCongrRight fun x ↦ ((Ju).fiberEquiv x).symm.toLinearEquiv

/-- The identity of the fibres sends one-forms with values in `u^* TN` to one-forms with values in
`u^*(TN, J)`. -/
private def fiberOneFormEquiv : (∀ x, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x) ≃ₗ[ℝ]
    ∀ x, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] (Ju).Fiber x :=
  LinearEquiv.piCongrRight fun x ↦ ((ContinuousLinearEquiv.refl ℝ
    (TangentSpace 𝓘(ℝ, ℂ) x)).arrowCongr ((Ju).fiberEquiv x).symm).toLinearEquiv

omit [IsManifold 𝓘(ℂ) ∞ S] [T2Space S] in
private theorem isSmoothSectionMap_fiberSectionEquiv :
    IsSmoothSectionMap ℂ E' G (Diffeomorph.refl 𝓘(ℝ, ℂ) S ∞)
      (fiberSectionEquiv u J : (∀ x, V x) →ₗ[ℝ] ∀ x, (Ju).Fiber x) :=
  isSmoothSectionMap_piCongrRight ((Ju).contMDiff_hom_fiberEquiv_symm G
    fun x ↦ J.contMDiffAt_pullbackComplexStructure (u.contMDiff x))

omit [T2Space S] in
private theorem isSmoothSectionMap_fiberOneFormEquiv :
    IsSmoothSectionMap ℂ (ℂ →L[ℝ] E') (ℂ →L[ℝ] G) (Diffeomorph.refl 𝓘(ℝ, ℂ) S ∞)
      (fiberOneFormEquiv u J : (∀ x, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x) →ₗ[ℝ]
        ∀ x, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] (Ju).Fiber x) :=
  isSmoothSectionMap_piCongrRight_comp ((Ju).contMDiff_hom_fiberEquiv_symm G
    fun x ↦ J.contMDiffAt_pullbackComplexStructure (u.contMDiff x))

/-- The elements of `W^{1,p}(u^* TN)`, for the real bundle `u^* TN`, are the elements of
`W^{1,p}(u^*(TN, J))`, for the complex bundle `u^*(TN, J)`: the isomorphism of Banach spaces induced
by the identity of the fibres. -/
def pullbackFiberEquivL : SobolevSection A volume p 1 ≃L[ℝ] SobolevSection B volume p 1 :=
  have : ContMDiffVectorBundle ∞ E' V 𝓘(ℝ, ℂ) := Bundle.Pullback.contMDiffVectorBundle u.contMDiff
  sectionMapEquivL B A (isSmoothSectionMap_fiberSectionEquiv u J) volume p 1

/-- The `L^p` one-forms with values in the real bundle `u^* TN` are the `L^p` one-forms with values
in the complex bundle `u^*(TN, J)`: the isomorphism of Banach spaces induced by the identity of the
fibres. -/
def pullbackFiberOneFormEquivL :
    SobolevSection A.tangentHom volume p 0 ≃L[ℝ] SobolevSection B.tangentHom volume p 0 :=
  have : ContMDiffVectorBundle ∞ E' V 𝓘(ℝ, ℂ) := Bundle.Pullback.contMDiffVectorBundle u.contMDiff
  sectionMapEquivL B.tangentHom A.tangentHom (isSmoothSectionMap_fiberOneFormEquiv u J) volume p 0

variable {A B p}

/-- If `s` represents `w`, then `s`, read in the fibres of `u^*(TN, J)`, represents the image of
`w`. -/
theorem Represents.pullbackFiberEquivL {w : SobolevSection A volume p 1} {s : ∀ x, V x}
    (hs : w.Represents s) : (pullbackFiberEquivL u J A B p w).Represents
      fun x ↦ ((Ju).fiberEquiv x).symm (s x) := by
  have : ContMDiffVectorBundle ∞ E' V 𝓘(ℝ, ℂ) := Bundle.Pullback.contMDiffVectorBundle u.contMDiff
  rw [SobolevSection.pullbackFiberEquivL, sectionMapEquivL_apply]
  exact Represents.sectionMapL (hT := isSmoothSectionMap_fiberSectionEquiv u J) hs

/-- If `θ` represents `w`, then `θ`, with values read in the fibres of `u^*(TN, J)`, represents the
image of `w`. -/
theorem Represents.pullbackFiberOneFormEquivL {w : SobolevSection A.tangentHom volume p 0}
    {θ : ∀ x, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x} (hθ : w.Represents θ) :
    (pullbackFiberOneFormEquivL u J A B p w).Represents
      fun x ↦ (((Ju).fiberEquiv x).symm : V x →L[ℝ] (Ju).Fiber x).comp (θ x) := by
  have : ContMDiffVectorBundle ∞ E' V 𝓘(ℝ, ℂ) := Bundle.Pullback.contMDiffVectorBundle u.contMDiff
  rw [SobolevSection.pullbackFiberOneFormEquivL, sectionMapEquivL_apply]
  exact Represents.sectionMapL (hT := isSmoothSectionMap_fiberOneFormEquiv u J) hθ

/-- If `s` represents `w`, then `s`, read in the fibres of `u^* TN`, represents the image of `w`
under the inverse isomorphism. -/
theorem Represents.pullbackFiberEquivL_symm {w : SobolevSection B volume p 1}
    {s : ∀ x, (Ju).Fiber x} (hs : w.Represents s) :
    ((SobolevSection.pullbackFiberEquivL u J A B p).symm w).Represents
      fun x ↦ (Ju).fiberEquiv x (s x) := by
  have : ContMDiffVectorBundle ∞ E' V 𝓘(ℝ, ℂ) := Bundle.Pullback.contMDiffVectorBundle u.contMDiff
  have h := Represents.sectionMapEquivL_symm (B := A)
    (hT := isSmoothSectionMap_fiberSectionEquiv u J) hs
  rw [← SobolevSection.pullbackFiberEquivL] at h
  convert h using 1
  funext x
  simp [fiberSectionEquiv]

/-- If `θ` represents `w`, then `θ`, with values read in the fibres of `u^* TN`, represents the
image of `w` under the inverse isomorphism. -/
theorem Represents.pullbackFiberOneFormEquivL_symm {w : SobolevSection B.tangentHom volume p 0}
    {θ : ∀ x, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] (Ju).Fiber x} (hθ : w.Represents θ) :
    ((SobolevSection.pullbackFiberOneFormEquivL u J A B p).symm w).Represents
      fun x ↦ ((Ju).fiberEquiv x : (Ju).Fiber x →L[ℝ] V x).comp (θ x) := by
  have : ContMDiffVectorBundle ∞ E' V 𝓘(ℝ, ℂ) := Bundle.Pullback.contMDiffVectorBundle u.contMDiff
  have h := Represents.sectionMapEquivL_symm (B := A.tangentHom)
    (hT := isSmoothSectionMap_fiberOneFormEquiv u J) hθ
  rw [← SobolevSection.pullbackFiberOneFormEquivL] at h
  convert h using 1
  funext x
  ext v
  simp [fiberOneFormEquiv, ContinuousLinearEquiv.arrowCongr_apply]

/-- The identification of `W^{1,p}(u^* TN)` with `W^{1,p}(u^*(TN, J))` commutes with lowering the
exponent. -/
theorem pullbackFiberEquivL_ofExponentLEL {q : ℝ≥0∞} [Fact (1 ≤ q)] (hpq : p ≤ q)
    (w : SobolevSection A volume q 1) :
    pullbackFiberEquivL u J A B p (A.sectionChartData.ofExponentLEL volume 1 hpq w) =
      B.sectionChartData.ofExponentLEL volume 1 hpq (pullbackFiberEquivL u J A B q w) := by
  have hw := w.represents_representative
  exact eq_of_ae_eq_coord (Represents.pullbackFiberEquivL u J
      fun i ↦ (chartValueL_ofExponentLEL_ae_eq hpq w i).trans (hw i))
    fun i ↦ (chartValueL_ofExponentLEL_ae_eq hpq _ i).trans
      (Represents.pullbackFiberEquivL (B := B) u J hw i)

/-- The identification of the `L^p` one-forms with values in `u^* TN` with those with values in
`u^*(TN, J)` commutes with lowering the exponent. -/
theorem pullbackFiberOneFormEquivL_ofExponentLEL {q : ℝ≥0∞} [Fact (1 ≤ q)] (hpq : p ≤ q)
    (w : SobolevSection A.tangentHom volume q 0) :
    pullbackFiberOneFormEquivL u J A B p
        (A.tangentHom.sectionChartData.ofExponentLEL volume 0 hpq w) =
      B.tangentHom.sectionChartData.ofExponentLEL volume 0 hpq
        (pullbackFiberOneFormEquivL u J A B q w) := by
  have hw := w.represents_representative
  exact eq_of_ae_eq_coord (Represents.pullbackFiberOneFormEquivL u J
      fun i ↦ (chartValueL_ofExponentLEL_ae_eq hpq w i).trans (hw i))
    fun i ↦ (chartValueL_ofExponentLEL_ae_eq hpq _ i).trans
      (Represents.pullbackFiberOneFormEquivL (B := B) u J hw i)

variable [I'.Boundaryless]
  (hJ : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J u)

include hJ in
/-- On an element of `W^{1,p}(u^* TN)` represented by a smooth section `s`, the realization of the
linearized operator `D_u` is represented by `D_u s`. -/
theorem represents_sobolevL_pullbackFiberEquivL
    {w : SobolevSection A volume p 1} {s : ∀ x, V x}
    (hs : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E')) ∞ (fun y ↦ TotalSpace.mk' E' y (s y)))
    (hw : w.Represents s) :
    ((isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator u J G hJ).sobolevL B
        (contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator u J G hJ) volume p
        (pullbackFiberEquivL u J A B p w) : SobolevSection B.tangentHom volume p 0).Represents
      (linearizedCauchyRiemannOperator u J fun x ↦ ((Ju).fiberEquiv x).symm (s x)) := by
  let η : Cₛ^∞⟮𝓘(ℝ, ℂ); G, (Ju).Fiber⟯ := ⟨fun x ↦ ((Ju).fiberEquiv x).symm (s x),
    (Ju).contMDiff_section_fiberEquiv_symm G
      (fun x ↦ J.contMDiffAt_pullbackComplexStructure (u.contMDiff x)) hs⟩
  have hη : pullbackFiberEquivL u J A B p w =
      ofContMDiffSection B volume p 1 ⟨η, η.contMDiff.of_le (by simp)⟩ :=
    eq_of_ae_eq_coord (Represents.pullbackFiberEquivL u J hw)
      (chartValueL_ofContMDiffSection_ae B volume p 1 ⟨η, η.contMDiff.of_le (by simp)⟩)
  rw [hη, IsRealCauchyRiemannOperator.sobolevL_ofContMDiffSection,
    coe_smoothZeroOneSectionsToSobolev]
  intro i
  refine (chartValueL_ofContMDiffSection_ae B.tangentHom volume p 0 _ i).trans (.of_eq ?_)
  congr 1
  funext x
  exact IsRealCauchyRiemannOperator.smoothL_apply _ _ η x

end SobolevSection

end TauCeti
