/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.DeterminantLine.Regularity
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Smooth
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Atlas
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Complex
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Exponent

/-!
# The canonical orientation of a real Cauchy–Riemann operator on a closed surface

Let `M` be a complex curve without boundary and `V → M` a complex vector bundle with
finite-dimensional model fibre `F` and a finite bundle atlas `A` (so `M` is compact). A smooth real
Cauchy–Riemann operator `D` on `V` has a Fredholm realization
`D : W^{1,p}(M, V) → Lᵖ(M, Λ^{0,1} ⊗ V)`, `1 < p < ∞`
(`TauCeti.IsRealCauchyRiemannOperator.isFredholm_sobolevL`). This file orients its determinant line
`det (ker D) ⊗ (det (coker D))^*`, and so defines the determinant sign of `D`, for every bundle.
This is the sign with which a regular embedded curve enters a count of pseudoholomorphic curves,
read from its normal operator.

* **The canonical orientation.** The complex-linear part `D^ℂ = (D - i D i) / 2`
  (`TauCeti.sectionComplexLinearPart`) is a smooth real Cauchy–Riemann operator commuting with
  multiplication by `i`, so its realization is complex linear
  (`TauCeti.IsRealCauchyRiemannOperator.isComplexLinearMap_sobolevL`), and `D - D^ℂ` is a compact
  operator (`TauCeti.IsRealCauchyRiemannOperator.isCompactOperator_sobolevL_sub`). The canonical
  orientation (`TauCeti.IsRealCauchyRiemannOperator.canonicalDetLineOrientation`) is the complex
  orientation of `D^ℂ` transported along the segment of Fredholm operators `D^ℂ + t (D - D^ℂ)`,
  `0 ≤ t ≤ 1` (`TauCeti.IsComplexLinearMap.canonicalDetLineOrientation`). Its sign
  (`Module.Ray.detLineSign`) is the determinant sign of `D`: `1` or `-1` when `D` is bijective,
  according as the canonical orientation is or is not the orientation given by bijectivity, and
  `0` otherwise.
* **Any complex-linear reference.** The complex-linear part is only one choice: the complex
  orientation of any smooth complex-linear real Cauchy–Riemann operator `D₀` on `V`, transported
  along the segment from `D₀` to `D`, is the same orientation
  (`TauCeti.IsRealCauchyRiemannOperator.canonicalDetLineOrientation_eq`), by the independence of the
  canonical orientation from the reference
  (`TauCeti.IsComplexLinearMap.canonicalDetLineOrientation_congr`). In particular the canonical
  orientation of a complex-linear operator is its complex orientation
  (`TauCeti.IsRealCauchyRiemannOperator.canonicalDetLineOrientation_of_isComplexLinearOperator`), so
  its determinant sign is never `-1`
  (`TauCeti.IsRealCauchyRiemannOperator.detLineSign_canonicalDetLineOrientation_ne_neg_one`).
* **Invertible segments.** If every operator of the segment from a complex-linear reference `D₀` to
  `D` is bijective, the determinant sign of `D` is `1`, by
  `TauCeti.IsRealCauchyRiemannOperator.detLineSign_canonicalDetLineOrientation_of_forall_bijective`.
* **Independence of the atlas.** The changes of atlas of sections and of `(0,1)`-forms conjugate the
  realizations on two finite bundle atlases and commute with multiplication by `i`, so they carry
  the canonical orientation on one atlas to that on the other
  (`TauCeti.IsRealCauchyRiemannOperator.map_detLineCongr_canonicalDetLineOrientation_atlasEquiv`),
  and the determinant signs agree
  (`TauCeti.IsRealCauchyRiemannOperator.detLineSign_canonicalDetLineOrientation_eq_of_atlas`).
* **Independence of the exponent.** For `1 < p ≤ p' < ∞`, lowering the exponent identifies the
  kernels and the cokernels of the realizations at `p'` and at `p`, by elliptic regularity
  (`TauCeti.IsRealCauchyRiemannOperator.exists_ofExponentLEL_eq_of_sobolevL_eq`). Every operator of
  the segment from `D^ℂ` to `D` is the realization of a smooth real Cauchy–Riemann operator, so this
  identification carries the canonical orientation at `p'` to that at `p`
  (`TauCeti.IsRealCauchyRiemannOperator.map_detLineEquivOfRegularity_canonicalDetLineOrientation`),
  and the determinant sign does not depend on `p`
  (`TauCeti.IsRealCauchyRiemannOperator.detLineSign_canonicalDetLineOrientation_eq_of_exponent`).

So the determinant sign is an invariant of the smooth operator `D` alone.

## Main definitions

* `TauCeti.IsRealCauchyRiemannOperator.canonicalDetLineOrientation`: the complex orientation of the
  complex-linear part, transported along the segment to `D`.

## Main results

* `TauCeti.IsRealCauchyRiemannOperator.canonicalDetLineOrientation_eq`: the canonical orientation
  can be read from any smooth complex-linear reference.
* `TauCeti.IsRealCauchyRiemannOperator.canonicalDetLineOrientation_of_isComplexLinearOperator`: the
  canonical orientation of a complex-linear operator is its complex orientation.
* `TauCeti.IsRealCauchyRiemannOperator.detLineSign_canonicalDetLineOrientation_of_forall_bijective`:
  the determinant sign is `1` along an invertible segment from a complex-linear reference.
* `TauCeti.IsRealCauchyRiemannOperator.detLineSign_canonicalDetLineOrientation_eq_of_atlas`,
  `TauCeti.IsRealCauchyRiemannOperator.detLineSign_canonicalDetLineOrientation_eq_of_exponent`: the
  determinant sign depends neither on the atlas nor on the exponent.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 3.1 and Appendix A.2 (orientations of determinant lines through the complex-linear part),
  Exercise C.1.7 (the complex-linear part) and Theorem C.1.10 (regularity of kernel and cokernel).
* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  **44** (1996), 818–893 (the signs of the normal operators of embedded curves).
-/

public section

noncomputable section

open Bundle MeasureTheory Set
open scoped Manifold ENNReal ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, ContinuousSMul ℂ (V x)] [FiberBundle F V] [VectorBundle ℂ F V]

local instance instVectorBundleRealCauchyRiemannOrientation : VectorBundle ℝ F V :=
  VectorBundle.restrictScalars ℝ ℂ F V

variable [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ)] (A : FiniteBundleAtlas ℂ M F V)
  {D : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
  (hD : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ M) D)
  (hDs : ContMDiffCovariantDerivativeOn F ∞ D univ)
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

namespace IsRealCauchyRiemannOperator

/-! ### The complex-linear part as a reference -/

/-- The realization `W^{1,p} → Lᵖ` of the complex-linear part `D^ℂ` of `D`, the complex-linear
reference of the canonical orientation. -/
abbrev complexLinearPartSobolevL (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    SobolevSection A volume p 1 →L[ℝ] zeroOneSobolevSections A volume p 0 :=
  hD.isRealCauchyRiemannOperator_sectionComplexLinearPart.sobolevL A
    (contMDiffCovariantDerivativeOn_sectionComplexLinearPart (by simp) hDs) volume p

variable (p) in
/-- The realization of the complex-linear part commutes with multiplication by `i`. -/
theorem isComplexLinearMap_complexLinearPartSobolevL :
    IsComplexLinearMap (SobolevSection.almostComplexStructure A volume p 1)
      (zeroOneSobolevSections.almostComplexStructure A volume p 0)
      (hD.complexLinearPartSobolevL A hDs p :
        SobolevSection A volume p 1 →ₗ[ℝ] zeroOneSobolevSections A volume p 0) :=
  isComplexLinearMap_sobolevL A volume p _ _ hD.isComplexLinearOperator_sectionComplexLinearPart

/-- The realization of the complex-linear part is Fredholm, `1 < p < ∞`. -/
theorem isFredholm_complexLinearPartSobolevL (hp : 1 < p) (hp_top : p ≠ ⊤) :
    (hD.complexLinearPartSobolevL A hDs p).IsFredholm :=
  isFredholm_sobolevL A _ _ hp hp_top

/-- The realization of `D` differs from that of its complex-linear part by a compact operator,
`1 ≤ p < ∞`. -/
theorem isCompactOperator_sobolevL_sub_complexLinearPartSobolevL (hp_top : p ≠ ⊤) :
    IsCompactOperator ⇑(hD.sobolevL A hDs volume p - hD.complexLinearPartSobolevL A hDs p) :=
  isCompactOperator_sobolevL_sub A _ _ hD hDs volume hp_top

/-! ### The canonical orientation -/

/-- The **canonical orientation** of the determinant line of the realization
`D : W^{1,p} → Lᵖ` of a smooth real Cauchy–Riemann operator, `1 < p < ∞`: the complex
orientation of the realization of the complex-linear part `D^ℂ = (D - i D i) / 2`, transported
along the segment of Fredholm operators `D^ℂ + t (D - D^ℂ)`, `0 ≤ t ≤ 1`
(`TauCeti.IsComplexLinearMap.canonicalDetLineOrientation`). Its sign (`Module.Ray.detLineSign`) is
the determinant sign of `D`. -/
def canonicalDetLineOrientation (hp : 1 < p) (hp_top : p ≠ ⊤) :
    Module.Ray ℝ (hD.sobolevL A hDs volume p :
      SobolevSection A volume p 1 →ₗ[ℝ] zeroOneSobolevSections A volume p 0).detLine :=
  (hD.isComplexLinearMap_complexLinearPartSobolevL A hDs p).canonicalDetLineOrientation
    (hD.isFredholm_complexLinearPartSobolevL A hDs (p := p) hp hp_top)
    (hD.isCompactOperator_sobolevL_sub_complexLinearPartSobolevL A hDs (p := p) hp_top)

/-- The canonical orientation of `D` is the canonical orientation of its realization as a compact
perturbation of the complex-linear realization of `D^ℂ`. -/
theorem canonicalDetLineOrientation_def (hp : 1 < p) (hp_top : p ≠ ⊤) :
    hD.canonicalDetLineOrientation A hDs hp hp_top =
      (hD.isComplexLinearMap_complexLinearPartSobolevL A hDs p).canonicalDetLineOrientation
        (hD.isFredholm_complexLinearPartSobolevL A hDs (p := p) hp hp_top)
        (hD.isCompactOperator_sobolevL_sub_complexLinearPartSobolevL A hDs (p := p) hp_top) :=
  (rfl)

/-- **The canonical orientation from any complex-linear reference.** Let `D₀` be a smooth real
Cauchy–Riemann operator on `V` commuting with multiplication by `i`. The complex orientation of its
realization, transported along the segment of Fredholm operators from it to the realization of
`D`, is the canonical orientation of `D`: the canonical orientation does not depend on the
complex-linear reference (`TauCeti.IsComplexLinearMap.canonicalDetLineOrientation_congr`). -/
theorem canonicalDetLineOrientation_eq
    {D₀ : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
    (hD₀ : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ M) D₀)
    (hD₀s : ContMDiffCovariantDerivativeOn F ∞ D₀ univ) (hD₀c : IsComplexLinearOperator F D₀)
    (hp : 1 < p) (hp_top : p ≠ ⊤) :
    hD.canonicalDetLineOrientation A hDs hp hp_top =
      (isComplexLinearMap_sobolevL A volume p hD₀ hD₀s hD₀c).canonicalDetLineOrientation
        (isFredholm_sobolevL A hD₀ hD₀s hp hp_top)
        (isCompactOperator_sobolevL_sub A hD₀ hD₀s hD hDs volume hp_top) :=
  (hD.canonicalDetLineOrientation_def A hDs hp hp_top).trans <|
    IsComplexLinearMap.canonicalDetLineOrientation_congr
    (SobolevSection.continuous_almostComplexStructure (A := A) (μ := volume) (p := p) (k := 1))
    _ _ _ _ _ _

/-- **The canonical orientation of a complex-linear operator** is the complex orientation of its
realization (`TauCeti.IsComplexLinearMap.complexDetLineOrientation`). -/
theorem canonicalDetLineOrientation_of_isComplexLinearOperator
    (hDc : IsComplexLinearOperator F D) (hp : 1 < p) (hp_top : p ≠ ⊤) :
    haveI hF := isFredholm_sobolevL A hD hDs hp hp_top
    haveI := hF.finite_ker
    haveI := hF.finite_coker
    hD.canonicalDetLineOrientation A hDs hp hp_top =
      (isComplexLinearMap_sobolevL A volume p hD hDs hDc).complexDetLineOrientation := by
  have hF := isFredholm_sobolevL A hD hDs hp hp_top
  have := hF.finite_ker
  have := hF.finite_coker
  rw [hD.canonicalDetLineOrientation_eq A hDs hD hDs hDc hp hp_top]
  exact IsComplexLinearMap.canonicalDetLineOrientation_self _ _ _

/-- **The determinant sign along an invertible segment.** Let `D₀` be a smooth complex-linear real
Cauchy–Riemann operator on `V`. If every operator `D₀ + t (D - D₀)`, `0 ≤ t ≤ 1`, of the segment
between the realizations is bijective, the determinant sign of `D` is `1`. -/
theorem detLineSign_canonicalDetLineOrientation_of_forall_bijective
    {D₀ : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
    (hD₀ : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ M) D₀)
    (hD₀s : ContMDiffCovariantDerivativeOn F ∞ D₀ univ) (hD₀c : IsComplexLinearOperator F D₀)
    (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, Function.Bijective ⇑(hD₀.sobolevL A hD₀s volume p +
      t • (hD.sobolevL A hDs volume p - hD₀.sobolevL A hD₀s volume p))) :
    (hD.canonicalDetLineOrientation A hDs hp hp_top).detLineSign = 1 := by
  rw [hD.canonicalDetLineOrientation_eq A hDs hD₀ hD₀s hD₀c hp hp_top]
  exact IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_of_forall_bijective _ _ _ hb

/-- **A bijective complex-linear operator has determinant sign `1`.** -/
theorem detLineSign_canonicalDetLineOrientation_of_isComplexLinearOperator
    (hDc : IsComplexLinearOperator F D) (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hb : Function.Bijective ⇑(hD.sobolevL A hDs volume p)) :
    (hD.canonicalDetLineOrientation A hDs hp hp_top).detLineSign = 1 :=
  hD.detLineSign_canonicalDetLineOrientation_of_forall_bijective A hDs hD hDs hDc hp hp_top
    fun _ _ ↦ by simpa using hb

/-- **A complex-linear operator has no negative determinant sign.** Its canonical orientation is
its complex orientation, so its determinant sign is `1` when it is bijective and `0` otherwise. -/
theorem detLineSign_canonicalDetLineOrientation_ne_neg_one (hDc : IsComplexLinearOperator F D)
    (hp : 1 < p) (hp_top : p ≠ ⊤) :
    (hD.canonicalDetLineOrientation A hDs hp hp_top).detLineSign ≠ -1 := by
  by_cases hb : Function.Bijective ⇑(hD.sobolevL A hDs volume p)
  · rw [hD.detLineSign_canonicalDetLineOrientation_of_isComplexLinearOperator A hDs hDc hp hp_top
      hb]
    decide
  · rw [Module.Ray.detLineSign_of_not_bijective hb]
    decide

/-! ### Independence of the atlas -/

section Atlas

variable {A' : FiniteBundleAtlas ℂ M F V}

/-- **The canonical orientation does not depend on the atlas.** Let `A` and `A'` be two finite
bundle atlases of `V`. The changes of atlas (`TauCeti.SobolevSection.atlasEquiv`,
`TauCeti.zeroOneAtlasEquiv`) conjugate the realizations of `D` on `A` and on `A'`, and the induced
isomorphism of determinant lines (`LinearMap.detLineCongr`) carries the canonical orientation for
`A` to the canonical orientation for `A'`. The changes of atlas commute with multiplication by `i`
and conjugate the realizations of the complex-linear part as well, so this is the naturality of
the canonical orientation
(`TauCeti.IsComplexLinearMap.map_detLineCongr_canonicalDetLineOrientation`). -/
theorem map_detLineCongr_canonicalDetLineOrientation_atlasEquiv
    (h : SobolevSection.TransfersTo A A' volume p 1)
    (h' : SobolevSection.TransfersTo A' A volume p 1)
    (h₀ : SobolevSection.TransfersTo A.tangentHom A'.tangentHom volume p 0)
    (h₀' : SobolevSection.TransfersTo A'.tangentHom A.tangentHom volume p 0) (hp : 1 < p)
    (hp_top : p ≠ ⊤) :
    Module.Ray.map ((hD.sobolevL A hDs volume p :
        SobolevSection A volume p 1 →ₗ[ℝ] zeroOneSobolevSections A volume p 0).detLineCongr
        (SobolevSection.atlasEquiv h h').toLinearEquiv (zeroOneAtlasEquiv h₀ h₀').toLinearEquiv
        (LinearMap.ext (hD.sobolevL_atlasEquiv_apply hDs h h' h₀ h₀' hp_top)))
      (hD.canonicalDetLineOrientation A hDs hp hp_top) =
      hD.canonicalDetLineOrientation A' hDs hp hp_top := by
  have hDc := hD.isRealCauchyRiemannOperator_sectionComplexLinearPart
  have hDcs := contMDiffCovariantDerivativeOn_sectionComplexLinearPart (by simp) hDs
  refine (congrArg _ (hD.canonicalDetLineOrientation_def A hDs hp hp_top)).trans
    (.trans ?_ (hD.canonicalDetLineOrientation_def A' hDs hp hp_top).symm)
  exact IsComplexLinearMap.map_detLineCongr_canonicalDetLineOrientation
    (hD.isComplexLinearMap_complexLinearPartSobolevL A hDs p)
    (hD.isFredholm_complexLinearPartSobolevL A hDs hp hp_top)
    (hD.isCompactOperator_sobolevL_sub_complexLinearPartSobolevL A hDs hp_top)
    (hD.isComplexLinearMap_complexLinearPartSobolevL A' hDs p)
    (hD.isFredholm_complexLinearPartSobolevL A' hDs hp hp_top)
    (hD.isCompactOperator_sobolevL_sub_complexLinearPartSobolevL A' hDs hp_top)
    (SobolevSection.atlasEquiv h h') (zeroOneAtlasEquiv h₀ h₀')
    (fun w ↦ by
      rw [SobolevSection.atlasEquiv_apply, SobolevSection.atlasEquiv_apply]
      exact SobolevSection.changeAtlas_almostComplexStructure h w)
    (fun w ↦ by
      rw [zeroOneAtlasEquiv_apply, zeroOneAtlasEquiv_apply]
      exact zeroOneChangeAtlas_almostComplexStructure h₀ w)
    (ContinuousLinearMap.ext (hDc.sobolevL_atlasEquiv_apply hDcs h h' h₀ h₀' hp_top))
    (ContinuousLinearMap.ext (hD.sobolevL_atlasEquiv_apply hDs h h' h₀ h₀' hp_top))

variable (A') in
/-- **The determinant sign does not depend on the atlas.** The realizations of a smooth real
Cauchy–Riemann operator on any two finite bundle atlases have the same determinant sign,
`1 < p < ∞`. -/
theorem detLineSign_canonicalDetLineOrientation_eq_of_atlas (hp : 1 < p) (hp_top : p ≠ ⊤) :
    (hD.canonicalDetLineOrientation A' hDs hp hp_top).detLineSign =
      (hD.canonicalDetLineOrientation A hDs hp hp_top).detLineSign := by
  refine (congrArg Module.Ray.detLineSign
    (hD.map_detLineCongr_canonicalDetLineOrientation_atlasEquiv A hDs (A' := A')
      SobolevSection.transfersTo_of_contMDiffVectorBundle
      SobolevSection.transfersTo_of_contMDiffVectorBundle
      SobolevSection.transfersTo_of_contMDiffVectorBundle
      SobolevSection.transfersTo_of_contMDiffVectorBundle hp hp_top)).symm.trans ?_
  exact Module.Ray.detLineSign_map_detLineCongr _ _ _ _

end Atlas

/-! ### Independence of the exponent -/

section Exponent

/-- **The segment from the complex-linear part.** For real `t`, the operator
`D^ℂ + t (D - D^ℂ)` between the realizations of `D^ℂ` and `D` is the realization of the smooth real
Cauchy–Riemann operator `(1 - t) D^ℂ + t D`. -/
private theorem exists_sobolevL_eq_complexLinearPartSobolevL_add_smul (t : ℝ) :
    ∃ (D' : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x)
      (hD' : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ M) D')
      (hD's : ContMDiffCovariantDerivativeOn F ∞ D' univ),
      ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], hD'.sobolevL A hD's volume p =
        hD.complexLinearPartSobolevL A hDs p +
          t • (hD.sobolevL A hDs volume p - hD.complexLinearPartSobolevL A hDs p) := by
  have hDc := hD.isRealCauchyRiemannOperator_sectionComplexLinearPart
  have hDcs := contMDiffCovariantDerivativeOn_sectionComplexLinearPart (by simp) hDs
  -- The weight of `D^ℂ` is the constant function `1 - t`.
  refine ⟨_, hDc.affineCombination hD fun _ ↦ 1 - t,
    hDcs.affine_combination (f := fun _ ↦ 1 - t) contMDiffOn_const hDs, fun p _ ↦ ?_⟩
  refine hDc.sobolevL_eq_add_smul_sub A hDcs volume p hD hDs _ _ t fun σ ↦ funext fun x ↦ ?_
  simp only [Pi.add_apply, Pi.smul_apply, Pi.smul_apply', Pi.sub_apply, Pi.one_apply]
  module

/-- **Regularity along the segment.** For `1 < p ≤ p' < ∞` and every operator
`D^ℂ + t (D - D^ℂ)` of the segment at exponent `p`, a `W^{1,p}` section whose image lies in
`L^{p'}` is a `W^{1,p'}` section: the operator is the realization of a smooth real Cauchy–Riemann
operator (`TauCeti.IsRealCauchyRiemannOperator.exists_ofExponentLEL_eq_of_sobolevL_eq`). -/
private theorem exists_ofExponentLEL_eq_of_segment_eq {p' : ℝ≥0∞} [Fact (1 ≤ p')] (t : ℝ)
    (hp : 1 < p) (hp'_top : p' ≠ ⊤) (hpp' : p ≤ p') {u : SobolevSection A volume p 1}
    {y : zeroOneSobolevSections A volume p' 0}
    (h : (hD.complexLinearPartSobolevL A hDs p +
      t • (hD.sobolevL A hDs volume p - hD.complexLinearPartSobolevL A hDs p)) u =
        zeroOneOfExponentLEL A volume 0 hpp' y) :
    ∃ u' : SobolevSection A volume p' 1, A.sectionChartData.ofExponentLEL volume 1 hpp' u' = u := by
  obtain ⟨D', hD', hD's, hD'eq⟩ := exists_sobolevL_eq_complexLinearPartSobolevL_add_smul A hD hDs t
  rw [← hD'eq] at h
  exact exists_ofExponentLEL_eq_of_sobolevL_eq A hD' hD's hp hp'_top hpp' h

/-- **The canonical orientation does not depend on the exponent.** For `1 < p ≤ p' < ∞`, lowering
the exponent identifies the kernels and the cokernels of the realizations `W^{1,p'} → L^{p'}` and
`W^{1,p} → Lᵖ` of `D`, and so their determinant lines
(`ContinuousLinearMap.IsFredholm.detLineEquivOfRegularity`). This identification carries the
canonical orientation at `p'` to the canonical orientation at `p`. -/
theorem map_detLineEquivOfRegularity_canonicalDetLineOrientation {p' : ℝ≥0∞} [Fact (1 ≤ p')]
    (hp : 1 < p) (hp'_top : p' ≠ ⊤) (hpp' : p ≤ p') :
    Module.Ray.map ((isFredholm_sobolevL A hD hDs hp
        (ne_top_of_le_ne_top hp'_top hpp')).detLineEquivOfRegularity
        (i := (A.sectionChartData.ofExponentLEL volume 1 hpp' :
          SobolevSection A volume p' 1 →ₗ[ℝ] SobolevSection A volume p 1))
        (j := (zeroOneOfExponentLEL A volume 0 hpp' :
          zeroOneSobolevSections A volume p' 0 →ₗ[ℝ] zeroOneSobolevSections A volume p 0))
        (hD.sobolevL_ofExponentLEL A hDs volume hpp')
        (SectionChartData.ofExponentLEL_injective hpp')
        (zeroOneOfExponentLEL_injective (A := A) (μ := volume) (k := 0) hpp')
        (denseRange_zeroOneOfExponentLEL A volume 0 hpp')
        (fun _ _ ↦ exists_ofExponentLEL_eq_of_sobolevL_eq A hD hDs hp hp'_top hpp'))
      (hD.canonicalDetLineOrientation A hDs (hp.trans_le hpp') hp'_top) =
    hD.canonicalDetLineOrientation A hDs hp (ne_top_of_le_ne_top hp'_top hpp') := by
  have hDc := hD.isRealCauchyRiemannOperator_sectionComplexLinearPart
  have hDcs := contMDiffCovariantDerivativeOn_sectionComplexLinearPart (by simp) hDs
  -- Unfold both canonical orientations, keeping the proof terms of the statement, so that the
  -- two sides are matched syntactically.
  refine (congrArg _
    (hD.canonicalDetLineOrientation_def A hDs (hp.trans_le hpp') hp'_top)).trans
    (.trans (IsComplexLinearMap.map_detLineEquivOfRegularity_canonicalDetLineOrientation
    (hD.isComplexLinearMap_complexLinearPartSobolevL A hDs p)
    (hD.isFredholm_complexLinearPartSobolevL A hDs (p := p) hp (ne_top_of_le_ne_top hp'_top hpp'))
    (hD.isCompactOperator_sobolevL_sub_complexLinearPartSobolevL A hDs (p := p)
      (ne_top_of_le_ne_top hp'_top hpp'))
    (hD.isComplexLinearMap_complexLinearPartSobolevL A hDs p')
    (hD.isFredholm_complexLinearPartSobolevL A hDs (p := p') (hp.trans_le hpp') hp'_top)
    (hD.isCompactOperator_sobolevL_sub_complexLinearPartSobolevL A hDs (p := p') hp'_top)
    (isFredholm_sobolevL A hD hDs hp (ne_top_of_le_ne_top hp'_top hpp'))
    (hDc.sobolevL_ofExponentLEL A hDcs volume hpp') (hD.sobolevL_ofExponentLEL A hDs volume hpp')
    (SectionChartData.ofExponentLEL_injective hpp')
    (zeroOneOfExponentLEL_injective (A := A) (μ := volume) (k := 0) hpp')
    (denseRange_zeroOneOfExponentLEL A volume 0 hpp')
    (fun t _ _ _ h ↦ exists_ofExponentLEL_eq_of_segment_eq A hD hDs t hp hp'_top hpp' h)
    (fun u ↦ (congrArg (A.sectionChartData.ofExponentLEL volume 1 hpp')
      (SobolevSection.almostComplexStructure_apply u)).trans
      ((SobolevSection.ofExponentLEL_complexStructureL hpp' u).trans
        (SobolevSection.almostComplexStructure_apply _).symm))
    (fun y ↦ (congrArg (zeroOneOfExponentLEL A volume 0 hpp')
      (zeroOneSobolevSections.almostComplexStructure_apply y)).trans
      ((zeroOneSobolevSections.zeroOneOfExponentLEL_complexStructureL hpp' y).trans
        (zeroOneSobolevSections.almostComplexStructure_apply _).symm)))
    (hD.canonicalDetLineOrientation_def A hDs hp (ne_top_of_le_ne_top hp'_top hpp')).symm)

/-- **The determinant sign does not depend on the exponent.** For `1 < p, p' < ∞`, the
determinant signs of the realizations `W^{1,p} → Lᵖ` and `W^{1,p'} → L^{p'}` of a smooth real
Cauchy–Riemann operator, read against their canonical orientations, agree. -/
theorem detLineSign_canonicalDetLineOrientation_eq_of_exponent {p' : ℝ≥0∞} [Fact (1 ≤ p')]
    (hp : 1 < p) (hp_top : p ≠ ⊤) (hp' : 1 < p') (hp'_top : p' ≠ ⊤) :
    (hD.canonicalDetLineOrientation A hDs hp hp_top).detLineSign =
      (hD.canonicalDetLineOrientation A hDs hp' hp'_top).detLineSign := by
  -- Lowering the exponent identifies the two canonical orientations; the orientations in the
  -- statement differ from those of that identification only in the proofs of the bounds on the
  -- exponents.
  wlog hpp' : p ≤ p' generalizing p p'
  · exact (this hp' hp'_top hp hp_top (le_of_not_ge hpp')).symm
  have h₁ : hD.canonicalDetLineOrientation A hDs hp hp_top =
      hD.canonicalDetLineOrientation A hDs hp (ne_top_of_le_ne_top hp'_top hpp') := by
    rw [Subsingleton.elim hp_top (ne_top_of_le_ne_top hp'_top hpp')]
  have h₂ : hD.canonicalDetLineOrientation A hDs hp' hp'_top =
      hD.canonicalDetLineOrientation A hDs (hp.trans_le hpp') hp'_top := by
    rw [Subsingleton.elim hp' (hp.trans_le hpp')]
  exact (congrArg _ h₁).trans <| (congrArg Module.Ray.detLineSign
    (hD.map_detLineEquivOfRegularity_canonicalDetLineOrientation A hDs hp hp'_top hpp')).symm.trans
    ((ContinuousLinearMap.IsFredholm.detLineSign_map_detLineEquivOfRegularity _ _ _ _ _ _ _).trans
      (congrArg _ h₂).symm)

end Exponent

end IsRealCauchyRiemannOperator

end TauCeti
