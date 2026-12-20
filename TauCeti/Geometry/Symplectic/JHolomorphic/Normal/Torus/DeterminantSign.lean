/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.DeterminantLine.Regularity
public import TauCeti.Geometry.Manifold.ContMDiff.LineMap
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Atlas
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Exponent
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Orientation
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.ComplexReference
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.FrameChange
import Mathlib.Analysis.Calculus.Deriv.AffineMap

/-!
# The determinant sign of the normal operator of a torus

In Taubes's count of pseudoholomorphic curves, an embedded square-zero torus `C = ℂ ⧸ Λ` enters
with a label read from the determinant signs of its normal operator twisted by its four real sign
lines. In the phase frame of a sign character each twisted operator is an operator

`D σ = ∂bar σ + (ν σ + μ conj σ) dzbar`

on the trivial line over `C` (`TauCeti.torusCauchyRiemannOperator`), with Fredholm realization
`D : W^{1,p}(C, ℂ) → Lᵖ(C, Λ^{0,1})` (`TauCeti.torusCauchyRiemannSobolevL`), `1 < p < ∞`. This
file orients the determinant line `det (ker D) ⊗ (det (coker D))^*` of `D`, and so defines its
determinant sign.

* **The canonical orientation.** The operator `D₀ = ∂bar + ν`, with no `conj σ` term, is complex
  linear for multiplication by `i` on sections and on `(0,1)`-forms
  (`TauCeti.isComplexLinearMap_torusCauchyRiemannSobolevL`), and `D - D₀` is compact
  (`TauCeti.isCompactOperator_torusCauchyRiemannSobolevL_sub`). The canonical orientation of the
  determinant line of `D` (`TauCeti.torusCanonicalDetLineOrientation`) is the complex orientation
  of `D₀` transported along the segment of Fredholm operators `D₀ + t (D - D₀)`, `0 ≤ t ≤ 1`
  (`TauCeti.IsComplexLinearMap.canonicalDetLineOrientation`).
* **The determinant sign.** Its sign (`Module.Ray.detLineSign`) is the determinant sign of `D`:
  when `D` is bijective, `1` if the canonical orientation is the orientation given by
  bijectivity (`LinearMap.detLineEquivOfBijective`) and `-1` if it is the opposite one; when `D`
  is not bijective, `0`.
* **Invertible segments.** If every operator of the segment is bijective, the sign is `1`
  (`TauCeti.detLineSign_torusCanonicalDetLineOrientation_of_forall_bijective`). In particular a
  bijective complex-linear operator `∂bar + ν` has sign `1`
  (`TauCeti.detLineSign_torusCanonicalDetLineOrientation_zero`), and a complex-linear operator
  never has sign `-1` (`TauCeti.detLineSign_torusCanonicalDetLineOrientation_ne_neg_one`).
* **The orientation as a real Cauchy–Riemann operator.** The canonical orientation of a smooth
  real Cauchy–Riemann operator on any bundle
  (`TauCeti.IsRealCauchyRiemannOperator.canonicalDetLineOrientation`) is read from its
  complex-linear part, which for `D` is `∂bar + ν`, and does not depend on the complex-linear
  reference. So the canonical orientation of `D` defined here is its canonical orientation as a
  real Cauchy–Riemann operator (`TauCeti.map_detLineCongrOfEq_torusCanonicalDetLineOrientation`),
  and so is its determinant sign, by
  `TauCeti.detLineSign_torusCanonicalDetLineOrientation_eq_detLineSign_canonicalDetLineOrientation`.
  The signs along invertible segments and of complex-linear operators, and the independence of the
  sign from the exponent and from the atlas, are read off from the general results through this
  comparison. For `D = D₀` the canonical orientation is the complex orientation of `D₀`
  (`TauCeti.torusCanonicalDetLineOrientation_zero`).

* **Independence of the exponent.** For `1 < p ≤ p' < ∞`, lowering the exponent identifies the
  determinant lines of the realizations at `p'` and at `p`, by elliptic regularity, and carries
  the canonical orientation at `p'` to that at `p`
  (`TauCeti.IsRealCauchyRiemannOperator.map_detLineEquivOfRegularity_canonicalDetLineOrientation`).
  Hence the determinant sign does not depend on `p`
  (`TauCeti.detLineSign_torusCanonicalDetLineOrientation_eq_of_exponent`).

Taubes's label `(σ(C), i(C))` of a torus with nondegenerate twisted normal operators is read from
these signs: `σ(C)` is the sign of the untwisted operator, and `i(C)` the number of negative signs
among the three twisted ones (`TauCeti.twistIndex`).

* **Deformations.** Along a segment of normal operators, with coefficients `ν + t (ν' - ν)` and
  `μ + t (μ' - μ)`, the realizations form a segment of operators
  (`TauCeti.torusCauchyRiemannSobolevL_add_smul_sub`), and orientation transport along it carries
  canonical orientations to canonical orientations. So if every operator of the segment is
  bijective, its two ends have the same determinant sign
  (`TauCeti.detLineSign_torusCanonicalDetLineOrientation_eq_of_forall_bijective`): the sign can
  only change where the normal operator degenerates. Where the segment crosses the degenerate
  operators once, regularly, with a kernel of dimension `k`, the sign changes by `(-1) ^ k`
  (`TauCeti.detLineSign_torusCanonicalDetLineOrientation_eq_neg_one_pow_mul_of_crossing`).
* **Independence of the trivialization.** A change of trivialization by a smooth nowhere vanishing
  `e` turns `D` into the operator `D'` with coefficients `ν + ∂bar e / e` and `μ conj e / e`, with
  `D ∘ e = e ∘ D'` (`TauCeti.torusCauchyRiemannSobolevL_comp_torusFrameSobolevEquiv`).
  Multiplication by `e` commutes with multiplication by `i` and also conjugates the complex-linear
  references, so the induced isomorphism of determinant lines carries the canonical orientation of
  `D'` to that of `D` (`TauCeti.map_detLineCongr_torusCanonicalDetLineOrientation`), and the two
  determinant signs agree
  (`TauCeti.detLineSign_torusCanonicalDetLineOrientation_eq_of_frame`). In particular the phase
  frames of two lifts of a sign character give the same sign
  (`TauCeti.detLineSign_torusCanonicalDetLineOrientation_eq_of_signTwisted`), so the sign of the
  operator twisted by a sign character depends on the character alone. The sign is the same at
  every exponent `1 < p < ∞`.
* **Independence of the atlas.** The changes of atlas between two finite bundle atlases `A` and
  `A'` of the trivial line carry the canonical orientation for `A` to that for `A'`
  (`TauCeti.IsRealCauchyRiemannOperator.map_detLineCongr_canonicalDetLineOrientation_atlasEquiv`),
  and the two determinant signs agree
  (`TauCeti.detLineSign_torusCanonicalDetLineOrientation_eq_of_atlas`). So the sign is an invariant
  of the operator, not of the atlas used to build its Sobolev spaces.

## Main definitions

* `TauCeti.TorusDetLineRay`: the orientations of the determinant line of the realization.
* `TauCeti.torusCanonicalDetLineOrientation`: the complex orientation of `∂bar + ν` transported
  along the segment to `∂bar + ν + μ conj`.

## Main results

* `TauCeti.map_detLineCongrOfEq_torusCanonicalDetLineOrientation`,
  `TauCeti.detLineSign_torusCanonicalDetLineOrientation_eq_detLineSign_canonicalDetLineOrientation`:
  the canonical orientation and the determinant sign are those of the operator as a real
  Cauchy–Riemann operator.
* `TauCeti.detLineSign_torusCanonicalDetLineOrientation_of_forall_bijective`: the determinant sign
  is `1` along an invertible segment.
* `TauCeti.detLineSign_torusCanonicalDetLineOrientation_eq_of_forall_bijective`: the determinant
  sign is constant along a segment of nondegenerate normal operators.
* `TauCeti.detLineSign_torusCanonicalDetLineOrientation_eq_neg_one_pow_mul_of_crossing`: the
  determinant sign changes by `(-1) ^ k` across a regular crossing with a kernel of dimension `k`.
* `TauCeti.torusCanonicalDetLineOrientation_zero`: the canonical orientation of the
  complex-linear operator `∂bar + ν` is its complex orientation.
* `TauCeti.detLineSign_torusCanonicalDetLineOrientation_zero`: a nondegenerate complex-linear
  operator has determinant sign `1`.
* `TauCeti.map_detLineCongr_torusCanonicalDetLineOrientation`: a change of trivialization carries
  the canonical orientation to the canonical orientation.
* `TauCeti.detLineSign_torusCanonicalDetLineOrientation_eq_of_frame`,
  `TauCeti.detLineSign_torusCanonicalDetLineOrientation_eq_of_signTwisted`: the determinant sign
  does not depend on the trivialization, nor on the lift of a sign character.
* `TauCeti.detLineSign_torusCanonicalDetLineOrientation_eq_of_atlas`: the determinant sign does
  not depend on the finite bundle atlas.
* `TauCeti.detLineSign_torusCanonicalDetLineOrientation_eq_of_exponent`: the determinant sign does
  not depend on the exponent.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  **44** (1996), 818–893 (the determinant signs of the twisted normal operators of tori).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 3.1 and Appendix A.2 (orientations of determinant lines through the complex-linear part)
  and Theorem C.1.10 (regularity of kernel and cokernel).
-/

public section

noncomputable section

open Bundle Set MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace TauCeti

variable {Λ : AddSubgroup ℂ} [DiscreteTopology Λ]
  (A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) ℂ (Trivial (ℂ ⧸ Λ) ℂ))
  {ν μ : ℂ ⧸ Λ → ℂ} (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν) (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ)
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable (p) in
/-- The orientations (`Module.Ray`) of the determinant line of the realization
`D : W^{1,p} → Lᵖ` of the normal operator `∂bar + ν + μ conj` of a torus, the type of
`TauCeti.torusCanonicalDetLineOrientation`. The name keeps the type of that definition small: its
unfolding repeats the realization in a long tower of instances, which elaboration would otherwise
walk term by term whenever it unifies an application of the definition. -/
abbrev TorusDetLineRay : Type :=
  Module.Ray ℝ (torusCauchyRiemannSobolevL A hν hμ p :
    SobolevSection A volume p 1 →ₗ[ℝ] zeroOneSobolevSections A volume p 0).detLine

/-- The **canonical orientation** of the determinant line of the realization
`D : W^{1,p} → Lᵖ` of the normal operator `∂bar + ν + μ conj` of a torus, `1 < p < ∞`: the
complex orientation of the realization `D₀` of the complex-linear operator `∂bar + ν`
transported along the segment of Fredholm operators `D₀ + t (D - D₀)`, `0 ≤ t ≤ 1`
(`TauCeti.IsComplexLinearMap.canonicalDetLineOrientation`). Its sign
(`Module.Ray.detLineSign`) is the determinant sign of `D`. -/
def torusCanonicalDetLineOrientation (hp : 1 < p) (hp_top : p ≠ ⊤) :
    TorusDetLineRay A hν hμ p :=
  (isComplexLinearMap_torusCauchyRiemannSobolevL A hν p).canonicalDetLineOrientation
    (isFredholm_torusCauchyRiemannSobolevL A hν contMDiff_const p hp hp_top)
    (isCompactOperator_torusCauchyRiemannSobolevL_sub A hν p hμ hp_top)

/-- The canonical orientation of the normal operator of a torus is the canonical orientation of
its realization as a compact perturbation of the complex-linear realization of `∂bar + ν`. -/
theorem torusCanonicalDetLineOrientation_def (hp : 1 < p) (hp_top : p ≠ ⊤) :
    torusCanonicalDetLineOrientation A hν hμ hp hp_top =
      (isComplexLinearMap_torusCauchyRiemannSobolevL A hν p).canonicalDetLineOrientation
        (isFredholm_torusCauchyRiemannSobolevL A hν contMDiff_const p hp hp_top)
        (isCompactOperator_torusCauchyRiemannSobolevL_sub A hν p hμ hp_top) :=
  (rfl)

/-- **The canonical orientation read from `∂bar`.** The canonical orientation of the normal
operator `∂bar + ν + μ conj` of a torus, built from the complex-linear reference `∂bar + ν`, is
also the canonical orientation built from the reference `∂bar`: both references are complex linear
and differ from the operator by compact operators
(`TauCeti.IsComplexLinearMap.canonicalDetLineOrientation_congr`). -/
theorem torusCanonicalDetLineOrientation_eq_canonicalDetLineOrientation_zero (hp : 1 < p)
    (hp_top : p ≠ ⊤) :
    torusCanonicalDetLineOrientation A hν hμ hp hp_top =
      (isComplexLinearMap_torusCauchyRiemannSobolevL A (ν := fun _ ↦ 0) contMDiff_const
        p).canonicalDetLineOrientation
        (isFredholm_torusCauchyRiemannSobolevL A (ν := fun _ ↦ 0) (μ := fun _ ↦ 0) contMDiff_const
          contMDiff_const p hp hp_top)
        (isCompactOperator_torusCauchyRiemannSobolevL_sub_torusCauchyRiemannSobolevL A hν p hμ
          contMDiff_const contMDiff_const hp_top) := by
  rw [torusCanonicalDetLineOrientation_def]
  exact IsComplexLinearMap.canonicalDetLineOrientation_congr
    (J := SobolevSection.almostComplexStructure A volume p 1)
    (J' := zeroOneSobolevSections.almostComplexStructure A volume p 0)
    SobolevSection.continuous_almostComplexStructure
    (isComplexLinearMap_torusCauchyRiemannSobolevL A hν p)
    (isFredholm_torusCauchyRiemannSobolevL A hν contMDiff_const p hp hp_top)
    (isCompactOperator_torusCauchyRiemannSobolevL_sub A hν p hμ hp_top)
    (isComplexLinearMap_torusCauchyRiemannSobolevL A (ν := fun _ ↦ 0) contMDiff_const p)
    (isFredholm_torusCauchyRiemannSobolevL A (ν := fun _ ↦ 0) (μ := fun _ ↦ 0) contMDiff_const
      contMDiff_const p hp hp_top)
    (isCompactOperator_torusCauchyRiemannSobolevL_sub_torusCauchyRiemannSobolevL A hν p hμ
      contMDiff_const contMDiff_const hp_top)

variable {A hν hμ}

/-- **The canonical orientation of the normal operator of a torus is its canonical orientation as
a real Cauchy–Riemann operator.** The canonical orientation of `∂bar + ν + μ conj` defined here is
read from the complex-linear reference `∂bar + ν`; the canonical orientation of a smooth real
Cauchy–Riemann operator (`TauCeti.IsRealCauchyRiemannOperator.canonicalDetLineOrientation`) is read
from its complex-linear part, and it can be read from any smooth complex-linear reference
(`TauCeti.IsRealCauchyRiemannOperator.canonicalDetLineOrientation_eq`). The realizations of the
references, and of the operator, agree (`TauCeti.torusCauchyRiemannSobolevL_def`), and the
identification of their determinant lines (`LinearMap.detLineCongrOfEq`) carries the one canonical
orientation to the other. -/
theorem map_detLineCongrOfEq_torusCanonicalDetLineOrientation (hp : 1 < p) (hp_top : p ≠ ⊤) :
    Module.Ray.map (LinearMap.detLineCongrOfEq
        (congrArg ((↑) : (SobolevSection A volume p 1 →L[ℝ] zeroOneSobolevSections A volume p 0) →
          SobolevSection A volume p 1 →ₗ[ℝ] zeroOneSobolevSections A volume p 0)
          (torusCauchyRiemannSobolevL_def A hν hμ p)))
      (torusCanonicalDetLineOrientation A hν hμ hp hp_top) =
      (isRealCauchyRiemannOperator_torusCauchyRiemannOperator ν μ).canonicalDetLineOrientation A
        (contMDiffCovariantDerivativeOn_torusCauchyRiemannOperator le_rfl hν hμ) hp hp_top := by
  have hD₀ := isRealCauchyRiemannOperator_torusCauchyRiemannOperator (Λ := Λ) ν fun _ ↦ 0
  have hD₀s := contMDiffCovariantDerivativeOn_torusCauchyRiemannOperator le_rfl hν
    (contMDiff_const (c := (0 : ℂ)))
  have hD₀c := isComplexLinearOperator_torusCauchyRiemannOperator (Λ := Λ) ν
  rw [(isRealCauchyRiemannOperator_torusCauchyRiemannOperator ν μ).canonicalDetLineOrientation_eq A
      (contMDiffCovariantDerivativeOn_torusCauchyRiemannOperator le_rfl hν hμ) hD₀ hD₀s hD₀c hp
      hp_top,
    torusCanonicalDetLineOrientation_def, LinearMap.detLineCongrOfEq_eq_detLineCongr]
  -- This is the naturality of the canonical orientation along the identity isomorphisms, which
  -- intertwine the two realizations of the reference `∂bar + ν` and of the operator.
  refine Eq.trans ?_ (IsComplexLinearMap.map_detLineCongr_canonicalDetLineOrientation
    (isComplexLinearMap_torusCauchyRiemannSobolevL A hν p)
    (isFredholm_torusCauchyRiemannSobolevL A hν contMDiff_const p hp hp_top)
    (isCompactOperator_torusCauchyRiemannSobolevL_sub A hν p hμ hp_top)
    (IsRealCauchyRiemannOperator.isComplexLinearMap_sobolevL A volume p hD₀ hD₀s hD₀c)
    (IsRealCauchyRiemannOperator.isFredholm_sobolevL A hD₀ hD₀s hp hp_top)
    (IsRealCauchyRiemannOperator.isCompactOperator_sobolevL_sub A hD₀ hD₀s _ _ volume hp_top)
    (ContinuousLinearEquiv.refl ℝ _) (ContinuousLinearEquiv.refl ℝ _) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (by ext; simp [torusCauchyRiemannSobolevL_def])
    (by ext; simp [torusCauchyRiemannSobolevL_def]))
  have h₁ : (ContinuousLinearEquiv.refl ℝ (SobolevSection A volume p 1)).toLinearEquiv =
      LinearEquiv.refl ℝ _ := by ext; rfl
  have h₂ : (ContinuousLinearEquiv.refl ℝ (zeroOneSobolevSections A volume p 0)).toLinearEquiv =
      LinearEquiv.refl ℝ _ := by ext; rfl
  simp only [h₁, h₂]

/-- **The determinant sign of the normal operator of a torus is its determinant sign as a real
Cauchy–Riemann operator**, by
`TauCeti.map_detLineCongrOfEq_torusCanonicalDetLineOrientation`. -/
theorem detLineSign_torusCanonicalDetLineOrientation_eq_detLineSign_canonicalDetLineOrientation
    (hp : 1 < p) (hp_top : p ≠ ⊤) :
    (torusCanonicalDetLineOrientation A hν hμ hp hp_top).detLineSign =
      ((isRealCauchyRiemannOperator_torusCauchyRiemannOperator ν μ).canonicalDetLineOrientation A
        (contMDiffCovariantDerivativeOn_torusCauchyRiemannOperator le_rfl hν hμ) hp
        hp_top).detLineSign :=
  (Module.Ray.detLineSign_map_detLineCongrOfEq _ _).symm.trans
    (congrArg _ (map_detLineCongrOfEq_torusCanonicalDetLineOrientation hp hp_top))

variable (A hν) in
/-- **The canonical orientation of a complex-linear operator.** For `μ = 0` the normal operator is
the complex-linear operator `∂bar + ν`, and its canonical orientation is the complex orientation
of its realization (`TauCeti.IsComplexLinearMap.complexDetLineOrientation`). -/
theorem torusCanonicalDetLineOrientation_zero (hp : 1 < p) (hp_top : p ≠ ⊤) :
    haveI hF := isFredholm_torusCauchyRiemannSobolevL A hν (μ := fun _ ↦ 0) contMDiff_const p
      hp hp_top
    haveI := hF.finite_ker
    haveI := hF.finite_coker
    torusCanonicalDetLineOrientation A hν (μ := fun _ ↦ 0) contMDiff_const hp hp_top =
      (isComplexLinearMap_torusCauchyRiemannSobolevL A hν p).complexDetLineOrientation := by
  have hD₀ := isRealCauchyRiemannOperator_torusCauchyRiemannOperator (Λ := Λ) ν fun _ ↦ 0
  have hD₀s := contMDiffCovariantDerivativeOn_torusCauchyRiemannOperator le_rfl hν
    (contMDiff_const (c := (0 : ℂ)))
  have hD₀c := isComplexLinearOperator_torusCauchyRiemannOperator (Λ := Λ) ν
  have hF₀ := isFredholm_torusCauchyRiemannSobolevL A hν (μ := fun _ ↦ 0) contMDiff_const p hp
    hp_top
  have := hF₀.finite_ker
  have := hF₀.finite_coker
  have hF := IsRealCauchyRiemannOperator.isFredholm_sobolevL A hD₀ hD₀s hp hp_top
  have := hF.finite_ker
  have := hF.finite_coker
  -- Both sides are carried to the canonical and the complex orientations of the same operator
  -- written as a generic realization, and these agree.
  refine (Module.Ray.map (LinearMap.detLineCongrOfEq (congrArg ((↑) :
    (SobolevSection A volume p 1 →L[ℝ] zeroOneSobolevSections A volume p 0) →
      SobolevSection A volume p 1 →ₗ[ℝ] zeroOneSobolevSections A volume p 0)
    (torusCauchyRiemannSobolevL_def A hν contMDiff_const p)))).injective ?_
  rw [map_detLineCongrOfEq_torusCanonicalDetLineOrientation,
    IsRealCauchyRiemannOperator.canonicalDetLineOrientation_of_isComplexLinearOperator A hD₀ hD₀s
      hD₀c hp hp_top, LinearMap.detLineCongrOfEq_eq_detLineCongr,
    IsComplexLinearMap.map_detLineCongr_complexDetLineOrientation _ _ _
      (isComplexLinearMap_torusCauchyRiemannSobolevL A hν p)
      (IsRealCauchyRiemannOperator.isComplexLinearMap_sobolevL A volume p hD₀ hD₀s hD₀c)
      (fun _ ↦ rfl) (fun _ ↦ rfl)]

/-- **The determinant sign along an invertible segment.** Let `D₀` and `D` be the realizations of
`∂bar + ν` and `∂bar + ν + μ conj`. If every operator `D₀ + t (D - D₀)`, `0 ≤ t ≤ 1`, is
bijective, then the determinant sign of `D` is `1`: transport along invertible operators carries
the complex orientation of `D₀` to the orientation given by bijectivity. -/
theorem detLineSign_torusCanonicalDetLineOrientation_of_forall_bijective (hp : 1 < p)
    (hp_top : p ≠ ⊤)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1,
      Function.Bijective ⇑(torusCauchyRiemannSobolevL A hν (μ := fun _ ↦ 0) contMDiff_const p +
        t • (torusCauchyRiemannSobolevL A hν hμ p -
          torusCauchyRiemannSobolevL A hν (μ := fun _ ↦ 0) contMDiff_const p))) :
    (torusCanonicalDetLineOrientation A hν hμ hp hp_top).detLineSign = 1 := by
  rw [detLineSign_torusCanonicalDetLineOrientation_eq_detLineSign_canonicalDetLineOrientation]
  simp only [torusCauchyRiemannSobolevL_def] at hb
  exact IsRealCauchyRiemannOperator.detLineSign_canonicalDetLineOrientation_of_forall_bijective A _
    _ (isRealCauchyRiemannOperator_torusCauchyRiemannOperator ν fun _ ↦ 0)
    (contMDiffCovariantDerivativeOn_torusCauchyRiemannOperator le_rfl hν contMDiff_const)
    (isComplexLinearOperator_torusCauchyRiemannOperator ν) hp hp_top hb

/-- **A nondegenerate complex-linear operator has determinant sign `1`.** If the realization of
the complex-linear operator `∂bar + ν` is bijective, its determinant sign is `1`. -/
theorem detLineSign_torusCanonicalDetLineOrientation_zero (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hb : Function.Bijective
      ⇑(torusCauchyRiemannSobolevL A hν (μ := fun _ ↦ 0) contMDiff_const p)) :
    (torusCanonicalDetLineOrientation A hν (μ := fun _ ↦ 0) contMDiff_const hp hp_top).detLineSign =
      1 :=
  detLineSign_torusCanonicalDetLineOrientation_of_forall_bijective (A := A) (hν := hν)
    (μ := fun _ ↦ 0) (hμ := contMDiff_const) hp hp_top fun t _ ↦ by
    simpa using hb

/-! ### Independence of the trivialization -/

section Frame

open ComplexConjugate SmoothAlmostComplexStructure

/-- **The canonical orientation does not depend on the trivialization.** Let `e` be smooth and
nowhere vanishing, and let `ν' = ν + ∂bar e / e` and `μ' = μ conj e / e` be the coefficients of
the normal operator `D = ∂bar + ν + μ conj` in the trivialization changed by `e`, so that
`D ∘ e = e ∘ D'` (`TauCeti.torusCauchyRiemannSobolevL_comp_torusFrameSobolevEquiv`). Then the
induced isomorphism of determinant lines (`LinearMap.detLineCongr`) carries the canonical
orientation of `D'` to that of `D`. Multiplication by `e` commutes with multiplication by `i`
(`TauCeti.torusFrameSobolevEquiv_almostComplexStructure`,
`TauCeti.torusFrameZeroOneEquiv_almostComplexStructure`) and conjugates the complex-linear
references `∂bar + ν'` and `∂bar + ν` as well, so this is the naturality of the canonical
orientation (`TauCeti.IsComplexLinearMap.map_detLineCongr_canonicalDetLineOrientation`). -/
theorem map_detLineCongr_torusCanonicalDetLineOrientation
    {ν' μ' e : ℂ ⧸ Λ → ℂ}
    (hν's : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν') (hμ's : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ')
    (he : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e) (he₀ : ∀ x, e x ≠ 0)
    (hν' : ∀ x, ν' x = ν x + (ofComplexManifold ℂ (ℂ ⧸ Λ)).dbarFunction e x (1 : ℂ) / e x)
    (hμ' : ∀ x, μ' x = μ x * conj (e x) / e x) (hp : 1 < p) (hp_top : p ≠ ⊤) :
    Module.Ray.map ((torusCauchyRiemannSobolevL A hν's hμ's p :
        SobolevSection A volume p 1 →ₗ[ℝ] zeroOneSobolevSections A volume p 0).detLineCongr
        (torusFrameSobolevEquiv A p he he₀).toLinearEquiv
        (torusFrameZeroOneEquiv A p he he₀).toLinearEquiv
        (LinearMap.ext fun w ↦ torusCauchyRiemannSobolevL_torusFrameSobolevEquiv A hν hμ hν's
          hμ's he he₀ hν' hμ' hp_top w))
      (torusCanonicalDetLineOrientation A hν's hμ's hp hp_top) =
      torusCanonicalDetLineOrientation A hν hμ hp hp_top := by
  rw [torusCanonicalDetLineOrientation_def, torusCanonicalDetLineOrientation_def]
  exact IsComplexLinearMap.map_detLineCongr_canonicalDetLineOrientation
    (isComplexLinearMap_torusCauchyRiemannSobolevL A hν's p)
    (isFredholm_torusCauchyRiemannSobolevL A hν's contMDiff_const p hp hp_top)
    (isCompactOperator_torusCauchyRiemannSobolevL_sub A hν's p hμ's hp_top)
    (isComplexLinearMap_torusCauchyRiemannSobolevL A hν p)
    (isFredholm_torusCauchyRiemannSobolevL A hν contMDiff_const p hp hp_top)
    (isCompactOperator_torusCauchyRiemannSobolevL_sub A hν p hμ hp_top)
    (torusFrameSobolevEquiv A p he he₀) (torusFrameZeroOneEquiv A p he he₀)
    (torusFrameSobolevEquiv_almostComplexStructure he he₀)
    (torusFrameZeroOneEquiv_almostComplexStructure he he₀)
    (torusCauchyRiemannSobolevL_comp_torusFrameSobolevEquiv A hν contMDiff_const hν's
      contMDiff_const he he₀ hν' (fun x ↦ by rw [zero_mul, zero_div]) hp_top)
    (torusCauchyRiemannSobolevL_comp_torusFrameSobolevEquiv A hν hμ hν's hμ's he he₀ hν' hμ'
      hp_top)

/-- **The determinant sign does not depend on the trivialization.** The normal operators
`∂bar + ν + μ conj` and `∂bar + ν' + μ' conj` with `ν' = ν + ∂bar e / e` and `μ' = μ conj e / e`,
for a smooth nowhere vanishing `e`, have the same determinant sign. -/
theorem detLineSign_torusCanonicalDetLineOrientation_eq_of_frame
    {ν' μ' e : ℂ ⧸ Λ → ℂ}
    (hν's : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν') (hμ's : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ')
    (he : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e) (he₀ : ∀ x, e x ≠ 0)
    (hν' : ∀ x, ν' x = ν x + (ofComplexManifold ℂ (ℂ ⧸ Λ)).dbarFunction e x (1 : ℂ) / e x)
    (hμ' : ∀ x, μ' x = μ x * conj (e x) / e x) (hp : 1 < p) (hp_top : p ≠ ⊤) :
    (torusCanonicalDetLineOrientation A hν's hμ's hp hp_top).detLineSign =
      (torusCanonicalDetLineOrientation A hν hμ hp hp_top).detLineSign := by
  rw [← map_detLineCongr_torusCanonicalDetLineOrientation hν's hμ's he he₀ hν' hμ' hp hp_top,
    Module.Ray.detLineSign_map_detLineCongr]

open Complex
open scoped Real

/-- **The determinant sign of a twisted operator does not depend on the lift of its sign
character.** Let `c` and `c'` be real linear forms lifting the same sign character `χ` of `Λ`, and
let `ν, μ` and `ν', μ'` be the coefficients of `∂bar + ν₀ + μ₀ conj` in the phase frames `e_c` and
`e_c'` (`TauCeti.phaseKernelEquiv`): `ν = ν₀ + π i (c 1 + i c i)`, `μ = μ₀ e_(-2c)`,
`ν' = ν₀ + π i (c' 1 + i c' i)` and `μ' = μ₀ e_(-2c')` on `ℂ`. Then the two periodic operators
have the same determinant sign, since they differ by the change of trivialization by the periodic
phase `e_(c' - c)` (`TauCeti.torusLinearPhase`). So the determinant sign of the operator twisted by
`χ` is a function of `χ` alone. -/
theorem detLineSign_torusCanonicalDetLineOrientation_eq_of_signTwisted {ν' μ' : ℂ ⧸ Λ → ℂ}
    (hν's : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν') (hμ's : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ')
    {χ : Λ →+ ZMod 2} {c c' : ℂ →L[ℝ] ℝ}
    (hc : ∀ g, cexp (2 * π * I * c (Λ.subtype g)) = (((-1 : ℤˣ) ^ χ g : ℤˣ) : ℂ))
    (hc' : ∀ g, cexp (2 * π * I * c' (Λ.subtype g)) = (((-1 : ℤˣ) ^ χ g : ℤˣ) : ℂ))
    {ν₀ μ₀ : ℂ → ℂ} (hν₀ : ∀ z : ℂ, ν z = ν₀ z + π * I * (c 1 + I * c I))
    (hμ₀ : ∀ z : ℂ, μ z = μ₀ z * linearPhase (-2 • c) z)
    (hν₀' : ∀ z : ℂ, ν' z = ν₀ z + π * I * (c' 1 + I * c' I))
    (hμ₀' : ∀ z : ℂ, μ' z = μ₀ z * linearPhase (-2 • c') z) (hp : 1 < p) (hp_top : p ≠ ⊤) :
    (torusCanonicalDetLineOrientation A hν's hμ's hp hp_top).detLineSign =
      (torusCanonicalDetLineOrientation A hν hμ hp hp_top).detLineSign :=
  detLineSign_torusCanonicalDetLineOrientation_eq_of_frame hν's hμ's
    (contMDiff_torusLinearPhase (cexp_sub_eq_one_of_signTwisted hc hc'))
    (torusLinearPhase_ne_zero (cexp_sub_eq_one_of_signTwisted hc hc'))
    (eq_add_dbarFunction_torusLinearPhase_div hc hc' hν₀ hν₀')
    (eq_mul_conj_torusLinearPhase_div hc hc' hμ₀ hμ₀') hp hp_top

end Frame

/-! ### Independence of the atlas -/

section Atlas

variable {A' : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) ℂ (Trivial (ℂ ⧸ Λ) ℂ)}

variable (A A') in
/-- **The determinant sign does not depend on the atlas.** The realizations of the normal operator
`∂bar + ν + μ conj` of a torus on any two finite bundle atlases of the trivial line have the same
determinant sign, `1 < p < ∞`. -/
theorem detLineSign_torusCanonicalDetLineOrientation_eq_of_atlas (hp : 1 < p) (hp_top : p ≠ ⊤) :
    (torusCanonicalDetLineOrientation A' hν hμ hp hp_top).detLineSign =
      (torusCanonicalDetLineOrientation A hν hμ hp hp_top).detLineSign := by
  rw [detLineSign_torusCanonicalDetLineOrientation_eq_detLineSign_canonicalDetLineOrientation,
    detLineSign_torusCanonicalDetLineOrientation_eq_detLineSign_canonicalDetLineOrientation]
  exact IsRealCauchyRiemannOperator.detLineSign_canonicalDetLineOrientation_eq_of_atlas A _ _ A' hp
    hp_top

end Atlas

/-- The determinant sign of the canonical orientation depends only on the coefficients, not on the
proofs of their smoothness. -/
theorem detLineSign_torusCanonicalDetLineOrientation_congr {ν' μ' : ℂ ⧸ Λ → ℂ}
    (hν' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν') (hμ' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ')
    (hνν' : ν = ν') (hμμ' : μ = μ') (hp : 1 < p) (hp_top : p ≠ ⊤) :
    (torusCanonicalDetLineOrientation A hν hμ hp hp_top).detLineSign =
      (torusCanonicalDetLineOrientation A hν' hμ' hp hp_top).detLineSign := by
  subst hνν' hμμ'
  rfl

/-- **A complex-linear operator has no negative determinant sign.** If `μ = 0`, the normal
operator `∂bar + ν` is complex linear and its canonical orientation is its complex orientation, so
its determinant sign is `1` when it is bijective and `0` otherwise, never `-1`. -/
theorem detLineSign_torusCanonicalDetLineOrientation_ne_neg_one (h : ∀ x, μ x = 0) (hp : 1 < p)
    (hp_top : p ≠ ⊤) : (torusCanonicalDetLineOrientation A hν hμ hp hp_top).detLineSign ≠ -1 := by
  rw [detLineSign_torusCanonicalDetLineOrientation_congr hν contMDiff_const rfl (funext h) hp
    hp_top]
  rw [detLineSign_torusCanonicalDetLineOrientation_eq_detLineSign_canonicalDetLineOrientation]
  exact IsRealCauchyRiemannOperator.detLineSign_canonicalDetLineOrientation_ne_neg_one A _ _
    (isComplexLinearOperator_torusCauchyRiemannOperator ν) hp hp_top

variable (A hν hμ p) in
/-- The realizations along a segment of coefficients are the segment of operators from `D` to
`D'`. -/
private theorem torusCauchyRiemannSobolevL_add_mul_sub_eq_lineMap {ν' μ' : ℂ ⧸ Λ → ℂ}
    (hν' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν') (hμ' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ') (t : ℝ) :
    torusCauchyRiemannSobolevL A (hν.add_mul_sub hν' (t : ℂ)) (hμ.add_mul_sub hμ' (t : ℂ)) p =
      AffineMap.lineMap (k := ℝ) (torusCauchyRiemannSobolevL A hν hμ p)
        (torusCauchyRiemannSobolevL A hν' hμ' p) t := by
  rw [torusCauchyRiemannSobolevL_add_smul_sub A hν hμ p hν' hμ' t, AffineMap.lineMap_apply_module',
    add_comm]

variable (A hν hμ) in
/-- The determinant signs of the two ends of a segment of coefficients, read as the determinant
signs of the real Cauchy–Riemann operators at the ends of the segment. -/
private theorem detLineSign_torusCanonicalDetLineOrientation_ends {ν' μ' : ℂ ⧸ Λ → ℂ}
    (hν' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν') (hμ' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ') (hp : 1 < p)
    (hp_top : p ≠ ⊤) :
    (torusCanonicalDetLineOrientation A hν hμ hp hp_top).detLineSign =
        ((isRealCauchyRiemannOperator_torusCauchyRiemannOperator _ _).canonicalDetLineOrientation A
          (contMDiffCovariantDerivativeOn_torusCauchyRiemannOperator le_rfl
            (hν.add_mul_sub hν' ((0 : ℝ) : ℂ)) (hμ.add_mul_sub hμ' ((0 : ℝ) : ℂ))) hp
          hp_top).detLineSign ∧
      (torusCanonicalDetLineOrientation A hν' hμ' hp hp_top).detLineSign =
        ((isRealCauchyRiemannOperator_torusCauchyRiemannOperator _ _).canonicalDetLineOrientation A
          (contMDiffCovariantDerivativeOn_torusCauchyRiemannOperator le_rfl
            (hν.add_mul_sub hν' ((1 : ℝ) : ℂ)) (hμ.add_mul_sub hμ' ((1 : ℝ) : ℂ))) hp
          hp_top).detLineSign := by
  rw [detLineSign_torusCanonicalDetLineOrientation_congr (hν := hν) (hμ := hμ)
      (hν.add_mul_sub hν' ((0 : ℝ) : ℂ)) (hμ.add_mul_sub hμ' ((0 : ℝ) : ℂ))
      (funext fun x ↦ by simp) (funext fun x ↦ by simp) hp hp_top,
    detLineSign_torusCanonicalDetLineOrientation_congr (hν := hν') (hμ := hμ')
      (hν.add_mul_sub hν' ((1 : ℝ) : ℂ)) (hμ.add_mul_sub hμ' ((1 : ℝ) : ℂ))
      (funext fun x ↦ by simp) (funext fun x ↦ by simp) hp hp_top,
    detLineSign_torusCanonicalDetLineOrientation_eq_detLineSign_canonicalDetLineOrientation,
    detLineSign_torusCanonicalDetLineOrientation_eq_detLineSign_canonicalDetLineOrientation]
  exact ⟨rfl, rfl⟩

/-- **The determinant sign is constant along nondegenerate segments.** Let `D` and `D'` be the
realizations of the normal operators `∂bar + ν + μ conj` and `∂bar + ν' + μ' conj` of a torus,
`1 < p < ∞`. If every operator `D + t (D' - D)`, `0 ≤ t ≤ 1`, the realization of the normal
operator with coefficients `ν + t (ν' - ν)` and `μ + t (μ' - μ)`
(`TauCeti.torusCauchyRiemannSobolevL_add_smul_sub`), is bijective, then `D` and `D'` have the same
determinant sign (in the namespace `TauCeti.IsRealCauchyRiemannOperator`,
`detLineSign_canonicalDetLineOrientation_eq_of_forall_bijective`). So the determinant sign of a
torus can only change where its normal operator degenerates. -/
theorem detLineSign_torusCanonicalDetLineOrientation_eq_of_forall_bijective {ν' μ' : ℂ ⧸ Λ → ℂ}
    (hν' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν') (hμ' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ') (hp : 1 < p)
    (hp_top : p ≠ ⊤)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, Function.Bijective ⇑(torusCauchyRiemannSobolevL A hν hμ p +
      t • (torusCauchyRiemannSobolevL A hν' hμ' p - torusCauchyRiemannSobolevL A hν hμ p))) :
    (torusCanonicalDetLineOrientation A hν hμ hp hp_top).detLineSign =
      (torusCanonicalDetLineOrientation A hν' hμ' hp hp_top).detLineSign := by
  -- The segment of coefficients, whose realizations are the segment of operators.
  have hνt (t : ℝ) := hν.add_mul_sub hν' (t : ℂ)
  have hμt (t : ℝ) := hμ.add_mul_sub hμ' (t : ℂ)
  have hseg (t : ℝ) := torusCauchyRiemannSobolevL_add_smul_sub A hν hμ p hν' hμ' t (hνt t) (hμt t)
  have hc : ContinuousOn (fun t : ℝ ↦ torusCauchyRiemannSobolevL A (hνt t) (hμt t) p)
      (uIcc 0 1) :=
    AffineMap.lineMap_continuous.continuousOn.congr fun t _ ↦
      torusCauchyRiemannSobolevL_add_mul_sub_eq_lineMap A hν hμ p hν' hμ' t
  simp only [torusCauchyRiemannSobolevL_def] at hseg hb hc
  -- The ends of the segment are the two operators.
  rw [(detLineSign_torusCanonicalDetLineOrientation_ends A hν hμ hν' hμ' hp hp_top).1,
    (detLineSign_torusCanonicalDetLineOrientation_ends A hν hμ hν' hμ' hp hp_top).2]
  exact IsRealCauchyRiemannOperator.detLineSign_canonicalDetLineOrientation_eq_of_forall_bijective A
    (fun t ↦ isRealCauchyRiemannOperator_torusCauchyRiemannOperator _ _)
    (fun t ↦ contMDiffCovariantDerivativeOn_torusCauchyRiemannOperator le_rfl (hνt t) (hμt t)) hc
    (fun t ht ↦ by simpa only [hseg] using hb t (uIcc_of_le (zero_le_one (α := ℝ)) ▸ ht)) hp
    hp_top

open IsRealCauchyRiemannOperator in
/-- **The determinant sign across a regular crossing.** Let `D` and `D'` be the realizations of the
normal operators `∂bar + ν + μ conj` and `∂bar + ν' + μ' conj` of a torus, `1 < p < ∞`, and `D_t`
the realization of the normal operator with coefficients `ν + t (ν' - ν)` and `μ + t (μ' - μ)`, so
that
`D_t = D + t (D' - D)` (`TauCeti.torusCauchyRiemannSobolevL_add_smul_sub`). Suppose that `D_t` is
bijective for every `t ∈ [0, 1]` except one `t₀ ∈ (0, 1)`, where the segment crosses regularly: the
crossing map `ker D_(t₀) → Lᵖ ⧸ range D_(t₀)`, `v ↦ [(D' - D) v]`, is bijective. Then the
determinant signs of `D'` and `D` differ by `(-1) ^ k`, where `k = dim ker D_(t₀)` (in the
namespace `TauCeti.IsRealCauchyRiemannOperator`,
`detLineSign_canonicalDetLineOrientation_eq_neg_one_pow_mul_of_crossing`). -/
theorem detLineSign_torusCanonicalDetLineOrientation_eq_neg_one_pow_mul_of_crossing
    {ν' μ' : ℂ ⧸ Λ → ℂ} (hν' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν')
    (hμ' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ') (hp : 1 < p) (hp_top : p ≠ ⊤) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, t ≠ t₀ → Function.Bijective
      (torusCauchyRiemannSobolevL A (hν.add_mul_sub hν' (t : ℂ)) (hμ.add_mul_sub hμ' (t : ℂ)) p))
    (hΓ : Function.Bijective (ContinuousLinearMap.parameterToCoker
      (Λ := LinearMap.ker (torusCauchyRiemannSobolevL A (hν.add_mul_sub hν' (t₀ : ℂ))
        (hμ.add_mul_sub hμ' (t₀ : ℂ)) p :
          SobolevSection A volume p 1 →ₗ[ℝ] zeroOneSobolevSections A volume p 0))
      (torusCauchyRiemannSobolevL A (hν.add_mul_sub hν' (t₀ : ℂ)) (hμ.add_mul_sub hμ' (t₀ : ℂ)) p)
      ((torusCauchyRiemannSobolevL A hν' hμ' p - torusCauchyRiemannSobolevL A hν hμ p) ∘L
        (LinearMap.ker (torusCauchyRiemannSobolevL A (hν.add_mul_sub hν' (t₀ : ℂ))
          (hμ.add_mul_sub hμ' (t₀ : ℂ)) p :
            SobolevSection A volume p 1 →ₗ[ℝ] zeroOneSobolevSections A volume p 0)).subtypeL))) :
    (torusCanonicalDetLineOrientation A hν' hμ' hp hp_top).detLineSign =
      (-1) ^ Module.finrank ℝ (LinearMap.ker (torusCauchyRiemannSobolevL A
          (hν.add_mul_sub hν' (t₀ : ℂ)) (hμ.add_mul_sub hμ' (t₀ : ℂ)) p :
            SobolevSection A volume p 1 →ₗ[ℝ] zeroOneSobolevSections A volume p 0)) *
        (torusCanonicalDetLineOrientation A hν hμ hp hp_top).detLineSign := by
  -- The segment of coefficients, whose realizations are the segment of operators, with
  -- derivative `D' - D`.
  have hνt (t : ℝ) := hν.add_mul_sub hν' (t : ℂ)
  have hμt (t : ℝ) := hμ.add_mul_sub hμ' (t : ℂ)
  have hline := torusCauchyRiemannSobolevL_add_mul_sub_eq_lineMap A hν hμ p hν' hμ'
  have hc : ContinuousOn (fun t : ℝ ↦ torusCauchyRiemannSobolevL A (hνt t) (hμt t) p)
      (uIcc 0 1) :=
    AffineMap.lineMap_continuous.continuousOn.congr fun t _ ↦ hline t
  have hd : HasDerivAt (fun t : ℝ ↦ torusCauchyRiemannSobolevL A (hνt t) (hμt t) p)
      (torusCauchyRiemannSobolevL A hν' hμ' p - torusCauchyRiemannSobolevL A hν hμ p) t₀ :=
    (AffineMap.hasDerivAt_lineMap (𝕜 := ℝ)
      (E := SobolevSection A volume p 1 →L[ℝ] zeroOneSobolevSections A volume p 0)
      (a := torusCauchyRiemannSobolevL A hν hμ p) (b := torusCauchyRiemannSobolevL A hν' hμ' p)
      (x := t₀)).congr_of_eventuallyEq (Filter.Eventually.of_forall hline)
  -- The ends of the segment are the two operators.
  rw [(detLineSign_torusCanonicalDetLineOrientation_ends A hν hμ hν' hμ' hp hp_top).1,
    (detLineSign_torusCanonicalDetLineOrientation_ends A hν hμ hν' hμ' hp hp_top).2]
  -- Read the realizations as realizations of real Cauchy–Riemann operators.
  simp only [torusCauchyRiemannSobolevL_def] at hb hc hd
  rw [torusCauchyRiemannSobolevL_def (hν := hνt t₀) (hμ := hμt t₀)] at hΓ ⊢
  rw [torusCauchyRiemannSobolevL_def (hν := hν') (hμ := hμ'),
    torusCauchyRiemannSobolevL_def (hν := hν) (hμ := hμ)] at hΓ
  exact detLineSign_canonicalDetLineOrientation_eq_neg_one_pow_mul_of_crossing A
    (fun t ↦ isRealCauchyRiemannOperator_torusCauchyRiemannOperator _ _)
    (fun t ↦ contMDiffCovariantDerivativeOn_torusCauchyRiemannOperator le_rfl (hνt t) (hμt t))
    ht₀.1 ht₀.2 hc hd (fun t ht hne ↦ hb t (uIcc_of_le (zero_le_one (α := ℝ)) ▸ ht) hne) hΓ hp
    hp_top

/-! ### Independence of the exponent -/

section Exponent

/-- **The determinant sign does not depend on the exponent.** For `1 < p, p' < ∞`, the
determinant signs of the realizations `W^{1,p} → Lᵖ` and `W^{1,p'} → L^{p'}` of the normal
operator `∂bar + ν + μ conj` of a torus, read against their canonical orientations, agree. -/
theorem detLineSign_torusCanonicalDetLineOrientation_eq_of_exponent {p' : ℝ≥0∞} [Fact (1 ≤ p')]
    (hp : 1 < p) (hp_top : p ≠ ⊤) (hp' : 1 < p') (hp'_top : p' ≠ ⊤) :
    (torusCanonicalDetLineOrientation A hν hμ hp hp_top).detLineSign =
      (torusCanonicalDetLineOrientation A hν hμ hp' hp'_top).detLineSign := by
  rw [detLineSign_torusCanonicalDetLineOrientation_eq_detLineSign_canonicalDetLineOrientation,
    detLineSign_torusCanonicalDetLineOrientation_eq_detLineSign_canonicalDetLineOrientation]
  exact IsRealCauchyRiemannOperator.detLineSign_canonicalDetLineOrientation_eq_of_exponent A _ _ hp
    hp_top hp' hp'_top

end Exponent

end TauCeti
