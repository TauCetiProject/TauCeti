/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.DeterminantLine.Regularity
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Atlas
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Exponent
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Orientation
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.ComplexReference
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.FrameChange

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
  (`TauCeti.IsComplexLinearMap.canonicalDetLineOrientation`). For `D = D₀` it is the complex
  orientation of `D₀` (`TauCeti.torusCanonicalDetLineOrientation_zero`).
* **The determinant sign.** Its sign (`Module.Ray.detLineSign`) is the determinant sign of `D`:
  when `D` is bijective, `1` if the canonical orientation is the orientation given by
  bijectivity (`LinearMap.detLineEquivOfBijective`) and `-1` if it is the opposite one; when `D`
  is not bijective, `0`.
* **Invertible segments.** If every operator of the segment is bijective, the sign is `1`
  (`TauCeti.detLineSign_torusCanonicalDetLineOrientation_of_forall_bijective`). In particular a
  bijective complex-linear operator `∂bar + ν` has sign `1`
  (`TauCeti.detLineSign_torusCanonicalDetLineOrientation_zero`), and a complex-linear operator
  never has sign `-1` (`TauCeti.detLineSign_torusCanonicalDetLineOrientation_ne_neg_one`).
* **The sign as a real Cauchy–Riemann operator.** The canonical orientation of a smooth real
  Cauchy–Riemann operator on any bundle
  (`TauCeti.IsRealCauchyRiemannOperator.canonicalDetLineOrientation`) is read from its
  complex-linear part, which for `D` is `∂bar + ν`, and does not depend on the complex-linear
  reference. So the determinant sign of `D` defined here is its determinant sign as a real
  Cauchy–Riemann operator, by
  `TauCeti.detLineSign_torusCanonicalDetLineOrientation_eq_detLineSign_canonicalDetLineOrientation`.

* **Independence of the exponent.** For `1 < p ≤ p' < ∞`, lowering the exponent identifies the
  kernels and cokernels of the realizations at `p'` and at `p`, by elliptic regularity
  (`TauCeti.exists_ofExponentLEL_eq_of_torusCauchyRiemannSobolevL_eq`), and so their determinant
  lines. This identification carries the canonical orientation at `p'` to that at `p`
  (`TauCeti.map_detLineEquivOfRegularity_torusCanonicalDetLineOrientation`): every operator of
  the segment from `D₀` to `D` is the realization of a smooth real Cauchy–Riemann operator
  (`TauCeti.torusCauchyRiemannSobolevL_ofReal_mul`), so orientation transport along it commutes
  with lowering the exponent (`TauCeti.detLineOrientationTransport_map_detLineEquivOfRegularity`).
  Hence the determinant sign does not depend on `p`
  (`TauCeti.detLineSign_torusCanonicalDetLineOrientation_eq_of_exponent`).

Taubes's label `(σ(C), i(C))` of a torus with nondegenerate twisted normal operators is read from
these signs: `σ(C)` is the sign of the untwisted operator, and `i(C)` the number of negative signs
among the three twisted ones (`TauCeti.twistIndex`).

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
* **Independence of the atlas.** The realizations on two finite bundle atlases `A` and `A'` of the
  trivial line correspond under the changes of atlas of sections and of `(0,1)`-forms
  (`TauCeti.torusCauchyRiemannSobolevL_atlasEquiv`), which are the identity on the underlying
  sections and so commute with multiplication by `i`. The induced isomorphism of determinant lines
  carries the canonical orientation for `A` to that for `A'`
  (`TauCeti.map_detLineCongr_torusCanonicalDetLineOrientation_atlasEquiv`), and the two determinant
  signs agree (`TauCeti.detLineSign_torusCanonicalDetLineOrientation_eq_of_atlas`). So the sign is
  an invariant of the operator, not of the atlas used to build its Sobolev spaces.

## Main definitions

* `TauCeti.torusCanonicalDetLineOrientation`: the complex orientation of `∂bar + ν` transported
  along the segment to `∂bar + ν + μ conj`.

## Main results

* `TauCeti.detLineSign_torusCanonicalDetLineOrientation_eq_detLineSign_canonicalDetLineOrientation`:
  the determinant sign is the determinant sign of the operator as a real Cauchy–Riemann operator.
* `TauCeti.detLineSign_torusCanonicalDetLineOrientation_of_forall_bijective`: the determinant sign
  is `1` along an invertible segment.
* `TauCeti.torusCanonicalDetLineOrientation_zero`: the canonical orientation of the
  complex-linear operator `∂bar + ν` is its complex orientation.
* `TauCeti.detLineSign_torusCanonicalDetLineOrientation_zero`: a nondegenerate complex-linear
  operator has determinant sign `1`.
* `TauCeti.map_detLineCongr_torusCanonicalDetLineOrientation`: a change of trivialization carries
  the canonical orientation to the canonical orientation.
* `TauCeti.detLineSign_torusCanonicalDetLineOrientation_eq_of_frame`,
  `TauCeti.detLineSign_torusCanonicalDetLineOrientation_eq_of_signTwisted`: the determinant sign
  does not depend on the trivialization, nor on the lift of a sign character.
* `TauCeti.map_detLineCongr_torusCanonicalDetLineOrientation_atlasEquiv`,
  `TauCeti.detLineSign_torusCanonicalDetLineOrientation_eq_of_atlas`: the canonical orientation and
  the determinant sign do not depend on the finite bundle atlas.
* `TauCeti.map_detLineEquivOfRegularity_torusCanonicalDetLineOrientation`: lowering the exponent
  carries the canonical orientation at `p'` to that at `p`.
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

/-- The **canonical orientation** of the determinant line of the realization
`D : W^{1,p} → Lᵖ` of the normal operator `∂bar + ν + μ conj` of a torus, `1 < p < ∞`: the
complex orientation of the realization `D₀` of the complex-linear operator `∂bar + ν`
transported along the segment of Fredholm operators `D₀ + t (D - D₀)`, `0 ≤ t ≤ 1`
(`TauCeti.IsComplexLinearMap.canonicalDetLineOrientation`). Its sign
(`Module.Ray.detLineSign`) is the determinant sign of `D`. -/
def torusCanonicalDetLineOrientation (hp : 1 < p) (hp_top : p ≠ ⊤) :
    Module.Ray ℝ (torusCauchyRiemannSobolevL A hν hμ p :
      SobolevSection A volume p 1 →ₗ[ℝ] zeroOneSobolevSections A volume p 0).detLine :=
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
  have hF := isFredholm_torusCauchyRiemannSobolevL A hν (μ := fun _ ↦ 0) contMDiff_const p
    hp hp_top
  have := hF.finite_ker
  have := hF.finite_coker
  unfold torusCanonicalDetLineOrientation
  exact IsComplexLinearMap.canonicalDetLineOrientation_self _ _ _

variable {A hν hμ}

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
  unfold torusCanonicalDetLineOrientation
  exact IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_of_forall_bijective _ _ _ hb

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

/-- **The determinant sign of the normal operator of a torus is its determinant sign as a real
Cauchy–Riemann operator.** The canonical orientation of `∂bar + ν + μ conj` defined here is read
from the complex-linear reference `∂bar + ν`; the canonical orientation of a smooth real
Cauchy–Riemann operator (`TauCeti.IsRealCauchyRiemannOperator.canonicalDetLineOrientation`) is read
from its complex-linear part, and it can be read from any smooth complex-linear reference
(`TauCeti.IsRealCauchyRiemannOperator.canonicalDetLineOrientation_eq`). The two realizations
of the references, and of the operator, agree (`TauCeti.torusCauchyRiemannSobolevL_def`), so the
two determinant signs agree. -/
theorem detLineSign_torusCanonicalDetLineOrientation_eq_detLineSign_canonicalDetLineOrientation
    (hp : 1 < p) (hp_top : p ≠ ⊤) :
    (torusCanonicalDetLineOrientation A hν hμ hp hp_top).detLineSign =
      ((isRealCauchyRiemannOperator_torusCauchyRiemannOperator ν μ).canonicalDetLineOrientation A
        (contMDiffCovariantDerivativeOn_torusCauchyRiemannOperator le_rfl hν hμ) hp
        hp_top).detLineSign := by
  have hD₀ := isRealCauchyRiemannOperator_torusCauchyRiemannOperator (Λ := Λ) ν fun _ ↦ 0
  have hD₀s := contMDiffCovariantDerivativeOn_torusCauchyRiemannOperator le_rfl hν
    (contMDiff_const (c := (0 : ℂ)))
  have hD₀c := isComplexLinearOperator_torusCauchyRiemannOperator (Λ := Λ) ν
  rw [(isRealCauchyRiemannOperator_torusCauchyRiemannOperator ν μ).canonicalDetLineOrientation_eq A
      (contMDiffCovariantDerivativeOn_torusCauchyRiemannOperator le_rfl hν hμ) hD₀ hD₀s hD₀c hp
      hp_top,
    torusCanonicalDetLineOrientation_def]
  -- The identity isomorphisms carry the orientation read from the realization of `∂bar + ν` to the
  -- orientation read from the same operator written as a generic realization.
  exact (Module.Ray.detLineSign_map_detLineCongr _ _ _ _).symm.trans <| congrArg _ <|
    IsComplexLinearMap.map_detLineCongr_canonicalDetLineOrientation
      (isComplexLinearMap_torusCauchyRiemannSobolevL A hν p)
      (isFredholm_torusCauchyRiemannSobolevL A hν contMDiff_const p hp hp_top)
      (isCompactOperator_torusCauchyRiemannSobolevL_sub A hν p hμ hp_top)
      (IsRealCauchyRiemannOperator.isComplexLinearMap_sobolevL A volume p hD₀ hD₀s hD₀c)
      (IsRealCauchyRiemannOperator.isFredholm_sobolevL A hD₀ hD₀s hp hp_top)
      (IsRealCauchyRiemannOperator.isCompactOperator_sobolevL_sub A hD₀ hD₀s _ _ volume hp_top)
      (ContinuousLinearEquiv.refl ℝ _) (ContinuousLinearEquiv.refl ℝ _) (fun _ ↦ by simp)
      (fun _ ↦ by simp) (by ext; simp [torusCauchyRiemannSobolevL_def])
      (by ext; simp [torusCauchyRiemannSobolevL_def])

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
    (torusFrameSobolevEquiv_almostComplexStructure he he₀ hp_top)
    (torusFrameZeroOneEquiv_almostComplexStructure he he₀ hp_top)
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

variable (hν hμ) in
/-- **The changes of atlas conjugate the realizations.** For `1 ≤ p < ∞`, the realization on the
atlas `A'` of the section with the chart data of `w` on `A` is the `(0,1)`-form with the chart data
of the realization of `w` on `A`. -/
theorem torusCauchyRiemannSobolevL_atlasEquiv (h : SobolevSection.TransfersTo A A' volume p 1)
    (h' : SobolevSection.TransfersTo A' A volume p 1)
    (h₀ : SobolevSection.TransfersTo A.tangentHom A'.tangentHom volume p 0)
    (h₀' : SobolevSection.TransfersTo A'.tangentHom A.tangentHom volume p 0) (hp_top : p ≠ ⊤)
    (w : SobolevSection A volume p 1) :
    torusCauchyRiemannSobolevL A' hν hμ p (SobolevSection.atlasEquiv h h' w) =
      zeroOneAtlasEquiv h₀ h₀' (torusCauchyRiemannSobolevL A hν hμ p w) := by
  rw [torusCauchyRiemannSobolevL_def, torusCauchyRiemannSobolevL_def]
  exact IsRealCauchyRiemannOperator.sobolevL_atlasEquiv_apply _ _ h h' h₀ h₀' hp_top w

/-- **The canonical orientation does not depend on the atlas.** Let `A` and `A'` be two finite
bundle atlases of the trivial line over `ℂ ⧸ Λ`. The changes of atlas
(`TauCeti.SobolevSection.atlasEquiv`, `TauCeti.zeroOneAtlasEquiv`) conjugate the realizations of
`∂bar + ν + μ conj` on `A` and on `A'`, and the induced isomorphism of determinant lines
(`LinearMap.detLineCongr`) carries the canonical orientation for `A` to the canonical orientation
for `A'`. The changes of atlas commute with multiplication by `i`
(`TauCeti.SobolevSection.changeAtlas_almostComplexStructure`,
`TauCeti.zeroOneChangeAtlas_almostComplexStructure`) and conjugate the complex-linear references as
well, so this is the naturality of the canonical orientation
(`TauCeti.IsComplexLinearMap.map_detLineCongr_canonicalDetLineOrientation`). -/
theorem map_detLineCongr_torusCanonicalDetLineOrientation_atlasEquiv
    (h : SobolevSection.TransfersTo A A' volume p 1)
    (h' : SobolevSection.TransfersTo A' A volume p 1)
    (h₀ : SobolevSection.TransfersTo A.tangentHom A'.tangentHom volume p 0)
    (h₀' : SobolevSection.TransfersTo A'.tangentHom A.tangentHom volume p 0) (hp : 1 < p)
    (hp_top : p ≠ ⊤) :
    Module.Ray.map ((torusCauchyRiemannSobolevL A hν hμ p :
        SobolevSection A volume p 1 →ₗ[ℝ] zeroOneSobolevSections A volume p 0).detLineCongr
        (SobolevSection.atlasEquiv h h').toLinearEquiv (zeroOneAtlasEquiv h₀ h₀').toLinearEquiv
        (LinearMap.ext (torusCauchyRiemannSobolevL_atlasEquiv hν hμ h h' h₀ h₀' hp_top)))
      (torusCanonicalDetLineOrientation A hν hμ hp hp_top) =
      torusCanonicalDetLineOrientation A' hν hμ hp hp_top := by
  rw [torusCanonicalDetLineOrientation_def, torusCanonicalDetLineOrientation_def]
  exact IsComplexLinearMap.map_detLineCongr_canonicalDetLineOrientation
    (isComplexLinearMap_torusCauchyRiemannSobolevL A hν p)
    (isFredholm_torusCauchyRiemannSobolevL A hν contMDiff_const p hp hp_top)
    (isCompactOperator_torusCauchyRiemannSobolevL_sub A hν p hμ hp_top)
    (isComplexLinearMap_torusCauchyRiemannSobolevL A' hν p)
    (isFredholm_torusCauchyRiemannSobolevL A' hν contMDiff_const p hp hp_top)
    (isCompactOperator_torusCauchyRiemannSobolevL_sub A' hν p hμ hp_top)
    (SobolevSection.atlasEquiv h h') (zeroOneAtlasEquiv h₀ h₀')
    (fun w ↦ by
      rw [SobolevSection.atlasEquiv_apply, SobolevSection.atlasEquiv_apply]
      exact SobolevSection.changeAtlas_almostComplexStructure h w)
    (fun w ↦ by
      rw [zeroOneAtlasEquiv_apply, zeroOneAtlasEquiv_apply]
      exact zeroOneChangeAtlas_almostComplexStructure h₀ w)
    (ContinuousLinearMap.ext
      (torusCauchyRiemannSobolevL_atlasEquiv hν contMDiff_const h h' h₀ h₀' hp_top))
    (ContinuousLinearMap.ext (torusCauchyRiemannSobolevL_atlasEquiv hν hμ h h' h₀ h₀' hp_top))

variable (A A') in
/-- **The determinant sign does not depend on the atlas.** The realizations of the normal operator
`∂bar + ν + μ conj` of a torus on any two finite bundle atlases of the trivial line have the same
determinant sign, `1 < p < ∞`. -/
theorem detLineSign_torusCanonicalDetLineOrientation_eq_of_atlas (hp : 1 < p) (hp_top : p ≠ ⊤) :
    (torusCanonicalDetLineOrientation A' hν hμ hp hp_top).detLineSign =
      (torusCanonicalDetLineOrientation A hν hμ hp hp_top).detLineSign := by
  rw [← map_detLineCongr_torusCanonicalDetLineOrientation_atlasEquiv
    SobolevSection.transfersTo_of_contMDiffVectorBundle
    SobolevSection.transfersTo_of_contMDiffVectorBundle
    SobolevSection.transfersTo_of_contMDiffVectorBundle
    SobolevSection.transfersTo_of_contMDiffVectorBundle hp hp_top,
    Module.Ray.detLineSign_map_detLineCongr]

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
  by_cases hb : Function.Bijective
    ⇑(torusCauchyRiemannSobolevL A hν (μ := fun _ ↦ 0) contMDiff_const p)
  · rw [detLineSign_torusCanonicalDetLineOrientation_zero hp hp_top hb]
    decide
  · rw [Module.Ray.detLineSign_of_not_bijective hb]
    decide

/-! ### Independence of the exponent -/

section Exponent

/-- **The canonical orientation does not depend on the exponent.** For `1 < p ≤ p' < ∞`, lowering
the exponent identifies the kernels and the cokernels of the realizations
`W^{1,p'} → L^{p'}` and `W^{1,p} → Lᵖ` of the normal operator `∂bar + ν + μ conj`, and so their
determinant lines (`ContinuousLinearMap.IsFredholm.detLineEquivOfRegularity`). This
identification carries the canonical orientation at `p'` to the canonical orientation at `p`. -/
theorem map_detLineEquivOfRegularity_torusCanonicalDetLineOrientation {p' : ℝ≥0∞}
    [Fact (1 ≤ p')] (hp : 1 < p) (hp'_top : p' ≠ ⊤) (hpp' : p ≤ p') :
    Module.Ray.map ((isFredholm_torusCauchyRiemannSobolevL A hν hμ p hp
        (ne_top_of_le_ne_top hp'_top hpp')).detLineEquivOfRegularity
        (i := (A.sectionChartData.ofExponentLEL volume 1 hpp' :
          SobolevSection A volume p' 1 →ₗ[ℝ] SobolevSection A volume p 1))
        (j := (zeroOneOfExponentLEL A volume 0 hpp' :
          zeroOneSobolevSections A volume p' 0 →ₗ[ℝ] zeroOneSobolevSections A volume p 0))
        (torusCauchyRiemannSobolevL_ofExponentLEL A hν hμ p hpp')
        (SectionChartData.ofExponentLEL_injective hpp')
        (zeroOneOfExponentLEL_injective (A := A) (μ := volume) (k := 0) hpp')
        (denseRange_zeroOneOfExponentLEL A volume 0 hpp')
        (fun _ _ ↦ exists_ofExponentLEL_eq_of_torusCauchyRiemannSobolevL_eq A hν hμ p hp hp'_top
          hpp'))
      (torusCanonicalDetLineOrientation A hν hμ (hp.trans_le hpp') hp'_top) =
    torusCanonicalDetLineOrientation A hν hμ hp (ne_top_of_le_ne_top hp'_top hpp') := by
  rw [torusCanonicalDetLineOrientation_def, torusCanonicalDetLineOrientation_def]
  refine IsComplexLinearMap.map_detLineEquivOfRegularity_canonicalDetLineOrientation _ _ _ _ _ _
    _ (torusCauchyRiemannSobolevL_ofExponentLEL A hν contMDiff_const p hpp')
    (torusCauchyRiemannSobolevL_ofExponentLEL A hν hμ p hpp')
    (SectionChartData.ofExponentLEL_injective hpp')
    (zeroOneOfExponentLEL_injective (A := A) (μ := volume) (k := 0) hpp')
    (denseRange_zeroOneOfExponentLEL A volume 0 hpp') (fun t _ u y h ↦ ?_)
    (fun u ↦ by simpa using SobolevSection.ofExponentLEL_complexStructureL hpp' u)
    (fun y ↦ by simpa using zeroOneSobolevSections.zeroOneOfExponentLEL_complexStructureL hpp' y)
  -- Each operator of the segment is the realization of a smooth real Cauchy–Riemann operator.
  rw [← torusCauchyRiemannSobolevL_ofReal_mul] at h
  exact exists_ofExponentLEL_eq_of_torusCauchyRiemannSobolevL_eq A hν _ p hp hp'_top hpp' h

/-- **The determinant sign does not depend on the exponent.** For `1 < p, p' < ∞`, the
determinant signs of the realizations `W^{1,p} → Lᵖ` and `W^{1,p'} → L^{p'}` of the normal
operator `∂bar + ν + μ conj` of a torus, read against their canonical orientations, agree. -/
theorem detLineSign_torusCanonicalDetLineOrientation_eq_of_exponent {p' : ℝ≥0∞} [Fact (1 ≤ p')]
    (hp : 1 < p) (hp_top : p ≠ ⊤) (hp' : 1 < p') (hp'_top : p' ≠ ⊤) :
    (torusCanonicalDetLineOrientation A hν hμ hp hp_top).detLineSign =
      (torusCanonicalDetLineOrientation A hν hμ hp' hp'_top).detLineSign := by
  rcases le_total p p' with hpp' | hp'p
  · rw [← map_detLineEquivOfRegularity_torusCanonicalDetLineOrientation hp hp'_top hpp',
      ContinuousLinearMap.IsFredholm.detLineEquivOfRegularity_def,
      Module.Ray.detLineSign_map_detLineCongrKerCoker]
  · rw [← map_detLineEquivOfRegularity_torusCanonicalDetLineOrientation hp' hp_top hp'p,
      ContinuousLinearMap.IsFredholm.detLineEquivOfRegularity_def,
      Module.Ray.detLineSign_map_detLineCongrKerCoker]

end Exponent

end TauCeti
