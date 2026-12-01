/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.DeterminantLine.Regularity
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Exponent
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.ComplexReference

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
  (`TauCeti.detLineSign_torusCanonicalDetLineOrientation_zero`).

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
among the three twisted ones (`TauCeti.twistIndex`). The sign is defined here for the operator in
a fixed phase frame; it is the same at every exponent `1 < p < ∞`.

## Main definitions

* `TauCeti.torusCanonicalDetLineOrientation`: the complex orientation of `∂bar + ν` transported
  along the segment to `∂bar + ν + μ conj`.

## Main results

* `TauCeti.detLineSign_torusCanonicalDetLineOrientation_of_forall_bijective`: the determinant sign
  is `1` along an invertible segment.
* `TauCeti.torusCanonicalDetLineOrientation_zero`: the canonical orientation of the
  complex-linear operator `∂bar + ν` is its complex orientation.
* `TauCeti.detLineSign_torusCanonicalDetLineOrientation_zero`: a nondegenerate complex-linear
  operator has determinant sign `1`.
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


/-! ### Independence of the exponent -/

section Exponent

variable {p' : ℝ≥0∞} [Fact (1 ≤ p')]

/-- **The canonical orientation does not depend on the exponent.** For `1 < p ≤ p' < ∞`, lowering
the exponent identifies the kernels and the cokernels of the realizations
`W^{1,p'} → L^{p'}` and `W^{1,p} → Lᵖ` of the normal operator `∂bar + ν + μ conj`, and so their
determinant lines (`ContinuousLinearMap.IsFredholm.detLineEquivOfRegularity`). This
identification carries the canonical orientation at `p'` to the canonical orientation at `p`. -/
theorem map_detLineEquivOfRegularity_torusCanonicalDetLineOrientation (hp : 1 < p)
    (hp'_top : p' ≠ ⊤) (hpp' : p ≤ p') :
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
theorem detLineSign_torusCanonicalDetLineOrientation_eq_of_exponent (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hp' : 1 < p') (hp'_top : p' ≠ ⊤) :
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
