/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Fredholm
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ZeroOneForm.Exponent
public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.MapChart.Exponential
public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.SobolevFiber
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Exponent
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.SmoothCokernel
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Density
import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.MapChart.Linearization

/-!
# The Cauchy–Riemann section as a Fredholm map

Let `u : S → N` be a smooth map from a closed Riemann surface to a Riemannian manifold with an
almost complex structure `J`, and let `p > 2`. The Cauchy–Riemann section in the exponential chart
at `u` (`TauCeti.SobolevSection.cauchyRiemannExpChart`) takes values in `L^p(Hom(TS, u^* TN))`, but
these values fill up only a part of this space, so in general its derivative at a zero is not onto.
This file composes it with the projection to `(0,1)`-forms in `u^*(TN, J)`. The result
(`TauCeti.SobolevSection.zeroOneCauchyRiemannExpChart`) is a smooth map

`F_u : W^{1,p}(u^* TN) ⊇ {ξ | ‖ξ x‖ < r} → L^p(Λ^{0,1} ⊗ u^*(TN, J))`

between Banach spaces. If `u` is pseudoholomorphic and `p < ∞`, its derivative at `0` is the
linearized operator `D_u` (`TauCeti.SobolevSection.fderiv_zeroOneCauchyRiemannExpChart_zero`), which
is a real Cauchy–Riemann operator and hence Fredholm. The two sides agree on smooth sections, which
are dense in `W^{1,p}`. McDuff and Salamon use another trivialization of the target, by parallel
transport for a connection which preserves `J`; at a pseudoholomorphic curve the derivatives of the
two sections agree.

## Main definitions

* `TauCeti.SobolevSection.zeroOneCauchyRiemannExpChart`: the `(0,1)`-part of the Cauchy–Riemann
  section in the exponential chart at `u`.

## Main results

* `TauCeti.SobolevSection.contDiffOn_zeroOneCauchyRiemannExpChart`: it is smooth on the source of
  the exponential chart.
* `TauCeti.SobolevSection.fderiv_zeroOneCauchyRiemannExpChart_zero`: at a pseudoholomorphic curve
  its derivative at `0` is the linearized operator `D_u`.
* `TauCeti.SobolevSection.isFredholm_fderiv_zeroOneCauchyRiemannExpChart_zero`: this derivative is
  Fredholm.
* `TauCeti.SobolevSection.surjective_fderiv_zeroOneCauchyRiemannExpChart_zero_iff`: it is onto
  exactly when `D_u` is onto on smooth sections.
* `TauCeti.SobolevSection.zeroOneCauchyRiemannExpChart_ofExponentLEL`,
  `TauCeti.SobolevSection.exists_ofExponentLEL_eq_of_fderiv_zeroOneCauchyRiemannExpChart_zero_eq`:
  on the source of the exponential chart the section commutes with lowering the exponent `p`, and
  its derivative at `0` is regular in the exponent.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 3.1, Proposition 3.1.1 and Theorem C.1.10.
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter MeasureTheory Module Set TopologicalSpace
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
local instance instVectorBundleRealMapChartFredholm : VectorBundle ℝ G (Ju).Fiber :=
  VectorBundle.restrictScalars ℝ ℂ G (Ju).Fiber

variable
  {A : FiniteBundleAtlas ℂ S E' ((ContinuousMap.mk u u.contMDiff.continuous : S → N) *ᵖ
    (TangentSpace I' : N → Type _))}
  {B : FiniteBundleAtlas ℂ S G (J.pullbackComplexStructure u).Fiber}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable [I'.Boundaryless] [T2Space N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ E' (fun y : N ↦ TangentSpace I' y)]
  (cov : CovariantDerivative 𝓘(ℝ, ℂ) E' ((ContinuousMap.mk u u.contMDiff.continuous : S → N) *ᵖ
    (TangentSpace I' : N → Type _)))
  [cov.ContMDiffCovariantDerivative ∞]
  (hp : (finrank ℝ ℂ : ℝ≥0∞) < p) {U : Set N} {r : ℝ} (hU : IsOpen U)
  (hr : ∀ q ∈ U, Manifold.IsNormalDomain I' N q (Metric.ball 0 r))

variable (A B) in
/-- **The `(0,1)`-part of the Cauchy–Riemann section in the exponential chart at `u`.** Its value at
`ξ` is the `(0,1)`-part of `TauCeti.SobolevSection.cauchyRiemannExpChart` at `ξ`, read as a one-form
with values in the complex bundle `u^*(TN, J)`. It is a map between fixed Banach spaces, from
`W^{1,p}(u^* TN)` to `L^p(Λ^{0,1} ⊗ u^*(TN, J))`. -/
def zeroOneCauchyRiemannExpChart (ξ : SobolevSection A volume p 1) :
    zeroOneSobolevSections B volume p 0 :=
  zeroOnePartSobolevL B volume p 0 (pullbackFiberOneFormEquivL u J A B p
    (cauchyRiemannExpChart (u := ⟨u, u.contMDiff.continuous⟩) u.contMDiff
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J cov hp hU hr ξ))

variable (A B) in
/-- The definition of `zeroOneCauchyRiemannExpChart`: the `(0,1)`-part of the Cauchy–Riemann section
in the exponential chart, read as a one-form with values in `u^*(TN, J)`. -/
theorem zeroOneCauchyRiemannExpChart_def (ξ : SobolevSection A volume p 1) :
    zeroOneCauchyRiemannExpChart u J A B cov hp hU hr ξ =
      zeroOnePartSobolevL B volume p 0 (pullbackFiberOneFormEquivL u J A B p
        (cauchyRiemannExpChart (u := ⟨u, u.contMDiff.continuous⟩) u.contMDiff
          (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J cov hp hU hr ξ)) :=
  (rfl)

/-- The `(0,1)`-part of the Cauchy–Riemann section in the exponential chart is smooth on the source
of the chart, which is open by `isOpen_expChart_source`. -/
theorem contDiffOn_zeroOneCauchyRiemannExpChart :
    ContDiffOn ℝ ∞ (zeroOneCauchyRiemannExpChart u J A B cov hp hU hr)
      (expChart (A := A) (u := ⟨u, u.contMDiff.continuous⟩) u.contMDiff (.of_finrank_lt hp) hU
        hr).source := by
  have h := contDiffOn_cauchyRiemannExpChart (A := A) (u := ⟨u, u.contMDiff.continuous⟩)
    u.contMDiff (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J cov hp hU hr
  have h' : ContDiffOn ℝ ∞ (fun ξ ↦ pullbackFiberOneFormEquivL u J A B p
      (cauchyRiemannExpChart (u := ⟨u, u.contMDiff.continuous⟩) u.contMDiff
        (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J cov hp hU hr ξ))
      (expChart (A := A) (u := ⟨u, u.contMDiff.continuous⟩) u.contMDiff (.of_finrank_lt hp) hU
        hr).source := (pullbackFiberOneFormEquivL u J A B p).contDiff.comp_contDiffOn h
  exact ContDiff.comp_contDiffOn (g := zeroOnePartSobolevL B volume p 0)
    (ContinuousLinearMap.contDiff (F := zeroOneSobolevSections B volume p 0) _) h'

/-- **The `(0,1)`-part of the Cauchy–Riemann section does not depend on the exponent.** For
`2 < p ≤ q`, its value on `W^{1,p}(u^* TN)` at the image of `ξ ∈ W^{1,q}(u^* TN)`, for `ξ` in the
source of the exponential chart, is the image in `L^p` of its value on `W^{1,q}(u^* TN)` at `ξ`. -/
theorem zeroOneCauchyRiemannExpChart_ofExponentLEL {q : ℝ≥0∞} [Fact (1 ≤ q)] (hpq : p ≤ q)
    {ξ : SobolevSection A volume q 1}
    (hξ : ξ ∈ (expChart (A := A) (u := ⟨u, u.contMDiff.continuous⟩) u.contMDiff
      (.of_finrank_lt (hp.trans_le hpq)) hU hr).source) :
    zeroOneCauchyRiemannExpChart u J A B cov hp hU hr
        (A.sectionChartData.ofExponentLEL volume 1 hpq ξ) =
      zeroOneOfExponentLEL B volume 0 hpq
        (zeroOneCauchyRiemannExpChart u J A B cov (hp.trans_le hpq) hU hr ξ) := by
  rw [zeroOneCauchyRiemannExpChart_def, zeroOneCauchyRiemannExpChart_def,
    cauchyRiemannExpChart_ofExponentLEL (u := ⟨u, u.contMDiff.continuous⟩) u.contMDiff _ J cov hp
      hU hr hpq hξ, pullbackFiberOneFormEquivL_ofExponentLEL, zeroOnePartSobolevL_ofExponentLEL]

omit [Fact (1 ≤ p)] in
include hp in
private theorem one_lt_of_finrank_lt : 1 < p :=
  lt_of_lt_of_le (by simp [Complex.finrank_real_complex]) hp.le

variable {u J} (hJ : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J u)

/-- The derivative at the zero section, before the comparison with the linearized operator. -/
private theorem fderiv_zeroOneCauchyRiemannExpChart_zero_aux (huU : ∀ x, u x ∈ U) :
    fderiv ℝ (zeroOneCauchyRiemannExpChart u J A B cov hp hU hr) 0 =
      ((zeroOnePartSobolevL B volume p 0).comp (pullbackFiberOneFormEquivL u J A B p :
        SobolevSection A.tangentHom volume p 0 →L[ℝ] _)).comp
      (fderiv ℝ (cauchyRiemannExpChart (A := A) (u := ⟨u, u.contMDiff.continuous⟩) u.contMDiff
        (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J cov hp hU hr) 0) := by
  have hd := ((contDiffOn_cauchyRiemannExpChart (A := A) (u := ⟨u, u.contMDiff.continuous⟩)
    u.contMDiff (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J cov hp hU
    hr).contDiffAt ((isOpen_expChart_source (u := ⟨u, u.contMDiff.continuous⟩) u.contMDiff
      (.of_finrank_lt hp) hU hr).mem_nhds (zero_mem_expChart_source
        (u := ⟨u, u.contMDiff.continuous⟩) u.contMDiff (.of_finrank_lt hp) hU hr
          huU))).differentiableAt (by simp)
  -- The codomain is named: without it, elaboration of `fderiv_comp_left` gets stuck on instances.
  exact ContinuousLinearMap.fderiv_comp_left (G := zeroOneSobolevSections B volume p 0)
    ((zeroOnePartSobolevL B volume p 0).comp (pullbackFiberOneFormEquivL u J A B p :
        SobolevSection A.tangentHom volume p 0 →L[ℝ] _)) hd

include hJ in
/-- The derivative at the zero section sends a section `s` of class `C²` to `D_u s`. -/
private theorem represents_fderiv_zeroOneCauchyRiemannExpChart_zero (huU : ∀ x, u x ∈ U)
    {w : SobolevSection A volume p 1} {s : ∀ x, V x}
    (hs : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E')) 2 (fun y ↦ TotalSpace.mk' E' y (s y)))
    (hw : w.Represents s) :
    (fderiv ℝ (zeroOneCauchyRiemannExpChart u J A B cov hp hU hr) 0 w :
      SobolevSection B.tangentHom volume p 0).Represents
        (linearizedCauchyRiemannOperator u J fun x ↦ ((Ju).fiberEquiv x).symm (s x)) := by
  have ht : (leviCivitaConnection I' N).IsTorsionFree :=
    (leviCivitaConnection I' N).isTorsionFree_iff_torsion_eq_zero.mpr
      (torsion_leviCivitaConnection_eq_zero I')
  have h := Represents.pullbackFiberOneFormEquivL (B := B) u J
    (represents_fderiv_cauchyRiemannExpChart_zero (A := A) (u := ⟨u, u.contMDiff.continuous⟩)
      u.contMDiff (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J cov hp hU hr ht huU hJ hs
      hw)
  have hθ (x : S) : (SmoothAlmostComplexStructure.ofComplexManifold ℂ S).zeroOnePart
      ((((Ju).fiberEquiv x).symm : V x →L[ℝ] (Ju).Fiber x).comp
        (covariantCauchyRiemannLinearization (leviCivitaConnection I' N)
          (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J u s x)) =
      linearizedCauchyRiemannOperator u J (fun x ↦ ((Ju).fiberEquiv x).symm (s x)) x := by
    have hx : (((Ju).fiberEquiv x).symm : V x →L[ℝ] (Ju).Fiber x).comp
        (covariantCauchyRiemannLinearization (leviCivitaConnection I' N)
          (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J u s x) =
        linearizedCauchyRiemannOperator u J (fun x ↦ ((Ju).fiberEquiv x).symm (s x)) x := by
      refine ContinuousLinearMap.ext fun v ↦ ((Ju).fiberEquiv x).injective ?_
      rw [fiberEquiv_linearizedCauchyRiemannOperator_eq_covariantCauchyRiemannLinearization u J ht
        (hJ.isPseudoholomorphicAt x)]
      simp only [ContinuousLinearEquiv.apply_symm_apply]
      exact ((Ju).fiberEquiv x).apply_symm_apply _
    rw [hx, SmoothAlmostComplexStructure.zeroOnePart_eq_self_iff]
    exact (isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator u J G hJ).isZeroOneForm _ x
  rw [fderiv_zeroOneCauchyRiemannExpChart_zero_aux cov hp hU hr huU]
  intro i
  exact (chartValueL_zeroOnePartSobolevL_ae_coord (h i)).trans
    (.of_eq (congrArg (B.tangentHom.coord i) (funext hθ)))

/-- **The linearization of the Cauchy–Riemann section.** Let `u` be a smooth pseudoholomorphic curve
from a closed Riemann surface, with `u(S) ⊆ U`, and let `2 < p < ∞`. The derivative at the zero
section of the `(0,1)`-part of the Cauchy–Riemann section in the exponential chart at `u` is the
realization `W^{1,p} → L^p` of the linearized operator `D_u`
(`TauCeti.linearizedCauchyRiemannOperator`), after the identification of the sections of `u^* TN`
with those of `u^*(TN, J)`. -/
theorem fderiv_zeroOneCauchyRiemannExpChart_zero (huU : ∀ x, u x ∈ U) (hp_top : p ≠ ⊤) :
    fderiv ℝ (zeroOneCauchyRiemannExpChart u J A B cov hp hU hr) 0 =
      ((isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator u J G hJ).sobolevL B
        (contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator u J G hJ) volume p).comp
        (pullbackFiberEquivL u J A B p : SobolevSection A volume p 1 →L[ℝ] _) := by
  have : ContMDiffVectorBundle ∞ E' V 𝓘(ℝ, ℂ) := Bundle.Pullback.contMDiffVectorBundle u.contMDiff
  refine DFunLike.coe_injective (DenseRange.equalizer
    (denseRange_ofContMDiffSection_comp_ofLE A volume p 1 hp_top)
    (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _) (funext fun s ↦ ?_))
  have hw : (ofContMDiffSection A volume p 1 (ContMDiffSection.ofLE (by simp) s)).Represents s :=
    fun i ↦ (chartValueL_ofContMDiffSection_ae A volume p 1 _ i).trans
      (.of_eq (congrArg (A.coord i) (ContMDiffSection.coe_ofLE _ s)))
  exact Subtype.ext (eq_of_ae_eq_coord
    (represents_fderiv_zeroOneCauchyRiemannExpChart_zero cov hp hU hr hJ huU
      (s.contMDiff.of_le (by simp)) hw)
    (represents_sobolevL_pullbackFiberEquivL u J hJ s.contMDiff hw))

include hJ in
/-- On a closed Riemann surface, the derivative at the zero section of the `(0,1)`-part of the
Cauchy–Riemann section in the exponential chart at a pseudoholomorphic curve is a Fredholm operator,
for `2 < p < ∞`. -/
theorem isFredholm_fderiv_zeroOneCauchyRiemannExpChart_zero (huU : ∀ x, u x ∈ U) (hp_top : p ≠ ⊤) :
    (fderiv ℝ (zeroOneCauchyRiemannExpChart u J A B cov hp hU hr) 0).IsFredholm := by
  rw [fderiv_zeroOneCauchyRiemannExpChart_zero cov hp hU hr hJ huU hp_top]
  exact (ContinuousLinearMap.isFredholm_comp_equiv (f := pullbackFiberEquivL u J A B p)).2
    (IsRealCauchyRiemannOperator.isFredholm_sobolevL B _ _ (one_lt_of_finrank_lt hp) hp_top)

/-- For a pseudoholomorphic curve `u` on a closed Riemann surface and `2 < p < ∞`, the derivative at
the zero section of the `(0,1)`-part of the Cauchy–Riemann section in the exponential chart at `u`
is onto exactly when the linearized operator `D_u` is onto on smooth sections. -/
theorem surjective_fderiv_zeroOneCauchyRiemannExpChart_zero_iff (huU : ∀ x, u x ∈ U)
    (hp_top : p ≠ ⊤) :
    Function.Surjective (fderiv ℝ (zeroOneCauchyRiemannExpChart u J A B cov hp hU hr) 0) ↔
      Function.Surjective (linearizedCauchyRiemannSmoothL G hJ) := by
  rw [fderiv_zeroOneCauchyRiemannExpChart_zero cov hp hU hr hJ huU hp_top,
    linearizedCauchyRiemannSmoothL_def,
    IsRealCauchyRiemannOperator.smoothL_surjective_iff_sobolevL_surjective B _ _
      (one_lt_of_finrank_lt hp) hp_top]
  exact (pullbackFiberEquivL u J A B p).surjective.of_comp_iff _

include hJ in
/-- **Regularity of the linearization in the exponent.** For a pseudoholomorphic curve `u` on a
closed Riemann surface and `2 < p ≤ q < ∞`, let `D` be the derivative at the zero section of the
`(0,1)`-part of the Cauchy–Riemann section on `W^{1,p}(u^* TN)`. If `D ξ` is in `L^q`, then `ξ` is
in `W^{1,q}(u^* TN)`. -/
theorem exists_ofExponentLEL_eq_of_fderiv_zeroOneCauchyRiemannExpChart_zero_eq
    (huU : ∀ x, u x ∈ U) {q : ℝ≥0∞} [Fact (1 ≤ q)] (hpq : p ≤ q) (hq_top : q ≠ ⊤)
    {ξ : SobolevSection A volume p 1} {y : zeroOneSobolevSections B volume q 0}
    (hξ : fderiv ℝ (zeroOneCauchyRiemannExpChart u J A B cov hp hU hr) 0 ξ =
      zeroOneOfExponentLEL B volume 0 hpq y) :
    ∃ ξ' : SobolevSection A volume q 1, A.sectionChartData.ofExponentLEL volume 1 hpq ξ' = ξ := by
  rw [fderiv_zeroOneCauchyRiemannExpChart_zero cov hp hU hr hJ huU
    (ne_top_of_le_ne_top hq_top hpq)] at hξ
  obtain ⟨η, hη⟩ := IsRealCauchyRiemannOperator.exists_ofExponentLEL_eq_of_sobolevL_eq B _ _
    (one_lt_of_finrank_lt hp) hq_top hpq hξ
  refine ⟨(pullbackFiberEquivL u J A B q).symm η, (pullbackFiberEquivL u J A B p).injective ?_⟩
  rw [pullbackFiberEquivL_ofExponentLEL, ContinuousLinearEquiv.apply_symm_apply]
  exact hη

end SobolevSection

end TauCeti
