/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.LocallyFlat.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential.GraphTube
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Basic
public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.MapChart.Basic
public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.Operator
import TauCeti.Analysis.Calculus.ImplicitFunction.Basic
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.VectorBundle.ComplexStructure
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Existence
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Fredholm
import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.MapChart.Linearization

/-!
# Pseudoholomorphic curves near a regular curve

Let `S` be a closed Riemann surface, `(N, J)` an almost complex manifold and `u : S → N` a
pseudoholomorphic curve. The curve is *regular* if its linearized operator
`D_u : W^{1,p}(S, u^*TN) → L^p(S, Λ^{0,1} ⊗ u^*TN)`, `2 < p < ∞`, is surjective. This file proves
that the pseudoholomorphic curves near a regular curve form a manifold modelled on `ker D_u`: in a
chart of the Banach space `W^{1,p}(S, u^*TN)` around `0` which is smooth together with its inverse,
the set of the sections `ξ` for which `x ↦ exp_{u x} (ξ x)` is a pseudoholomorphic curve is the
linear subspace `ker D_u`. If `S` is connected, the dimension of `ker D_u` is
`m χ(S) + 2 ⟨c₁(TN, J), u_*[S]⟩`, where `m` is the complex dimension of `N`
(`TauCeti.finrank_ker_sobolevL_linearizedCauchyRiemannOperator_of_surjective`).

The Cauchy–Riemann section with values in the `(0,1)`-forms along `u`
(`TauCeti.SobolevSection.cauchyRiemannZeroOneMapChart`) is smooth, its zeros near `0` are the
pseudoholomorphic curves near `u` by elliptic regularity, and its derivative at `0` is `D_u`, which
is a Fredholm operator. The kernel of `D_u` is therefore finite-dimensional, hence complemented, and
the implicit function theorem applies.

The chart is a neighbourhood in the `W^{1,p}` topology. The metric on `N` only serves to
parametrize the maps near `u` and need not be compatible with `J`. The first theorem is stated for
an arbitrary fibrewise chart `Φ (x, v) = (x, φ_x v)` from `u^*(TN, J)` to `S × N` with `φ_x 0 = u x`
and `dφ_x(0) = id`; the exponential map along `u` is the main example.

## Main definitions

* `TauCeti.SmoothAlmostComplexStructure.pullbackExpGraphTube`: the exponential map along `u`, on the
  complex vector bundle `u^*(TN, J)`.

## Main results

* `TauCeti.SmoothAlmostComplexStructure.fiberwiseDeriv_pullbackExpGraphTube_zero`: its fibre
  derivative along the zero section is the identity.
* `TauCeti.SobolevSection.exists_isSliceChart_isPseudoholomorphic_mapChart`: near a regular curve,
  the pseudoholomorphic curves are flattened onto `ker D_u`, for a general fibrewise chart.
* `TauCeti.SobolevSection.exists_isSliceChart_isPseudoholomorphic_riemannianExp`: the same for the
  exponential map along `u`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 3.1 (moduli spaces near regular curves) and Appendix A.3 (the implicit function theorem).
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Module Set
open scoped Manifold ContDiff ENNReal Topology TauCeti.ComplexManifold

namespace TauCeti

open TauCeti.Manifold SmoothAlmostComplexStructure

/-- **The implicit function theorem at a regular zero, for a reformulated zero set.** Let `F` be
smooth near `0` with surjective Fredholm derivative `D` at `0`. If the zeros of `F` near `0` are the
points of `Z`, and `Q` holds near `0`, then a chart around `0` with `Q` on its source, smooth
together with its inverse, flattens `Z` onto `ker D`. -/
private theorem exists_isSliceChart_ker_of_eventually {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {F : X → Y} {D : X →L[ℝ] Y} {Q : X → Prop} {Z : Set X} (hF : HasFDerivAt F D 0)
    (hC : ∀ᶠ ξ in 𝓝 0, ContDiffAt ℝ ∞ F ξ) (hD : Function.Surjective D) (hfred : D.IsFredholm)
    (hQ : ∀ᶠ ξ in 𝓝 0, Q ξ) (hZ : ∀ᶠ ξ in 𝓝 0, F ξ = 0 ↔ ξ ∈ Z) :
    ∃ e : OpenPartialHomeomorph X X, 0 ∈ e.source ∧ (∀ ξ ∈ e.source, Q ξ) ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      IsSliceChart e (D.ker : Set X) Z := by
  obtain ⟨O, hO, hOo, h0O⟩ := eventually_nhds_iff.1 (hC.and (hQ.and hZ))
  obtain ⟨e, he0, heO, hes, het, he⟩ := (hC.self_of_nhds.hasStrictFDerivAt hF
    (by simp)).exists_isSliceChart_preimage_zero (LinearMap.range_eq_top.2 hD)
      hfred.closedComplemented_ker hOo h0O fun ξ hξ ↦ (hO ξ hξ).1
  refine ⟨e, he0, fun ξ hξ ↦ (hO ξ (heO hξ)).2.1, fun ξ hξ ↦ (hes ξ hξ).contDiffWithinAt,
    fun ξ hξ ↦ (het ξ hξ).contDiffWithinAt, isSliceChart_iff.2 fun ξ hξ ↦ ?_⟩
  rw [← isSliceChart_iff.1 he ξ hξ, mem_preimage, mem_singleton_iff]
  exact (hO ξ (heO hξ)).2.2.symm

/-- `u^*(TN, J)` as a real vector bundle, by restriction of scalars. -/
local instance instVectorBundleRealMapChartRegular {E H N X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [TopologicalSpace X] {K : Type*}
    [FunLike K X N] [ContinuousMapClass K X N] {J : SmoothAlmostComplexStructure I N} {u : K}
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
    [Fact (finrank ℝ E = 2 * finrank ℂ G)] :
    VectorBundle ℝ G (J.pullbackComplexStructure u).Fiber :=
  VectorBundle.restrictScalars ℝ ℂ G _

namespace SmoothAlmostComplexStructure

section Exponential

variable {EX HX X : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} [TopologicalSpace X] [ChartedSpace HX X]
  {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : N ↦ TangentSpace I y)]
  (J : SmoothAlmostComplexStructure I N)
  (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E = 2 * finrank ℂ G)]
  (u : C^∞⟮IX, X; I, N⟯) {U : Set N} {r : ℝ} (hU : IsOpen U)
  (hr : ∀ q ∈ U, IsNormalDomain I N q (Metric.ball 0 r))

omit [I.Boundaryless] [T2Space N] [RiemannianBundle (fun y : N ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : N ↦ TangentSpace I y)] [FiniteDimensional ℝ E] in
/-- The complex structure of `u^*(TN, J)` is a smooth field of endomorphisms of `u^*TN`. -/
private theorem contMDiff_pullbackComplexStructure :
    ContMDiff IX (IX.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x ↦ ((u : X → N) *ᵖ (TangentSpace I)) x →L[ℝ] ((u : X → N) *ᵖ (TangentSpace I)) x)
        x (J.pullbackComplexStructure u x)) :=
  fun x ↦ J.contMDiffAt_pullbackComplexStructure (u.contMDiff x)

/-- `TauCeti.Manifold.riemannianExpGraphTube` for a bundled smooth map `u`, on the total space of
the pullback along the function `u`. -/
private def expGraphTube : PartialDiffeomorph (IX.prod 𝓘(ℝ, E)) (IX.prod I)
    (TotalSpace E ((u : X → N) *ᵖ (TangentSpace I : N → Type _))) (X × N) ∞ :=
  riemannianExpGraphTube (u := ⟨u, u.contMDiff.continuous⟩) u.contMDiff hU hr

/-- **The exponential map along `u` on the complex bundle `u^*(TN, J)`.** This is
`TauCeti.Manifold.riemannianExpGraphTube`, `(x, v) ↦ (x, exp_{u x} v)`, on the vectors of norm less
than `r` at the points `x` with `u x ∈ U`, read on the total space of `u^*TN` with the complex
structure `J`. -/
def pullbackExpGraphTube :
    PartialDiffeomorph (IX.prod 𝓘(ℝ, G)) (IX.prod I)
      (TotalSpace G (J.pullbackComplexStructure u).Fiber) (X × N) ∞ :=
  ((J.pullbackComplexStructure u).totalSpaceDiffeomorph G
    (J.contMDiff_pullbackComplexStructure u)).toPartialDiffeomorph.trans
      (expGraphTube u hU hr)

/-- The value of the exponential map along `u` at `(x, v)` is `(x, exp_{u x} v)`. -/
@[simp]
theorem pullbackExpGraphTube_apply (z : TotalSpace G (J.pullbackComplexStructure u).Fiber) :
    J.pullbackExpGraphTube G u hU hr z = (z.proj, riemannianExp I N (u z.proj)
      ((J.pullbackComplexStructure u).fiberEquiv z.proj z.snd)) := by
  rw [pullbackExpGraphTube, PartialDiffeomorph.coe_trans, Function.comp_apply,
    Diffeomorph.coe_toPartialDiffeomorph,
    Bundle.ContinuousComplexStructure.totalSpaceDiffeomorph_apply]
  exact riemannianExpGraphTube_apply hr u.contMDiff hU _

/-- The source of the exponential map along `u` consists of the vectors of norm less than `r` at the
points `x` with `u x ∈ U`. -/
@[simp]
theorem mem_pullbackExpGraphTube_source {z : TotalSpace G (J.pullbackComplexStructure u).Fiber} :
    z ∈ (J.pullbackExpGraphTube G u hU hr).source ↔ u z.proj ∈ U ∧
      ‖((J.pullbackComplexStructure u).fiberEquiv z.proj z.snd :
        TangentSpace I (u z.proj))‖ < r := by
  rw [pullbackExpGraphTube, PartialDiffeomorph.trans_source, mem_inter_iff, mem_preimage,
    Diffeomorph.coe_toPartialDiffeomorph,
    Bundle.ContinuousComplexStructure.totalSpaceDiffeomorph_apply]
  exact (and_iff_right (by simp [Diffeomorph.toPartialDiffeomorph_toPartialEquiv])).trans
    (mem_riemannianExpGraphTube_source hr (u := ⟨u, u.contMDiff.continuous⟩) u.contMDiff hU)

/-- The source of the exponential map along `u` contains the zero vectors at the points `x` with
`u x ∈ U`. -/
theorem zero_mem_pullbackExpGraphTube_source (hr₀ : 0 < r) {x : X} (hx : u x ∈ U) :
    TotalSpace.mk' G x (0 : (J.pullbackComplexStructure u).Fiber x) ∈
      (J.pullbackExpGraphTube G u hU hr).source := by
  refine (J.mem_pullbackExpGraphTube_source G u hU hr).2 ⟨hx, ?_⟩
  rw [map_zero]
  exact (norm_zero (E := TangentSpace I (u x))).trans_lt hr₀

/-- **The exponential map along `u` is infinitesimally the identity.** Its fibre derivative at the
zero vector over `x` is the identity of `T_{u x} N`. -/
theorem fiberwiseDeriv_pullbackExpGraphTube_zero (hr₀ : 0 < r) {x : X} (hx : u x ∈ U)
    (v : (J.pullbackComplexStructure u).Fiber x) :
    (fiberwiseDeriv IX I (J.pullbackExpGraphTube G u hU hr) (TotalSpace.mk' G x 0) v : E) =
      (J.pullbackComplexStructure u).fiberEquiv x v := by
  let w : TangentSpace I (u x) := (J.pullbackComplexStructure u).fiberEquiv x v
  have hfun : (fun t : ℝ ↦ (J.pullbackExpGraphTube G u hU hr
      (TotalSpace.mk' G x (0 + t • v))).2) = fun t : ℝ ↦ riemannianExp I N (u x) (t • w) := by
    funext t
    rw [pullbackExpGraphTube_apply, zero_add]
    exact congrArg (riemannianExp I N (u x)) (map_smul _ t v)
  refine (mfderiv_snd_totalSpaceMk_add_smul_apply_one ((J.pullbackExpGraphTube G u hU
    hr).mdifferentiableAt (by simp) (J.zero_mem_pullbackExpGraphTube_source G u hU hr hr₀ hx))
      v).symm.trans ((congrArg (fun g : ℝ → N ↦ (mfderiv 𝓘(ℝ) I g 0 (1 : ℝ) : E)) hfun).trans ?_)
  exact curveVelocity_apply.symm.trans (curveVelocity_riemannianExp_smul_zero (u x) w)

end Exponential

end SmoothAlmostComplexStructure

section Regular

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S] [T2Space S]
  {u : C^∞⟮𝓘(ℝ, ℂ), S; I', N⟯} {J : SmoothAlmostComplexStructure I' N}
  (hu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u)
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E' = 2 * finrank ℂ G)]

variable {A : FiniteBundleAtlas ℂ S G (J.pullbackComplexStructure u).Fiber} {p : ℝ≥0∞}
  [Fact (1 ≤ p)]

namespace SobolevSection

/-- **Pseudoholomorphic curves near a regular curve, in a general chart.** Let `u : S → N` be a
pseudoholomorphic curve on a closed Riemann surface whose linearized operator
`D_u : W^{1,p}(S, u^*TN) → L^p(S, Λ^{0,1} ⊗ u^*TN)` is surjective, `2 < p < ∞`. Let
`Φ (x, v) = (x, φ_x v)` be a fibrewise chart from `u^*(TN, J)` to `S × N` with `φ_x 0 = u x` and
`dφ_x(0) = id`. Then a chart of `W^{1,p}(S, u^*TN)` around `0`, smooth together with its inverse,
flattens the set of the sections `ξ` for which `x ↦ φ_x (ξ x)` is a smooth pseudoholomorphic curve
onto the finite-dimensional subspace `ker D_u`. -/
theorem exists_isSliceChart_isPseudoholomorphic_mapChart
    {Φ : PartialDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, G)) (𝓘(ℝ, ℂ).prod I')
      (TotalSpace G (J.pullbackComplexStructure u).Fiber) (S × N) ∞}
    (hproj : ∀ z ∈ Φ.source, (Φ z).1 = z.proj)
    (h0 : ∀ x, TotalSpace.mk' G x (0 : (J.pullbackComplexStructure u).Fiber x) ∈ Φ.source)
    (hΦu : ∀ x, (Φ (TotalSpace.mk' G x (0 : (J.pullbackComplexStructure u).Fiber x))).2 = u x)
    (hΦL : ∀ x (v : (J.pullbackComplexStructure u).Fiber x),
      (fiberwiseDeriv 𝓘(ℝ, ℂ) I' Φ (TotalSpace.mk' G x 0) v : E') =
        (J.pullbackComplexStructure u).fiberEquiv x v)
    {cov : CovariantDerivative I' E' (TangentSpace I' : N → Type _)} (hcov : cov.IsTorsionFree)
    (hp : 2 < p) (hp_top : p ≠ ⊤)
    (hD : Function.Surjective
      ((isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator u J G hu).sobolevL A
        (contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator u J G hu) volume p)) :
    ∃ e : OpenPartialHomeomorph (SobolevSection A volume p 1) (SobolevSection A volume p 1),
      0 ∈ e.source ∧ (∀ ξ ∈ e.source, ∀ x, TotalSpace.mk' G x (toSection ξ x) ∈ Φ.source) ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      IsSliceChart e
        (((isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator u J G hu).sobolevL A
          (contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator u J G hu)
          volume p).ker : Set (SobolevSection A volume p 1))
        {ξ | ContMDiff 𝓘(ℝ, ℂ) I' ∞ (fun x ↦ (Φ (TotalSpace.mk' G x (toSection ξ x))).2) ∧
          IsPseudoholomorphic (ofComplexManifold ℂ S) J
            fun x ↦ (Φ (TotalSpace.mk' G x (toSection ξ x))).2} := by
  have := A.compactSpace
  have hp' : (finrank ℝ ℂ : ℝ≥0∞) < p := by simpa using hp
  -- The charts `Φ` do not involve a connection on `u^*TN`; choose one.
  obtain ⟨cov', hcov'⟩ := CovariantDerivative.exists_contMDiffCovariantDerivative (I := 𝓘(ℝ, ℂ))
    (F := G) (V := (J.pullbackComplexStructure u).Fiber) (n := ⊤) (k := ∞) (by simp)
  have hL (x : S) (v : (J.pullbackComplexStructure u).Fiber x) :
      fiberwiseDeriv 𝓘(ℝ, ℂ) I' Φ (TotalSpace.mk' G x 0) (Complex.I • v) =
        J.toEndomorphism (Φ (TotalSpace.mk' G x 0)).2
          (fiberwiseDeriv 𝓘(ℝ, ℂ) I' Φ (TotalSpace.mk' G x 0) v) := by
    have hJ {y y' : N} (hy : y = y') {a a' : E'} (ha : a = a') :
        (J.toEndomorphism y a : E') = J.toEndomorphism y' a' := by rw [hy, ha]
    exact (hΦL x _).trans (((J.pullbackComplexStructure u).fiberEquiv_I_smul x v).trans
      ((J.pullbackComplexStructure_apply_apply u x _).trans (hJ (hΦu x) (hΦL x v)).symm))
  exact exists_isSliceChart_ker_of_eventually
    (hasFDerivAt_cauchyRiemannZeroOneMapChart_zero hu cov' hproj h0 hΦu hΦL hp' hp_top hcov)
    (eventually_contDiffAt_cauchyRiemannZeroOneMapChart J cov' hp' hproj h0) hD
    (IsRealCauchyRiemannOperator.isFredholm_sobolevL A _ _ (ENNReal.one_lt_two.trans hp) hp_top)
    (setOfPred_forall_mk_toSection_mem_mem_nhds_zero hp' h0)
    (eventually_cauchyRiemannZeroOneMapChart_eq_zero_iff_isPseudoholomorphic J cov' hp' hproj h0 hL)

/-- **Pseudoholomorphic curves near a regular curve.** Let `u : S → N` be a pseudoholomorphic curve
on a closed Riemann surface whose linearized operator
`D_u : W^{1,p}(S, u^*TN) → L^p(S, Λ^{0,1} ⊗ u^*TN)` is surjective, `2 < p < ∞`. Choose a Riemannian
metric on `N` for which the tangent balls of radius `r` are normal domains at all points of an open
set `U` containing `u(S)`. Then a chart of `W^{1,p}(S, u^*TN)` around `0`, smooth together with its
inverse and defined on sections of pointwise norm less than `r`, flattens the set of the `ξ` for
which `x ↦ exp_{u x} (ξ x)` is a smooth pseudoholomorphic curve onto the finite-dimensional subspace
`ker D_u`.

Such `U` and `r` exist by
`IsCompact.exists_pos_exists_isOpen_superset_forall_isNormalDomain_ball`. -/
theorem exists_isSliceChart_isPseudoholomorphic_riemannianExp [T2Space N]
    [RiemannianBundle (fun y : N ↦ TangentSpace I' y)]
    [IsContMDiffRiemannianBundle I' ∞ E' (fun y : N ↦ TangentSpace I' y)]
    {U : Set N} {r : ℝ} (hU : IsOpen U) (hr : ∀ q ∈ U, IsNormalDomain I' N q (Metric.ball 0 r))
    (huU : ∀ x, u x ∈ U) (hr₀ : 0 < r) (hp : 2 < p) (hp_top : p ≠ ⊤)
    (hD : Function.Surjective
      ((isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator u J G hu).sobolevL A
        (contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator u J G hu) volume p)) :
    ∃ e : OpenPartialHomeomorph (SobolevSection A volume p 1) (SobolevSection A volume p 1),
      0 ∈ e.source ∧ (∀ ξ ∈ e.source, ∀ x,
        ‖((J.pullbackComplexStructure u).fiberEquiv x (toSection ξ x) :
          TangentSpace I' (u x))‖ < r) ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      IsSliceChart e
        (((isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator u J G hu).sobolevL A
          (contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator u J G hu)
          volume p).ker : Set (SobolevSection A volume p 1))
        {ξ | ContMDiff 𝓘(ℝ, ℂ) I' ∞ (fun x ↦ riemannianExp I' N (u x)
            ((J.pullbackComplexStructure u).fiberEquiv x (toSection ξ x))) ∧
          IsPseudoholomorphic (ofComplexManifold ℂ S) J fun x ↦ riemannianExp I' N (u x)
            ((J.pullbackComplexStructure u).fiberEquiv x (toSection ξ x))} := by
  have : IsManifold I' 2 N := .of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle I' 1 E' (fun y : N ↦ TangentSpace I' y) :=
    .of_le (n := ∞) (by simp)
  obtain ⟨e, he0, hesrc, hes, het, he⟩ := exists_isSliceChart_isPseudoholomorphic_mapChart
    (A := A) hu (Φ := J.pullbackExpGraphTube G u hU hr)
    (fun z _ ↦ by rw [pullbackExpGraphTube_apply])
    (fun x ↦ J.zero_mem_pullbackExpGraphTube_source G u hU hr hr₀ (huU x))
    (fun x ↦ by
      rw [pullbackExpGraphTube_apply, map_zero]
      exact riemannianExp_zero (u x))
    (fun x v ↦ J.fiberwiseDeriv_pullbackExpGraphTube_zero G u hU hr hr₀ (huU x) v)
    ((CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).2
      (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection I' (M := N)).torsion)
    hp hp_top hD
  refine ⟨e, he0, fun ξ hξ x ↦
    ((J.mem_pullbackExpGraphTube_source G u hU hr).1 (hesrc ξ hξ x)).2, hes, het, ?_⟩
  simpa only [pullbackExpGraphTube_apply] using he

end SobolevSection

end Regular

end TauCeti
