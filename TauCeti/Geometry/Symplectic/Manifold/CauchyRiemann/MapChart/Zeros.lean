/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.MapChart.Fredholm
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.AlmostEverywhere
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity
import TauCeti.Geometry.Symplectic.AlmostComplex.Topology
import TauCeti.Topology.VectorBundle.Hom

/-!
# Zeros of the projected Cauchy–Riemann section

Let `u : S → N` be a smooth map from a closed Riemann surface to a Riemannian manifold with an
almost complex structure `J`, and let `p > 2`. The `(0,1)`-part of the Cauchy–Riemann section in the
exponential chart at `u`
(`TauCeti.SobolevSection.zeroOneCauchyRiemannExpChart`) takes values in the fixed Banach space
`L^p(Λ^{0,1} ⊗ u^*(TN, J))`. This file proves that near the zero section its zeros are the zeros of
the Cauchy–Riemann section itself, that is, the pseudoholomorphic curves near `u`
(`TauCeti.SobolevSection.eventually_zeroOneCauchyRiemannExpChart_eq_zero_iff`).

The statement is linear algebra at each point `x`. Let `L` be the derivative at `ξ x` of the
exponential map at `u x`, and let `P = L⁻¹`. The value of the Cauchy–Riemann section at `x` is
`α = P ∘ β` for a form `β` with `J ∘ β ∘ i = β`, so `α ∘ i = - P J L ∘ α`. If the `(0,1)`-part of
`α` in `u^*(TN, J)` vanishes, then also `α ∘ i = J(u x) ∘ α`, so `(J(u x) + P J L) ∘ α = 0`. At
`ξ = 0` the endomorphism `J(u x) + P J L` is `2 J(u x)`, so it is invertible when `ξ` is uniformly
small, and elements of `W^{1,p}` close to `0` are uniformly small since `p > 2`.

## Main results

* `TauCeti.SobolevSection.eventually_zeroOneCauchyRiemannExpChart_eq_zero_iff`: near `0`, the
  Cauchy–Riemann section in the exponential chart and its `(0,1)`-part have the same zeros.
* `TauCeti.SobolevSection.`
  `eventually_zeroOneCauchyRiemannExpChart_eq_zero_iff_contMDiff_and_isPseudoholomorphic`:
  near `0`, the zeros of the `(0,1)`-part are the elements giving smooth pseudoholomorphic curves.
* `TauCeti.SobolevSection.zeroOneCauchyRiemannExpChart_zero_eq_zero_iff_isPseudoholomorphic`: the
  `(0,1)`-part vanishes at the zero section exactly when `u` is pseudoholomorphic.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 3.1.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Module Set TopologicalSpace
open scoped Manifold ContDiff ENNReal Topology TauCeti.ComplexManifold

namespace TauCeti

section Pointwise

variable {E H M E' H' N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] [T2Space N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ E' (fun y : N ↦ TangentSpace I' y)]
  {u : C(M, N)} (hu : ContMDiff I I' ∞ u) (J : SmoothAlmostComplexStructure I' N)
  (cov : CovariantDerivative I E' ((u : M → N) *ᵖ (TangentSpace I' : N → Type _)))
  {U : Set N} {r : ℝ} (hU : IsOpen U)
  (hr : ∀ q ∈ U, Manifold.IsNormalDomain I' N q (Metric.ball 0 r))

/-- The endomorphism `J(u x) + P J L` of the fibre of `u^* TN` through `w = (x, v)`, for the fibre
derivative `L` of the exponential map along `u` at `w` and its inverse `P`. At `v = 0` it is
`2 J(u x)`. -/
private def addConj (w : TotalSpace E' ((u : M → N) *ᵖ (TangentSpace I' : N → Type _))) :
    ((u : M → N) *ᵖ (TangentSpace I' : N → Type _)) w.proj →L[ℝ]
      ((u : M → N) *ᵖ (TangentSpace I' : N → Type _)) w.proj :=
  have : ContMDiffVectorBundle ∞ E' ((u : M → N) *ᵖ (TangentSpace I' : N → Type _)) I :=
    Bundle.Pullback.contMDiffVectorBundle hu
  J.pullbackComplexStructure u w.proj +
    (cov.fiberwiseChartVertical I' (Manifold.riemannianExpGraphTube hu hU hr) w).comp
      ((J.toEndomorphism (Manifold.riemannianExpGraphTube hu hU hr w).2).comp
        (Manifold.fiberwiseDeriv I I' (Manifold.riemannianExpGraphTube hu hU hr) w))

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The value of `addConj` in the model space `E'`, in which the fibres of `TN` are added. -/
private theorem addConj_apply
    [ContMDiffVectorBundle 1 E' ((u : M → N) *ᵖ (TangentSpace I' : N → Type _)) I]
    (w : TotalSpace E' ((u : M → N) *ᵖ (TangentSpace I' : N → Type _)))
    (b : ((u : M → N) *ᵖ (TangentSpace I' : N → Type _)) w.proj) :
    (addConj hu J cov hU hr w b : E') = (show E' from J.pullbackComplexStructure u w.proj b) +
      (show E' from cov.fiberwiseChartVertical I' (Manifold.riemannianExpGraphTube hu hU hr) w
        (J.toEndomorphism (Manifold.riemannianExpGraphTube hu hU hr w).2
          (Manifold.fiberwiseDeriv I I' (Manifold.riemannianExpGraphTube hu hU hr) w b))) :=
  rfl

variable [cov.ContMDiffCovariantDerivative ∞]

/-- The endomorphism `J(u x) + P J L` is invertible near the zero section. -/
private theorem eventually_isInvertible_addConj (hr0 : 0 < r) {x : M} (hxU : u x ∈ U) :
    ∀ᶠ w in 𝓝 (⟨x, 0⟩ : TotalSpace E' ((u : M → N) *ᵖ (TangentSpace I' : N → Type _))),
      (addConj hu J cov hU hr w).IsInvertible := by
  have : ContMDiffVectorBundle ∞ E' ((u : M → N) *ᵖ (TangentSpace I' : N → Type _)) I :=
    Bundle.Pullback.contMDiffVectorBundle hu
  have hx : (⟨x, 0⟩ : TotalSpace E' ((u : M → N) *ᵖ (TangentSpace I' : N → Type _))) ∈
      (Manifold.riemannianExpGraphTube hu hU hr).source :=
    (Manifold.mem_riemannianExpGraphTube_source hr hu hU).2 ⟨hxU, by simpa using hr0⟩
  have h₁ := (cov.contMDiffOn_fiberwiseChartVertical_comp_comp_fiberwiseDeriv
    (Φ := Manifold.riemannianExpGraphTube hu hU hr)
    (fun _ _ ↦ by rw [Manifold.riemannianExpGraphTube_apply])
      J.toEndomorphism.contMDiff).contMDiffAt
        ((Manifold.riemannianExpGraphTube hu hU hr).open_source.mem_nhds hx)
  have h₂ := (J.contMDiffAt_pullbackComplexStructure (n := ⊤) (hu x)).comp
    (⟨x, 0⟩ : TotalSpace E' ((u : M → N) *ᵖ (TangentSpace I' : N → Type _)))
    (contMDiff_proj _ _)
  refine ContinuousAt.eventually_clm_bundle_isInvertible (h₂.add_sectionAlong h₁).continuousAt ?_
  -- At the zero section both terms are `J (u x)`, which is invertible with inverse `-J (u x)`.
  have hz : (Manifold.riemannianExpGraphTube hu hU hr ⟨x, 0⟩).2 = u x := by
    rw [Manifold.riemannianExpGraphTube_apply]
    exact Manifold.riemannianExp_zero (I := I') (u x)
  have hT (b : ((u : M → N) *ᵖ (TangentSpace I' : N → Type _)) x) :
      addConj hu J cov hU hr ⟨x, 0⟩ b = (2 : ℝ) • J.pullbackComplexStructure u x b := by
    have hb : (J.toEndomorphism (Manifold.riemannianExpGraphTube hu hU hr ⟨x, 0⟩).2
        (Manifold.fiberwiseDeriv I I' (Manifold.riemannianExpGraphTube hu hU hr) ⟨x, 0⟩ b) : E') =
        J.toEndomorphism (u x) b :=
      congrArg₂ (fun (y : N) (c : E') ↦ (J.toEndomorphism y c : E')) hz
        (Manifold.fiberwiseDeriv_riemannianExpGraphTube_zero hr hu hU hr0 hxU b)
    have hP := (congrArg (fun c : E' ↦ (cov.fiberwiseChartVertical I'
      (Manifold.riemannianExpGraphTube hu hU hr) ⟨x, 0⟩ c : E')) hb).trans
        (Manifold.fiberwiseChartVertical_riemannianExpGraphTube_zero hr hu hU cov hr0 hxU _)
    rw [two_smul]
    refine (addConj_apply hu J cov hU hr _ b).trans (congrArg₂ (· + ·) rfl ?_)
    exact hP.trans (J.pullbackComplexStructure_apply_apply u x b).symm
  -- So it is `2 J(u x)`, invertible since `J(u x)` is an almost complex structure on the fibre,
  -- which is the finite-dimensional model space `E'` by definition.
  have : FiniteDimensional ℝ (((u : M → N) *ᵖ (TangentSpace I' : N → Type _)) x) :=
    inferInstanceAs (FiniteDimensional ℝ E')
  rw [show addConj hu J cov hU hr ⟨x, 0⟩ = (2 : ℝ) •
      ((J.pullbackComplexStructure u).almostComplexStructureAt x).toLinearMap.toContinuousLinearMap
    from ContinuousLinearMap.ext fun b ↦ by simp [hT],
    ContinuousLinearMap.isInvertible_smul_iff two_ne_zero]
  exact AlmostComplexStructure.isInvertible_toContinuousLinearMap _

end Pointwise

/-- The linear algebra behind the comparison of zeros: if `L P = 1`, `J β j = β` and
`α j = J₀ α` for `α = P β`, then `(J₀ + P J L) α = 0`. -/
private theorem add_conj_apply_eq_zero {X Y Z : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [AddCommGroup Z] [Module ℝ Z] {j : X →ₗ[ℝ] X} {J₀ : Y →ₗ[ℝ] Y}
    {J : Z →ₗ[ℝ] Z} {P : Z →ₗ[ℝ] Y} {L : Y →ₗ[ℝ] Z} {β : X →ₗ[ℝ] Z} (hj : ∀ v, j (j v) = -v)
    (hLP : ∀ z, L (P z) = z) (hβ : ∀ v, J (β (j v)) = β v)
    (hα : ∀ v, P (β (j v)) = J₀ (P (β v))) (v : X) :
    J₀ (P (β v)) + P (J (L (P (β v)))) = 0 := by
  rw [hLP, ← hα, ← hβ (j v), hj, map_neg, map_neg, map_neg, neg_add_cancel]

namespace SobolevSection

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S] [T2Space S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [T2Space N]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E' = 2 * finrank ℂ G)]
  (u : C^∞⟮𝓘(ℝ, ℂ), S; I', N⟯) (J : SmoothAlmostComplexStructure I' N)

/-- The pullback `u^* TN`, as a real vector bundle. -/
local notation "V" => ((ContinuousMap.mk u u.contMDiff.continuous : S → N) *ᵖ
  (TangentSpace I' : N → Type _))

/-- The complex structure `x ↦ J (u x)` on `u^* TN`. -/
local notation "Ju" => (SmoothAlmostComplexStructure.pullbackComplexStructure J u)

/-- `u^*(TN, J)` as a real vector bundle, by restriction of scalars. -/
local instance instVectorBundleRealMapChartZeros : VectorBundle ℝ G (Ju).Fiber :=
  VectorBundle.restrictScalars ℝ ℂ G (Ju).Fiber

omit [T2Space S] [FiniteDimensional ℝ E'] [I'.Boundaryless] [T2Space N] in
/-- A one-form whose `(0,1)`-part vanishes in `u^*(TN, J)` is complex linear. -/
private theorem apply_apply_eq_of_zeroOnePart_eq_zero {x : S}
    {α : TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
    (hα : (SmoothAlmostComplexStructure.ofComplexManifold ℂ S).zeroOnePart
      ((((Ju).fiberEquiv x).symm : V x →L[ℝ] (Ju).Fiber x).comp α) = 0)
    (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    α ((SmoothAlmostComplexStructure.ofComplexManifold ℂ S) x v) = Ju x (α v) := by
  have h := ((isComplexLinear_iff_complexAntilinearPart_eq_zero
    Complex.toLinearMap_I_comp_toLinearMap_I _).2
      ((SmoothAlmostComplexStructure.toLinearMap_zeroOnePart _).symm.trans
        (congrArg ContinuousLinearMap.toLinearMap hα))).apply v
  -- Transport `α (i v) = i • α v` from the complex fibre of `u^*(TN, J)` to that of `u^* TN`; the
  -- simp set only cancels `fiberEquiv` against its inverse and unfolds the coercions.
  have h' := (congrArg ((Ju).fiberEquiv x) h).trans ((Ju).fiberEquiv_I_smul _ _)
  simpa only [ContinuousMap.coe_mk, SmoothAlmostComplexStructure.pullbackComplexStructure_apply,
    ContinuousLinearMap.toLinearMap_comp, ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap,
    ContinuousLinearEquiv.toLinearEquiv_symm, ContinuousLinearMap.coe_coe, LinearMap.coe_comp,
    LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_symm_toLinearEquiv, Function.comp_apply,
    ContinuousLinearEquiv.apply_symm_apply] using h'

variable
  {A : FiniteBundleAtlas ℂ S E' ((ContinuousMap.mk u u.contMDiff.continuous : S → N) *ᵖ
    (TangentSpace I' : N → Type _))}
  {B : FiniteBundleAtlas ℂ S G (J.pullbackComplexStructure u).Fiber}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]
  [RiemannianBundle (fun y : N ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ E' (fun y : N ↦ TangentSpace I' y)]
  (cov : CovariantDerivative 𝓘(ℝ, ℂ) E' ((ContinuousMap.mk u u.contMDiff.continuous : S → N) *ᵖ
    (TangentSpace I' : N → Type _)))
  [cov.ContMDiffCovariantDerivative ∞]
  (hp : (finrank ℝ ℂ : ℝ≥0∞) < p) {U : Set N} {r : ℝ} (hU : IsOpen U)
  (hr : ∀ q ∈ U, Manifold.IsNormalDomain I' N q (Metric.ball 0 r))

omit [T2Space S] [cov.ContMDiffCovariantDerivative ∞] in
/-- The pointwise comparison. At a point `w = (x, v)` of the tube at which `J(u x) + P J L` is
invertible, let `y` be the image of `w` in `N` and let `D : T_x S → T_y N` be linear. If the
`(0,1)`-part of `α = P ∘ ½ (D + J(y) ∘ D ∘ i)` vanishes, then so does `α`. -/
private theorem comp_eq_zero_of_zeroOnePart_eq_zero {x : S} {v : V x}
    (hw : TotalSpace.mk' E' (E := V) x v ∈ (Manifold.riemannianExpGraphTube
      (u := ⟨u, u.contMDiff.continuous⟩) u.contMDiff hU hr).source)
    (hinv : (addConj (u := ⟨u, u.contMDiff.continuous⟩) u.contMDiff J cov hU hr
      ⟨x, v⟩).IsInvertible) {y : N}
    (hy : (Manifold.riemannianExpGraphTube (u := ⟨u, u.contMDiff.continuous⟩) u.contMDiff hU hr
      ⟨x, v⟩).2 = y) {D : TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace I' y}
    (h : haveI : ContMDiffVectorBundle ∞ E' V 𝓘(ℝ, ℂ) :=
        Bundle.Pullback.contMDiffVectorBundle u.contMDiff
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ S).zeroOnePart
        ((((Ju).fiberEquiv x).symm : V x →L[ℝ] (Ju).Fiber x).comp
          ((cov.fiberwiseChartVertical I' (Manifold.riemannianExpGraphTube
            (u := ⟨u, u.contMDiff.continuous⟩) u.contMDiff hU hr) ⟨x, v⟩).comp
              ((2⁻¹ : ℝ) • (D + (J.toEndomorphism y).comp (D.comp
                ((SmoothAlmostComplexStructure.ofComplexManifold ℂ S).toEndomorphism x)))))) = 0) :
    haveI : ContMDiffVectorBundle ∞ E' V 𝓘(ℝ, ℂ) :=
      Bundle.Pullback.contMDiffVectorBundle u.contMDiff
    (cov.fiberwiseChartVertical I' (Manifold.riemannianExpGraphTube
      (u := ⟨u, u.contMDiff.continuous⟩) u.contMDiff hU hr) ⟨x, v⟩).comp
        ((2⁻¹ : ℝ) • (D + (J.toEndomorphism y).comp (D.comp
          ((SmoothAlmostComplexStructure.ofComplexManifold ℂ S).toEndomorphism x)))) = 0 := by
  have : ContMDiffVectorBundle ∞ E' V 𝓘(ℝ, ℂ) := Bundle.Pullback.contMDiffVectorBundle u.contMDiff
  have hα := apply_apply_eq_of_zeroOnePart_eq_zero u J h
  set w : TotalSpace E' V := ⟨x, v⟩
  refine ContinuousLinearMap.ext fun c ↦ hinv.injective (Eq.trans ?_ (map_zero _).symm)
  refine (addConj_apply _ _ _ _ _ _ _).trans ?_
  have key := add_conj_apply_eq_zero (X := ℂ) (Y := E') (Z := E')
    (j := ((SmoothAlmostComplexStructure.ofComplexManifold ℂ S).toEndomorphism x).toLinearMap)
    (J₀ := (Ju x).toLinearMap)
    (J := (J.toEndomorphism (Manifold.riemannianExpGraphTube (u := ⟨u, u.contMDiff.continuous⟩)
      u.contMDiff hU hr w).2).toLinearMap)
    (P := (cov.fiberwiseChartVertical I' (Manifold.riemannianExpGraphTube
      (u := ⟨u, u.contMDiff.continuous⟩) u.contMDiff hU hr) w).toLinearMap)
    (L := (Manifold.fiberwiseDeriv 𝓘(ℝ, ℂ) I' (Manifold.riemannianExpGraphTube
      (u := ⟨u, u.contMDiff.continuous⟩) u.contMDiff hU hr) w).toLinearMap)
    (β := ((2⁻¹ : ℝ) • (D + (J.toEndomorphism y).comp (D.comp
      ((SmoothAlmostComplexStructure.ofComplexManifold ℂ S).toEndomorphism x)))).toLinearMap)
    ?_ ?_ ?_ hα c
  · refine Eq.trans (congrArg₂ (fun a b : E' ↦ a + b) ?_ rfl) key
    -- The two sides are the complex structures along `u` as a continuous and as a smooth map.
    exact (J.pullbackComplexStructure_apply_apply (⟨u, u.contMDiff.continuous⟩ : C(S, N)) x _).trans
      (J.pullbackComplexStructure_apply_apply u x _).symm
  · exact (SmoothAlmostComplexStructure.ofComplexManifold ℂ S).apply_apply x
  · exact cov.fiberwiseDeriv_fiberwiseChartVertical (by simp)
      (fun _ _ ↦ by rw [Manifold.riemannianExpGraphTube_apply]) hw
  · intro (c : TangentSpace 𝓘(ℝ, ℂ) x)
    refine (congrArg (fun y' ↦ (J.toEndomorphism y' (((2⁻¹ : ℝ) • (D + (J.toEndomorphism y).comp
      (D.comp ((SmoothAlmostComplexStructure.ofComplexManifold ℂ S).toEndomorphism x))))
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ S) x c)) : E')) hy).trans ?_
    -- `½ (D + J D i)` is the complex antilinear part of `D`.
    have hβ := (isComplexAntilinear_complexAntilinearPart
      ((SmoothAlmostComplexStructure.ofComplexManifold ℂ S).almostComplexStructureAt x).square_neg
      (J.almostComplexStructureAt y).square_neg D.toLinearMap).apply c
    simp only [complexAntilinearPart_apply,
      SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap,
      ContinuousLinearMap.coe_coe] at hβ
    exact (congrArg (J y) hβ).trans (((J.toEndomorphism y).map_neg _).trans
      ((congrArg Neg.neg (J.apply_apply y _)).trans (neg_neg _)))

/-- **Projecting to `(0,1)`-forms creates no zeros near `u`.** Let `u` be a smooth map from a closed
Riemann surface, with `u(S) ⊆ U`, and let `p > 2`. For every `ξ` in a neighbourhood of `0` in
`W^{1,p}(u^* TN)`, the `(0,1)`-part of the Cauchy–Riemann section in the exponential chart at `u`
vanishes at `ξ` exactly when the section itself does. The map `u` need not be pseudoholomorphic. -/
theorem eventually_zeroOneCauchyRiemannExpChart_eq_zero_iff (huU : ∀ x, u x ∈ U) :
    ∀ᶠ ξ in 𝓝 (0 : SobolevSection A volume p 1),
      zeroOneCauchyRiemannExpChart u J A B cov hp hU hr ξ = 0 ↔
        cauchyRiemannExpChart (A := A) (u := ⟨u, u.contMDiff.continuous⟩) u.contMDiff
          (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J cov hp hU hr ξ = 0 := by
  have : ContMDiffVectorBundle ∞ E' V 𝓘(ℝ, ℂ) := Bundle.Pullback.contMDiffVectorBundle u.contMDiff
  have hc : HasContinuousRepresentatives A volume p 1 := .of_finrank_lt hp
  have hO := (isOpen_setOfPred_forall_mk_toSection_mem hc (isOpen_interior
    (s := {w | (addConj (u := ⟨u, u.contMDiff.continuous⟩) u.contMDiff J cov hU hr
      w).IsInvertible}))).mem_nhds (x := 0) (by
        intro x
        rw [toSection_zero hc]
        exact mem_interior_iff_mem_nhds.2 (eventually_isInvertible_addConj
          (u := ⟨u, u.contMDiff.continuous⟩) u.contMDiff J cov hU hr
            (Metric.pos_of_mem_ball (hr (u x) (huU x)).zero_mem) (huU x)))
  have hsrc := (isOpen_expChart_source (A := A) (u := ⟨u, u.contMDiff.continuous⟩) u.contMDiff hc
    hU hr).mem_nhds (zero_mem_expChart_source (u := ⟨u, u.contMDiff.continuous⟩) u.contMDiff hc
      hU hr huU)
  filter_upwards [hO, hsrc] with ξ hξO hξ
  rw [zeroOneCauchyRiemannExpChart_def]
  refine ⟨fun h ↦ ?_, fun h ↦ by
    rw [h, (pullbackFiberOneFormEquivL u J A B p).map_zero, map_zero]⟩
  have := A.compactSpace
  have : SecondCountableTopology S := ChartedSpace.secondCountable_of_sigmaCompact ℂ S
  have htarget := (expChart (A := A) (u := ⟨u, u.contMDiff.continuous⟩) u.contMDiff hc hU
    hr).map_source hξ
  rw [expChart_target] at htarget
  obtain ⟨Df, hDf⟩ := htarget.1.exists_hasWeakMFDerivMap
  have hrep := represents_cauchyRiemannExpChart (A := A) (u := ⟨u, u.contMDiff.continuous⟩)
    u.contMDiff (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J cov hp hU hr hξ hDf
  have h01 : (zeroOnePartSobolevL B volume p 0 (pullbackFiberOneFormEquivL u J A B p
      (cauchyRiemannExpChart (u := ⟨u, u.contMDiff.continuous⟩) u.contMDiff
        (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J cov hp hU hr ξ)) :
          SobolevSection B.tangentHom volume p 0) = 0 := congrArg Subtype.val h
  have hrep' := Represents.pullbackFiberOneFormEquivL (B := B) u J hrep
  rw [(show SobolevSection.Represents _ _ from
    fun i ↦ chartValueL_zeroOnePartSobolevL_ae_coord (hrep' i)).eq_zero_iff] at h01
  rw [hrep.eq_zero_iff]
  filter_upwards [h01] with x hx
  have hws : TotalSpace.mk' E' (E := V) x (toSection ξ x) ∈ (Manifold.riemannianExpGraphTube
      (u := ⟨u, u.contMDiff.continuous⟩) u.contMDiff hU hr).source := by
    rw [expChart_source] at hξ
    exact (Manifold.mem_riemannianExpGraphTube_source hr u.contMDiff hU).2 (hξ x)
  -- The base point of the chart in `N` is the value at `x` of the map `exp_u ξ`.
  exact comp_eq_zero_of_zeroOnePart_eq_zero u J cov hU hr hws (interior_subset (hξO x))
    ((congrArg Prod.snd (Manifold.riemannianExpGraphTube_apply hr u.contMDiff hU _)).trans
      (expChart_apply (u := ⟨u, u.contMDiff.continuous⟩) u.contMDiff hc hU hr ξ x).symm) hx

/-- **The zeros of the `(0,1)`-part near `u` are the pseudoholomorphic curves near `u`.** Let `u` be
a smooth map from a closed Riemann surface, with `u(S) ⊆ U`, and let `p > 2`. For every `ξ` in a
neighbourhood of `0` in `W^{1,p}(u^* TN)`, the `(0,1)`-part of the Cauchy–Riemann section in the
exponential chart at `u` vanishes at `ξ` exactly when the map `x ↦ exp_{u x} (ξ x)` is a smooth
pseudoholomorphic curve. The map `u` need not be pseudoholomorphic. -/
theorem eventually_zeroOneCauchyRiemannExpChart_eq_zero_iff_contMDiff_and_isPseudoholomorphic
    (huU : ∀ x, u x ∈ U) :
    ∀ᶠ ξ in 𝓝 (0 : SobolevSection A volume p 1),
      zeroOneCauchyRiemannExpChart u J A B cov hp hU hr ξ = 0 ↔
        ContMDiff 𝓘(ℝ, ℂ) I' ∞ (expChart (A := A) (u := ⟨u, u.contMDiff.continuous⟩) u.contMDiff
          (.of_finrank_lt hp) hU hr ξ) ∧
        IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J
          (expChart (A := A) (u := ⟨u, u.contMDiff.continuous⟩) u.contMDiff
            (.of_finrank_lt hp) hU hr ξ) := by
  filter_upwards [(isOpen_expChart_source (A := A) (u := ⟨u, u.contMDiff.continuous⟩) u.contMDiff
      (.of_finrank_lt hp) hU hr).mem_nhds (zero_mem_expChart_source
        (u := ⟨u, u.contMDiff.continuous⟩) u.contMDiff (.of_finrank_lt hp) hU hr huU),
    eventually_zeroOneCauchyRiemannExpChart_eq_zero_iff (B := B) u J cov hp hU hr huU] with ξ hξ h
  exact h.trans (cauchyRiemannExpChart_eq_zero_iff_contMDiff_and_isPseudoholomorphic
    (u := ⟨u, u.contMDiff.continuous⟩) u.contMDiff J cov hp hU hr hξ)

/-- The `(0,1)`-part of the Cauchy–Riemann section in the exponential chart at a smooth map `u` from
a closed Riemann surface, with `u(S) ⊆ U` and `p > 2`, vanishes at the zero section exactly when
`u` is pseudoholomorphic. -/
theorem zeroOneCauchyRiemannExpChart_zero_eq_zero_iff_isPseudoholomorphic (huU : ∀ x, u x ∈ U) :
    zeroOneCauchyRiemannExpChart u J A B cov hp hU hr 0 = 0 ↔
      IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J u :=
  (eventually_zeroOneCauchyRiemannExpChart_eq_zero_iff u J cov hp hU hr huU).self_of_nhds.trans
    (cauchyRiemannExpChart_zero_eq_zero_iff_isPseudoholomorphic (u := ⟨u, u.contMDiff.continuous⟩)
      u.contMDiff _ J cov hp hU hr huU)

end SobolevSection

end TauCeti
