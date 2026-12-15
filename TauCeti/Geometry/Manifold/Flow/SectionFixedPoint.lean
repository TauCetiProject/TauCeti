/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import TauCeti.Geometry.Manifold.Flow.Parametric
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.ProjKerAlong
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Fredholm.LevelSet.FiniteDimensional
import TauCeti.Geometry.Manifold.Boundary.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred

/-!
# The closed-orbit equation on a transverse section

Let `V` be a family of vector fields on a boundaryless manifold `M` modelled on a
finite-dimensional space `E`, indexed by a finite-dimensional space `Λ`, and let `p` lie on a
closed orbit of `V 0` of period `T₀` with `V 0 p ≠ 0`. The density step of the Kupka–Smale theorem
(`TauCeti.exists_ae_not_hasEigenvalue_returnDerivative_flowOf_of_range_sup_span_eq_top`) solves the
closed-orbit equation `Φ^{V w}_t(x) = x` in the unknowns `(t, x)`, which has one more unknown than
equations, so the parametric transversality theorem needs the family to be `C²` there. This file
removes the time translation by restricting the unknown to a transverse section, and proves the
same conclusion for `C¹` families.

**The section equation.** Choose a linear form `ℓ` on `E` with `ℓ (V 0 p) ≠ 0` and cut out the
section `{ℓ ∘ φ = ℓ (φ p)}` through `p`, with `φ` the extended chart at `p`. The return branches
`P_w` of the fields `V w` to this section near `(0, p)` are the transition map of the vertical field
`(w, x) ↦ (0, V w x)` on `Λ × M` (`TauCeti.verticalField`), so they form a `C¹` family. Read in the
chart, the fixed points of `P_w` on the section are the zeros of

`F(y, w) = π (φ (P_w (φ⁻¹ (φ p + y))) - (φ p + y))`,  `y ∈ ker ℓ`,

where `π` is the projection of `E` onto `ker ℓ` along `V 0 p`. Both its unknown `y` and its value
lie in `ker ℓ`, so the parametric transversality theorem
(`TauCeti.exists_mem_nhds_addHaar_setOf_exists_not_surjective_fderiv_comp_inl_eq_zero`) applies at
regularity `C¹`.

* `F` is `C¹` at the origin and vanishes there.
* Its derivative in the parameter `w'` at the origin is `π (D w')`, where `D` is the derivative of
  `w ↦ Φ^{V w}_{T₀}(p)`: the change of the hitting time only adds a multiple of `V 0 p`, which `π`
  kills. So `F` is submersive at the origin when `D` and `V 0 p` span `T_p M`.
* At a zero `(y, w)` of `F` near the origin, the point `x = φ⁻¹ (φ p + y)` is a fixed point of
  `P_w`, and the derivative of `F` in `y` is `DP_w - 1` read on `ker ℓ`. If it is onto, it is
  injective, so `1` is not an eigenvalue of the linearized return map of `x`.

Every closed orbit near `p` with period near `T₀` meets the section near `p`, at a point where its
nondegeneracy can be read off; by `TauCeti.hasEigenvalue_returnDerivative_iff` nondegeneracy does
not depend on the section or the base point on the orbit.

## Main results

* `TauCeti.flowOf_sectionEquation` gives the equation on the kernel of a transverse form,
  its regularity, the local correspondence between zeros and returns, and both partial
  derivatives. It works for Banach model and parameter spaces.
* `TauCeti.exists_ae_not_hasEigenvalue_returnDerivative_flowOf_of_range_sup_span_eq_top_of_ne_zero`:
  for a `C¹` family `V` whose parameter derivative at a closed orbit of `V 0` through a point
  `p` with `V 0 p ≠ 0` spans `T_p M` together with the field, for almost every small `w`, every
  closed orbit of `V w` through a point near `p` with period near `T₀` is nondegenerate.

## References

* M. M. Peixoto, *On an approximation theorem of Kupka and Smale*, J. Differential Equations 3
  (1967), 214–227, §2.
* J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*, Springer 1982, Chapter 3, §§3–4
  (the Poincaré map and the Kupka–Smale theorem).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Manifold Topology ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ℓ : E →L[ℝ] ℝ}

variable {H M : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M]

/-! ### The transverse section in chart coordinates -/

/-- The function `x ↦ ℓ (φ x)` cutting out the section, with `φ` the extended chart at `p`. -/
private def sectionFun (p : M) (ℓ : E →L[ℝ] ℝ) : M → ℝ :=
  fun x ↦ ℓ (extChartAt I p x)

/-- The point of `M` with coordinates `φ p + y` in the extended chart `φ` at `p`. -/
private def sectionPoint (p : M) (y : E) : M :=
  (extChartAt I p).symm (extChartAt I p p + y)

private theorem sectionPoint_zero {p : M} : sectionPoint (I := I) p 0 = p := by
  simp [sectionPoint]

variable [IsManifold I 1 M] {p : M}

private theorem contMDiffAt_sectionFun {x : M} (hx : x ∈ (extChartAt I p).source) :
    ContMDiffAt I 𝓘(ℝ) 1 (sectionFun (I := I) p ℓ) x :=
  ℓ.contDiff.contMDiff.contMDiffAt.comp x (contMDiffAt_extChartAt' (by simpa using hx))

private theorem mvfderiv_sectionFun_apply {x : M} (hx : x ∈ (extChartAt I p).source)
    (u : TangentSpace I x) :
    mvfderiv I (sectionFun (I := I) p ℓ) x u = ℓ (mfderiv I 𝓘(ℝ, E) (extChartAt I p) x u) := by
  have h := mvfderiv_comp_apply (g := ℓ) (f := extChartAt I p) x
    ℓ.differentiable.differentiableAt.mdifferentiableAt
    (mdifferentiableAt_extChartAt (by simpa using hx)) u
  simp only [mvfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at h
  exact h

/-- The section is transverse to any vector on which the defining form is nonzero. -/
private theorem mvfderiv_sectionFun_self_ne_zero {v : TangentSpace I p} (hℓ : ℓ v ≠ 0) :
    mvfderiv I (sectionFun (I := I) p ℓ) p v ≠ 0 := by
  rw [mvfderiv_sectionFun_apply (mem_extChartAt_source p), mfderiv_extChartAt_self]
  exact hℓ

/-! ### The vertical field and its return branches -/

section Family

variable [T2Space M] [BoundarylessManifold I M]
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  {V : Λ → (x : M) → TangentSpace I x} {T₀ : ℝ}

variable (hV : ContMDiff (𝓘(ℝ, Λ).prod I) I.tangent 1
  (fun z : Λ × M ↦ (⟨z.2, V z.1 z.2⟩ : TangentBundle I M)))
variable (hV₀ : CMDiff 1 (fun x ↦ (⟨x, V 0 x⟩ : TangentBundle I M)))
variable (hP : (T₀, p) ∈ flowDomain (V 0)) (hp : flowOf (V 0) T₀ p = p)
  (hℓ : ℓ (V 0 p) ≠ 0)

include hV₀ hp in
private theorem flowOf_verticalField_base :
    flowOf (verticalField 𝓘(ℝ, Λ) V) T₀ (0, p) = (0, p) := by
  rw [flowOf_verticalField hV₀, hp]

include hV hP hp hℓ in
/-- The hypotheses of the hitting-time and transition API for the vertical field at `(0, p)`. -/
private theorem sectionData :
    CMDiff 1 (fun z : Λ × M ↦
        (⟨z, verticalField 𝓘(ℝ, Λ) V z⟩ : TangentBundle (𝓘(ℝ, Λ).prod I) (Λ × M))) ∧
      (T₀, ((0 : Λ), p)) ∈ flowDomain (verticalField 𝓘(ℝ, Λ) V) ∧
      ContMDiffAt (𝓘(ℝ, Λ).prod I) 𝓘(ℝ) 1 (sectionFun (I := I) p ℓ ∘ Prod.snd)
        (flowOf (verticalField 𝓘(ℝ, Λ) V) T₀ (0, p)) ∧
      mvfderiv (𝓘(ℝ, Λ).prod I) (sectionFun (I := I) p ℓ ∘ Prod.snd)
        (flowOf (verticalField 𝓘(ℝ, Λ) V) T₀ (0, p))
        (verticalField 𝓘(ℝ, Λ) V (flowOf (verticalField 𝓘(ℝ, Λ) V) T₀ (0, p))) ≠ 0 := by
  rw [flowOf_verticalField_base (hV.apply_param 0) hp]
  exact ⟨contMDiff_verticalField hV, mem_flowDomain_verticalField_iff.2 hP,
    (contMDiffAt_sectionFun (mem_extChartAt_source p)).comp _ contMDiffAt_snd,
    by rw [mvfderiv_comp_snd_verticalField]; exact mvfderiv_sectionFun_self_ne_zero hℓ⟩

section Banach

variable [CompleteSpace E] [CompleteSpace Λ]

/-- The hitting time of the vertical field of `V` at the level `{ℓ ∘ φ = ℓ (φ p)}`, near `T₀` and
`(0, p)`. -/
private def sectionTime (V : Λ → (x : M) → TangentSpace I x) (p : M) (T₀ : ℝ)
    (ℓ : E →L[ℝ] ℝ) : Λ × M → ℝ :=
  flowHittingTime (verticalField 𝓘(ℝ, Λ) V) (sectionFun (I := I) p ℓ ∘ Prod.snd) T₀ (0, p)

/-- The family of return branches of the fields `V w` to the section `{ℓ ∘ φ = ℓ (φ p)}`, as the
transition map of the vertical field. -/
private def sectionReturn (V : Λ → (x : M) → TangentSpace I x) (p : M) (T₀ : ℝ)
    (ℓ : E →L[ℝ] ℝ) : Λ × M → Λ × M :=
  flowTransition (verticalField 𝓘(ℝ, Λ) V) (sectionFun (I := I) p ℓ ∘ Prod.snd) T₀ (0, p)

/-- **The fixed-point equation of the return branches on the section**, read in the chart `φ` at
`p`: for `y ∈ ker ℓ`, the displacement `φ (P_w (φ⁻¹ (φ p + y))) - (φ p + y)` of the return branch
`P_w` of `V w`, projected to `ker ℓ` by `π`. Its unknown and its value both lie in `ker ℓ`. -/
private def sectionEquation (V : Λ → (x : M) → TangentSpace I x) (p : M) (T₀ : ℝ)
    (ℓ : E →L[ℝ] ℝ) (π : E →L[ℝ] LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)) :
    LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) × Λ → LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) :=
  fun z ↦ π (extChartAt I p (sectionReturn V p T₀ ℓ (z.2, sectionPoint (I := I) p z.1)).2 -
    extChartAt I p p - z.1)

private theorem sectionReturn_apply {w : Λ}
    (hw : CMDiff 1 (fun y ↦ (⟨y, V w y⟩ : TangentBundle I M))) (x : M) :
    sectionReturn V p T₀ ℓ (w, x) = (w, flowOf (V w) (sectionTime V p T₀ ℓ (w, x)) x) := by
  rw [sectionReturn, sectionTime, flowTransition_apply, flowOf_verticalField hw]

include hV₀ hp in
private theorem sectionReturn_base : sectionReturn V p T₀ ℓ (0, p) = (0, p) := by
  rw [sectionReturn, flowTransition_self, flowOf_verticalField_base hV₀ hp]

include hV₀ hp in
private theorem sectionEquation_zero (π : E →L[ℝ] LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)) :
    sectionEquation V p T₀ ℓ π 0 = 0 := by
  simp [sectionEquation, sectionPoint_zero, sectionReturn_base hV₀ hp]

/-! ### Regularity and the parameter derivative -/

section Parameter

include hV hP hp

include hℓ in
/-- The section equation is `C¹` at the origin. -/
private theorem contDiffAt_sectionEquation (π : E →L[ℝ] LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)) :
    ContDiffAt ℝ 1 (sectionEquation V p T₀ ℓ π) 0 := by
  obtain ⟨hVv, hT, hg, hgv⟩ := sectionData hV hP hp hℓ
  set φ := extChartAt I p
  have hsub : ContDiff ℝ 1 (fun z : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) × Λ ↦ (z.1 : E)) :=
    (LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)).subtypeL.contDiff.comp contDiff_fst
  have hsymm : ContMDiffAt 𝓘(ℝ, E) I 1 φ.symm
      (φ p + ((0 : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) × Λ).1 : E)) := by
    simp only [Prod.fst_zero, ZeroMemClass.coe_zero, add_zero]
    exact (contMDiffOn_extChartAt_symm p).contMDiffAt
      (ModelWithCorners.extChartAt_target_mem_nhds_of_isInteriorPoint
        (k := 1) one_ne_zero p (mem_extChartAt_source p) BoundarylessManifold.isInteriorPoint)
  have hι : ContMDiffAt 𝓘(ℝ, LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) × Λ) (𝓘(ℝ, Λ).prod I) 1
      (fun z : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) × Λ ↦ (z.2, sectionPoint p (z.1 : E))) 0 :=
    contDiff_snd.contMDiff.contMDiffAt.prodMk
      (hsymm.comp (0 : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) × Λ)
        (f := fun z : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) × Λ ↦ φ p + (z.1 : E))
        (contDiff_const.add hsub).contMDiff.contMDiffAt)
  have hR := (contMDiffAt_flowTransition le_rfl hVv hT hg hgv).comp_of_eq hι
    (by simp [sectionPoint_zero])
  have h2 : ContMDiffAt 𝓘(ℝ, LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) × Λ) 𝓘(ℝ, E) 1
      (fun z : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) × Λ ↦
        φ (sectionReturn V p T₀ ℓ (z.2, sectionPoint p (z.1 : E))).2) 0 :=
    contMDiffAt_extChartAt.comp_of_eq (contMDiffAt_snd.comp _ hR)
      (by simp [sectionPoint_zero, sectionReturn_base (hV.apply_param 0) hp])
  rw [contMDiffAt_iff_contDiffAt] at h2
  exact π.contDiff.contDiffAt.comp _ ((h2.sub (contDiffAt_const (c := φ p))).sub hsub.contDiffAt)

/-- **The parameter derivative of the section equation.** At the origin, the derivative of the
section equation in the direction of a parameter `w'` is `π (D w')`, where `D` is the derivative
of `w ↦ Φ^{V w}_{T₀}(p)`: the change of the hitting time only adds a multiple of `V 0 p`, which
`π` kills. The derivative `D` is read in the model space `E`. -/
private theorem fderiv_sectionEquation_zero_inr (hℓ : ℓ (V 0 p) ≠ 0) {D : Λ →L[ℝ] E}
    (hD : HasMFDerivAt 𝓘(ℝ, Λ) I (fun w ↦ flowOf (V w) T₀ p) 0 D) (w' : Λ) :
    fderiv ℝ (sectionEquation V p T₀ ℓ (ℓ.projKerAlong (V 0 p) hℓ)) 0 (0, w') =
      ℓ.projKerAlong (V 0 p) hℓ (D w') := by
  obtain ⟨hVv, hT, hg, hgv⟩ := sectionData hV hP hp hℓ
  set π := ℓ.projKerAlong (V 0 p) hℓ
  -- The hitting time `σ` of the points `(w, p)`.
  set σ : Λ → ℝ := fun w ↦ sectionTime V p T₀ ℓ (w, p)
  have hσ : DifferentiableAt ℝ σ 0 := by
    have h := (contMDiffAt_flowHittingTime le_rfl hVv hT hg hgv).comp (0 : Λ)
      (contMDiffAt_id.prodMk contMDiffAt_const :
        ContMDiffAt 𝓘(ℝ, Λ) (𝓘(ℝ, Λ).prod I) 1 (fun w : Λ ↦ (w, p)) 0)
    rw [contMDiffAt_iff_contDiffAt] at h
    exact h.differentiableAt (by simp)
  have hσ0 : σ 0 = T₀ := flowHittingTime_self ..
  -- The flow from `p` read in the chart, and its partial derivatives.
  have hΨ := hasFDerivAt_extChartAt_flowOf_param hV hP hp hD
  rw [← hσ0] at hΨ
  -- The derivative along the parameter, computed through `Ψ` and `σ`.
  have hS : DifferentiableAt ℝ (sectionEquation V p T₀ ℓ π)
      ((0 : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)), (0 : Λ)) := by
    rw [Prod.mk_zero_zero]
    exact (contDiffAt_sectionEquation hV hP hp hℓ π).differentiableAt (by simp)
  have hslice := (π.hasFDerivAt.comp (0 : Λ)
    ((hΨ.comp_graph hσ.hasFDerivAt).sub_const (extChartAt I p p))).congr_of_eventuallyEq
      (f₁ := fun w ↦ sectionEquation V p T₀ ℓ π (0, w))
      (Eventually.of_forall fun w ↦ by
        simp [sectionEquation, sectionPoint_zero, sectionReturn_apply (hV.apply_param w), σ])
  have h := congrArg (· w') ((fderiv_slice_right hS).symm.trans hslice.fderiv)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_id', id_eq, Prod.mk_zero_zero] at h
  rw [h, ContinuousLinearMap.coprod_apply, map_add, add_eq_left]
  -- `π` kills the multiple of the field added by the change of the hitting time.
  exact (π.map_smul _ (V 0 p)).trans (by rw [ℓ.projKerAlong_apply_self _ hℓ, smul_zero])

/-- **The section equation is submersive at the origin** when the parameter derivative `D` of
`w ↦ Φ^{V w}_{T₀}(p)` and the field `V 0 p` span the tangent space. -/
private theorem surjective_fderiv_sectionEquation (hℓ : ℓ (V 0 p) ≠ 0)
    {D : Λ →L[ℝ] E}
    (hD : HasMFDerivAt 𝓘(ℝ, Λ) I (fun w ↦ flowOf (V w) T₀ p) 0 D)
    (hDrange : LinearMap.range (D : Λ →ₗ[ℝ] E) ⊔ (ℝ ∙ (V 0 p : E)) = ⊤) :
    Surjective (fderiv ℝ (sectionEquation V p T₀ ℓ (ℓ.projKerAlong (V 0 p) hℓ)) 0) := by
  intro k
  -- Write `k = D w' + c • V 0 p`.
  have hk : (k : E) ∈ (⊤ : Submodule ℝ E) := Submodule.mem_top
  rw [← hDrange] at hk
  obtain ⟨a, ⟨w', rfl⟩, b, hb, hab⟩ := Submodule.mem_sup.1 hk
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hb
  refine ⟨(0, w'), ?_⟩
  rw [fderiv_sectionEquation_zero_inr hV hP hp hℓ hD, ← ℓ.projKerAlong_apply_idem _ hℓ k,
    ← hab, map_add]
  symm
  apply add_eq_left.mpr
  exact ((ℓ.projKerAlong (V 0 p) hℓ).map_smul c (V 0 p)).trans
    (by rw [ℓ.projKerAlong_apply_self _ hℓ, smul_zero])

end Parameter

/-! ### Zeros and the derivative along the section -/

/-- **Zeros of the section equation are fixed points.** If `(y, w)` is a zero of the section
equation and the trajectory of `x = φ⁻¹ (φ p + y)` reaches the section at its hitting time `τ` at a
point of the chart, then `x` returns to itself at time `τ`. -/
private theorem flowOf_eq_of_sectionEquation_eq_zero (hℓ : ℓ (V 0 p) ≠ 0)
    {y : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)} {w : Λ} {x : M} (hx : sectionPoint (I := I) p y = x)
    (hw : CMDiff 1 (fun z ↦ (⟨z, V w z⟩ : TangentBundle I M)))
    {τ : ℝ} (hτ : sectionTime V p T₀ ℓ (w, x) = τ)
    (htgt : extChartAt I p p + (y : E) ∈ (extChartAt I p).target)
    (hlevel : sectionFun (I := I) p ℓ (flowOf (V w) τ x) = sectionFun (I := I) p ℓ p)
    (hretsrc : flowOf (V w) τ x ∈ (extChartAt I p).source)
    (hS0 : sectionEquation V p T₀ ℓ (ℓ.projKerAlong (V 0 p) hℓ) (y, w) = 0) :
    flowOf (V w) τ x = x := by
  subst hx hτ
  set φ := extChartAt I p
  set π := ℓ.projKerAlong (V 0 p) hℓ
  have hφx : φ (sectionPoint (I := I) p y) = φ p + y := φ.right_inv htgt
  set x := sectionPoint (I := I) p (y : E)
  set τ := sectionTime V p T₀ ℓ (w, x)
  have h0 : π (φ (flowOf (V w) τ x) - φ p - y) = 0 := by
    simpa only [sectionEquation, sectionReturn_apply hw] using hS0
  -- The displacement lies in `ker ℓ`, where `π` is the identity.
  have hΔ : φ (flowOf (V w) τ x) - φ p - (y : E) ∈ LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) := by
    have hy := LinearMap.mem_ker.1 y.property
    rw [ContinuousLinearMap.coe_coe] at hy
    unfold sectionFun at hlevel
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, map_sub, hlevel, hy, sub_self,
      sub_zero]
  have h1 := ℓ.projKerAlong_apply_idem _ hℓ ⟨_, hΔ⟩
  rw [h0] at h1
  have h2 : φ (flowOf (V w) τ x) = φ x := by
    rw [hφx]
    have := congrArg Subtype.val h1
    simp only [ZeroMemClass.coe_zero] at this
    rw [sub_sub, eq_comm, sub_eq_zero] at this
    exact this
  exact φ.injOn hretsrc (φ.map_target htgt) h2

/-- Near `y`, the section equation at the parameter `w` reads the transition map `P` of `V w`
which agrees near `φ⁻¹ (φ p + y)` with the return branch of the vertical field:
`F (y', w) = π (φ (P (φ⁻¹ (φ p + y'))) - φ p - y')`. -/
private theorem sectionEquation_eventuallyEq (π : E →L[ℝ] LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ))
    {y : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)} {w : Λ} {P : M → M}
    (htgt : extChartAt I p p + (y : E) ∈ (extChartAt I p).target)
    (hgerm : (fun x' ↦ (sectionReturn V p T₀ ℓ (w, x')).2) =ᶠ[𝓝 (sectionPoint (I := I) p y)] P) :
    (fun y' ↦ sectionEquation V p T₀ ℓ π (y', w)) =ᶠ[𝓝 y] fun y' ↦
      π (extChartAt I p (P ((extChartAt I p).symm (extChartAt I p p + y'))) - extChartAt I p p -
        y') := by
  have hcont : ContinuousAt
      (fun y' : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) ↦ sectionPoint (I := I) p (y' : E)) y :=
    (continuousAt_extChartAt_symm'' htgt).comp
      (f := fun y' : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) ↦ extChartAt I p p + (y' : E))
      (continuous_const.add continuous_subtypeVal).continuousAt
  filter_upwards [hcont.preimage_mem_nhds hgerm] with y' hy'
  exact congrArg (fun q ↦ π (extChartAt I p q - extChartAt I p p - (y' : E))) hy'

/-- At a fixed point of a differentiable return germ `P`, the derivative in the section
direction `dφ ξ` is `π (dφ (DP ξ) - dφ ξ)`. -/
private theorem fderiv_sectionEquation_inl_apply (π : E →L[ℝ] LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ))
    {y : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)} {w : Λ} {x : M} (hx : sectionPoint (I := I) p y = x)
    (htgt : extChartAt I p p + (y : E) ∈ (extChartAt I p).target)
    {P : M → M} (hPx : P x = x) (hPd : MDifferentiableAt I I P x)
    (hgerm : (fun x' ↦ (sectionReturn V p T₀ ℓ (w, x')).2) =ᶠ[𝓝 x] P)
    (hSdiff : DifferentiableAt ℝ (sectionEquation V p T₀ ℓ π) (y, w))
    (ξ : TangentSpace I x) (hAξ : ℓ (mfderiv I 𝓘(ℝ, E) (extChartAt I p) x ξ) = 0) :
    (fderiv ℝ (sectionEquation V p T₀ ℓ π) (y, w)).comp
        (ContinuousLinearMap.inl ℝ (LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)) Λ) ⟨_, hAξ⟩ =
      π (mfderiv I 𝓘(ℝ, E) (extChartAt I p) x (mfderiv I I P x ξ) -
        mfderiv I 𝓘(ℝ, E) (extChartAt I p) x ξ) := by
  set φ := extChartAt I p
  set Ksub := (LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)).subtypeL
  have hxsrc : x ∈ φ.source := hx ▸ φ.map_target htgt
  have hφx : φ x = φ p + y := by rw [← hx]; exact φ.right_inv htgt
  have hφd : MDifferentiableAt I 𝓘(ℝ, E) φ x :=
    mdifferentiableAt_extChartAt (by simpa [φ] using hxsrc)
  -- Differentiate the coordinate expression once, then use the chart chain rule on `dφ ξ`.
  have hd : DifferentiableAt ℝ ((φ ∘ P) ∘ φ.symm) (φ p + y) := by
    have htarget := ModelWithCorners.extChartAt_target_mem_nhds_of_isInteriorPoint
      (k := 1) one_ne_zero p hxsrc BoundarylessManifold.isInteriorPoint
    rw [hφx] at htarget
    have hsymm := ((contMDiffOn_extChartAt_symm (I := I) (n := 1) p).contMDiffAt
      htarget).mdifferentiableAt one_ne_zero
    exact mdifferentiableAt_iff_differentiableAt.mp
      ((hφd.comp_of_eq x hPd hPx).comp_of_eq _ hsymm hx)
  have hcoord : fderiv ℝ ((φ ∘ P) ∘ φ.symm) (φ p + y) (mfderiv I 𝓘(ℝ, E) φ x ξ) =
      mfderiv I 𝓘(ℝ, E) φ x (mfderiv I I P x ξ) := by
    rw [← hφx] at hd ⊢
    rw [← mfderiv_comp_apply_of_eq x hφd hPd hPx,
      mfderiv_eq_fderiv_comp_mfderiv_extChartAt hxsrc hd]
    rfl
  have hf := hd.hasFDerivAt.comp y (Ksub.hasFDerivAt.const_add (φ p))
  rw [← hx] at hgerm
  have hslice := (π.hasFDerivAt.comp y ((hf.sub_const (φ p)).sub
    Ksub.hasFDerivAt)).congr_of_eventuallyEq (sectionEquation_eventuallyEq π htgt hgerm)
  rw [← fderiv_slice_left hSdiff, hslice.fderiv]
  simp only [ContinuousLinearMap.comp_apply, sub_apply, Submodule.subtypeL_apply, Ksub]
  exact congrArg π (congrArg₂ (fun a b : E ↦ a - b) hcoord rfl)

/-! ### Nearby returns and entry into the section -/

include hV

include hP hp in
/-- **The return branches near `(0, p)`.** For `(w, x)` near `(0, p)`, the trajectory of `x` under
`V w` starts and ends in the chart at `p` and reaches the section at time `τ`. The level of
`sectionFun` through `x` is transverse to `V w` there, and the vertical return branch agrees
near `x` with the transition map of `V w` from `x` at time `τ`. -/
private theorem eventually_sectionReturn (hℓ : ℓ (V 0 p) ≠ 0) :
    ∀ᶠ q : Λ × M in 𝓝 (0, p), q.2 ∈ (extChartAt I p).source ∧
      (sectionTime V p T₀ ℓ q, q.2) ∈ flowDomain (V q.1) ∧
      sectionFun (I := I) p ℓ (flowOf (V q.1) (sectionTime V p T₀ ℓ q) q.2) =
        sectionFun (I := I) p ℓ p ∧
      flowOf (V q.1) (sectionTime V p T₀ ℓ q) q.2 ∈ (extChartAt I p).source ∧
      ContMDiffAt I 𝓘(ℝ) 1 (sectionFun (I := I) p ℓ) q.2 ∧
      mvfderiv I (sectionFun (I := I) p ℓ) q.2 (V q.1 q.2) ≠ 0 ∧
      (fun x ↦ (sectionReturn V p T₀ ℓ (q.1, x)).2) =ᶠ[𝓝 q.2]
        flowTransition (V q.1) (sectionFun (I := I) p ℓ) (sectionTime V p T₀ ℓ q) q.2 := by
  obtain ⟨hVv, hT, hg, hgv⟩ := sectionData hV hP hp hℓ
  have hgp : ContMDiffAt I 𝓘(ℝ) 1 (sectionFun (I := I) p ℓ) p :=
    contMDiffAt_sectionFun (mem_extChartAt_source p)
  have hgvp : mvfderiv I (sectionFun (I := I) p ℓ) p (V 0 p) ≠ 0 :=
    mvfderiv_sectionFun_self_ne_zero hℓ
  have hR : ContinuousAt (sectionReturn V p T₀ ℓ) (0, p) :=
    continuousAt_flowTransition hVv hT hg hgv
  have hret : ∀ᶠ q in 𝓝 ((0 : Λ), p), (sectionReturn V p T₀ ℓ q).2 ∈ (extChartAt I p).source :=
    (continuousAt_snd.comp hR).preimage_mem_nhds ((isOpen_extChartAt_source p).mem_nhds (by
      rw [comp_apply, sectionReturn_base (hV.apply_param 0) hp]
      exact mem_extChartAt_source p))
  have hgerm := (tendsto_flowHittingTime_prodMk (v := verticalField 𝓘(ℝ, Λ) V)
    (g := sectionFun (I := I) p ℓ ∘ Prod.snd) (T := T₀) (p := ((0 : Λ), p))).eventually
      (eventually_eventuallyEq_snd_flowTransition_verticalField hV hP (by rwa [hp])
        (by rwa [hp]))
  filter_upwards [eventually_flowHittingTime hVv hT hg hgv, hret,
    eventually_contMDiffAt_and_mvfderiv_apply_ne_zero hV.continuous.continuousAt hgp hgvp, hgerm,
    continuousAt_snd.preimage_mem_nhds ((isOpen_extChartAt_source (I := I) p).mem_nhds
      (mem_extChartAt_source (I := I) p))] with ⟨w, x⟩ ⟨hdom, hlevel⟩ hretx ⟨hgx, hgvx⟩ hgermx hx
  rw [flowOf_verticalField (hV.apply_param w), flowOf_verticalField_base (hV.apply_param 0) hp,
    comp_apply, comp_apply] at hlevel
  rw [sectionReturn_apply (hV.apply_param w)] at hretx
  exact ⟨hx, mem_flowDomain_verticalField_iff.1 hdom, hlevel, hretx, hgx, hgvx,
    hgermx (by rw [hp]; exact hlevel)⟩

include hP hp in
/-- **The transverse-section equation for a family of flows.** In the chart `φ` at `p`, write
`X y = φ⁻¹ (φ p + y)` for the point of the section with coordinate `y ∈ ker ℓ`. The equation
`S` projects the displacement of the return branch to the same kernel. It is `C¹` at zero,
vanishes there and has parameter derivative `π ∘ D` for the fixed-time parameter derivative `D`.

For nearby `(y, w)`, the trajectory from `X y` hits the section at time `τ`. The equation
vanishes exactly when this is a return to `X y`. At such a zero the derivative along the
section is the projected difference of the transition derivative and the identity, read
in the chart. -/
theorem flowOf_sectionEquation (hℓ : ℓ (V 0 p) ≠ 0) :
    let φ := extChartAt I p
    let g := fun x ↦ ℓ (φ x)
    let π := ℓ.projKerAlong (V 0 p) hℓ
    let K := LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)
    let X := fun y : K ↦ φ.symm (φ p + y)
    let v := verticalField 𝓘(ℝ, Λ) V
    let τ := flowHittingTime v (g ∘ Prod.snd) T₀ (0, p)
    let R := flowTransition v (g ∘ Prod.snd) T₀ (0, p)
    let S := fun z : K × Λ ↦ π (φ (R (z.2, X z.1)).2 - φ p - z.1)
    ContDiffAt ℝ 1 S 0 ∧ S 0 = 0 ∧
      (∀ {D : Λ →L[ℝ] E}, HasMFDerivAt 𝓘(ℝ, Λ) I (fun w ↦ flowOf (V w) T₀ p) 0 D →
        ∀ w' : Λ, fderiv ℝ S 0 (0, w') = π (D w')) ∧
      ∀ᶠ z in 𝓝 (0 : K × Λ),
        let x := X z.1
        let t := τ (z.2, x)
        let A := mfderiv I 𝓘(ℝ, E) φ x
        let P := flowTransition (V z.2) g t x
        x ∈ φ.source ∧ g x = g p ∧ mvfderiv I g x (V z.2 x) ≠ 0 ∧
          (t, x) ∈ flowDomain (V z.2) ∧ g (flowOf (V z.2) t x) = g p ∧
          (S z = 0 ↔ flowOf (V z.2) t x = x) ∧
          (S z = 0 → ∀ (ξ : TangentSpace I x) (hξ : ℓ (A ξ) = 0),
            fderiv ℝ S z (⟨_, hξ⟩, 0) = π (A (mfderiv I I P x ξ) - A ξ)) := by
  intro φ g π K X v time R S
  refine ⟨contDiffAt_sectionEquation hV hP hp hℓ π, sectionEquation_zero (hV.apply_param 0) hp π,
    fun {_} hD ↦ fderiv_sectionEquation_zero_inr hV hP hp hℓ hD, ?_⟩
  have hc : Tendsto (fun z : K × Λ ↦ φ p + (z.1 : E)) (𝓝 0) (𝓝 (φ p)) :=
    (continuous_const.add (continuous_subtypeVal.comp continuous_fst)).tendsto' _ _ (by simp)
  have hι : Tendsto (fun z : K × Λ ↦ (z.2, sectionPoint (I := I) p z.1))
      (𝓝 0) (𝓝 ((0 : Λ), p)) := by
    refine (continuous_snd.tendsto' _ _ rfl).prodMk_nhds ?_
    have h := (continuousAt_extChartAt_symm'' (mem_extChartAt_target (I := I) p)).tendsto.comp hc
    rwa [extChartAt_to_inv] at h
  filter_upwards [hι.eventually (eventually_sectionReturn hV hP hp hℓ),
    hc.eventually (ModelWithCorners.extChartAt_target_mem_nhds_of_isInteriorPoint
      (k := 1) one_ne_zero p (mem_extChartAt_source p) BoundarylessManifold.isInteriorPoint),
    (contDiffAt_sectionEquation hV hP hp hℓ π).eventually (by simp)] with
    ⟨y, w⟩ ⟨hxsrc, hdom, hlevel, hretsrc, hgx, hgvx, hgerm⟩ htgt hSdiff
  dsimp only at hxsrc hdom hlevel hretsrc hgx hgvx hgerm htgt hSdiff ⊢
  set x := sectionPoint (I := I) p (y : E) with ← hx
  set τ := sectionTime V p T₀ ℓ (w, x) with ← hτ
  have hVw := hV.apply_param w
  have hφx : φ x = φ p + y := by rw [← hx]; exact φ.right_inv htgt
  have hg : g x = g p := by
    have hy : ℓ y = 0 := y.property
    simp only [g, hφx, map_add, hy, add_zero]
  have hfix : S (y, w) = 0 ↔ flowOf (V w) τ x = x := by
    refine ⟨flowOf_eq_of_sectionEquation_eq_zero hℓ hx hVw hτ htgt hlevel hretsrc, fun h ↦ ?_⟩
    change sectionEquation V p T₀ ℓ π (y, w) = 0
    simp only [sectionEquation, hx, sectionReturn_apply hVw, hτ, h]
    rw [hφx, add_sub_cancel_left, sub_self, map_zero]
  refine ⟨hxsrc, hg, hgvx, hdom, hlevel, hfix, fun hS0 ξ hξ ↦ ?_⟩
  have hret := hfix.mp hS0
  have hPx := (flowTransition_self _ g _ _).trans hret
  have hPd := mdifferentiableAt_flowTransition (g := g) hVw hdom (by rwa [hret]) (by rwa [hret])
  exact fderiv_sectionEquation_inl_apply π hx htgt hPx hPd hgerm
    (hSdiff.differentiableAt one_ne_zero) ξ hξ

/-- **Entering the section.** The return branches at time `0`, `R₀`, which flow each `(w, z)` near
`(0, p)` along `V w` into the section, tend to `(0, p)` at
`(0, p)`; near `(0, p)` the flow is defined at its hitting time and lands in the section; and the
chart coordinate of the entry point, projected to `ker ℓ`, together with the parameter, tends to
`0`. -/
private theorem sectionEntry_facts (hℓ : ℓ (V 0 p) ≠ 0) :
    Tendsto (sectionReturn V p 0 ℓ) (𝓝 ((0 : Λ), p)) (𝓝 ((0 : Λ), p)) ∧
      (∀ᶠ q : Λ × M in 𝓝 (0, p), (sectionTime V p 0 ℓ q, q.2) ∈ flowDomain (V q.1) ∧
        sectionFun (I := I) p ℓ (sectionReturn V p 0 ℓ q).2 = sectionFun (I := I) p ℓ p) ∧
      Tendsto (fun q : Λ × M ↦ (ℓ.projKerAlong (V 0 p) hℓ
        (extChartAt I p (sectionReturn V p 0 ℓ q).2 - extChartAt I p p), q.1))
        (𝓝 ((0 : Λ), p)) (𝓝 0) := by
  obtain ⟨hVv, hT0, hg0, hgv0⟩ :=
    sectionData (T₀ := 0) hV (mem_flowDomain_zero (hV.apply_param 0 p)) (flowOf_zero _ p) hℓ
  have hR₀ : ContinuousAt (sectionReturn V p 0 ℓ) ((0 : Λ), p) :=
    continuousAt_flowTransition hVv hT0 hg0 hgv0
  have hR₀p := sectionReturn_base (T₀ := 0) (ℓ := ℓ) (hV.apply_param 0) (flowOf_zero _ p)
  refine ⟨by simpa only [hR₀p] using hR₀.tendsto, ?_, ?_⟩
  · filter_upwards [eventually_sectionReturn hV (mem_flowDomain_zero (hV.apply_param 0 p))
      (flowOf_zero _ p) hℓ] with ⟨w, z⟩ ⟨_, hdom, hlev, _⟩
    rw [sectionReturn_apply (hV.apply_param w)]
    exact ⟨hdom, hlev⟩
  · have h1 : ContinuousAt (fun q : Λ × M ↦ extChartAt I p (sectionReturn V p 0 ℓ q).2)
        ((0 : Λ), p) :=
      (continuousAt_extChartAt' (by rw [hR₀p]; exact mem_extChartAt_source p)).comp
        (continuousAt_snd.comp hR₀)
    have hc : ContinuousAt (fun q : Λ × M ↦ (ℓ.projKerAlong (V 0 p) hℓ
        (extChartAt I p (sectionReturn V p 0 ℓ q).2 - extChartAt I p p), q.1)) ((0 : Λ), p) :=
      ((ℓ.projKerAlong (V 0 p) hℓ).continuous.continuousAt.comp
        (h1.sub continuousAt_const)).prodMk continuousAt_fst
    simpa only [hR₀p, sub_self, map_zero, Prod.mk_zero_zero] using hc.tendsto

include hP hp in
/-- **Closed orbits near `p` meet the section.** For `(w, t, z)` near `(0, T₀, p)` with `z`
returning to itself under `V w` at time `t`, the trajectory of `z` meets the section at a point
`x = φ⁻¹ (φ p + y)` with `(y, w)` in a given neighbourhood `N` of the origin; `(y, w)` is a zero of
the section equation, `t` is the hitting time of `x`, and the section is transverse to `V w` at
`x`. -/
private theorem eventually_exists_sectionEquation_eq_zero (hℓ : ℓ (V 0 p) ≠ 0)
    {N : Set (LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) × Λ)} (hN : N ∈ 𝓝 0) :
    ∀ᶠ q : Λ × ℝ × M in 𝓝 ((0 : Λ), T₀, p), (q.2.1, q.2.2) ∈ flowDomain (V q.1) →
      flowOf (V q.1) q.2.1 q.2.2 = q.2.2 →
      ∃ (y : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)) (s : ℝ), (y, q.1) ∈ N ∧
        (s, q.2.2) ∈ flowDomain (V q.1) ∧ flowOf (V q.1) s q.2.2 = sectionPoint (I := I) p y ∧
        sectionTime V p T₀ ℓ (q.1, sectionPoint (I := I) p y) = q.2.1 ∧
        sectionEquation V p T₀ ℓ (ℓ.projKerAlong (V 0 p) hℓ) (y, q.1) = 0 ∧
        ContMDiffAt I 𝓘(ℝ) 1 (sectionFun (I := I) p ℓ) (sectionPoint (I := I) p y) ∧
        mvfderiv I (sectionFun (I := I) p ℓ) (sectionPoint (I := I) p y)
          (V q.1 (sectionPoint (I := I) p y)) ≠ 0 := by
  obtain ⟨hVv, hT, hg, hgv⟩ := sectionData hV hP hp hℓ
  obtain ⟨hR₀t, hentry, hΘ⟩ := sectionEntry_facts hV hℓ
  set φ := extChartAt I p
  set π := ℓ.projKerAlong (V 0 p) hℓ
  have hpr : Tendsto (fun q : Λ × ℝ × M ↦ (q.1, q.2.2)) (𝓝 ((0 : Λ), T₀, p)) (𝓝 ((0 : Λ), p)) :=
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).tendsto' _ _ rfl
  have hpr2 : Tendsto (fun q : Λ × ℝ × M ↦ (q.2.1, sectionReturn V p 0 ℓ (q.1, q.2.2)))
      (𝓝 ((0 : Λ), T₀, p)) (𝓝 (T₀, ((0 : Λ), p))) :=
    ((continuous_fst.comp continuous_snd).tendsto' _ _ rfl).prodMk_nhds (hR₀t.comp hpr)
  filter_upwards [hpr.eventually (hentry.and ((hΘ.eventually hN).and
    (hR₀t.eventually (eventually_sectionReturn hV hP hp hℓ)))),
      hpr2.eventually (eventually_eq_flowHittingTime_iff hVv hT hg hgv)] with
    ⟨w, t, z⟩ ⟨⟨hdomz, hlev⟩, hNw, hfacts⟩ huniq htz hfz
  dsimp only at hdomz hlev hNw hfacts huniq htz hfz ⊢
  rw [sectionReturn_apply (T₀ := 0) (hV.apply_param w)] at hlev hNw hfacts huniq
  -- The entry point `x` of the trajectory of `z` into the section, and its coordinate `y`.
  set x := flowOf (V w) (sectionTime V p 0 ℓ (w, z)) z
  obtain ⟨hxsrc, -, -, -, hgx, hgvx, -⟩ := hfacts
  have hVw := hV.apply_param w
  obtain ⟨-, hftx⟩ := flowOf_flowOf_of_flowOf_eq hVw (t := sectionTime V p 0 ℓ (w, z)) htz hfz
  have ht : t = sectionTime V p T₀ ℓ (w, x) := by
    refine huniq.1 ?_
    rw [flowOf_verticalField hVw, hftx, flowOf_verticalField_base (hV.apply_param 0) hp]
    exact hlev
  unfold sectionFun at hlev
  have hyker : φ x - φ p ∈ LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, sub_eq_zero]
    exact hlev
  have hy : sectionPoint (I := I) p (φ x - φ p) = x := by
    rw [sectionPoint, add_sub_cancel, φ.left_inv hxsrc]
  rw [ℓ.projKerAlong_apply_idem _ hℓ ⟨_, hyker⟩] at hNw
  refine ⟨⟨_, hyker⟩, _, hNw, hdomz, hy.symm, by rw [hy, ht], ?_, by rwa [hy], by rwa [hy]⟩
  simp only [sectionEquation, hy, sectionReturn_apply hVw, ← ht]
  rw [hftx, sub_self, map_zero]

end Banach

/-! ### Nondegeneracy at regular zeros -/

variable [FiniteDimensional ℝ E] [CompleteSpace Λ]

include hV hP hp in
/-- **A submersive zero of the section equation is a nondegenerate closed orbit.** Near the
origin, if `z = (y, w)` is a zero of the section equation at which its derivative in `y` is onto,
then the point `x = φ⁻¹ (φ p + y)` of the section returns to itself under `V w` at its hitting time
`τ`, and this closed orbit is nondegenerate. -/
private theorem eventually_not_hasEigenvalue_returnDerivative_sectionPoint
    (hℓ : ℓ (V 0 p) ≠ 0) :
    ∀ᶠ z : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) × Λ in 𝓝 0,
      sectionEquation V p T₀ ℓ (ℓ.projKerAlong (V 0 p) hℓ) z = 0 →
      Surjective ((fderiv ℝ (sectionEquation V p T₀ ℓ (ℓ.projKerAlong (V 0 p) hℓ)) z).comp
        (ContinuousLinearMap.inl ℝ (LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)) Λ)) →
      ¬(returnDerivative (V z.2) (sectionFun (I := I) p ℓ)
        (sectionTime V p T₀ ℓ (z.2, sectionPoint (I := I) p z.1))
          (sectionPoint (I := I) p z.1)).HasEigenvalue 1 := by
  set φ := extChartAt I p
  set π := ℓ.projKerAlong (V 0 p) hℓ
  obtain ⟨_, _, _, hnear⟩ := flowOf_sectionEquation hV hP hp hℓ
  filter_upwards [hnear] with ⟨y, w⟩ ⟨hxsrc, _, hgvx, hdom, _, hiff, hder⟩ hS0 hsurj
  dsimp only at hxsrc hgvx hdom hiff hder hS0 hsurj ⊢
  set x := sectionPoint (I := I) p (y : E)
  set τ := sectionTime V p T₀ ℓ (w, x)
  change x ∈ φ.source at hxsrc
  change (τ, x) ∈ flowDomain (V w) at hdom
  have hVw := hV.apply_param w
  have hgx := contMDiffAt_sectionFun (ℓ := ℓ) (I := I) (p := p) hxsrc
  have hfix : flowOf (V w) τ x = x := hiff.mp hS0
  rw [← isNondegenerateFixedPt_flowTransition_iff hVw hdom hfix hgx hgvx,
    isNondegenerateFixedPt_iff]
  have hPx := (flowTransition_self _ (sectionFun (I := I) p ℓ) _ _).trans hfix
  have hPd := mdifferentiableAt_flowTransition (g := sectionFun (I := I) p ℓ) hVw hdom
    (by rwa [hfix]) (by rwa [hfix])
  refine ⟨hPx, hPd, fun ξ hξ ↦ ?_⟩
  -- The derivative in `y` is injective, being an onto endomorphism of the finite-dimensional
  -- `ker ℓ`; it kills the chart image of `ξ`, which is tangent to the section as `ξ = DP ξ`.
  have hinj : Injective ((fderiv ℝ (sectionEquation V p T₀ ℓ π) (y, w)).comp
      (ContinuousLinearMap.inl ℝ (LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)) Λ)) :=
    LinearMap.injective_iff_surjective.2 hsurj
  have hAξ : ℓ (mfderiv I 𝓘(ℝ, E) φ x ξ) = 0 := by
    rw [← mvfderiv_sectionFun_apply hxsrc, ← hξ]
    exact mvfderiv_mfderiv_flowTransition_apply_eq_zero hVw hdom hfix hgx hgvx ξ
  have hη := hder hS0 ξ hAξ
  erw [hξ] at hη
  have hη' := hη.trans ((congrArg π (sub_self (mfderiv I 𝓘(ℝ, E) φ x ξ : E))).trans (map_zero π))
  have hη0 := congrArg Subtype.val (hinj (hη'.trans (map_zero _).symm))
  exact (isInvertible_mfderiv_extChartAt hxsrc).injective (hη0.trans (map_zero _).symm)

end Family

/-! ### Almost every parameter gives nondegenerate returns -/

variable [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M]
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  {V : Λ → (x : M) → TangentSpace I x} {T₀ : ℝ}

/-- **Generic parameters make a closed orbit nondegenerate, for `C¹` families.** Let `V` be a `C¹`
family of vector fields indexed by a finite-dimensional space `Λ`, and let `p` lie on a closed
orbit of `V 0` of period `T₀` with `V 0 p ≠ 0`. If the derivative `D` at `w = 0` of
`w ↦ Φ^{V w}_{T₀}(p)` and the field span `T_p M`, there is a neighbourhood `U` of `(0, T₀, p)` in
`Λ × ℝ × M` such that for almost every `w`, for additive Haar measure on `Λ`, every closed orbit
of `V w` through a point `x` with period `t` and `(w, t, x) ∈ U` is nondegenerate: `1` is not an
eigenvalue of the linearized return map of any section through `x` transverse to the field.

The closed-orbit equation is solved on a transverse section, where its unknown and its value both
have the dimension of the section. Hence the parametric transversality theorem applies to `C¹`
families. -/
theorem exists_ae_not_hasEigenvalue_returnDerivative_flowOf_of_range_sup_span_eq_top_of_ne_zero
    [MeasurableSpace Λ] [BorelSpace Λ] (μ : Measure Λ) [μ.IsAddHaarMeasure]
    (hV : ContMDiff (𝓘(ℝ, Λ).prod I) I.tangent 1
      (fun z : Λ × M ↦ (⟨z.2, V z.1 z.2⟩ : TangentBundle I M)))
    (hP : (T₀, p) ∈ flowDomain (V 0)) (hp : flowOf (V 0) T₀ p = p) (hp0 : V 0 p ≠ 0)
    {D : Λ →L[ℝ] TangentSpace I (flowOf (V 0) T₀ p)}
    (hD : HasMFDerivAt 𝓘(ℝ, Λ) I (fun w ↦ flowOf (V w) T₀ p) 0 D)
    (hDrange : LinearMap.range (D : Λ →ₗ[ℝ] TangentSpace I (flowOf (V 0) T₀ p)) ⊔
      (ℝ ∙ V 0 (flowOf (V 0) T₀ p)) = ⊤) :
    ∃ U ∈ 𝓝 ((0 : Λ), T₀, p), ∀ᵐ w ∂μ, ∀ t x, (w, t, x) ∈ U →
      (t, x) ∈ flowDomain (V w) → flowOf (V w) t x = x →
      ∀ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x → mvfderiv I g x (V w x) ≠ 0 →
        ¬(returnDerivative (V w) g t x).HasEigenvalue 1 := by
  -- A linear form `ℓ` with `ℓ (V 0 p) ≠ 0` cuts out a section `{ℓ ∘ φ = ℓ (φ p)}` through `p`.
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : StrongDual ℝ E, ℓ (V 0 p) ≠ 0 := SeparatingDual.exists_ne_zero hp0
  set S := sectionEquation V p T₀ ℓ (ℓ.projKerAlong (V 0 p) hℓ)
  -- Parametric transversality for the section equation.
  have hsurj : Surjective (fderiv ℝ S 0) := by
    refine surjective_fderiv_sectionEquation hV hP hp hℓ (D := D) hD ?_
    have hv : (V 0 p : E) = V 0 (flowOf (V 0) T₀ p) := by rw [hp]
    rw [hv]
    exact hDrange
  obtain ⟨Q, hQ, hnull⟩ :=
    exists_mem_nhds_addHaar_setOf_exists_not_surjective_fderiv_comp_inl_eq_zero μ
      (f := S) (x := 0) (l := 0) (c := 0)
      (by rw [Prod.mk_zero_zero]; exact contDiffAt_sectionEquation hV hP hp hℓ _)
      (by rwa [Prod.mk_zero_zero])
      (by rw [Prod.mk_zero_zero]; exact sectionEquation_zero (hV.apply_param 0) hp _)
      (by simp)
  rw [Prod.mk_zero_zero] at hQ
  -- Every closed orbit near `p` gives a zero of the section equation in `Q`, near which its
  -- submersivity is nondegeneracy.
  refine ⟨_, eventually_exists_sectionEquation_eq_zero hV hP hp hℓ (inter_mem hQ
    (eventually_not_hasEigenvalue_returnDerivative_sectionPoint hV hP hp hℓ)), ?_⟩
  rw [ae_iff]
  refine measure_mono_null (fun w hw ↦ ?_) hnull
  simp only [mem_ofPred_eq, not_forall] at hw
  obtain ⟨t, z, hU, htz, hfz, g', hg', hgv', heig⟩ := hw
  obtain ⟨y, s, ⟨hQw, hnd⟩, hdomz, hsz, ht, hSy, hgx, hgvx⟩ := hU htz hfz
  refine ⟨y, hQw, hSy, fun hsurj ↦ ?_⟩
  have h1 := hnd hSy hsurj
  rw [ht] at h1
  exact h1 ((hasEigenvalue_returnDerivative_iff (hV.apply_param w) hdomz hsz htz hfz hg' hgv' hgx
    hgvx 1).1 (not_not.1 heig))

end TauCeti
