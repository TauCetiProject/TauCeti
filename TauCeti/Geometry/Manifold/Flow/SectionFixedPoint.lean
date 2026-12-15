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

## Main definitions

In `TauCeti.TransverseSection`, `point` parametrizes the level of `levelFun` through the
base point. The vertical field supplies the `hittingTime` and `returnMap` used in `equation`.
These constructions work for Banach model and parameter spaces.

## Main results

* `TauCeti.TransverseSection.extChartAt_point` and `TauCeti.TransverseSection.point_extChartAt_sub`
  convert between chart displacements and points. `TauCeti.TransverseSection.levelFun_point`
  puts displacements in the kernel on the level through the base point.
* `TauCeti.TransverseSection.hittingTime_base` gives the prescribed time at the base point.
  `TauCeti.TransverseSection.returnMap_base` shows that a closed orbit fixes the base point.
* `TauCeti.TransverseSection.eventually_mem_flowDomain_and_levelFun_flowOf_hittingTime_eq`
  describes the hit for nearby initial conditions.
  `TauCeti.TransverseSection.eventually_eventuallyEq_snd_returnMap` identifies the return germ
  with that of the individual field.
* `TauCeti.TransverseSection.contDiffAt_equation_zero` and
  `TauCeti.TransverseSection.equation_zero` give regularity and vanishing at the origin.
* `TauCeti.TransverseSection.eventually_equation_eq_zero_iff_flowOf_eq` identifies nearby
  zeros with returns at the hitting time.
* `TauCeti.TransverseSection.fderiv_equation_zero_inr_apply` computes the parameter derivative.
  `TauCeti.TransverseSection.eventually_fderiv_equation_inl_apply` computes the derivative
  along the section at nearby zeros.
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

namespace TransverseSection

/-! ### The transverse section in chart coordinates -/

/-- The function `x ↦ ℓ (φ x)` cutting out the section, with `φ` the extended chart at `p`. -/
def levelFun (p : M) (ℓ : E →L[ℝ] ℝ) : M → ℝ :=
  fun x ↦ ℓ (extChartAt I p x)

/-- Read the defining function of the section in the extended chart at `p`. -/
theorem levelFun_apply {p x : M} : levelFun (I := I) p ℓ x = ℓ (extChartAt I p x) := by
  rw [levelFun]

/-- Apply the inverse of the extended chart `φ` at `p` to `φ p + y`. -/
def point (p : M) (y : E) : M :=
  (extChartAt I p).symm (extChartAt I p p + y)

/-- Read a displacement in chart coordinates using the inverse chart. -/
theorem point_def {p : M} (y : E) :
    point (I := I) p y = (extChartAt I p).symm (extChartAt I p p + y) := by
  rw [point]

/-- Zero displacement gives the base point. -/
@[simp]
theorem point_zero {p : M} : point (I := I) p 0 = p := by
  simp [point_def]

/-- Reading a point in the chart recovers its prescribed coordinates on the target. -/
theorem extChartAt_point {p : M} {y : E}
    (hy : extChartAt I p p + y ∈ (extChartAt I p).target) :
    extChartAt I p (point (I := I) p y) = extChartAt I p p + y := by
  rw [point_def, (extChartAt I p).right_inv hy]

/-- A point of the chart source is recovered from its displacement from the base point. -/
theorem point_extChartAt_sub {p x : M} (hx : x ∈ (extChartAt I p).source) :
    point (I := I) p (extChartAt I p x - extChartAt I p p) = x := by
  rw [point_def, add_sub_cancel, (extChartAt I p).left_inv hx]

/-- Displacements in the kernel of the form stay on the base level inside the chart. -/
theorem levelFun_point {p : M} {y : E}
    (htgt : extChartAt I p p + y ∈ (extChartAt I p).target) (hy : ℓ y = 0) :
    levelFun (I := I) p ℓ (point (I := I) p y) = levelFun (I := I) p ℓ p := by
  rw [levelFun_apply, levelFun_apply, extChartAt_point htgt, map_add, hy, add_zero]

section Coordinates

variable {Λ : Type*} [TopologicalSpace Λ] [Zero Λ] {p : M}

private theorem tendsto_extChartAt_add :
    Tendsto (fun z : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) × Λ ↦ extChartAt I p p + (z.1 : E))
      (𝓝 0) (𝓝 (extChartAt I p p)) :=
  (continuous_const.add (continuous_subtypeVal.comp continuous_fst)).tendsto' _ _ (by simp)

/-- Nearby section coordinates and parameters give nearby initial conditions. -/
theorem tendsto_prodMk_point :
    Tendsto (fun z : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) × Λ ↦ (z.2, point (I := I) p z.1))
      (𝓝 0) (𝓝 ((0 : Λ), p)) := by
  refine (continuous_snd.tendsto' _ _ rfl).prodMk_nhds ?_
  have h := (continuousAt_extChartAt_symm'' (mem_extChartAt_target (I := I) p)).tendsto.comp
    (tendsto_extChartAt_add (ℓ := ℓ) (Λ := Λ))
  rwa [extChartAt_to_inv] at h

/-- Small displacements from the base point stay in the chart target. -/
theorem eventually_extChartAt_add_mem_target [IsManifold I 1 M] [BoundarylessManifold I M] :
    ∀ᶠ z : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) × Λ in 𝓝 0,
      extChartAt I p p + (z.1 : E) ∈ (extChartAt I p).target :=
  (tendsto_extChartAt_add (I := I) (p := p) (ℓ := ℓ) (Λ := Λ)).eventually
    (ModelWithCorners.extChartAt_target_mem_nhds_of_isInteriorPoint
      (k := 1) one_ne_zero p (mem_extChartAt_source p) BoundarylessManifold.isInteriorPoint)

end Coordinates

variable [IsManifold I 1 M] {p : M}

/-- The section function is C¹ on the chart source. -/
theorem contMDiffAt_levelFun {x : M} (hx : x ∈ (extChartAt I p).source) :
    ContMDiffAt I 𝓘(ℝ) 1 (levelFun (I := I) p ℓ) x :=
  ℓ.contDiff.contMDiff.contMDiffAt.comp x (contMDiffAt_extChartAt' (by simpa using hx))

/-- The section differential is the chart differential followed by the linear form. -/
theorem mvfderiv_levelFun_apply {x : M} (hx : x ∈ (extChartAt I p).source)
    (u : TangentSpace I x) :
    mvfderiv I (levelFun (I := I) p ℓ) x u = ℓ (mfderiv I 𝓘(ℝ, E) (extChartAt I p) x u) := by
  have h := mvfderiv_comp_apply (g := ℓ) (f := extChartAt I p) x
    ℓ.differentiable.differentiableAt.mdifferentiableAt
    (mdifferentiableAt_extChartAt (by simpa using hx)) u
  simp only [mvfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at h
  exact h

/-- The section is transverse to any vector on which the defining form is nonzero. -/
private theorem mvfderiv_levelFun_self_ne_zero {v : TangentSpace I p} (hℓ : ℓ v ≠ 0) :
    mvfderiv I (levelFun (I := I) p ℓ) p v ≠ 0 := by
  rw [mvfderiv_levelFun_apply (mem_extChartAt_source p), mfderiv_extChartAt_self]
  exact hℓ

/-- A continuous family transverse to the level at the base point is transverse to
each nearby point's own level in the chart. -/
theorem eventually_mem_source_and_mvfderiv_levelFun_ne_zero {Λ : Type*}
    [TopologicalSpace Λ] [Zero Λ] {V : Λ → (x : M) → TangentSpace I x}
    (hV : ContinuousAt (fun z : Λ × M ↦ (⟨z.2, V z.1 z.2⟩ : TangentBundle I M)) (0, p))
    (hℓ : ℓ (V 0 p) ≠ 0) :
    ∀ᶠ q : Λ × M in 𝓝 (0, p), q.2 ∈ (extChartAt I p).source ∧
      mvfderiv I (levelFun (I := I) p ℓ) q.2 (V q.1 q.2) ≠ 0 := by
  have hx := (isOpen_extChartAt_source (I := I) p).mem_nhds (mem_extChartAt_source p)
  filter_upwards [continuousAt_snd.preimage_mem_nhds hx,
    eventually_contMDiffAt_and_mvfderiv_apply_ne_zero hV
      (contMDiffAt_levelFun (mem_extChartAt_source p)) (mvfderiv_levelFun_self_ne_zero hℓ)]
    with q hq ⟨_, hgv⟩
  exact ⟨hq, hgv⟩

/-! ### The vertical field and its return branches -/

section Family

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  {V : Λ → (x : M) → TangentSpace I x} {T₀ : ℝ}

variable [BoundarylessManifold I M] [T2Space M]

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
      ContMDiffAt (𝓘(ℝ, Λ).prod I) 𝓘(ℝ) 1 (levelFun (I := I) p ℓ ∘ Prod.snd)
        (flowOf (verticalField 𝓘(ℝ, Λ) V) T₀ (0, p)) ∧
      mvfderiv (𝓘(ℝ, Λ).prod I) (levelFun (I := I) p ℓ ∘ Prod.snd)
        (flowOf (verticalField 𝓘(ℝ, Λ) V) T₀ (0, p))
        (verticalField 𝓘(ℝ, Λ) V (flowOf (verticalField 𝓘(ℝ, Λ) V) T₀ (0, p))) ≠ 0 := by
  rw [flowOf_verticalField_base (hV.apply_param 0) hp]
  exact ⟨contMDiff_verticalField hV, mem_flowDomain_verticalField_iff.2 hP,
    (contMDiffAt_levelFun (mem_extChartAt_source p)).comp _ contMDiffAt_snd,
    by rw [mvfderiv_comp_snd_verticalField]; exact mvfderiv_levelFun_self_ne_zero hℓ⟩

section Banach

variable [CompleteSpace E] [CompleteSpace Λ]

/-- The hitting time of the vertical field of `V` at the level `{ℓ ∘ φ = ℓ (φ p)}`, near `T₀` and
`(0, p)`. -/
def hittingTime (V : Λ → (x : M) → TangentSpace I x) (p : M) (T₀ : ℝ)
    (ℓ : E →L[ℝ] ℝ) : Λ × M → ℝ :=
  flowHittingTime (verticalField 𝓘(ℝ, Λ) V) (levelFun (I := I) p ℓ ∘ Prod.snd) T₀ (0, p)

/-- The time is the hitting time of the vertical field in the product manifold. -/
theorem hittingTime_def :
    hittingTime V p T₀ ℓ =
      flowHittingTime (verticalField 𝓘(ℝ, Λ) V) (levelFun (I := I) p ℓ ∘ Prod.snd) T₀ (0, p) := by
  rw [hittingTime]

/-- The hitting time at the base point is the prescribed time, even without transversality. -/
@[simp]
theorem hittingTime_base : hittingTime V p T₀ ℓ (0, p) = T₀ := by
  rw [hittingTime_def, flowHittingTime_self]

/-- The family of return branches of the fields `V w` to the section `{ℓ ∘ φ = ℓ (φ p)}`, as the
transition map of the vertical field. -/
def returnMap (V : Λ → (x : M) → TangentSpace I x) (p : M) (T₀ : ℝ)
    (ℓ : E →L[ℝ] ℝ) : Λ × M → Λ × M :=
  flowTransition (verticalField 𝓘(ℝ, Λ) V) (levelFun (I := I) p ℓ ∘ Prod.snd) T₀ (0, p)

/-- The return map is the transition of the vertical field to the prescribed level. -/
theorem returnMap_def :
    returnMap V p T₀ ℓ =
      flowTransition (verticalField 𝓘(ℝ, Λ) V) (levelFun (I := I) p ℓ ∘ Prod.snd) T₀ (0, p) := by
  rw [returnMap]

/-- **The fixed-point equation of the return branches on the section**, read in the chart `φ` at
`p`: for `y ∈ ker ℓ`, the displacement `φ (P_w (φ⁻¹ (φ p + y))) - (φ p + y)` of the return branch
`P_w` of `V w`, mapped to `ker ℓ` by `π`. For the return criterion, take `π` to be the
projection along `V 0 p`. -/
def equation (V : Λ → (x : M) → TangentSpace I x) (p : M) (T₀ : ℝ)
    (ℓ : E →L[ℝ] ℝ) (π : E →L[ℝ] LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)) :
    LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) × Λ → LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) :=
  fun z ↦ π (extChartAt I p (returnMap V p T₀ ℓ (z.2, point (I := I) p z.1)).2 -
    extChartAt I p p - z.1)

/-- The equation evaluates the projected displacement of the return map in the chart. -/
theorem equation_apply (π : E →L[ℝ] LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ))
    (z : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) × Λ) :
    equation V p T₀ ℓ π z =
      π (extChartAt I p (returnMap V p T₀ ℓ (z.2, point (I := I) p z.1)).2 -
        extChartAt I p p - z.1) := by
  rw [equation]

/-- The return map fixes the parameter and follows the corresponding field until the hit. -/
theorem returnMap_apply {w : Λ}
    (hw : CMDiff 1 (fun y ↦ (⟨y, V w y⟩ : TangentBundle I M))) (x : M) :
    returnMap V p T₀ ℓ (w, x) = (w, flowOf (V w) (hittingTime V p T₀ ℓ (w, x)) x) := by
  rw [returnMap_def, hittingTime_def, flowTransition_apply, flowOf_verticalField hw]

include hV₀ hp in
/-- The return map fixes the base point when the unperturbed trajectory returns there. -/
theorem returnMap_base : returnMap V p T₀ ℓ (0, p) = (0, p) := by
  rw [returnMap_apply hV₀, hittingTime_base, hp]

include hV₀ hp in
/-- The equation vanishes at zero for every choice of the linear map `π`. -/
theorem equation_zero (π : E →L[ℝ] LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)) :
    equation V p T₀ ℓ π 0 = 0 := by
  simp [equation_apply, point_zero, returnMap_base hV₀ hp]

/-! ### Regularity and the parameter derivative -/

section Parameter

include hV hP hp

include hℓ in
/-- The section equation is `C¹` at the origin. -/
theorem contDiffAt_equation_zero (π : E →L[ℝ] LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)) :
    ContDiffAt ℝ 1 (equation V p T₀ ℓ π) 0 := by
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
      (fun z : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) × Λ ↦ (z.2, point p (z.1 : E))) 0 :=
    contDiff_snd.contMDiff.contMDiffAt.prodMk
      (hsymm.comp (0 : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) × Λ)
        (f := fun z : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) × Λ ↦ φ p + (z.1 : E))
        (contDiff_const.add hsub).contMDiff.contMDiffAt)
  have hR := (contMDiffAt_flowTransition le_rfl hVv hT hg hgv).comp_of_eq hι
    (by simp [point_zero])
  have h2 : ContMDiffAt 𝓘(ℝ, LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) × Λ) 𝓘(ℝ, E) 1
      (fun z : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) × Λ ↦
        φ (returnMap V p T₀ ℓ (z.2, point p (z.1 : E))).2) 0 :=
    contMDiffAt_extChartAt.comp_of_eq (contMDiffAt_snd.comp _ hR)
      (by simp [point_zero, returnMap_base (hV.apply_param 0) hp])
  rw [contMDiffAt_iff_contDiffAt] at h2
  exact π.contDiff.contDiffAt.comp _ ((h2.sub (contDiffAt_const (c := φ p))).sub hsub.contDiffAt)

/-- **The parameter derivative of the section equation.** At the origin, the derivative of the
section equation in the direction of a parameter `w'` is `π (D w')`, where `D` is the derivative
of `w ↦ Φ^{V w}_{T₀}(p)`: the change of the hitting time only adds a multiple of `V 0 p`, which
`π` kills. The derivative `D` is read in the model space `E`. -/
theorem fderiv_equation_zero_inr_apply (hℓ : ℓ (V 0 p) ≠ 0) {D : Λ →L[ℝ] E}
    (hD : HasMFDerivAt 𝓘(ℝ, Λ) I (fun w ↦ flowOf (V w) T₀ p) 0 D) (w' : Λ) :
    fderiv ℝ (equation V p T₀ ℓ (ℓ.projKerAlong (V 0 p) hℓ)) 0 (0, w') =
      ℓ.projKerAlong (V 0 p) hℓ (D w') := by
  obtain ⟨hVv, hT, hg, hgv⟩ := sectionData hV hP hp hℓ
  set π := ℓ.projKerAlong (V 0 p) hℓ
  -- The hitting time `σ` of the points `(w, p)`.
  set σ : Λ → ℝ := fun w ↦ hittingTime V p T₀ ℓ (w, p)
  have hσ : DifferentiableAt ℝ σ 0 := by
    have h := (contMDiffAt_flowHittingTime le_rfl hVv hT hg hgv).comp (0 : Λ)
      (contMDiffAt_id.prodMk contMDiffAt_const :
        ContMDiffAt 𝓘(ℝ, Λ) (𝓘(ℝ, Λ).prod I) 1 (fun w : Λ ↦ (w, p)) 0)
    rw [contMDiffAt_iff_contDiffAt] at h
    exact h.differentiableAt (by simp)
  have hσ0 : σ 0 = T₀ := hittingTime_base
  -- The flow from `p` read in the chart, and its partial derivatives.
  have hΨ := hasFDerivAt_extChartAt_flowOf_param hV hP hp hD
  rw [← hσ0] at hΨ
  -- The derivative along the parameter, computed through `Ψ` and `σ`.
  have hS : DifferentiableAt ℝ (equation V p T₀ ℓ π)
      ((0 : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)), (0 : Λ)) := by
    rw [Prod.mk_zero_zero]
    exact (contDiffAt_equation_zero hV hP hp hℓ π).differentiableAt (by simp)
  have hslice := (π.hasFDerivAt.comp (0 : Λ)
    ((hΨ.comp_graph hσ.hasFDerivAt).sub_const (extChartAt I p p))).congr_of_eventuallyEq
      (f₁ := fun w ↦ equation V p T₀ ℓ π (0, w))
      (Eventually.of_forall fun w ↦ by
        simp [equation_apply, point_zero, returnMap_apply (hV.apply_param w), σ])
  have h := congrArg (· w') ((fderiv_slice_right hS).symm.trans hslice.fderiv)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_id', id_eq, Prod.mk_zero_zero] at h
  rw [h, ContinuousLinearMap.coprod_apply, map_add, add_eq_left]
  -- `π` kills the multiple of the field added by the change of the hitting time.
  exact (π.map_smul _ (V 0 p)).trans (by rw [ℓ.projKerAlong_apply_self _ hℓ, smul_zero])

/-- **The section equation is submersive at the origin** when the parameter derivative `D` of
`w ↦ Φ^{V w}_{T₀}(p)` and the field `V 0 p` span the tangent space. -/
theorem surjective_fderiv_equation (hℓ : ℓ (V 0 p) ≠ 0)
    {D : Λ →L[ℝ] E}
    (hD : HasMFDerivAt 𝓘(ℝ, Λ) I (fun w ↦ flowOf (V w) T₀ p) 0 D)
    (hDrange : LinearMap.range (D : Λ →ₗ[ℝ] E) ⊔ (ℝ ∙ (V 0 p : E)) = ⊤) :
    Surjective (fderiv ℝ (equation V p T₀ ℓ (ℓ.projKerAlong (V 0 p) hℓ)) 0) := by
  intro k
  -- Write `k = D w' + c • V 0 p`.
  have hk : (k : E) ∈ (⊤ : Submodule ℝ E) := Submodule.mem_top
  rw [← hDrange] at hk
  obtain ⟨a, ⟨w', rfl⟩, b, hb, hab⟩ := Submodule.mem_sup.1 hk
  have hker : ℝ ∙ (V 0 p : E) ≤ (ℓ.projKerAlong (V 0 p) hℓ).ker :=
    (Submodule.span_singleton_le_iff_mem _ _).2 (ℓ.projKerAlong_apply_self _ hℓ)
  have hb0 : ℓ.projKerAlong (V 0 p) hℓ b = 0 := hker hb
  refine ⟨(0, w'), ?_⟩
  rw [fderiv_equation_zero_inr_apply hV hP hp hℓ hD, ← ℓ.projKerAlong_apply_idem _ hℓ k,
    ← hab, ContinuousLinearMap.coe_coe, map_add, hb0, add_zero]

end Parameter

/-! ### Zeros and the derivative along the section -/

/-- **Zeros of the section equation are fixed points.** If `(y, w)` is a zero of the section
equation and the trajectory of `x = φ⁻¹ (φ p + y)` reaches the section at its hitting time `τ` at a
point of the chart, then `x` returns to itself at time `τ`. -/
private theorem flowOf_eq_of_equation_eq_zero (hℓ : ℓ (V 0 p) ≠ 0)
    {y : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)} {w : Λ} {x : M} (hx : point (I := I) p y = x)
    (hw : CMDiff 1 (fun z ↦ (⟨z, V w z⟩ : TangentBundle I M)))
    {τ : ℝ} (hτ : hittingTime V p T₀ ℓ (w, x) = τ)
    (htgt : extChartAt I p p + (y : E) ∈ (extChartAt I p).target)
    (hlevel : levelFun (I := I) p ℓ (flowOf (V w) τ x) = levelFun (I := I) p ℓ p)
    (hretsrc : flowOf (V w) τ x ∈ (extChartAt I p).source)
    (hS0 : equation V p T₀ ℓ (ℓ.projKerAlong (V 0 p) hℓ) (y, w) = 0) :
    flowOf (V w) τ x = x := by
  subst hx hτ
  set φ := extChartAt I p
  set π := ℓ.projKerAlong (V 0 p) hℓ
  have hφx : φ (point (I := I) p y) = φ p + y := extChartAt_point htgt
  set x := point (I := I) p (y : E)
  set τ := hittingTime V p T₀ ℓ (w, x)
  have h0 : π (φ (flowOf (V w) τ x) - φ p - y) = 0 := by
    simpa only [equation_apply, returnMap_apply hw] using hS0
  -- The displacement lies in `ker ℓ`, where `π` is the identity.
  have hΔ : φ (flowOf (V w) τ x) - φ p - (y : E) ∈ LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) := by
    have hlev := hlevel.trans (levelFun_point htgt (ℓ := ℓ) y.property).symm
    rw [levelFun_apply, levelFun_apply] at hlev
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_sub, ← hφx, map_sub, sub_eq_zero]
    exact hlev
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
private theorem equation_eventuallyEq (π : E →L[ℝ] LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ))
    {y : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)} {w : Λ} {P : M → M}
    (htgt : extChartAt I p p + (y : E) ∈ (extChartAt I p).target)
    (hgerm : (fun x' ↦ (returnMap V p T₀ ℓ (w, x')).2) =ᶠ[𝓝 (point (I := I) p y)] P) :
    (fun y' ↦ equation V p T₀ ℓ π (y', w)) =ᶠ[𝓝 y] fun y' ↦
      π (extChartAt I p (P ((extChartAt I p).symm (extChartAt I p p + y'))) - extChartAt I p p -
        y') := by
  have hcont : ContinuousAt
      (fun y' : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) ↦ point (I := I) p (y' : E)) y :=
    (continuousAt_extChartAt_symm'' htgt).comp
      (f := fun y' : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) ↦ extChartAt I p p + (y' : E))
      (continuous_const.add continuous_subtypeVal).continuousAt
  filter_upwards [hcont.preimage_mem_nhds hgerm] with y' hy'
  exact congrArg (fun q ↦ π (extChartAt I p q - extChartAt I p p - (y' : E))) hy'

/-- At a fixed point of a differentiable return germ `P`, the derivative in the section
direction `dφ ξ` is `π (dφ (DP ξ) - dφ ξ)`. -/
private theorem fderiv_equation_inl_apply_of_eventuallyEq
    (π : E →L[ℝ] LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ))
    {y : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)} {w : Λ} {x : M} (hx : point (I := I) p y = x)
    (htgt : extChartAt I p p + (y : E) ∈ (extChartAt I p).target)
    {P : M → M} (hPx : P x = x) (hPd : MDifferentiableAt I I P x)
    (hgerm : (fun x' ↦ (returnMap V p T₀ ℓ (w, x')).2) =ᶠ[𝓝 x] P)
    (hSdiff : DifferentiableAt ℝ (equation V p T₀ ℓ π) (y, w))
    (ξ : TangentSpace I x) (hAξ : ℓ (mfderiv I 𝓘(ℝ, E) (extChartAt I p) x ξ) = 0) :
    (fderiv ℝ (equation V p T₀ ℓ π) (y, w)).comp
        (ContinuousLinearMap.inl ℝ (LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)) Λ) ⟨_, hAξ⟩ =
      π (mfderiv I 𝓘(ℝ, E) (extChartAt I p) x (mfderiv I I P x ξ) -
        mfderiv I 𝓘(ℝ, E) (extChartAt I p) x ξ) := by
  set φ := extChartAt I p
  set Ksub := (LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)).subtypeL
  have hxsrc : x ∈ φ.source := hx ▸ φ.map_target htgt
  have hφx : φ x = φ p + y := by rw [← hx, extChartAt_point htgt]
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
    -- The chart derivative takes values in a tangent space of the model space, which is
    -- definitionally `E`. Composition of the two linear maps acts by successive application.
    rfl
  have hf := hd.hasFDerivAt.comp y (Ksub.hasFDerivAt.const_add (φ p))
  rw [← hx] at hgerm
  have hslice := (π.hasFDerivAt.comp y ((hf.sub_const (φ p)).sub
    Ksub.hasFDerivAt)).congr_of_eventuallyEq (equation_eventuallyEq π htgt hgerm)
  rw [← fderiv_slice_left hSdiff, hslice.fderiv]
  simp only [ContinuousLinearMap.comp_apply, sub_apply, Submodule.subtypeL_apply, Ksub]
  exact congrArg π (congrArg₂ (fun a b : E ↦ a - b) hcoord rfl)

/-! ### Nearby returns and entry into the section -/

include hV

include hP hp in
/-- For any nearby initial point and parameter, the flow is defined at the hitting time
and lands on the level through the base point. -/
theorem eventually_mem_flowDomain_and_levelFun_flowOf_hittingTime_eq (hℓ : ℓ (V 0 p) ≠ 0) :
    ∀ᶠ q : Λ × M in 𝓝 (0, p), (hittingTime V p T₀ ℓ q, q.2) ∈ flowDomain (V q.1) ∧
      levelFun (I := I) p ℓ (flowOf (V q.1) (hittingTime V p T₀ ℓ q) q.2) =
        levelFun (I := I) p ℓ p := by
  obtain ⟨hVv, hT, hg, hgv⟩ := sectionData hV hP hp hℓ
  filter_upwards [eventually_flowHittingTime hVv hT hg hgv] with ⟨w, x⟩ ⟨hdom, hlevel⟩
  rw [flowOf_verticalField (hV.apply_param w), flowOf_verticalField_base (hV.apply_param 0) hp,
    comp_apply, comp_apply] at hlevel
  exact ⟨mem_flowDomain_verticalField_iff.1 hdom, hlevel⟩

include hP hp in
/-- Nearby trajectories reach the section inside the chart. -/
theorem eventually_flowOf_hittingTime_mem_source (hℓ : ℓ (V 0 p) ≠ 0) :
    ∀ᶠ q : Λ × M in 𝓝 (0, p),
      flowOf (V q.1) (hittingTime V p T₀ ℓ q) q.2 ∈ (extChartAt I p).source := by
  obtain ⟨hVv, hT, hg, hgv⟩ := sectionData hV hP hp hℓ
  have hR : ContinuousAt (returnMap V p T₀ ℓ) (0, p) :=
    continuousAt_flowTransition hVv hT hg hgv
  have hret : ∀ᶠ q in 𝓝 ((0 : Λ), p), (returnMap V p T₀ ℓ q).2 ∈ (extChartAt I p).source :=
    (continuousAt_snd.comp hR).preimage_mem_nhds ((isOpen_extChartAt_source p).mem_nhds (by
      rw [comp_apply, returnMap_base (hV.apply_param 0) hp]
      exact mem_extChartAt_source p))
  filter_upwards [hret] with ⟨w, x⟩ hx
  rwa [returnMap_apply (hV.apply_param w)] at hx

include hP hp in
/-- Near the base point the vertical return branch agrees locally with the transition
map of the individual field at the hitting time. -/
theorem eventually_eventuallyEq_snd_returnMap (hℓ : ℓ (V 0 p) ≠ 0) :
    ∀ᶠ q : Λ × M in 𝓝 (0, p),
      (fun x ↦ (returnMap V p T₀ ℓ (q.1, x)).2) =ᶠ[𝓝 q.2]
        flowTransition (V q.1) (levelFun (I := I) p ℓ) (hittingTime V p T₀ ℓ q) q.2 := by
  have hgp : ContMDiffAt I 𝓘(ℝ) 1 (levelFun (I := I) p ℓ) p :=
    contMDiffAt_levelFun (mem_extChartAt_source p)
  have hgvp := mvfderiv_levelFun_self_ne_zero (I := I) (p := p) hℓ
  have hgerm := (tendsto_flowHittingTime_prodMk (v := verticalField 𝓘(ℝ, Λ) V)
    (g := levelFun (I := I) p ℓ ∘ Prod.snd) (T := T₀) (p := ((0 : Λ), p))).eventually
      (eventually_eventuallyEq_snd_flowTransition_verticalField hV hP (by rwa [hp])
        (by rwa [hp]))
  filter_upwards [hgerm, eventually_mem_flowDomain_and_levelFun_flowOf_hittingTime_eq
    hV hP hp hℓ] with q hq ⟨_, hlevel⟩
  exact hq (by rw [hp]; exact hlevel)

include hP hp in
/-- Near the origin a zero of the equation is exactly a return of the section point to
itself at the hitting time. The projection is along the original field at `p`. -/
theorem eventually_equation_eq_zero_iff_flowOf_eq (hℓ : ℓ (V 0 p) ≠ 0) :
    ∀ᶠ z : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) × Λ in 𝓝 0,
      let x := point (I := I) p z.1
      equation V p T₀ ℓ (ℓ.projKerAlong (V 0 p) hℓ) z = 0 ↔
        flowOf (V z.2) (hittingTime V p T₀ ℓ (z.2, x)) x = x := by
  have hι := tendsto_prodMk_point (I := I) (p := p) (ℓ := ℓ) (Λ := Λ)
  filter_upwards [eventually_extChartAt_add_mem_target (I := I) (p := p),
    hι.eventually (eventually_mem_flowDomain_and_levelFun_flowOf_hittingTime_eq hV hP hp hℓ),
    hι.eventually (eventually_flowOf_hittingTime_mem_source hV hP hp hℓ)] with
    ⟨y, w⟩ htgt ⟨_, hlevel⟩ hretsrc
  dsimp only at htgt hlevel hretsrc ⊢
  refine ⟨flowOf_eq_of_equation_eq_zero hℓ rfl (hV.apply_param w) rfl htgt hlevel hretsrc,
    fun h ↦ ?_⟩
  simp only [equation_apply, returnMap_apply (hV.apply_param w), h, extChartAt_point htgt,
    add_sub_cancel_left, sub_self, map_zero]

include hP hp in
/-- At nearby zeros, the derivative in a tangent direction `dφ ξ` is the projected
difference `π (dφ (DP ξ) - dφ ξ)` for the transition map `P` of the individual field. -/
theorem eventually_fderiv_equation_inl_apply (hℓ : ℓ (V 0 p) ≠ 0) :
    ∀ᶠ z : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) × Λ in 𝓝 0,
      let x := point (I := I) p z.1
      let t := hittingTime V p T₀ ℓ (z.2, x)
      let P := flowTransition (V z.2) (levelFun (I := I) p ℓ) t x
      let A := mfderiv I 𝓘(ℝ, E) (extChartAt I p) x
      let π := ℓ.projKerAlong (V 0 p) hℓ
      equation V p T₀ ℓ π z = 0 → ∀ (ξ : TangentSpace I x) (hξ : ℓ (A ξ) = 0),
        fderiv ℝ (equation V p T₀ ℓ π) z (⟨_, hξ⟩, 0) =
          π (A (mfderiv I I P x ξ) - A ξ) := by
  set π := ℓ.projKerAlong (V 0 p) hℓ
  have hι := tendsto_prodMk_point (I := I) (p := p) (ℓ := ℓ) (Λ := Λ)
  filter_upwards [
    hι.eventually (eventually_mem_source_and_mvfderiv_levelFun_ne_zero
      hV.continuous.continuousAt hℓ),
    hι.eventually (eventually_mem_flowDomain_and_levelFun_flowOf_hittingTime_eq hV hP hp hℓ),
    eventually_equation_eq_zero_iff_flowOf_eq hV hP hp hℓ,
    eventually_extChartAt_add_mem_target (I := I) (p := p),
    hι.eventually (eventually_eventuallyEq_snd_returnMap hV hP hp hℓ),
    (contDiffAt_equation_zero hV hP hp hℓ π).eventually (by simp)] with
    ⟨y, w⟩ ⟨hxsrc, hgvx⟩ ⟨hdom, _⟩ hiff htgt hgerm hSdiff
  dsimp only at htgt hxsrc hgvx hdom hgerm hiff hSdiff ⊢
  intro hS0 ξ hξ
  have hret := hiff.mp hS0
  have hgx := contMDiffAt_levelFun (ℓ := ℓ) hxsrc
  have hPx := (flowTransition_self _ (levelFun (I := I) p ℓ) _ _).trans hret
  have hPd := mdifferentiableAt_flowTransition (g := levelFun (I := I) p ℓ)
    (hV.apply_param w) hdom (by rwa [hret]) (by rwa [hret])
  exact fderiv_equation_inl_apply_of_eventuallyEq π rfl htgt hPx hPd hgerm
    (hSdiff.differentiableAt one_ne_zero) ξ hξ

/-- **Entering the section.** The return branches at time `0`, `R₀`, which flow each `(w, z)` near
`(0, p)` along `V w` into the section, tend to `(0, p)` at
`(0, p)`; near `(0, p)` the flow is defined at its hitting time and lands in the section; and the
chart coordinate of the entry point, projected to `ker ℓ`, together with the parameter, tends to
`0`. -/
private theorem sectionEntry_facts (hℓ : ℓ (V 0 p) ≠ 0) :
    Tendsto (returnMap V p 0 ℓ) (𝓝 ((0 : Λ), p)) (𝓝 ((0 : Λ), p)) ∧
      (∀ᶠ q : Λ × M in 𝓝 (0, p), (hittingTime V p 0 ℓ q, q.2) ∈ flowDomain (V q.1) ∧
        levelFun (I := I) p ℓ (returnMap V p 0 ℓ q).2 = levelFun (I := I) p ℓ p) ∧
      Tendsto (fun q : Λ × M ↦ (ℓ.projKerAlong (V 0 p) hℓ
        (extChartAt I p (returnMap V p 0 ℓ q).2 - extChartAt I p p), q.1))
        (𝓝 ((0 : Λ), p)) (𝓝 0) := by
  obtain ⟨hVv, hT0, hg0, hgv0⟩ :=
    sectionData (T₀ := 0) hV (mem_flowDomain_zero (hV.apply_param 0 p)) (flowOf_zero _ p) hℓ
  have hR₀ : ContinuousAt (returnMap V p 0 ℓ) ((0 : Λ), p) :=
    continuousAt_flowTransition hVv hT0 hg0 hgv0
  have hR₀p := returnMap_base (T₀ := 0) (ℓ := ℓ) (hV.apply_param 0) (flowOf_zero _ p)
  refine ⟨by simpa only [hR₀p] using hR₀.tendsto, ?_, ?_⟩
  · filter_upwards [eventually_mem_flowDomain_and_levelFun_flowOf_hittingTime_eq hV
      (mem_flowDomain_zero (hV.apply_param 0 p)) (flowOf_zero _ p) hℓ] with ⟨w, z⟩ ⟨hdom, hlev⟩
    rw [returnMap_apply (hV.apply_param w)]
    exact ⟨hdom, hlev⟩
  · have h1 : ContinuousAt (fun q : Λ × M ↦ extChartAt I p (returnMap V p 0 ℓ q).2)
        ((0 : Λ), p) :=
      (continuousAt_extChartAt' (by rw [hR₀p]; exact mem_extChartAt_source p)).comp
        (continuousAt_snd.comp hR₀)
    have hc : ContinuousAt (fun q : Λ × M ↦ (ℓ.projKerAlong (V 0 p) hℓ
        (extChartAt I p (returnMap V p 0 ℓ q).2 - extChartAt I p p), q.1)) ((0 : Λ), p) :=
      ((ℓ.projKerAlong (V 0 p) hℓ).continuous.continuousAt.comp
        (h1.sub continuousAt_const)).prodMk continuousAt_fst
    simpa only [hR₀p, sub_self, map_zero, Prod.mk_zero_zero] using hc.tendsto

include hP hp in
/-- **Closed orbits near `p` meet the section.** For `(w, t, z)` near `(0, T₀, p)` with `z`
returning to itself under `V w` at time `t`, the trajectory of `z` meets the section at a point
`x = φ⁻¹ (φ p + y)` with `(y, w)` in a given neighbourhood `N` of the origin; `(y, w)` is a zero of
the section equation, `t` is the hitting time of `x`, and the section is transverse to `V w` at
`x`. -/
theorem eventually_exists_equation_eq_zero (hℓ : ℓ (V 0 p) ≠ 0)
    {N : Set (LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) × Λ)} (hN : N ∈ 𝓝 0) :
    ∀ᶠ q : Λ × ℝ × M in 𝓝 ((0 : Λ), T₀, p), (q.2.1, q.2.2) ∈ flowDomain (V q.1) →
      flowOf (V q.1) q.2.1 q.2.2 = q.2.2 →
      ∃ (y : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)) (s : ℝ), (y, q.1) ∈ N ∧
        (s, q.2.2) ∈ flowDomain (V q.1) ∧ flowOf (V q.1) s q.2.2 = point (I := I) p y ∧
        hittingTime V p T₀ ℓ (q.1, point (I := I) p y) = q.2.1 ∧
        equation V p T₀ ℓ (ℓ.projKerAlong (V 0 p) hℓ) (y, q.1) = 0 ∧
        ContMDiffAt I 𝓘(ℝ) 1 (levelFun (I := I) p ℓ) (point (I := I) p y) ∧
        mvfderiv I (levelFun (I := I) p ℓ) (point (I := I) p y)
          (V q.1 (point (I := I) p y)) ≠ 0 := by
  obtain ⟨hVv, hT, hg, hgv⟩ := sectionData hV hP hp hℓ
  obtain ⟨hR₀t, hentry, hΘ⟩ := sectionEntry_facts hV hℓ
  set φ := extChartAt I p
  set π := ℓ.projKerAlong (V 0 p) hℓ
  have hpr : Tendsto (fun q : Λ × ℝ × M ↦ (q.1, q.2.2)) (𝓝 ((0 : Λ), T₀, p)) (𝓝 ((0 : Λ), p)) :=
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).tendsto' _ _ rfl
  have hpr2 : Tendsto (fun q : Λ × ℝ × M ↦ (q.2.1, returnMap V p 0 ℓ (q.1, q.2.2)))
      (𝓝 ((0 : Λ), T₀, p)) (𝓝 (T₀, ((0 : Λ), p))) :=
    ((continuous_fst.comp continuous_snd).tendsto' _ _ rfl).prodMk_nhds (hR₀t.comp hpr)
  filter_upwards [hpr.eventually (hentry.and ((hΘ.eventually hN).and
    (hR₀t.eventually (eventually_mem_source_and_mvfderiv_levelFun_ne_zero
      hV.continuous.continuousAt hℓ)))),
      hpr2.eventually (eventually_eq_flowHittingTime_iff hVv hT hg hgv)] with
    ⟨w, t, z⟩ ⟨⟨hdomz, hlev⟩, hNw, hfacts⟩ huniq htz hfz
  dsimp only at hdomz hlev hNw hfacts huniq htz hfz ⊢
  rw [returnMap_apply (T₀ := 0) (hV.apply_param w)] at hlev hNw hfacts huniq
  -- The entry point `x` of the trajectory of `z` into the section, and its coordinate `y`.
  set x := flowOf (V w) (hittingTime V p 0 ℓ (w, z)) z
  obtain ⟨hxsrc, hgvx⟩ := hfacts
  have hgx := contMDiffAt_levelFun (ℓ := ℓ) hxsrc
  have hVw := hV.apply_param w
  obtain ⟨-, hftx⟩ := flowOf_flowOf_of_flowOf_eq hVw (t := hittingTime V p 0 ℓ (w, z)) htz hfz
  have ht : t = hittingTime V p T₀ ℓ (w, x) := by
    refine huniq.1 ?_
    rw [flowOf_verticalField hVw, hftx, flowOf_verticalField_base (hV.apply_param 0) hp]
    exact hlev
  rw [levelFun_apply, levelFun_apply] at hlev
  have hyker : φ x - φ p ∈ LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, sub_eq_zero]
    exact hlev
  have hy : point (I := I) p (φ x - φ p) = x := point_extChartAt_sub hxsrc
  rw [ℓ.projKerAlong_apply_idem _ hℓ ⟨_, hyker⟩] at hNw
  refine ⟨⟨_, hyker⟩, _, hNw, hdomz, hy.symm, by rw [hy, ht], ?_, by rwa [hy], by rwa [hy]⟩
  simp only [equation_apply, hy, returnMap_apply hVw, ← ht]
  rw [hftx, sub_self, map_zero]

end Banach

/-! ### Nondegeneracy at regular zeros -/

variable [FiniteDimensional ℝ E] [CompleteSpace Λ]

include hV hP hp in
/-- **A submersive zero of the section equation is a nondegenerate closed orbit.** Near the
origin, if `z = (y, w)` is a zero of the section equation at which its derivative in `y` is onto,
then the point `x = φ⁻¹ (φ p + y)` of the section returns to itself under `V w` at its hitting time
`τ`, and this closed orbit is nondegenerate. -/
private theorem eventually_not_hasEigenvalue_returnDerivative_point
    (hℓ : ℓ (V 0 p) ≠ 0) :
    ∀ᶠ z : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) × Λ in 𝓝 0,
      equation V p T₀ ℓ (ℓ.projKerAlong (V 0 p) hℓ) z = 0 →
      Surjective ((fderiv ℝ (equation V p T₀ ℓ (ℓ.projKerAlong (V 0 p) hℓ)) z).comp
        (ContinuousLinearMap.inl ℝ (LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)) Λ)) →
      ¬(returnDerivative (V z.2) (levelFun (I := I) p ℓ)
        (hittingTime V p T₀ ℓ (z.2, point (I := I) p z.1))
          (point (I := I) p z.1)).HasEigenvalue 1 := by
  set φ := extChartAt I p
  set π := ℓ.projKerAlong (V 0 p) hℓ
  have hι := tendsto_prodMk_point (I := I) (p := p) (ℓ := ℓ) (Λ := Λ)
  filter_upwards [
    hι.eventually (eventually_mem_source_and_mvfderiv_levelFun_ne_zero
      hV.continuous.continuousAt hℓ),
    hι.eventually (eventually_mem_flowDomain_and_levelFun_flowOf_hittingTime_eq hV hP hp hℓ),
    eventually_equation_eq_zero_iff_flowOf_eq hV hP hp hℓ,
    eventually_fderiv_equation_inl_apply hV hP hp hℓ] with
    ⟨y, w⟩ ⟨hxsrc, hgvx⟩ ⟨hdom, _⟩ hiff hder hS0 hsurj
  dsimp only at hxsrc hgvx hdom hiff hder hS0 hsurj ⊢
  set x := point (I := I) p (y : E)
  set τ := hittingTime V p T₀ ℓ (w, x)
  have hVw := hV.apply_param w
  have hgx := contMDiffAt_levelFun (ℓ := ℓ) (I := I) (p := p) hxsrc
  have hfix : flowOf (V w) τ x = x := hiff.mp hS0
  rw [← isNondegenerateFixedPt_flowTransition_iff hVw hdom hfix hgx hgvx,
    isNondegenerateFixedPt_iff]
  have hPx := (flowTransition_self _ (levelFun (I := I) p ℓ) _ _).trans hfix
  have hPd := mdifferentiableAt_flowTransition (g := levelFun (I := I) p ℓ) hVw hdom
    (by rwa [hfix]) (by rwa [hfix])
  refine ⟨hPx, hPd, fun ξ hξ ↦ ?_⟩
  -- The derivative in `y` is injective, being an onto endomorphism of the finite-dimensional
  -- `ker ℓ`; it kills the chart image of `ξ`, which is tangent to the section as `ξ = DP ξ`.
  have hinj : Injective ((fderiv ℝ (equation V p T₀ ℓ π) (y, w)).comp
      (ContinuousLinearMap.inl ℝ (LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)) Λ)) :=
    LinearMap.injective_iff_surjective.2 hsurj
  have hAξ : ℓ (mfderiv I 𝓘(ℝ, E) φ x ξ) = 0 := by
    rw [← mvfderiv_levelFun_apply hxsrc, ← hξ]
    exact mvfderiv_mfderiv_flowTransition_apply_eq_zero hVw hdom hfix hgx hgvx ξ
  have hη := hder hS0 ξ hAξ
  rw [hξ] at hη
  have hη' := hη.trans ((congrArg π (sub_self (mfderiv I 𝓘(ℝ, E) φ x ξ : E))).trans (map_zero π))
  have hη0 := congrArg Subtype.val (hinj (hη'.trans (map_zero _).symm))
  exact (isInvertible_mfderiv_extChartAt hxsrc).injective (hη0.trans (map_zero _).symm)

end Family

end TransverseSection

open TransverseSection

/-! ### Almost every parameter gives nondegenerate returns -/

variable [IsManifold I 1 M] {p : M}
  [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M]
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
  set S := equation V p T₀ ℓ (ℓ.projKerAlong (V 0 p) hℓ)
  -- Parametric transversality for the section equation.
  have hsurj : Surjective (fderiv ℝ S 0) := by
    refine surjective_fderiv_equation hV hP hp hℓ (D := D) hD ?_
    have hv : (V 0 p : E) = V 0 (flowOf (V 0) T₀ p) := by rw [hp]
    rw [hv]
    exact hDrange
  obtain ⟨Q, hQ, hnull⟩ :=
    exists_mem_nhds_addHaar_setOf_exists_not_surjective_fderiv_comp_inl_eq_zero μ
      (f := S) (x := 0) (l := 0) (c := 0)
      (by rw [Prod.mk_zero_zero]; exact contDiffAt_equation_zero hV hP hp hℓ _)
      (by rwa [Prod.mk_zero_zero])
      (by rw [Prod.mk_zero_zero]; exact equation_zero (hV.apply_param 0) hp _)
      (by simp)
  rw [Prod.mk_zero_zero] at hQ
  -- Every closed orbit near `p` gives a zero of the section equation in `Q`, near which its
  -- submersivity is nondegeneracy.
  refine ⟨_, eventually_exists_equation_eq_zero hV hP hp hℓ (inter_mem hQ
    (eventually_not_hasEigenvalue_returnDerivative_point hV hP hp hℓ)), ?_⟩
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
