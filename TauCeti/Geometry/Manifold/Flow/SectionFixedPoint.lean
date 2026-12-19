/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import TauCeti.Geometry.Manifold.Flow.Parametric
public import TauCeti.Geometry.Manifold.MFDeriv.Chart.Slice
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
  kills. The full derivative is onto when the range of `D` and `V 0 p` span `T_p M`.
* At a zero `(y, w)` of `F` near the origin, the point `x = φ⁻¹ (φ p + y)` is a fixed point of
  `P_w`, and the derivative of `F` in `y` is `DP_w - 1` read on `ker ℓ`. If it is onto, it is
  injective, so `1` is not an eigenvalue of the linearized return map of `x`.

The local results also apply to Banach spaces and arbitrary continuous linear maps
`π : E →L[ℝ] ker ℓ`. Writing `ρ` for the canonical projection above, the parameter derivative
becomes `π (ρ (D w'))`. If `π` maps the kernel onto itself, the same spanning condition gives
surjectivity of the full derivative at the origin. Injectivity of `π` on the kernel suffices
to identify zeros with fixed points. To exclude eigenvalue `1` we use injectivity of the
derivative in `y` at a zero. Only in finite dimension do we infer this from surjectivity in `y`.

Every closed orbit near `p` with period near `T₀` meets the section near `p`, at a point where its
nondegeneracy can be read off; by `TauCeti.hasEigenvalue_returnDerivative_iff` nondegeneracy does
not depend on the section or the base point on the orbit.

## Main definitions

The chart displacement map `ModelWithCorners.extChartAtSymmAdd`, restricted to the kernel of the
defining form, parametrizes the level of `TauCeti.TransverseSection.levelFun` through the base
point. In `TauCeti.TransverseSection`, the vertical field supplies the `hittingTime` and
`returnMap` used in `equation`. These constructions work for Banach model and parameter spaces.

## Main results

* `TauCeti.TransverseSection.levelFun_extChartAtSymmAdd` puts displacements in the kernel
  on the level through the base point.
* `TauCeti.TransverseSection.hittingTime_base` gives the prescribed time at the base point.
  `TauCeti.TransverseSection.returnMap_base` shows that a closed orbit fixes the base point.
* `TauCeti.TransverseSection.eventually_mem_flowDomain_hittingTime` gives nearby domain
  membership and `TauCeti.TransverseSection.tendsto_flowOf_hittingTime` gives convergence
  to the base endpoint, even without transversality.
* For a transverse hit at this endpoint,
  `TauCeti.TransverseSection.eventually_levelFun_flowOf_hittingTime_eq` gives landing on its
  level and `TauCeti.TransverseSection.eventually_eq_hittingTime_iff` gives local uniqueness.
  `TauCeti.TransverseSection.eventually_eventuallyEq_snd_returnMap` identifies the return germ
  with that of the individual field.
* `TauCeti.TransverseSection.contMDiffAt_hittingTime` and
  `TauCeti.TransverseSection.contMDiffAt_returnMap` give joint `C^n` regularity in the parameter
  and initial point for `1 ≤ n ≤ ∞`, including the constant-time case. Both use regularity
  of the field and level. The return map also needs the base time in the flow domain.
* `TauCeti.TransverseSection.contDiffAt_equation_zero` gives `C^n` regularity at the origin
  when the base trajectory is defined at `T₀` and its endpoint lies in the chart.
  `TauCeti.TransverseSection.equation_zero` gives vanishing there for a closed return.
* `TauCeti.TransverseSection.eventually_equation_eq_zero_iff_flowOf_eq` identifies nearby
  zeros with returns at the hitting time.
* `TauCeti.TransverseSection.fderiv_equation_zero_inr_apply` computes the parameter derivative.
  `TauCeti.TransverseSection.eventually_fderiv_equation_inl_apply` computes the derivative
  along the section at nearby zeros.
* `TauCeti.TransverseSection.eventually_exists_equation_eq_zero` gives nearby flow-domain
  membership and sends nearby closed orbits to zeros of the section equation.
* `TauCeti.TransverseSection.eventually_not_hasEigenvalue_returnDerivative_extChartAtSymmAdd`
  gives nondegeneracy for Banach models at nearby zeros where the derivative in `y`
  is injective.
* `TauCeti.exists_ae_not_hasEigenvalue_returnDerivative_flowOf_of_range_sup_span_eq_top_of_ne_zero`:
  for a `C¹` family `V` satisfying the spanning condition at a closed orbit with `V 0 p ≠ 0`,
  there is a neighbourhood of `(0, T₀, p)` inside the flow domain where, for almost every `w`,
  every return of `V w` is nondegenerate.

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

/-- The level function is the linear form composed with the preferred chart. -/
theorem levelFun_def {p : M} :
    levelFun (I := I) p ℓ = ℓ ∘ extChartAt I p := by
  funext x
  rw [levelFun, comp_apply]

/-- Read the defining function of the section in the extended chart at `p`. -/
theorem levelFun_apply {p x : M} : levelFun (I := I) p ℓ x = ℓ (extChartAt I p x) := by
  rw [levelFun_def, comp_apply]

/-- Two points on the same level have chart coordinates differing by a vector in the kernel. -/
theorem extChartAt_sub_mem_ker_of_levelFun_eq {p x y : M}
    (h : levelFun (I := I) p ℓ x = levelFun (I := I) p ℓ y) :
    extChartAt I p x - extChartAt I p y ∈ LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) :=
  LinearMap.sub_mem_ker_iff.mpr h

/-- Displacements in the kernel of the form stay on the base level inside the chart. -/
theorem levelFun_extChartAtSymmAdd {p : M} {y : E}
    (htgt : extChartAt I p p + y ∈ (extChartAt I p).target) (hy : ℓ y = 0) :
    levelFun (I := I) p ℓ (I.extChartAtSymmAdd p y) = levelFun (I := I) p ℓ p := by
  rw [levelFun_apply, levelFun_apply, extChartAt_extChartAtSymmAdd htgt, map_add, hy, add_zero]

section Coordinates

variable {Λ : Type*} [TopologicalSpace Λ] [Zero Λ] {p : M}

private theorem tendsto_sectionDisplacement :
    Tendsto (fun z : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) × Λ ↦ (z.1 : E)) (𝓝 0) (𝓝 0) :=
  (continuous_subtypeVal.comp continuous_fst).tendsto' _ _ rfl

private theorem tendsto_sectionInitialData :
    Tendsto (fun z : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) × Λ ↦ (z.2, I.extChartAtSymmAdd p z.1))
      (𝓝 0) (𝓝 ((0 : Λ), p)) := by
  refine (continuous_snd.tendsto' _ _ rfl).prodMk_nhds ?_
  have h := (continuousAt_extChartAtSymmAdd_zero (I := I) (p := p)).tendsto.comp
    (tendsto_sectionDisplacement (ℓ := ℓ) (Λ := Λ))
  rwa [extChartAtSymmAdd_zero] at h

end Coordinates

variable {p : M}

/-- The section function is `C^n` on the chart source of a `C^n` manifold. -/
theorem contMDiffAt_levelFun {n : ℕ∞ω} [IsManifold I n M] {x : M}
    (hx : x ∈ (extChartAt I p).source) :
    ContMDiffAt I 𝓘(ℝ) n (levelFun (I := I) p ℓ) x :=
  ℓ.contDiff.contMDiff.contMDiffAt.comp x (contMDiffAt_extChartAt' (by simpa using hx))

variable [IsManifold I 1 M]

/-- The section differential is the chart differential followed by the linear form. -/
theorem mvfderiv_levelFun_apply {x : M} (hx : x ∈ (extChartAt I p).source)
    (u : TangentSpace I x) :
    mvfderiv I (levelFun (I := I) p ℓ) x u = ℓ (mfderiv I 𝓘(ℝ, E) (extChartAt I p) x u) :=
  ℓ.mvfderiv_comp_apply (g := extChartAt I p) (mdifferentiableAt_extChartAt (by simpa using hx)) u

/-- At the chart center the differential of the level function is the defining form. -/
@[simp]
theorem mvfderiv_levelFun_self_apply (v : TangentSpace I p) :
    mvfderiv I (levelFun (I := I) p ℓ) p v = ℓ v := by
  rw [mvfderiv_levelFun_apply (mem_extChartAt_source p), mfderiv_extChartAt_self]
  exact congrArg ℓ (ContinuousLinearMap.id_apply v)

/-- A continuous family transverse to the level at the base point is transverse to
each nearby point's own level in the chart. -/
theorem eventually_mem_source_and_mvfderiv_levelFun_ne_zero {Λ : Type*}
    [TopologicalSpace Λ] {a₀ : Λ} {V : Λ → (x : M) → TangentSpace I x}
    (hV : ContinuousAt (fun z : Λ × M ↦ (⟨z.2, V z.1 z.2⟩ : TangentBundle I M)) (a₀, p))
    (hℓ : ℓ (V a₀ p) ≠ 0) :
    ∀ᶠ q : Λ × M in 𝓝 (a₀, p), q.2 ∈ (extChartAt I p).source ∧
      mvfderiv I (levelFun (I := I) p ℓ) q.2 (V q.1 q.2) ≠ 0 := by
  have hx := (isOpen_extChartAt_source (I := I) p).mem_nhds (mem_extChartAt_source p)
  filter_upwards [continuousAt_snd.preimage_mem_nhds hx,
    eventually_contMDiffAt_and_mvfderiv_apply_ne_zero hV
      (contMDiffAt_levelFun (mem_extChartAt_source p)) (by simpa using hℓ)]
    with q hq ⟨_, hgv⟩
  exact ⟨hq, hgv⟩

private theorem levelFun_at_return {v : (x : M) → TangentSpace I x} {T₀ : ℝ}
    (hp : flowOf v T₀ p = p) (hℓ : ℓ (v p) ≠ 0) :
    ContMDiffAt I 𝓘(ℝ) 1 (levelFun (I := I) p ℓ) (flowOf v T₀ p) ∧
      mvfderiv I (levelFun (I := I) p ℓ) (flowOf v T₀ p) (v (flowOf v T₀ p)) ≠ 0 := by
  rw [hp]
  exact ⟨contMDiffAt_levelFun (mem_extChartAt_source p), by simpa using hℓ⟩

/-! ### The vertical field and its return branches -/

section Family

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  {V : Λ → (x : M) → TangentSpace I x} {T₀ : ℝ}

variable [BoundarylessManifold I M] [T2Space M]

variable (hV : ContMDiff (𝓘(ℝ, Λ).prod I) I.tangent 1
  (fun z : Λ × M ↦ (⟨z.2, V z.1 z.2⟩ : TangentBundle I M)))
variable (hV₀ : CMDiff 1 (fun x ↦ (⟨x, V 0 x⟩ : TangentBundle I M)))
variable {n : ℕ∞} (hn : 1 ≤ n)
  (hVn : ContMDiff (𝓘(ℝ, Λ).prod I) I.tangent n
    (fun z : Λ × M ↦ (⟨z.2, V z.1 z.2⟩ : TangentBundle I M)))
variable (hP : (T₀, p) ∈ flowDomain (V 0)) (hp : flowOf (V 0) T₀ p = p)

section Banach

variable [CompleteSpace E] [CompleteSpace Λ]

/-- The hitting time of the vertical field near `T₀` and `(0, p)`. For a jointly C¹ family with
`(T₀, p)` in the flow domain of `V 0`, the target is the level of `levelFun p ℓ` through the
endpoint `q = flowOf (V 0) T₀ p`. If this function is C¹ at `q` with nonzero derivative along
`V 0 q`, nearby trajectories reach that level at a unique nearby time. When `q = p`, this is
the section through `p` and the transversality condition is `ℓ (V 0 p) ≠ 0`. Outside the hitting
hypotheses the chosen time is constant and need not give a hit. -/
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

/-- The transition of the vertical field at `hittingTime`. Under the local hitting hypotheses
above it preserves the parameter and reaches the level through `flowOf (V 0) T₀ p`. If the base
trajectory returns to `p`, restriction to the section through `p` gives the return branches. -/
def returnMap (V : Λ → (x : M) → TangentSpace I x) (p : M) (T₀ : ℝ)
    (ℓ : E →L[ℝ] ℝ) : Λ × M → Λ × M :=
  flowTransition (verticalField 𝓘(ℝ, Λ) V) (levelFun (I := I) p ℓ ∘ Prod.snd) T₀ (0, p)

/-- The return map is the transition of the vertical field to the prescribed level. -/
theorem returnMap_def :
    returnMap V p T₀ ℓ =
      flowTransition (verticalField 𝓘(ℝ, Λ) V) (levelFun (I := I) p ℓ ∘ Prod.snd) T₀ (0, p) := by
  rw [returnMap]

/-- The displacement `φ (P_w (φ⁻¹ (φ p + y))) - (φ p + y)` of the transition `P_w` in the chart
`φ` at `p`, mapped by `π` to `ker ℓ`. Under the hypotheses of `hittingTime`, the transition lands
on the level through `flowOf (V 0) T₀ p`. When this endpoint equals `p` and `π` is injective on
`ker ℓ`, nearby zeros are precisely the fixed points of the return branches on the section. -/
def equation (V : Λ → (x : M) → TangentSpace I x) (p : M) (T₀ : ℝ)
    (ℓ : E →L[ℝ] ℝ) (π : E →L[ℝ] LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)) :
    LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) × Λ → LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) :=
  fun z ↦ π (extChartAt I p (returnMap V p T₀ ℓ (z.2, I.extChartAtSymmAdd p z.1)).2 -
    extChartAt I p p - z.1)

/-- The section equation is the projected chart displacement as a function of both inputs. -/
theorem equation_def {π : E →L[ℝ] LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)} :
    equation V p T₀ ℓ π = fun z ↦
      π (extChartAt I p (returnMap V p T₀ ℓ (z.2, I.extChartAtSymmAdd p z.1)).2 -
        extChartAt I p p - z.1) := by
  funext z
  rw [equation]

/-- The equation evaluates the projected displacement of the return map in the chart. -/
theorem equation_apply {π : E →L[ℝ] LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)}
    (z : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) × Λ) :
    equation V p T₀ ℓ π z =
      π (extChartAt I p (returnMap V p T₀ ℓ (z.2, I.extChartAtSymmAdd p z.1)).2 -
        extChartAt I p p - z.1) := by
  rw [equation_def]

/-- The return map fixes the parameter and follows the field for the chosen time. -/
theorem returnMap_apply {w : Λ}
    (hw : CMDiff 1 (fun y ↦ (⟨y, V w y⟩ : TangentBundle I M))) (x : M) :
    returnMap V p T₀ ℓ (w, x) = (w, flowOf (V w) (hittingTime V p T₀ ℓ (w, x)) x) :=
  flowTransition_verticalField (G := levelFun (I := I) p ℓ ∘ Prod.snd) hw x

section Base

-- Use the simp normal form of `flowOf (V 0) T₀ p = p` for both base-point rules.
variable (hret : maximalIntegralCurve (V 0) p T₀ = p)
include hV₀ hret

/-- The return map fixes the base point when the unperturbed trajectory returns there. -/
@[simp]
theorem returnMap_base : returnMap V p T₀ ℓ (0, p) = (0, p) := by
  rw [returnMap_apply hV₀, hittingTime_base, flowOf_apply, hret]

/-- The equation vanishes at zero for every choice of the linear map `π`. -/
@[simp]
theorem equation_zero (π : E →L[ℝ] LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)) :
    equation V p T₀ ℓ π 0 = 0 := by
  simp [equation_apply, extChartAtSymmAdd_zero, returnMap_base hV₀ hret]

end Base

/-! ### Regularity of the section equation -/

section Smooth

variable [IsManifold I n M]

include hn hVn

/-- For a jointly `C^n` family and a level function `C^n` at the base endpoint, the chosen
time is jointly `C^n` at `(0, p)`. Outside the transverse hitting hypotheses it is constant. -/
theorem contMDiffAt_hittingTime
    (hg : ContMDiffAt I 𝓘(ℝ) n (levelFun (I := I) p ℓ) (flowOf (V 0) T₀ p)) :
    ContMDiffAt (𝓘(ℝ, Λ).prod I) 𝓘(ℝ) n (hittingTime V p T₀ ℓ) (0, p) :=
  contMDiffAt_flowHittingTime_verticalField hn hVn (hg.comp ((0 : Λ), _) contMDiffAt_snd)

include hP

/-- The return map is jointly `C^n` at `(0, p)` if the base trajectory is defined at `T₀`
and the level function is `C^n` at its endpoint. No return or transversality is needed. -/
theorem contMDiffAt_returnMap
    (hg : ContMDiffAt I 𝓘(ℝ) n (levelFun (I := I) p ℓ) (flowOf (V 0) T₀ p)) :
    ContMDiffAt (𝓘(ℝ, Λ).prod I) (𝓘(ℝ, Λ).prod I) n (returnMap V p T₀ ℓ) (0, p) :=
  contMDiffAt_flowTransition_verticalField hn hVn hP (hg.comp ((0 : Λ), _) contMDiffAt_snd)

/-- For a jointly `C^n` family the section equation is `C^n` at the origin if the base
trajectory is defined at `T₀` and its endpoint lies in the chart. -/
theorem contDiffAt_equation_zero (hsrc : flowOf (V 0) T₀ p ∈ (extChartAt I p).source)
    (π : E →L[ℝ] LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)) :
    ContDiffAt ℝ n (equation V p T₀ ℓ π) 0 := by
  have hn1 : (1 : ℕ∞ω) ≤ n := by exact_mod_cast hn
  set φ := extChartAt I p
  let K := LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)
  let L : K × Λ →L[ℝ] E := K.subtypeL.comp (ContinuousLinearMap.fst ℝ K Λ)
  have hslice : ContMDiffAt 𝓘(ℝ, K × Λ) I n (I.extChartAtSymmAdd p ∘ L) 0 := by
    rw [extChartAtSymmAdd_comp]
    exact (contMDiffOn_extChartAt_symm_add p L).contMDiffAt
      (tendsto_sectionDisplacement.eventually (eventually_extChartAt_add_mem_target
        (p := p) (I := I) BoundarylessManifold.isInteriorPoint))
  have hι : ContMDiffAt 𝓘(ℝ, K × Λ) (𝓘(ℝ, Λ).prod I) n
      (fun z : K × Λ ↦ (z.2, I.extChartAtSymmAdd p z.1)) 0 :=
    contDiff_snd.contMDiff.contMDiffAt.prodMk hslice
  have hR := (contMDiffAt_returnMap hn hVn hP (contMDiffAt_levelFun (ℓ := ℓ) hsrc)).comp_of_eq hι
    (by simp [extChartAtSymmAdd_zero])
  have h2 : ContMDiffAt 𝓘(ℝ, K × Λ) 𝓘(ℝ, E) n
      (fun z : K × Λ ↦ φ (returnMap V p T₀ ℓ (z.2, I.extChartAtSymmAdd p z.1)).2) 0 :=
    (contMDiffAt_extChartAt' (x' := flowOf (V 0) T₀ p) (by simpa [φ] using hsrc)).comp_of_eq
      (contMDiffAt_snd.comp _ hR)
      (by simp [extChartAtSymmAdd_zero, returnMap_apply ((hVn.apply_param 0).of_le hn1)])
  rw [contMDiffAt_iff_contDiffAt] at h2
  exact π.contDiff.contDiffAt.comp _
    ((h2.sub (contDiffAt_const (c := φ p))).sub L.contDiff.contDiffAt)

end Smooth

/-! ### Nearby hitting times -/

section HittingTime

include hV hP

/-- Nearby trajectories are defined at the chosen time, even in the constant-time case. -/
theorem eventually_mem_flowDomain_hittingTime :
    ∀ᶠ q : Λ × M in 𝓝 (0, p), (hittingTime V p T₀ ℓ q, q.2) ∈ flowDomain (V q.1) :=
  eventually_mem_flowDomain_flowHittingTime_verticalField
    (G := levelFun (I := I) p ℓ ∘ Prod.snd) hV hP

/-- Nearby endpoints at the chosen time tend to the base endpoint. In particular they remain
in any chart containing it, even without a transverse hit or a closed return. -/
theorem tendsto_flowOf_hittingTime :
    Tendsto (fun q : Λ × M ↦ flowOf (V q.1) (hittingTime V p T₀ ℓ q) q.2)
      (𝓝 (0, p)) (𝓝 (flowOf (V 0) T₀ p)) :=
  tendsto_flowOf_flowHittingTime_verticalField (G := levelFun (I := I) p ℓ ∘ Prod.snd) hV hP

section Transverse

variable (hg : ContMDiffAt I 𝓘(ℝ) 1 (levelFun (I := I) p ℓ) (flowOf (V 0) T₀ p))
  (hgv : mvfderiv I (levelFun (I := I) p ℓ) (flowOf (V 0) T₀ p) (V 0 (flowOf (V 0) T₀ p)) ≠ 0)
include hg hgv

/-- **Local uniqueness of the hitting time.** For a transverse hit and `(t, w, x)` near
`(T₀, 0, p)`, the trajectory from `x` under `V w` reaches the level through the base endpoint
at time `t` exactly when `t` is the chosen hitting time. -/
theorem eventually_eq_hittingTime_iff :
    ∀ᶠ q : ℝ × Λ × M in 𝓝 (T₀, 0, p),
      levelFun (I := I) p ℓ (flowOf (V q.2.1) q.1 q.2.2) =
        levelFun (I := I) p ℓ (flowOf (V 0) T₀ p) ↔ q.1 = hittingTime V p T₀ ℓ q.2 :=
  eventually_eq_flowHittingTime_verticalField_iff (G := levelFun (I := I) p ℓ ∘ Prod.snd)
    hV hP (hg.comp (0, _) contMDiffAt_snd) hgv

/-- Nearby trajectories reach the level through the base endpoint at their hitting time. -/
theorem eventually_levelFun_flowOf_hittingTime_eq :
    ∀ᶠ q : Λ × M in 𝓝 (0, p),
      levelFun (I := I) p ℓ (flowOf (V q.1) (hittingTime V p T₀ ℓ q) q.2) =
        levelFun (I := I) p ℓ (flowOf (V 0) T₀ p) :=
  (eventually_flowHittingTime_verticalField (G := levelFun (I := I) p ℓ ∘ Prod.snd)
    hV hP (hg.comp (0, _) contMDiffAt_snd) hgv).mono fun _ h ↦ h.2

/-- Near the base point the vertical return branch agrees locally with the transition
map of the individual field at the hitting time. -/
theorem eventually_eventuallyEq_snd_returnMap :
    ∀ᶠ q : Λ × M in 𝓝 (0, p),
      (fun x ↦ (returnMap V p T₀ ℓ (q.1, x)).2) =ᶠ[𝓝 q.2]
        flowTransition (V q.1) (levelFun (I := I) p ℓ) (hittingTime V p T₀ ℓ q) q.2 :=
  eventually_eventuallyEq_snd_flowTransition_verticalField_at_hittingTime
    (G := levelFun (I := I) p ℓ ∘ Prod.snd) hV hP (hg.comp (0, _) contMDiffAt_snd) hgv

end Transverse

include hp

/-! ### The parameter derivative -/

/-- **The parameter derivative for the canonical projection.** Let `ρ` be projection onto
`ker ℓ` along `V 0 p`. At the origin the derivative in direction `w'` is `ρ (D w')`, where `D`
is the derivative of `w ↦ Φ^{V w}_{T₀}(p)`. The change in hitting time only adds a multiple
of `V 0 p`, which `ρ` kills. -/
private theorem fderiv_equation_projKerAlong_zero_inr_apply (hℓ : ℓ (V 0 p) ≠ 0)
    {D : Λ →L[ℝ] E}
    (hD : HasMFDerivAt 𝓘(ℝ, Λ) I (fun w ↦ flowOf (V w) T₀ p) 0 D) (w' : Λ) :
    fderiv ℝ (equation V p T₀ ℓ (ℓ.projKerAlong (V 0 p) hℓ)) 0 (0, w') =
      ℓ.projKerAlong (V 0 p) hℓ (D w') := by
  set π := ℓ.projKerAlong (V 0 p) hℓ
  have hsrc : flowOf (V 0) T₀ p ∈ (extChartAt I p).source := by
    rw [hp]
    exact mem_extChartAt_source p
  -- The hitting time `σ` of the points `(w, p)`.
  set σ : Λ → ℝ := fun w ↦ hittingTime V p T₀ ℓ (w, p)
  have hσ : DifferentiableAt ℝ σ 0 := by
    have hτ := contMDiffAt_hittingTime le_rfl hV (contMDiffAt_levelFun (ℓ := ℓ) hsrc)
    have h := hτ.comp (0 : Λ)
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
    exact (contDiffAt_equation_zero le_rfl hV hP hsrc π).differentiableAt (by simp)
  have hslice := (π.hasFDerivAt.comp (0 : Λ)
    ((hΨ.comp_graph hσ.hasFDerivAt).sub_const (extChartAt I p p))).congr_of_eventuallyEq
      (f₁ := fun w ↦ equation V p T₀ ℓ π (0, w))
      (Eventually.of_forall fun w ↦ by
        simp [equation_apply, extChartAtSymmAdd_zero, returnMap_apply (hV.apply_param w), σ])
  have h := congrArg (· w') ((fderiv_slice_right hS).symm.trans hslice.fderiv)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_id', id_eq, Prod.mk_zero_zero] at h
  rw [h, ContinuousLinearMap.coprod_apply, map_add, add_eq_left]
  -- `π` kills the multiple of the field added by the change of the hitting time.
  exact (π.map_smul _ (V 0 p)).trans (by rw [ℓ.projKerAlong_apply_self _ hℓ, smul_zero])

/-- The parameter derivative for any `π` is the fixed-time derivative projected along the
velocity, followed by `π`. Indeed the displacement of a true hit belongs to `ker ℓ`. -/
theorem fderiv_equation_zero_inr_apply (hℓ : ℓ (V 0 p) ≠ 0)
    (π : E →L[ℝ] LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)) {D : Λ →L[ℝ] E}
    (hD : HasMFDerivAt 𝓘(ℝ, Λ) I (fun w ↦ flowOf (V w) T₀ p) 0 D) (w' : Λ) :
    fderiv ℝ (equation V p T₀ ℓ π) 0 (0, w') = π (ℓ.projKerAlong (V 0 p) hℓ (D w')) := by
  set ρ := ℓ.projKerAlong (V 0 p) hℓ
  let L := π.comp (LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)).subtypeL
  have heq : equation V p T₀ ℓ π =ᶠ[𝓝 0] L ∘ equation V p T₀ ℓ ρ := by
    obtain ⟨hg, hgv⟩ := levelFun_at_return hp hℓ
    have hlevel := eventually_levelFun_flowOf_hittingTime_eq hV hP hg hgv
    rw [hp] at hlevel
    filter_upwards [(tendsto_sectionInitialData (I := I) (ℓ := ℓ)).eventually hlevel]
      with ⟨y, w⟩ hy
    simp only [equation_apply, comp_apply, returnMap_apply (hV.apply_param w),
      L, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
    apply congrArg π
    refine (congrArg Subtype.val (ℓ.projKerAlong_apply_idem _ hℓ ⟨_, ?_⟩)).symm
    exact Submodule.sub_mem _ (extChartAt_sub_mem_ker_of_levelFun_eq hy) y.property
  have hd := (contDiffAt_equation_zero le_rfl hV hP
    (by rw [hp]; exact mem_extChartAt_source p) ρ).differentiableAt one_ne_zero
  rw [heq.fderiv_eq, fderiv_comp _ L.differentiableAt hd, L.fderiv,
    ContinuousLinearMap.comp_apply, fderiv_equation_projKerAlong_zero_inr_apply hV hP hp hℓ hD]
  simp only [L, ρ, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]

/-- **Surjectivity of the differential at the origin.** If the range of the parameter derivative
`D` of `w ↦ Φ^{V w}_{T₀}(p)` and the field `V 0 p` span the tangent space and `π` maps `ker ℓ` onto
itself, the derivative of the section equation in `(y, w)` at the origin is onto `ker ℓ`.
In Banach spaces this need not give
a continuous linear right inverse. -/
theorem surjective_fderiv_equation (hℓ : ℓ (V 0 p) ≠ 0)
    (π : E →L[ℝ] LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ))
    (hπ : Surjective fun u : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) ↦ π u)
    {D : Λ →L[ℝ] E}
    (hD : HasMFDerivAt 𝓘(ℝ, Λ) I (fun w ↦ flowOf (V w) T₀ p) 0 D)
    (hDrange : LinearMap.range (D : Λ →ₗ[ℝ] E) ⊔ (ℝ ∙ (V 0 p : E)) = ⊤) :
    Surjective (fderiv ℝ (equation V p T₀ ℓ π) 0) := by
  intro u
  obtain ⟨k, rfl⟩ := hπ u
  -- Write `k = D w' + c • V 0 p`.
  have hk : (k : E) ∈ (⊤ : Submodule ℝ E) := Submodule.mem_top
  rw [← hDrange] at hk
  obtain ⟨a, ⟨w', rfl⟩, b, hb, hab⟩ := Submodule.mem_sup.1 hk
  have hker : ℝ ∙ (V 0 p : E) ≤ (ℓ.projKerAlong (V 0 p) hℓ).ker :=
    (Submodule.span_singleton_le_iff_mem _ _).2 (ℓ.projKerAlong_apply_self _ hℓ)
  have hb0 : ℓ.projKerAlong (V 0 p) hℓ b = 0 := hker hb
  refine ⟨(0, w'), ?_⟩
  rw [fderiv_equation_zero_inr_apply hV hP hp hℓ π hD]
  apply congrArg π
  apply congrArg Subtype.val
  rw [← ℓ.projKerAlong_apply_idem _ hℓ k,
    ← hab, ContinuousLinearMap.coe_coe, map_add, hb0, add_zero]

end HittingTime

/-! ### Zeros and the derivative along the section -/

/-- **Zeros of the section equation are fixed points.** If `(y, w)` is a zero of the section
equation and the trajectory of `x = φ⁻¹ (φ p + y)` reaches the section at its hitting time `τ` at a
point of the chart, then `x` returns to itself at time `τ`. -/
private theorem flowOf_eq_of_equation_eq_zero
    {π : E →L[ℝ] LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)}
    (hπ : Injective fun u : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) ↦ π u)
    {y : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)} {w : Λ} {x : M} (hx : I.extChartAtSymmAdd p y = x)
    (hw : CMDiff 1 (fun z ↦ (⟨z, V w z⟩ : TangentBundle I M)))
    {τ : ℝ} (hτ : hittingTime V p T₀ ℓ (w, x) = τ)
    (htgt : extChartAt I p p + (y : E) ∈ (extChartAt I p).target)
    (hlevel : levelFun (I := I) p ℓ (flowOf (V w) τ x) = levelFun (I := I) p ℓ p)
    (hretsrc : flowOf (V w) τ x ∈ (extChartAt I p).source)
    (hS0 : equation V p T₀ ℓ π (y, w) = 0) :
    flowOf (V w) τ x = x := by
  subst hx hτ
  set φ := extChartAt I p
  have hφx : φ (I.extChartAtSymmAdd p y) = φ p + y := extChartAt_extChartAtSymmAdd htgt
  set x := I.extChartAtSymmAdd p (y : E)
  set τ := hittingTime V p T₀ ℓ (w, x)
  have h0 : π (φ (flowOf (V w) τ x) - φ p - y) = 0 := by
    simpa only [equation_apply, returnMap_apply hw] using hS0
  -- The displacement lies in `ker ℓ`, where `π` is injective.
  have hΔ : φ (flowOf (V w) τ x) - φ p - (y : E) ∈ LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) := by
    exact Submodule.sub_mem _ (extChartAt_sub_mem_ker_of_levelFun_eq hlevel) y.property
  have h1 : (⟨_, hΔ⟩ : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)) = 0 := hπ (h0.trans (map_zero π).symm)
  have h2 : φ (flowOf (V w) τ x) = φ x := by
    rw [hφx]
    have := congrArg Subtype.val h1
    simp only [ZeroMemClass.coe_zero] at this
    rw [sub_sub, sub_eq_zero] at this
    exact this
  exact φ.injOn hretsrc (extChartAtSymmAdd_mem_source htgt) h2

/-- Near `y`, the section equation at the parameter `w` reads the transition map `P` of `V w`
which agrees near `φ⁻¹ (φ p + y)` with the return branch of the vertical field:
`F (y', w) = π (φ (P (φ⁻¹ (φ p + y'))) - φ p - y')`. -/
private theorem equation_eventuallyEq (π : E →L[ℝ] LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ))
    {y : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)} {w : Λ} {P : M → M}
    (htgt : extChartAt I p p + (y : E) ∈ (extChartAt I p).target)
    (hgerm : (fun x' ↦ (returnMap V p T₀ ℓ (w, x')).2) =ᶠ[𝓝 (I.extChartAtSymmAdd p y)] P) :
    (fun y' ↦ equation V p T₀ ℓ π (y', w)) =ᶠ[𝓝 y] fun y' ↦
      π (extChartAt I p (P ((extChartAt I p).symm (extChartAt I p p + y'))) - extChartAt I p p -
        y') := by
  have hcont : ContinuousAt
      (fun y' : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) ↦ I.extChartAtSymmAdd p (y' : E)) y :=
    (continuousAt_extChartAtSymmAdd htgt).comp continuous_subtypeVal.continuousAt
  filter_upwards [hcont.preimage_mem_nhds hgerm] with y' hy'
  rw [equation_apply, ← extChartAtSymmAdd_apply]
  exact congrArg (fun q ↦ π (extChartAt I p q - extChartAt I p p - (y' : E))) hy'

/-- At a fixed point of a differentiable return germ `P`, the derivative in the section
direction `dφ ξ` is `π (dφ (DP ξ) - dφ ξ)`. -/
private theorem fderiv_equation_inl_apply_of_eventuallyEq
    (π : E →L[ℝ] LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ))
    {y : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)} {w : Λ} {x : M} (hx : I.extChartAtSymmAdd p y = x)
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
  have hsymmx : φ.symm (φ p + y) = x := by rwa [← extChartAtSymmAdd_apply]
  have hxsrc : x ∈ φ.source := hx ▸ extChartAtSymmAdd_mem_source htgt
  have hφx : φ x = φ p + y := by rw [← hx, extChartAt_extChartAtSymmAdd htgt]
  have hφd : MDifferentiableAt I 𝓘(ℝ, E) φ x :=
    mdifferentiableAt_extChartAt (by simpa [φ] using hxsrc)
  -- Differentiate the coordinate expression once, then use the chart chain rule on `dφ ξ`.
  have hd : DifferentiableAt ℝ ((φ ∘ P) ∘ φ.symm) (φ p + y) := by
    have htarget := ModelWithCorners.extChartAt_target_mem_nhds_of_isInteriorPoint
      (k := 1) one_ne_zero p hxsrc BoundarylessManifold.isInteriorPoint
    rw [hφx] at htarget
    -- Here the coordinate derivative uses the inverse chart itself at the displaced point.
    have hsymm := mdifferentiableOn_extChartAt_symm.mdifferentiableAt htarget
    exact mdifferentiableAt_iff_differentiableAt.mp
      ((hφd.comp_of_eq x hPd hPx).comp_of_eq _ hsymm hsymmx)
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

include hV hP hp

/-! ### Closed returns and zeros -/

/-- Near the origin a zero of the equation is exactly a return of the section point to
itself at the hitting time. It suffices that `π` be injective on `ker ℓ`. -/
theorem eventually_equation_eq_zero_iff_flowOf_eq (hℓ : ℓ (V 0 p) ≠ 0)
    (π : E →L[ℝ] LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ))
    (hπ : Injective fun u : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) ↦ π u) :
    ∀ᶠ z : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) × Λ in 𝓝 0,
      let x := I.extChartAtSymmAdd p z.1
      equation V p T₀ ℓ π z = 0 ↔
        flowOf (V z.2) (hittingTime V p T₀ ℓ (z.2, x)) x = x := by
  have hι := tendsto_sectionInitialData (I := I) (p := p) (ℓ := ℓ) (Λ := Λ)
  obtain ⟨hg, hgv⟩ := levelFun_at_return hp hℓ
  have hlevel := eventually_levelFun_flowOf_hittingTime_eq hV hP hg hgv
  have hend := tendsto_flowOf_hittingTime (ℓ := ℓ) hV hP
  rw [hp] at hlevel hend
  filter_upwards [tendsto_sectionDisplacement.eventually
      (eventually_extChartAt_add_mem_target (I := I) (p := p) BoundarylessManifold.isInteriorPoint),
    hι.eventually hlevel, hι.eventually (hend.eventually (extChartAt_source_mem_nhds
      (I := I) p))] with ⟨y, w⟩ htgt hlevel hretsrc
  dsimp only at htgt hlevel hretsrc ⊢
  refine ⟨flowOf_eq_of_equation_eq_zero hπ rfl (hV.apply_param w) rfl htgt hlevel hretsrc,
    fun h ↦ ?_⟩
  simp only [equation_apply, returnMap_apply (hV.apply_param w), h,
    extChartAt_extChartAtSymmAdd htgt, add_sub_cancel_left, sub_self, map_zero]

/-- At nearby zeros, the derivative in a tangent direction `dφ ξ` is the projected
difference `π (dφ (DP ξ) - dφ ξ)` for the transition map `P` of the individual field. -/
theorem eventually_fderiv_equation_inl_apply (hℓ : ℓ (V 0 p) ≠ 0)
    (π : E →L[ℝ] LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ))
    (hπ : Injective fun u : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) ↦ π u) :
    ∀ᶠ z : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) × Λ in 𝓝 0,
      let x := I.extChartAtSymmAdd p z.1
      let t := hittingTime V p T₀ ℓ (z.2, x)
      let P := flowTransition (V z.2) (levelFun (I := I) p ℓ) t x
      let A := mfderiv I 𝓘(ℝ, E) (extChartAt I p) x
      equation V p T₀ ℓ π z = 0 → ∀ (ξ : TangentSpace I x) (hξ : ℓ (A ξ) = 0),
        fderiv ℝ (equation V p T₀ ℓ π) z (⟨_, hξ⟩, 0) =
          π (A (mfderiv I I P x ξ) - A ξ) := by
  have hι := tendsto_sectionInitialData (I := I) (p := p) (ℓ := ℓ) (Λ := Λ)
  obtain ⟨hg, hgv⟩ := levelFun_at_return hp hℓ
  filter_upwards [
    hι.eventually (eventually_mem_flowDomain_hittingTime (ℓ := ℓ) hV hP),
    eventually_equation_eq_zero_iff_flowOf_eq hV hP hp hℓ π hπ,
    tendsto_sectionDisplacement.eventually
      (eventually_extChartAt_add_mem_target (I := I) (p := p) BoundarylessManifold.isInteriorPoint),
    hι.eventually (eventually_eventuallyEq_snd_returnMap hV hP hg hgv),
    (contDiffAt_equation_zero le_rfl hV hP
      (by rw [hp]; exact mem_extChartAt_source p) π).eventually (by simp)] with
    ⟨y, w⟩ hdom hiff htgt hgerm hSdiff
  dsimp only at htgt hdom hgerm hiff hSdiff ⊢
  intro hS0 ξ hξ
  have hret := hiff.mp hS0
  have hPx := (flowTransition_self _ (levelFun (I := I) p ℓ) _ _).trans hret
  have hPd := mdifferentiableAt_flowTransition (g := levelFun (I := I) p ℓ)
    (hV.apply_param w) hdom
  exact fderiv_equation_inl_apply_of_eventuallyEq π rfl htgt hPx hPd hgerm
    (hSdiff.differentiableAt one_ne_zero) ξ hξ

/-! ### Nondegeneracy from the derivative along the section -/

/-- Suppose `z = (y, w)` is a zero near the origin at which the derivative of the section
equation in `y` is injective. Then the return derivative at `x = φ⁻¹ (φ p + y)` for the
hitting time of `V w` has no eigenvalue `1`. -/
theorem eventually_not_hasEigenvalue_returnDerivative_extChartAtSymmAdd
    (hℓ : ℓ (V 0 p) ≠ 0)
    (π : E →L[ℝ] LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ))
    (hπ : Injective fun u : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) ↦ π u) :
    ∀ᶠ z : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) × Λ in 𝓝 0,
      equation V p T₀ ℓ π z = 0 →
      Injective ((fderiv ℝ (equation V p T₀ ℓ π) z).comp
        (ContinuousLinearMap.inl ℝ (LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)) Λ)) →
      ¬(returnDerivative (V z.2) (levelFun (I := I) p ℓ)
        (hittingTime V p T₀ ℓ (z.2, I.extChartAtSymmAdd p z.1))
          (I.extChartAtSymmAdd p z.1)).HasEigenvalue 1 := by
  set φ := extChartAt I p
  have hι := tendsto_sectionInitialData (I := I) (p := p) (ℓ := ℓ) (Λ := Λ)
  filter_upwards [
    hι.eventually (eventually_mem_source_and_mvfderiv_levelFun_ne_zero
      hV.continuous.continuousAt hℓ),
    hι.eventually (eventually_mem_flowDomain_hittingTime (ℓ := ℓ) hV hP),
    eventually_equation_eq_zero_iff_flowOf_eq hV hP hp hℓ π hπ,
    eventually_fderiv_equation_inl_apply hV hP hp hℓ π hπ] with
    ⟨y, w⟩ ⟨hxsrc, hgvx⟩ hdom hiff hder hS0 hinj
  dsimp only at hxsrc hgvx hdom hiff hder hS0 hinj ⊢
  set x := I.extChartAtSymmAdd p (y : E)
  set τ := hittingTime V p T₀ ℓ (w, x)
  have hVw := hV.apply_param w
  have hgx := contMDiffAt_levelFun (n := 1) (ℓ := ℓ) (I := I) (p := p) hxsrc
  have hfix : flowOf (V w) τ x = x := hiff.mp hS0
  rw [← isNondegenerateFixedPt_flowTransition_iff hVw hdom hfix,
    isNondegenerateFixedPt_iff]
  have hPx := (flowTransition_self _ (levelFun (I := I) p ℓ) _ _).trans hfix
  have hPd := mdifferentiableAt_flowTransition (g := levelFun (I := I) p ℓ) hVw hdom
  refine ⟨hPx, hPd, fun ξ hξ ↦ ?_⟩
  -- A fixed vector of the transition derivative is tangent to the section. Its chart
  -- image is killed by the derivative in `y`, hence vanishes by injectivity.
  have hAξ : ℓ (mfderiv I 𝓘(ℝ, E) φ x ξ) = 0 := by
    rw [← mvfderiv_levelFun_apply hxsrc, ← hξ]
    exact mvfderiv_mfderiv_flowTransition_apply_eq_zero hVw hdom hfix hgx hgvx ξ
  have hη := hder hS0 ξ hAξ
  rw [hξ] at hη
  have hη' := hη.trans ((congrArg π (sub_self (mfderiv I 𝓘(ℝ, E) φ x ξ : E))).trans (map_zero π))
  have hη0 := congrArg Subtype.val (hinj (hη'.trans (map_zero _).symm))
  exact (isInvertible_mfderiv_extChartAt hxsrc).injective (hη0.trans (map_zero _).symm)

/-! ### Entry into the section -/

/-- **Closed orbits near `p` meet the section.** For `(w, t, z)` near `(0, T₀, p)`, the flow of
`V w` from `z` is defined at time `t`. If it returns to `z`, the trajectory meets the section at
`x = φ⁻¹ (φ p + y)` with `(y, w)` in a given neighbourhood `N` of the origin. Then `(y, w)` is a
zero of the section equation for any `π`, `t` is the hitting time of `x` and the section
is transverse to `V w` at `x`. -/
theorem eventually_exists_equation_eq_zero (hℓ : ℓ (V 0 p) ≠ 0)
    (π : E →L[ℝ] LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ))
    {N : Set (LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) × Λ)} (hN : N ∈ 𝓝 0) :
    ∀ᶠ q : Λ × ℝ × M in 𝓝 ((0 : Λ), T₀, p), q.2 ∈ flowDomain (V q.1) ∧
      (flowOf (V q.1) q.2.1 q.2.2 = q.2.2 →
        ∃ (y : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)) (s : ℝ), (y, q.1) ∈ N ∧
          (s, q.2.2) ∈ flowDomain (V q.1) ∧ flowOf (V q.1) s q.2.2 = I.extChartAtSymmAdd p y ∧
          hittingTime V p T₀ ℓ (q.1, I.extChartAtSymmAdd p y) = q.2.1 ∧
          equation V p T₀ ℓ π (y, q.1) = 0 ∧
          ContMDiffAt I 𝓘(ℝ) 1 (levelFun (I := I) p ℓ) (I.extChartAtSymmAdd p y) ∧
          mvfderiv I (levelFun (I := I) p ℓ) (I.extChartAtSymmAdd p y)
            (V q.1 (I.extChartAtSymmAdd p y)) ≠ 0) := by
  obtain ⟨σ, hentry, hπ⟩ := exists_eventually_flowOf_mem_level_and_tendsto
    (G := levelFun (I := I) p ℓ ∘ Prod.snd) hV
    ((contMDiffAt_levelFun (mem_extChartAt_source p)).comp (0, p) contMDiffAt_snd)
    ((mvfderiv_levelFun_self_apply (ℓ := ℓ) (V 0 p)).trans_ne hℓ)
  set φ := extChartAt I p
  set ρ := ℓ.projKerAlong (V 0 p) hℓ
  -- Read the entry point in projected chart coordinates, retaining the parameter.
  have hΘ : Tendsto (fun q : Λ × M ↦ (ρ (φ (flowOf (V q.1) (σ q) q.2) - φ p), q.1))
      (𝓝 ((0 : Λ), p)) (𝓝 0) := by
    have hφ := (continuousAt_extChartAt (I := I) p).tendsto.comp hπ
    simpa only [comp_apply, φ, sub_self, map_zero, Prod.mk_zero_zero] using
      ((ρ.continuous.tendsto _).comp (hφ.sub_const (φ p))).prodMk_nhds
        (continuous_fst.tendsto ((0 : Λ), p))
  have hpr : Tendsto (fun q : Λ × ℝ × M ↦ (q.1, q.2.2)) (𝓝 ((0 : Λ), T₀, p)) (𝓝 ((0 : Λ), p)) :=
    (continuous_fst.prodMk continuous_snd.snd).tendsto _
  have hhit : Tendsto (fun q : Λ × ℝ × M ↦ (q.2.1, q.1, flowOf (V q.1) (σ (q.1, q.2.2)) q.2.2))
      (𝓝 ((0 : Λ), T₀, p)) (𝓝 (T₀, (0 : Λ), p)) :=
    (continuous_snd.fst.tendsto _).prodMk_nhds
      ((continuous_fst.tendsto _).prodMk_nhds (hπ.comp hpr))
  obtain ⟨hg, hgv⟩ := levelFun_at_return hp hℓ
  filter_upwards [eventually_mem_flowDomain_param hV hP, hpr.eventually hentry,
    hpr.eventually (hΘ.eventually hN),
    hhit.snd_nhds.eventually (eventually_mem_source_and_mvfderiv_levelFun_ne_zero
      hV.continuous.continuousAt hℓ),
    hhit.eventually (eventually_eq_hittingTime_iff hV hP hg hgv)] with
    ⟨w, t, z⟩ htz ⟨hdomz, hlev⟩ hNw ⟨hxsrc, hgvx⟩ huniq
  refine ⟨htz, fun hfz ↦ ?_⟩
  dsimp only at hdomz hlev hNw hxsrc hgvx huniq htz hfz ⊢
  set x := flowOf (V w) (σ (w, z)) z
  have hgx := contMDiffAt_levelFun (n := 1) (ℓ := ℓ) hxsrc
  have hVw := hV.apply_param w
  obtain ⟨-, hftx⟩ := flowOf_flowOf_of_flowOf_eq hVw (t := σ (w, z)) htz hfz
  have ht : t = hittingTime V p T₀ ℓ (w, x) := by
    refine huniq.1 ?_
    rw [hftx, hp]
    exact hlev
  have hyker : φ x - φ p ∈ LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) :=
    extChartAt_sub_mem_ker_of_levelFun_eq (p := p) (ℓ := ℓ) hlev
  have hy : I.extChartAtSymmAdd p (φ x - φ p) = x := extChartAtSymmAdd_extChartAt_sub hxsrc
  rw [ℓ.projKerAlong_apply_idem _ hℓ ⟨_, hyker⟩] at hNw
  refine ⟨⟨_, hyker⟩, _, hNw, hdomz, hy.symm, by rw [hy, ht], ?_, by rwa [hy], by rwa [hy]⟩
  simp only [equation_apply, hy, returnMap_apply hVw, ← ht]
  rw [hftx, sub_self, map_zero]

end Banach

end Family

end TransverseSection

open TransverseSection

/-! ### Almost every parameter gives nondegenerate returns -/

variable [IsManifold I 1 M] {p : M}
  [CompleteSpace E] [T2Space M] [BoundarylessManifold I M]
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  {V : Λ → (x : M) → TangentSpace I x} {T₀ : ℝ}

/-- **Generic parameters make a closed orbit nondegenerate, for `C¹` families.** Let `V` be a `C¹`
family of vector fields indexed by a finite-dimensional space `Λ`, and let `p` lie on a closed
orbit of `V 0` of period `T₀` with `V 0 p ≠ 0`. If the derivative `D` at `w = 0` of
`w ↦ Φ^{V w}_{T₀}(p)` and the field span `T_p M`, there is a neighbourhood `U` of `(0, T₀, p)` in
`Λ × ℝ × M` such that for all `(w, t, x) ∈ U` the flow of `V w` from `x` is defined at time `t`.
For almost every `w` with respect to additive Haar measure on `Λ`, every closed orbit through
`x` of period `t` in this neighbourhood is nondegenerate. Its linearized return map on any
section through `x` transverse to the field has no eigenvalue `1`.

The spanning condition forces the model space to be finite-dimensional. The closed-orbit
equation is solved on a transverse section, where its unknown and its value both have the
dimension of the section. Hence the parametric transversality theorem applies to `C¹` families. -/
theorem exists_ae_not_hasEigenvalue_returnDerivative_flowOf_of_range_sup_span_eq_top_of_ne_zero
    [MeasurableSpace Λ] [BorelSpace Λ] (μ : Measure Λ) [μ.IsAddHaarMeasure]
    (hV : ContMDiff (𝓘(ℝ, Λ).prod I) I.tangent 1
      (fun z : Λ × M ↦ (⟨z.2, V z.1 z.2⟩ : TangentBundle I M)))
    (hP : (T₀, p) ∈ flowDomain (V 0)) (hp : flowOf (V 0) T₀ p = p) (hp0 : V 0 p ≠ 0)
    {D : Λ →L[ℝ] TangentSpace I (flowOf (V 0) T₀ p)}
    (hD : HasMFDerivAt 𝓘(ℝ, Λ) I (fun w ↦ flowOf (V w) T₀ p) 0 D)
    (hDrange : LinearMap.range (D : Λ →ₗ[ℝ] TangentSpace I (flowOf (V 0) T₀ p)) ⊔
      (ℝ ∙ V 0 (flowOf (V 0) T₀ p)) = ⊤) :
    ∃ U ∈ 𝓝 ((0 : Λ), T₀, p), (∀ q ∈ U, q.2 ∈ flowDomain (V q.1)) ∧
      ∀ᵐ w ∂μ, ∀ t x, (w, t, x) ∈ U → flowOf (V w) t x = x →
      ∀ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x → mvfderiv I g x (V w x) ≠ 0 →
        ¬(returnDerivative (V w) g t x).HasEigenvalue 1 := by
  have : Module.Finite ℝ (TangentSpace I (flowOf (V 0) T₀ p)) := by
    rw [Module.finite_def, ← hDrange, ← Module.Finite.iff_fg]
    infer_instance
  have : FiniteDimensional ℝ E :=
    (tangentSpaceCastModel I (flowOf (V 0) T₀ p)).toLinearEquiv.finiteDimensional
  -- A linear form `ℓ` with `ℓ (V 0 p) ≠ 0` cuts out a section `{ℓ ∘ φ = ℓ (φ p)}` through `p`.
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : StrongDual ℝ E, ℓ (V 0 p) ≠ 0 := SeparatingDual.exists_ne_zero hp0
  set π := ℓ.projKerAlong (V 0 p) hℓ
  have hπid : (fun u : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) ↦ π u) = id :=
    funext (ℓ.projKerAlong_apply_idem _ hℓ)
  have hπ : Bijective fun u : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) ↦ π u := by
    rw [hπid]
    exact bijective_id
  set S := equation V p T₀ ℓ π
  -- Parametric transversality for the section equation.
  have hsurj : Surjective (fderiv ℝ S 0) := by
    refine surjective_fderiv_equation hV hP hp hℓ π hπ.2 (D := D) hD ?_
    have hv : (V 0 p : E) = V 0 (flowOf (V 0) T₀ p) := by rw [hp]
    rw [hv]
    exact hDrange
  obtain ⟨Q, hQ, hnull⟩ :=
    exists_mem_nhds_addHaar_setOf_exists_not_surjective_fderiv_comp_inl_eq_zero μ
      (f := S) (x := 0) (l := 0) (c := 0)
      (by
        rw [Prod.mk_zero_zero]
        exact contDiffAt_equation_zero le_rfl hV hP (by rw [hp]; exact mem_extChartAt_source p) _)
      (by rwa [Prod.mk_zero_zero])
      (by rw [Prod.mk_zero_zero]; exact equation_zero (hV.apply_param 0) (by simpa using hp) _)
      (by simp)
  rw [Prod.mk_zero_zero] at hQ
  -- Every nearby closed orbit gives a zero in `Q` where surjectivity of the derivative in
  -- the section variable implies nondegeneracy.
  refine ⟨_, eventually_exists_equation_eq_zero hV hP hp hℓ π (inter_mem hQ
    (eventually_not_hasEigenvalue_returnDerivative_extChartAtSymmAdd hV hP hp hℓ π hπ.1)),
    fun _ h ↦ h.1, ?_⟩
  rw [ae_iff]
  refine measure_mono_null (fun w hw ↦ ?_) hnull
  simp only [mem_ofPred_eq, not_forall] at hw
  obtain ⟨t, z, ⟨htz, hU⟩, hfz, g', hg', hgv', heig⟩ := hw
  obtain ⟨y, s, ⟨hQw, hnd⟩, -, hsz, ht, hSy, hgx, hgvx⟩ := hU hfz
  refine ⟨y, hQw, hSy, fun hsurj ↦ ?_⟩
  have h1 := hnd hSy (LinearMap.injective_iff_surjective.2 hsurj)
  rw [ht] at h1
  exact h1 ((hasEigenvalue_returnDerivative_iff (hV.apply_param w) hsz htz hfz hg' hgv' hgx
    hgvx 1).1 (not_not.1 heig))

end TauCeti
