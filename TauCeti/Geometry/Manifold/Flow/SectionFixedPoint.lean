/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import TauCeti.Geometry.Manifold.Flow.ReturnDerivative
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Fredholm.LevelSet.FiniteDimensional
import TauCeti.Geometry.Manifold.Flow.NondegenerateOrbit
import TauCeti.Geometry.Manifold.Flow.Parametric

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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ℓ : E →L[ℝ] ℝ} {v : E}

/-- The projection of `E` onto `ker ℓ` along a vector `v` with `ℓ v ≠ 0`. -/
private def sectionProj (ℓ : E →L[ℝ] ℝ) (v : E) (hℓ : ℓ v ≠ 0) :
    E →L[ℝ] LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) :=
  ℓ.projKerOfRightInverse (ContinuousLinearMap.toSpanSingleton ℝ ((ℓ v)⁻¹ • v))
    fun c ↦ by simp [hℓ]

private theorem sectionProj_apply_self (hℓ : ℓ v ≠ 0) : sectionProj ℓ v hℓ v = 0 := by
  have h := ℓ.projKerOfRightInverse_comp_inv
    (ContinuousLinearMap.toSpanSingleton ℝ ((ℓ v)⁻¹ • v)) (fun c ↦ by simp [hℓ]) (ℓ v)
  rwa [ContinuousLinearMap.toSpanSingleton_apply, smul_smul, mul_inv_cancel₀ hℓ, one_smul] at h

private theorem sectionProj_apply_mem (hℓ : ℓ v ≠ 0) (y : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)) :
    sectionProj ℓ v hℓ y = y :=
  ℓ.projKerOfRightInverse_apply_idem _ _ y

variable {H M : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] {p : M}

/-- The function `x ↦ ℓ (φ x)` cutting out the section, with `φ` the extended chart at `p`. -/
private def sectionFun (p : M) (ℓ : E →L[ℝ] ℝ) : M → ℝ :=
  fun x ↦ ℓ (extChartAt I p x)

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

variable [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless]
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  {V : Λ → (x : M) → TangentSpace I x} {T₀ : ℝ}

/-- The point of `M` with coordinates `φ p + y` in the extended chart `φ` at `p`. -/
private def sectionPoint (p : M) (y : E) : M :=
  (extChartAt I p).symm (extChartAt I p p + y)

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

omit [IsManifold I 1 M] [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless] in
private theorem sectionPoint_zero : sectionPoint (I := I) p 0 = p := by
  simp [sectionPoint]

variable (hV : ContMDiff (𝓘(ℝ, Λ).prod I) I.tangent 1
  (fun z : Λ × M ↦ (⟨z.2, V z.1 z.2⟩ : TangentBundle I M)))
include hV

private theorem sectionReturn_apply (w : Λ) (x : M) :
    sectionReturn V p T₀ ℓ (w, x) = (w, flowOf (V w) (sectionTime V p T₀ ℓ (w, x)) x) := by
  rw [sectionReturn, flowTransition_apply, flowOf_verticalField (hV.apply_param w)]
  rfl

variable (hP : (T₀, p) ∈ flowDomain (V 0)) (hp : flowOf (V 0) T₀ p = p)
  (hℓ : ℓ (V 0 p) ≠ 0)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ Λ] in
include hp in
private theorem flowOf_verticalField_base :
    flowOf (verticalField 𝓘(ℝ, Λ) V) T₀ (0, p) = (0, p) := by
  rw [flowOf_verticalField (hV.apply_param 0), hp]

omit [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless] [FiniteDimensional ℝ Λ] hV in
include hℓ in
private theorem mvfderiv_sectionFun_snd_ne_zero :
    mvfderiv (𝓘(ℝ, Λ).prod I) (sectionFun (I := I) p ℓ ∘ Prod.snd) (0, p)
      (verticalField 𝓘(ℝ, Λ) V (0, p)) ≠ 0 := by
  rw [mvfderiv_comp_snd_verticalField, mvfderiv_sectionFun_apply (mem_extChartAt_source p),
    mfderiv_extChartAt_self]
  exact hℓ

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ Λ] in
include hP hp hℓ in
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
  rw [flowOf_verticalField_base hV hp]
  exact ⟨contMDiff_verticalField hV, mem_flowDomain_verticalField_iff.2 hP,
    (contMDiffAt_sectionFun (mem_extChartAt_source p)).comp _ contMDiffAt_snd,
    mvfderiv_sectionFun_snd_ne_zero hℓ⟩

include hp in
private theorem sectionReturn_base : sectionReturn V p T₀ ℓ (0, p) = (0, p) := by
  rw [sectionReturn, flowTransition_self, flowOf_verticalField_base hV hp]

include hP hp hℓ in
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
    exact (contMDiffOn_extChartAt_symm p).contMDiffAt (extChartAt_target_mem_nhds p)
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
      (by simp [sectionPoint_zero, sectionReturn_base hV hp])
  rw [contMDiffAt_iff_contDiffAt] at h2
  exact π.contDiff.contDiffAt.comp _ ((h2.sub (contDiffAt_const (c := φ p))).sub hsub.contDiffAt)

include hp in
private theorem sectionEquation_zero (π : E →L[ℝ] LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)) :
    sectionEquation V p T₀ ℓ π 0 = 0 := by
  simp [sectionEquation, sectionPoint_zero, sectionReturn_base hV hp]

/-- Along the parameter, the section equation is `w ↦ π (φ (Φ^{V w}_{σ w} p) - φ p)`, where `σ w`
is the hitting time of `(w, p)`. -/
private theorem sectionEquation_zero_param (π : E →L[ℝ] LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)) (w : Λ) :
    sectionEquation V p T₀ ℓ π (0, w) =
      π (extChartAt I p (flowOf (V w) (sectionTime V p T₀ ℓ (w, p)) p) - extChartAt I p p) := by
  simp [sectionEquation, sectionPoint_zero, sectionReturn_apply hV]

omit [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless] [FiniteDimensional ℝ Λ] hV in
/-- A derivative at a point mapped to `p`, read in the extended chart at `p`: the chart has
derivative the identity at `p`. -/
private theorem hasFDerivAt_extChartAt_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → M} {a : F} {L : F →L[ℝ] TangentSpace I (f a)} (hf : HasMFDerivAt 𝓘(ℝ, F) I f a L)
    (ha : f a = p) : HasFDerivAt (fun b ↦ extChartAt I p (f b)) (L : F →L[ℝ] E) a := by
  subst ha
  have h := (mdifferentiableAt_extChartAt (mem_chart_source H (f a))).hasMFDerivAt.comp a hf
  rw [mfderiv_extChartAt_self] at h
  refine (hasMFDerivAt_iff_hasFDerivAt.1 h).congr_fderiv ?_
  ext u
  rfl

include hP hp in
/-- **The flow from `p` read in the chart.** The map `(w, t) ↦ φ (Φ^{V w}_t(p))` is differentiable
at `(0, T₀)`, with partial derivatives `D` in the parameter and `V 0 p` in the time; `d` and `v₀`
are `D` and `V 0 p` read in the model space `E`. -/
private theorem fderiv_chartFlow {D : Λ →L[ℝ] TangentSpace I (flowOf (V 0) T₀ p)}
    (hD : HasMFDerivAt 𝓘(ℝ, Λ) I (fun w ↦ flowOf (V w) T₀ p) 0 D) {d : Λ →L[ℝ] E} (hd : d = D)
    {v₀ : E} (hv₀def : v₀ = V 0 p) :
    DifferentiableAt ℝ (fun q : Λ × ℝ ↦ extChartAt I p (flowOf (V q.1) q.2 p)) (0, T₀) ∧
      ∀ u s, fderiv ℝ (fun q : Λ × ℝ ↦ extChartAt I p (flowOf (V q.1) q.2 p)) (0, T₀) (u, s) =
        d u + s • v₀ := by
  set Ψ : Λ × ℝ → E := fun q ↦ extChartAt I p (flowOf (V q.1) q.2 p)
  have hΨ : DifferentiableAt ℝ Ψ (0, T₀) := by
    have hin : ContMDiffAt 𝓘(ℝ, Λ × ℝ) (𝓘(ℝ, Λ).prod (𝓘(ℝ).prod I)) 1
        (fun q : Λ × ℝ ↦ (q.1, q.2, p)) (0, T₀) :=
      contDiff_fst.contMDiff.contMDiffAt.prodMk
        (contDiff_snd.contMDiff.contMDiffAt.prodMk contMDiffAt_const)
    have hfl := contMDiffAt_flowOf_param (n := 1) le_rfl hV hP
    have hfl' := hfl.comp ((0 : Λ), T₀) hin
    have h := (contMDiffAt_extChartAt (x := p)).comp_of_eq hfl' hp
    rw [contMDiffAt_iff_contDiffAt] at h
    exact h.differentiableAt (by simp)
  have hv₀ : (V 0 (flowOf (V 0) T₀ p) : E) = v₀ := by rw [hp, hv₀def]
  have hΨw : HasFDerivAt (fun w ↦ Ψ (w, T₀)) d 0 := by
    rw [hd]
    exact hasFDerivAt_extChartAt_comp hD hp
  have hΨt : HasFDerivAt (fun t ↦ Ψ (0, t)) (ContinuousLinearMap.toSpanSingleton ℝ v₀) T₀ := by
    have h := hasFDerivAt_extChartAt_comp
      (mdifferentiableAt_flowOf (hV.apply_param 0) hP).hasMFDerivAt hp
    have hder : (mfderiv 𝓘(ℝ) I (fun s ↦ flowOf (V 0) s p) T₀ : ℝ →L[ℝ] E) =
        ContinuousLinearMap.toSpanSingleton ℝ v₀ := by
      ext1
      exact (mfderiv_flowOf_trajectory_apply (hV.apply_param 0) hP 1).trans
        (congrArg (fun u : E ↦ (1 : ℝ) • u) hv₀)
    rw [hder] at h
    exact h
  have hc1 := hΨ.hasFDerivAt.comp (0 : Λ) (f := fun w : Λ ↦ (w, T₀))
    (hasFDerivAt_prodMk_left (0 : Λ) T₀)
  have hc2 := hΨ.hasFDerivAt.comp T₀ (f := fun t : ℝ ↦ ((0 : Λ), t))
    (hasFDerivAt_prodMk_right (0 : Λ) T₀)
  refine ⟨hΨ, fun u s ↦ ?_⟩
  rw [show (u, s) = (u, 0) + (0, s) by simp, map_add]
  exact congrArg₂ (· + ·) (congrArg (· u) (hc1.unique hΨw)) (congrArg (· s) (hc2.unique hΨt))

include hP hp in
/-- **The parameter derivative of the section equation.** At the origin, the derivative of the
section equation in the direction of a parameter `w'` is `π (D w')`, where `D` is the derivative
of `w ↦ Φ^{V w}_{T₀}(p)`: the change of the hitting time only adds a multiple of `V 0 p`, which
`π` kills. -/
private theorem fderiv_sectionEquation_zero_inr (hℓ : ℓ (V 0 p) ≠ 0)
    {D : Λ →L[ℝ] TangentSpace I (flowOf (V 0) T₀ p)}
    (hD : HasMFDerivAt 𝓘(ℝ, Λ) I (fun w ↦ flowOf (V w) T₀ p) 0 D) (w' : Λ) :
    fderiv ℝ (sectionEquation V p T₀ ℓ (sectionProj ℓ (V 0 p) hℓ)) 0 (0, w') =
      sectionProj ℓ (V 0 p) hℓ (D w') := by
  obtain ⟨hVv, hT, hg, hgv⟩ := sectionData hV hP hp hℓ
  set π := sectionProj ℓ (V 0 p) hℓ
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
  obtain ⟨d, hd⟩ : ∃ d : Λ →L[ℝ] E, d = D := ⟨D, rfl⟩
  obtain ⟨v₀, hv₀def⟩ : ∃ v₀ : E, v₀ = V 0 p := ⟨_, rfl⟩
  obtain ⟨hΨ, hL⟩ := fderiv_chartFlow hV hP hp hD hd hv₀def
  set Ψ : Λ × ℝ → E := fun q ↦ extChartAt I p (flowOf (V q.1) q.2 p)
  -- The derivative along the parameter, computed through `Ψ` and `σ`.
  have hS : DifferentiableAt ℝ (sectionEquation V p T₀ ℓ π)
      ((0 : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)), (0 : Λ)) := by
    rw [Prod.mk_zero_zero]
    exact (contDiffAt_sectionEquation hV hP hp hℓ π).differentiableAt (by simp)
  have h1 := hS.hasFDerivAt.comp (0 : Λ)
    (hasFDerivAt_prodMk_right (0 : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)) (0 : Λ))
  have hΨ' : HasFDerivAt Ψ (fderiv ℝ Ψ (0, T₀)) (0, σ 0) := by
    rw [hσ0]
    exact hΨ.hasFDerivAt
  have h2 := (π.hasFDerivAt.comp (0 : Λ)
    ((hΨ'.comp (0 : Λ) ((hasFDerivAt_id (0 : Λ)).prodMk hσ.hasFDerivAt)).sub_const
      (extChartAt I p p))).congr_of_eventuallyEq
      (f₁ := fun w ↦ sectionEquation V p T₀ ℓ π (0, w))
      (Eventually.of_forall fun w ↦ sectionEquation_zero_param hV π w)
  have h := congrArg (· w') (h1.unique h2)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_id', id_eq, Prod.mk_zero_zero] at h
  -- `π` kills the multiple of the field added by the change of the hitting time.
  have hπv : π v₀ = 0 := by
    rw [hv₀def]
    exact sectionProj_apply_self hℓ
  rw [h, hL, map_add, map_smul, hπv, smul_zero, add_zero]
  exact congrArg π (congrArg (· w') hd)

include hP hp in
/-- **The section equation is submersive at the origin** when the parameter derivative `D` of
`w ↦ Φ^{V w}_{T₀}(p)` and the field `V 0 p` span the tangent space. -/
private theorem surjective_fderiv_sectionEquation (hℓ : ℓ (V 0 p) ≠ 0)
    {D : Λ →L[ℝ] TangentSpace I (flowOf (V 0) T₀ p)}
    (hD : HasMFDerivAt 𝓘(ℝ, Λ) I (fun w ↦ flowOf (V w) T₀ p) 0 D)
    (hDrange : LinearMap.range (D : Λ →ₗ[ℝ] TangentSpace I (flowOf (V 0) T₀ p)) ⊔
      (ℝ ∙ V 0 (flowOf (V 0) T₀ p)) = ⊤) :
    Surjective (fderiv ℝ (sectionEquation V p T₀ ℓ (sectionProj ℓ (V 0 p) hℓ)) 0) := by
  intro k
  -- Write `k = D w' + c • V 0 p`.
  let T := TangentSpace I (flowOf (V 0) T₀ p)
  have hk : (k : E) ∈ (⊤ : Submodule ℝ T) := Submodule.mem_top (M := T)
  rw [← hDrange] at hk
  obtain ⟨a, ⟨w', rfl⟩, b, hb, hab⟩ := (Submodule.mem_sup (M := T)).1 hk
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_singleton (M := T)).1 hb
  -- The vectors involved, read in the model space `E`.
  obtain ⟨d, hd⟩ : ∃ d : Λ →L[ℝ] E, d = D := ⟨D, rfl⟩
  obtain ⟨v₀, hv₀def⟩ : ∃ v₀ : E, v₀ = V 0 (flowOf (V 0) T₀ p) := ⟨_, rfl⟩
  have hab' : (k : E) = d w' + c • v₀ := by
    rw [hd, hv₀def]
    exact hab.symm
  have hπv : sectionProj ℓ (V 0 p) hℓ v₀ = 0 := by
    rw [hv₀def, hp]
    exact sectionProj_apply_self hℓ
  refine ⟨(0, w'), ?_⟩
  rw [fderiv_sectionEquation_zero_inr hV hP hp hℓ hD, ← hd, ← sectionProj_apply_mem hℓ k, hab',
    map_add, map_smul, hπv, smul_zero, add_zero]
  -- The two sides differ only in reading `d w'` in the model space or in the tangent space.
  rfl

include hP hp in
/-- **The return branches near `(0, p)`.** For `(w, x)` near `(0, p)`, the trajectory of `x` under
`V w` reaches the section at the hitting time `τ`, stays in the chart at `p`, the section is
transverse to `V w` at `x`, and the return branch of the vertical field restricts near `x` to the
transition map of `V w` from `x` at time `τ`. -/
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
  have hgvp : mvfderiv I (sectionFun (I := I) p ℓ) p (V 0 p) ≠ 0 := by
    rw [mvfderiv_sectionFun_apply (mem_extChartAt_source p), mfderiv_extChartAt_self]
    exact hℓ
  have hR : ContinuousAt (sectionReturn V p T₀ ℓ) (0, p) :=
    continuousAt_flowTransition hVv hT hg hgv
  have hret : ∀ᶠ q in 𝓝 ((0 : Λ), p), (sectionReturn V p T₀ ℓ q).2 ∈ (extChartAt I p).source :=
    (continuousAt_snd.comp hR).preimage_mem_nhds ((isOpen_extChartAt_source p).mem_nhds (by
      rw [comp_apply, sectionReturn_base hV hp]
      exact mem_extChartAt_source p))
  have hgerm := (tendsto_flowHittingTime_prodMk (v := verticalField 𝓘(ℝ, Λ) V)
    (g := sectionFun (I := I) p ℓ ∘ Prod.snd) (T := T₀) (p := ((0 : Λ), p))).eventually
      (eventually_eventuallyEq_snd_flowTransition_verticalField hV hP (by rwa [hp])
        (by rwa [hp]))
  filter_upwards [eventually_flowHittingTime hVv hT hg hgv, hret,
    eventually_contMDiffAt_and_mvfderiv_apply_ne_zero hV.continuous.continuousAt hgp hgvp, hgerm,
    continuousAt_snd.preimage_mem_nhds ((isOpen_extChartAt_source (I := I) p).mem_nhds
      (mem_extChartAt_source (I := I) p))] with ⟨w, x⟩ ⟨hdom, hlevel⟩ hretx ⟨hgx, hgvx⟩ hgermx hx
  rw [flowOf_verticalField (hV.apply_param w), flowOf_verticalField_base hV hp] at hlevel
  rw [sectionReturn_apply hV] at hretx
  have hlevel' : sectionFun (I := I) p ℓ (flowOf (V w) (sectionTime V p T₀ ℓ (w, x)) x) =
      sectionFun (I := I) p ℓ p := hlevel
  exact ⟨hx, mem_flowDomain_verticalField_iff.1 hdom, hlevel', hretx, hgx, hgvx,
    hgermx (by rw [hp]; exact hlevel')⟩

/-- **Zeros of the section equation are fixed points.** If `(y, w)` is a zero of the section
equation and the trajectory of `x = φ⁻¹ (φ p + y)` reaches the section at its hitting time `τ` at a
point of the chart, then `x` returns to itself at time `τ`. -/
private theorem flowOf_eq_of_sectionEquation_eq_zero (hℓ : ℓ (V 0 p) ≠ 0)
    {y : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)} {w : Λ} {x : M} (hx : sectionPoint (I := I) p y = x)
    {τ : ℝ} (hτ : sectionTime V p T₀ ℓ (w, x) = τ)
    (htgt : extChartAt I p p + (y : E) ∈ (extChartAt I p).target)
    (hxsrc : x ∈ (extChartAt I p).source)
    (hlevel : sectionFun (I := I) p ℓ (flowOf (V w) τ x) = sectionFun (I := I) p ℓ p)
    (hretsrc : flowOf (V w) τ x ∈ (extChartAt I p).source)
    (hS0 : sectionEquation V p T₀ ℓ (sectionProj ℓ (V 0 p) hℓ) (y, w) = 0) :
    flowOf (V w) τ x = x := by
  subst hx hτ
  set φ := extChartAt I p
  set π := sectionProj ℓ (V 0 p) hℓ
  have hφx : φ (sectionPoint (I := I) p y) = φ p + y := φ.right_inv htgt
  set x := sectionPoint (I := I) p (y : E)
  set τ := sectionTime V p T₀ ℓ (w, x)
  have h0 : π (φ (flowOf (V w) τ x) - φ p - y) = 0 := by
    have := hS0
    simp only [sectionEquation, sectionReturn_apply hV] at this
    exact this
  -- The displacement lies in `ker ℓ`, where `π` is the identity.
  have hΔ : φ (flowOf (V w) τ x) - φ p - (y : E) ∈ LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) := by
    have hy : ℓ y = 0 := y.property
    have hl : ℓ (φ (flowOf (V w) τ x)) = ℓ (φ p) := hlevel
    refine LinearMap.mem_ker.2 ?_
    change ℓ (φ (flowOf (V w) τ x) - φ p - y) = 0
    rw [map_sub, map_sub, hl, hy, sub_self, sub_zero]
  have h1 := sectionProj_apply_mem hℓ ⟨_, hΔ⟩
  rw [h0] at h1
  have h2 : φ (flowOf (V w) τ x) = φ x := by
    rw [hφx]
    have := congrArg Subtype.val h1
    simp only [ZeroMemClass.coe_zero] at this
    rw [sub_sub, eq_comm, sub_eq_zero] at this
    exact this
  exact φ.injOn hretsrc hxsrc h2

omit hV in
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

/-- **The derivative of the section equation in `y`** at a fixed point `x = φ⁻¹ (φ p + y)` of the
transition map `P` of `V w` from `x`, applied to the chart image `dφ ξ` of a vector `ξ` tangent to
the section, is `π (dφ (DP ξ) - dφ ξ)`. -/
private theorem fderiv_sectionEquation_inl_apply (hℓ : ℓ (V 0 p) ≠ 0)
    {y : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)} {w : Λ} {x : M} (hx : sectionPoint (I := I) p y = x)
    {τ : ℝ} (htgt : extChartAt I p p + (y : E) ∈ (extChartAt I p).target)
    (hxsrc : x ∈ (extChartAt I p).source) (hdom : (τ, x) ∈ flowDomain (V w))
    (hfix : flowOf (V w) τ x = x) (hgx : ContMDiffAt I 𝓘(ℝ) 1 (sectionFun (I := I) p ℓ) x)
    (hgvx : mvfderiv I (sectionFun (I := I) p ℓ) x (V w x) ≠ 0)
    (hgerm : (fun x' ↦ (sectionReturn V p T₀ ℓ (w, x')).2) =ᶠ[𝓝 x]
      flowTransition (V w) (sectionFun (I := I) p ℓ) τ x)
    (hSdiff : DifferentiableAt ℝ (sectionEquation V p T₀ ℓ (sectionProj ℓ (V 0 p) hℓ)) (y, w))
    (ξ : TangentSpace I x) (hAξ : ℓ (mfderiv I 𝓘(ℝ, E) (extChartAt I p) x ξ) = 0) :
    (fderiv ℝ (sectionEquation V p T₀ ℓ (sectionProj ℓ (V 0 p) hℓ)) (y, w)).comp
        (ContinuousLinearMap.inl ℝ (LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)) Λ) ⟨_, hAξ⟩ =
      sectionProj ℓ (V 0 p) hℓ (mfderiv I 𝓘(ℝ, E) (extChartAt I p) x
        (mfderiv I I (flowTransition (V w) (sectionFun (I := I) p ℓ) τ x) x ξ) -
          mfderiv I 𝓘(ℝ, E) (extChartAt I p) x ξ) := by
  subst hx
  set φ := extChartAt I p
  set π := sectionProj ℓ (V 0 p) hℓ
  set P := flowTransition (V w) (sectionFun (I := I) p ℓ) τ (sectionPoint (I := I) p y)
  set Ksub := (LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)).subtypeL
  have hφx : φ (sectionPoint (I := I) p y) = φ p + y := φ.right_inv htgt
  have hPx : P (sectionPoint (I := I) p y) = sectionPoint (I := I) p y :=
    (flowTransition_self _ _ _ _).trans hfix
  -- The chain rule for `y' ↦ φ (P (φ⁻¹ (φ p + y')))`.
  have hPd : MDifferentiableAt I I P (sectionPoint (I := I) p y) :=
    mdifferentiableAt_flowTransition (hV.apply_param w) hdom (by rwa [hfix]) (by rwa [hfix])
  have hsymm : MDifferentiableAt 𝓘(ℝ, E) I φ.symm (φ p + y) := by
    have h := mdifferentiableWithinAt_extChartAt_symm (I := I) (x := p) htgt
    rwa [I.range_eq_univ, mdifferentiableWithinAt_univ] at h
  have hadd : HasMFDerivAt 𝓘(ℝ, LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)) 𝓘(ℝ, E)
      (fun y' : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) ↦ φ p + (y' : E)) y Ksub :=
    hasMFDerivAt_iff_hasFDerivAt.2 (Ksub.hasFDerivAt.const_add (φ p))
  have hφd : MDifferentiableAt I 𝓘(ℝ, E) φ (P (sectionPoint (I := I) p y)) := by
    apply mdifferentiableAt_extChartAt
    rw [hPx, ← extChartAt_source (I := I)]
    exact hxsrc
  have hf := hasMFDerivAt_iff_hasFDerivAt.1
    (hφd.hasMFDerivAt.comp y (hPd.hasMFDerivAt.comp y (hsymm.hasMFDerivAt.comp y hadd)))
  have hLeq := (HasFDerivAt.comp (f := fun e ↦ (e, w)) y hSdiff.hasFDerivAt
    (hasFDerivAt_prodMk_left y w)).unique ((π.hasFDerivAt.comp y ((hf.sub_const (φ p)).sub
      Ksub.hasFDerivAt)).congr_of_eventuallyEq (sectionEquation_eventuallyEq π htgt hgerm))
  -- The derivatives in the composite, read as endomorphisms of the model space `E`.
  obtain ⟨A₁, hA₁⟩ : ∃ L : E →L[ℝ] E, L = mfderiv I 𝓘(ℝ, E) φ (P (sectionPoint (I := I) p y)) :=
    ⟨_, rfl⟩
  obtain ⟨DP₁, hDP₁⟩ : ∃ L : E →L[ℝ] E, L = mfderiv I I P (sectionPoint (I := I) p y) := ⟨_, rfl⟩
  obtain ⟨B₁, hB₁⟩ : ∃ L : E →L[ℝ] E, L = mfderiv 𝓘(ℝ, E) I φ.symm (φ p + y) := ⟨_, rfl⟩
  have hLeq' : (fderiv ℝ (sectionEquation V p T₀ ℓ π) (y, w)).comp
      (ContinuousLinearMap.inl ℝ (LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)) Λ) =
        π ∘L (A₁ ∘L DP₁ ∘L B₁ ∘L Ksub - Ksub) := by
    rw [hA₁, hDP₁, hB₁]
    exact hLeq
  -- `B₁` inverts the derivative of the chart, and `A₁` is that derivative, since `P x = x`.
  have hBA : B₁ (mfderiv I 𝓘(ℝ, E) φ (sectionPoint (I := I) p y) ξ) = ξ := by
    have h := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := I) hxsrc
    rw [I.range_eq_univ, mfderivWithin_univ, hφx] at h
    rw [hB₁]
    exact DFunLike.congr_fun h ξ
  have hA (u : E) : A₁ u = mfderiv I 𝓘(ℝ, E) φ (sectionPoint (I := I) p y) u := by
    rw [hA₁, hPx]
    rfl
  rw [hLeq']
  simp only [ContinuousLinearMap.comp_apply, sub_apply, Submodule.subtypeL_apply, Ksub]
  rw [hBA, hA, hDP₁]
  -- The two sides differ only in reading the differences in `E` or in the tangent space.
  rfl

include hP hp in
/-- **A submersive zero of the section equation is a nondegenerate closed orbit.** Near the
origin, if `z = (y, w)` is a zero of the section equation at which its derivative in `y` is onto,
then the point `x = φ⁻¹ (φ p + y)` of the section returns to itself under `V w` at its hitting time
`τ`, and this closed orbit is nondegenerate. -/
private theorem eventually_not_hasEigenvalue_returnDerivative_sectionPoint
    (hℓ : ℓ (V 0 p) ≠ 0) :
    ∀ᶠ z : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) × Λ in 𝓝 0,
      sectionEquation V p T₀ ℓ (sectionProj ℓ (V 0 p) hℓ) z = 0 →
      Surjective ((fderiv ℝ (sectionEquation V p T₀ ℓ (sectionProj ℓ (V 0 p) hℓ)) z).comp
        (ContinuousLinearMap.inl ℝ (LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)) Λ)) →
      ¬(returnDerivative (V z.2) (sectionFun (I := I) p ℓ)
        (sectionTime V p T₀ ℓ (z.2, sectionPoint (I := I) p z.1))
          (sectionPoint (I := I) p z.1)).HasEigenvalue 1 := by
  set φ := extChartAt I p
  set π := sectionProj ℓ (V 0 p) hℓ
  have hc : Tendsto (fun z : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) × Λ ↦ φ p + (z.1 : E)) (𝓝 0)
      (𝓝 (φ p)) :=
    (continuous_const.add (continuous_subtypeVal.comp continuous_fst)).tendsto' _ _ (by simp)
  have hι' : Tendsto
      (fun z : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) × Λ ↦ (z.2, sectionPoint (I := I) p z.1))
      (𝓝 0) (𝓝 ((0 : Λ), p)) := by
    refine (continuous_snd.tendsto' _ _ rfl).prodMk_nhds ?_
    have h := (continuousAt_extChartAt_symm'' (mem_extChartAt_target (I := I) p)).tendsto.comp hc
    rwa [extChartAt_to_inv] at h
  filter_upwards [hι'.eventually (eventually_sectionReturn hV hP hp hℓ),
    hc.eventually (extChartAt_target_mem_nhds p),
    (contDiffAt_sectionEquation hV hP hp hℓ π).eventually (by simp)] with
    ⟨y, w⟩ ⟨hxsrc, hdom, hlevel, hretsrc, hgx, hgvx, hgerm⟩ htgt hSdiff hS0 hsurj
  dsimp only at hxsrc hdom hlevel hretsrc hgx hgvx hgerm htgt hSdiff hS0 hsurj ⊢
  generalize hx : sectionPoint (I := I) p (y : E) = x at hxsrc hdom hlevel hretsrc hgx hgvx hgerm ⊢
  generalize hτ : sectionTime V p T₀ ℓ (w, x) = τ at hdom hlevel hretsrc hgerm ⊢
  have hfix := flowOf_eq_of_sectionEquation_eq_zero hV hℓ hx hτ htgt hxsrc hlevel hretsrc hS0
  have hVw := hV.apply_param w
  rw [← isNondegenerateFixedPt_flowTransition_iff hVw hdom hfix hgx hgvx,
    isNondegenerateFixedPt_iff]
  refine ⟨(flowTransition_self _ _ _ _).trans hfix,
    mdifferentiableAt_flowTransition hVw hdom (by rwa [hfix]) (by rwa [hfix]), fun ξ hξ ↦ ?_⟩
  -- The derivative in `y` is injective, being an onto endomorphism of the finite-dimensional
  -- `ker ℓ`; it kills the chart image of `ξ`, which is tangent to the section as `ξ = DP ξ`.
  have hinj : Injective ((fderiv ℝ (sectionEquation V p T₀ ℓ π) (y, w)).comp
      (ContinuousLinearMap.inl ℝ (LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)) Λ)) :=
    LinearMap.injective_iff_surjective.2 hsurj
  have hAξ : ℓ (mfderiv I 𝓘(ℝ, E) φ x ξ) = 0 := by
    rw [← mvfderiv_sectionFun_apply hxsrc, ← hξ]
    exact mvfderiv_mfderiv_flowTransition_apply_eq_zero hVw hdom hfix hgx hgvx ξ
  have hη := fderiv_sectionEquation_inl_apply hV hℓ hx htgt hxsrc hdom hfix hgx hgvx hgerm
    (hSdiff.differentiableAt (by simp)) ξ hAξ
  rw [hξ] at hη
  have hη' := hη.trans ((congrArg π (sub_self (mfderiv I 𝓘(ℝ, E) φ x ξ : E))).trans (map_zero π))
  have hη0 := congrArg Subtype.val (hinj (hη'.trans (map_zero _).symm))
  exact (isInvertible_mfderiv_extChartAt hxsrc).injective (hη0.trans (map_zero _).symm)

/-- The transition of the vertical field at time `0` to the section `{ℓ ∘ φ = ℓ (φ p)}`: it flows
each `(w, z)` near `(0, p)` along `V w` into the section. -/
private def sectionEntry (V : Λ → (x : M) → TangentSpace I x) (p : M) (ℓ : E →L[ℝ] ℝ) :
    Λ × M → Λ × M :=
  flowTransition (verticalField 𝓘(ℝ, Λ) V) (sectionFun (I := I) p ℓ ∘ Prod.snd) 0 (0, p)

/-- The hitting time of `sectionEntry`. -/
private def sectionEntryTime (V : Λ → (x : M) → TangentSpace I x) (p : M) (ℓ : E →L[ℝ] ℝ) :
    Λ × M → ℝ :=
  flowHittingTime (verticalField 𝓘(ℝ, Λ) V) (sectionFun (I := I) p ℓ ∘ Prod.snd) 0 (0, p)

private theorem sectionEntry_apply (w : Λ) (z : M) :
    sectionEntry V p ℓ (w, z) = (w, flowOf (V w) (sectionEntryTime V p ℓ (w, z)) z) := by
  rw [sectionEntry, flowTransition_apply, flowOf_verticalField (hV.apply_param w)]
  rfl

/-- **Entering the section.** The time-`0` transition `R₀` to the section tends to `(0, p)` at
`(0, p)`; near `(0, p)` the flow is defined at its hitting time and lands in the section; and the
chart coordinate of the entry point, projected to `ker ℓ`, together with the parameter, tends to
`0`. -/
private theorem sectionEntry_facts (hℓ : ℓ (V 0 p) ≠ 0) :
    Tendsto (sectionEntry V p ℓ) (𝓝 ((0 : Λ), p)) (𝓝 ((0 : Λ), p)) ∧
      (∀ᶠ q : Λ × M in 𝓝 (0, p), (sectionEntryTime V p ℓ q, q.2) ∈ flowDomain (V q.1) ∧
        sectionFun (I := I) p ℓ (sectionEntry V p ℓ q).2 = sectionFun (I := I) p ℓ p) ∧
      Tendsto (fun q : Λ × M ↦ (sectionProj ℓ (V 0 p) hℓ
        (extChartAt I p (sectionEntry V p ℓ q).2 - extChartAt I p p), q.1))
        (𝓝 ((0 : Λ), p)) (𝓝 0) := by
  have hVv := contMDiff_verticalField hV
  have hflow0 : flowOf (verticalField 𝓘(ℝ, Λ) V) 0 ((0 : Λ), p) = ((0 : Λ), p) := flowOf_zero _ _
  have hT0 : ((0 : ℝ), ((0 : Λ), p)) ∈ flowDomain (verticalField 𝓘(ℝ, Λ) V) :=
    mem_flowDomain_zero (hVv _)
  have hg0 : ContMDiffAt (𝓘(ℝ, Λ).prod I) 𝓘(ℝ) 1 (sectionFun (I := I) p ℓ ∘ Prod.snd)
      (flowOf (verticalField 𝓘(ℝ, Λ) V) 0 ((0 : Λ), p)) := by
    rw [hflow0]
    exact (contMDiffAt_sectionFun (mem_extChartAt_source p)).comp _ contMDiffAt_snd
  have hgv0 : mvfderiv (𝓘(ℝ, Λ).prod I) (sectionFun (I := I) p ℓ ∘ Prod.snd)
      (flowOf (verticalField 𝓘(ℝ, Λ) V) 0 ((0 : Λ), p))
      (verticalField 𝓘(ℝ, Λ) V (flowOf (verticalField 𝓘(ℝ, Λ) V) 0 ((0 : Λ), p))) ≠ 0 := by
    rw [hflow0]
    exact mvfderiv_sectionFun_snd_ne_zero hℓ
  have hR₀ : ContinuousAt (sectionEntry V p ℓ) ((0 : Λ), p) :=
    continuousAt_flowTransition hVv hT0 hg0 hgv0
  have hR₀p : sectionEntry V p ℓ ((0 : Λ), p) = ((0 : Λ), p) := by
    rw [sectionEntry, flowTransition_self, hflow0]
  have hR₀t : Tendsto (sectionEntry V p ℓ) (𝓝 ((0 : Λ), p)) (𝓝 ((0 : Λ), p)) := by
    have h := hR₀.tendsto
    rwa [hR₀p] at h
  refine ⟨hR₀t, ?_, ?_⟩
  · filter_upwards [eventually_flowHittingTime hVv hT0 hg0 hgv0] with ⟨w, z⟩ ⟨hdom, hlev⟩
    rw [flowOf_verticalField (hV.apply_param w), hflow0] at hlev
    rw [sectionEntry_apply hV]
    exact ⟨mem_flowDomain_verticalField_iff.1 hdom, hlev⟩
  · have h1 : ContinuousAt (fun q : Λ × M ↦ extChartAt I p (sectionEntry V p ℓ q).2)
        ((0 : Λ), p) :=
      (continuousAt_extChartAt' (by rw [hR₀p]; exact mem_extChartAt_source p)).comp
        (continuousAt_snd.comp hR₀)
    have hc : ContinuousAt (fun q : Λ × M ↦ (sectionProj ℓ (V 0 p) hℓ
        (extChartAt I p (sectionEntry V p ℓ q).2 - extChartAt I p p), q.1)) ((0 : Λ), p) :=
      ((sectionProj ℓ (V 0 p) hℓ).continuous.continuousAt.comp
        (h1.sub continuousAt_const)).prodMk continuousAt_fst
    have h := hc.tendsto
    have hval : (sectionProj ℓ (V 0 p) hℓ (extChartAt I p (sectionEntry V p ℓ ((0 : Λ), p)).2 -
        extChartAt I p p), ((0 : Λ), p).1) = 0 := by
      simp [hR₀p]
    rwa [hval] at h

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
        sectionEquation V p T₀ ℓ (sectionProj ℓ (V 0 p) hℓ) (y, q.1) = 0 ∧
        ContMDiffAt I 𝓘(ℝ) 1 (sectionFun (I := I) p ℓ) (sectionPoint (I := I) p y) ∧
        mvfderiv I (sectionFun (I := I) p ℓ) (sectionPoint (I := I) p y)
          (V q.1 (sectionPoint (I := I) p y)) ≠ 0 := by
  obtain ⟨hVv, hT, hg, hgv⟩ := sectionData hV hP hp hℓ
  obtain ⟨hR₀t, hentry, hΘ⟩ := sectionEntry_facts hV hℓ
  set φ := extChartAt I p
  set π := sectionProj ℓ (V 0 p) hℓ
  have hpr : Tendsto (fun q : Λ × ℝ × M ↦ (q.1, q.2.2)) (𝓝 ((0 : Λ), T₀, p)) (𝓝 ((0 : Λ), p)) :=
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).tendsto' _ _ rfl
  have hpr2 : Tendsto (fun q : Λ × ℝ × M ↦ (q.2.1, sectionEntry V p ℓ (q.1, q.2.2)))
      (𝓝 ((0 : Λ), T₀, p)) (𝓝 (T₀, ((0 : Λ), p))) :=
    ((continuous_fst.comp continuous_snd).tendsto' _ _ rfl).prodMk_nhds (hR₀t.comp hpr)
  filter_upwards [hpr.eventually (hentry.and ((hΘ.eventually hN).and
    (hR₀t.eventually (eventually_sectionReturn hV hP hp hℓ)))),
      hpr2.eventually (eventually_eq_flowHittingTime_iff hVv hT hg hgv)] with
    ⟨w, t, z⟩ ⟨⟨hdomz, hlev⟩, hNw, hfacts⟩ huniq htz hfz
  dsimp only at hdomz hlev hNw hfacts huniq htz hfz ⊢
  rw [sectionEntry_apply hV] at hlev hNw hfacts huniq
  -- The entry point `x` of the trajectory of `z` into the section, and its coordinate `y`.
  set x := flowOf (V w) (sectionEntryTime V p ℓ (w, z)) z
  obtain ⟨hxsrc, -, -, -, hgx, hgvx, -⟩ := hfacts
  have hVw := hV.apply_param w
  obtain ⟨-, hftx⟩ := flowOf_flowOf_of_flowOf_eq hVw (t := sectionEntryTime V p ℓ (w, z)) htz hfz
  have ht : t = sectionTime V p T₀ ℓ (w, x) := by
    refine huniq.1 ?_
    rw [flowOf_verticalField hVw, hftx, flowOf_verticalField_base hV hp]
    exact hlev
  have hyker : φ x - φ p ∈ LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) := by
    refine LinearMap.mem_ker.2 ?_
    change ℓ (φ x - φ p) = 0
    rw [map_sub, sub_eq_zero]
    exact hlev
  have hy : sectionPoint (I := I) p (φ x - φ p) = x := by
    change φ.symm (φ p + (φ x - φ p)) = x
    rw [add_sub_cancel, φ.left_inv hxsrc]
  rw [sectionProj_apply_mem hℓ ⟨_, hyker⟩] at hNw
  refine ⟨⟨_, hyker⟩, _, hNw, hdomz, hy.symm, by rw [hy, ht], ?_, by rwa [hy], by rwa [hy]⟩
  change π (φ (sectionReturn V p T₀ ℓ (w, sectionPoint (I := I) p (φ x - φ p))).2 - φ p -
    (φ x - φ p)) = 0
  rw [hy, sectionReturn_apply hV, ← ht, hftx, sub_sub, add_sub_cancel, sub_self, map_zero]

omit hV in
/-- **Generic parameters make a closed orbit nondegenerate, for `C¹` families.** Let `V` be a `C¹`
family of vector fields indexed by a finite-dimensional space `Λ`, and let `p` lie on a closed
orbit of `V 0` of period `T₀` with `V 0 p ≠ 0`. If the derivative `D` at `w = 0` of
`w ↦ Φ^{V w}_{T₀}(p)` and the field span `T_p M`, there is a neighbourhood `U` of `(0, T₀, p)` in
`Λ × ℝ × M` such that for almost every `w`, for additive Haar measure on `Λ`, every closed orbit
of `V w` through a point `x` with period `t` and `(w, t, x) ∈ U` is nondegenerate: `1` is not an
eigenvalue of the linearized return map of any section through `x` transverse to the field.

The closed-orbit equation is solved on a transverse section, where its unknown and its value both
have the dimension of the section; so the parametric transversality theorem applies to `C¹`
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
  obtain ⟨v, hv⟩ : ∃ v : E, v = V 0 p := ⟨_, rfl⟩
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_ne_zero (R := ℝ) (x := v) (by rw [hv]; exact hp0)
  rw [hv] at hℓ
  set S := sectionEquation V p T₀ ℓ (sectionProj ℓ (V 0 p) hℓ)
  -- Parametric transversality for the section equation.
  have hcont : ContDiffAt ℝ 1 S ((0 : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)), (0 : Λ)) := by
    rw [Prod.mk_zero_zero]
    exact contDiffAt_sectionEquation hV hP hp hℓ _
  have hsurj : Surjective (fderiv ℝ S ((0 : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)), (0 : Λ))) := by
    rw [Prod.mk_zero_zero]
    exact surjective_fderiv_sectionEquation hV hP hp hℓ hD hDrange
  have hS0 : S ((0 : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)), (0 : Λ)) = 0 := by
    rw [Prod.mk_zero_zero]
    exact sectionEquation_zero hV hp _
  obtain ⟨Q, hQ, hnull⟩ :=
    exists_mem_nhds_addHaar_setOf_exists_not_surjective_fderiv_comp_inl_eq_zero μ hcont hsurj hS0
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
