/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.ReturnDerivative
public import Mathlib.MeasureTheory.Group.Measure
import TauCeti.Analysis.Fredholm.LevelSet.FiniteDimensional
import TauCeti.Geometry.Manifold.Flow.Monodromy
import TauCeti.Geometry.Manifold.Flow.Parametric
import TauCeti.Geometry.Manifold.Flow.ShiftPerturbation

/-!
# Generic perturbations of a closed orbit are nondegenerate

Let `v` be a smooth vector field on a smooth manifold `M` with finite-dimensional boundaryless
model `E`, and let `p` lie on a closed orbit of `v` of least period `T₀ > 0`. This file shows that
the flow-box translations of `TauCeti.Geometry.Manifold.Flow.ShiftPerturbation` make the closed
orbits near this one nondegenerate for almost every value of the parameter: this is the density
step of the Kupka–Smale theorem for one closed orbit.

**The family.** For every neighbourhood `N` of `p`,
`TauCeti.exists_hasMFDerivAt_flowOf_add_range_sup_span_eq_top` supplies a linear family `W` of
smooth vector fields, vanishing outside a compact subset of `N`, such that the derivative `D` at
`w = 0` of `w ↦ Φ^{v + W · w}_{T₀}(p)` satisfies `range D + ℝ ∙ v p = T_p M`. The fields
`v + W · w`, `w ∈ E`, form a smooth family (`ContMDiff.add_clm_apply_param`).

**The closed-orbit equation.** Read in the chart `φ` at `p`, the closed orbits of the family are
the zeros of

`F((t, y), w) = φ (Φ^{v + W · w}_t (φ⁻¹ y)) - y`.

Its derivative in the directions of `t` and `w` at `((T₀, φ p), 0)` is `(τ, w') ↦ τ • v p + D w'`
in the chart, which is onto by the choice of `W`. Its derivative in `(t, y)` at a solution
`((t, φ x), w)` is `(τ, η) ↦ τ • v x + (DΦ_t - 1) ξ` read in the chart, with `η` the chart image
of `ξ`; when it is onto, the closed orbit through `x` is nondegenerate
(`TauCeti.not_hasEigenvalue_returnDerivative_of_surjective`). Time translation is not removed:
the closed-orbit equation has one more unknown than equations, and when its fixed-parameter
linearization is onto, the eigenvalue `1` of the monodromy is simple, which is nondegeneracy.

**Parametric transversality.** The local measure form of the parametric transversality theorem,
`TauCeti.exists_mem_nhds_addHaar_setOf_exists_not_surjective_fderiv_comp_inl_eq_zero`, then puts
the parameters `w` near `0` that carry a nearby solution with non-surjective fixed-parameter
linearization in a set of Haar measure zero. This holds for every smooth family `V` of fields
indexed by a finite-dimensional space whose parameter derivative `D` satisfies
`range D + ℝ ∙ V 0 p = T_p M`
(`TauCeti.exists_ae_not_hasEigenvalue_returnDerivative_flowOf_of_range_sup_span_eq_top`), and in
particular for the flow-box family
(`TauCeti.exists_ae_not_hasEigenvalue_returnDerivative_flowOf_add`). The good parameters of the
flow-box family are dense (`TauCeti.exists_dense_not_hasEigenvalue_returnDerivative_flowOf_add`).

The statement concerns the closed orbits with period near `T₀`; covers of the orbit, with periods
near multiples of `T₀`, and the passage from one orbit to all closed orbits of bounded period in a
compact window are not treated here. Openness of nondegeneracy is
`TauCeti.isOpen_setOf_forall_not_hasEigenvalue_returnDerivative`.

## Main results

* `TauCeti.exists_ae_not_hasEigenvalue_returnDerivative_flowOf_of_range_sup_span_eq_top`: for a
  smooth family `V` of fields whose parameter derivative at a closed orbit of `V 0` spans `T_p M`
  together with the field, for almost every small `w`, every closed orbit of `V w` through a point
  near `p` with period near `T₀` is nondegenerate.
* `TauCeti.exists_ae_not_hasEigenvalue_returnDerivative_flowOf_add`: for almost every small `w`,
  every closed orbit of `v + W · w` through a point near `p` with period near `T₀` is
  nondegenerate.
* `TauCeti.exists_dense_not_hasEigenvalue_returnDerivative_flowOf_add`: the parameters with this
  property are dense.

## References

* M. M. Peixoto, *On an approximation theorem of Kupka and Smale*, J. Differential Equations 3
  (1967), 214–227, §2.
* J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*, Springer 1982, Chapter 3, §§3–4
  (the Kupka–Smale theorem).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Manifold Topology ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [I.Boundaryless] [IsManifold I ∞ M] {p : M}

section ChartOrbitEquation

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  {V : Λ → (x : M) → TangentSpace I x}

/-- The closed-orbit equation `φ (Φ^{V w}_t (φ⁻¹ y)) - y` of a family of vector fields, read in the
chart `φ` at `p`. -/
private def chartOrbitEquation (V : Λ → (x : M) → TangentSpace I x) (p : M) :
    (ℝ × E) × Λ → E :=
  fun z ↦ extChartAt I p (flowOf (V z.2) z.1.1 ((extChartAt I p).symm z.1.2)) - z.1.2

variable (hV : ContMDiff (𝓘(ℝ, Λ).prod I) I.tangent ∞
  (fun z : Λ × M ↦ (⟨z.2, V z.1 z.2⟩ : TangentBundle I M)))
include hV

/-- The closed-orbit equation is smooth at every point of the chart whose trajectory ends in the
chart. -/
private theorem contDiffAt_chartOrbitEquation {w : Λ} {t : ℝ} {x : M}
    (hx : x ∈ (extChartAt I p).source) (hdom : (t, x) ∈ flowDomain (V w))
    (hfx : flowOf (V w) t x ∈ (extChartAt I p).source) :
    ContDiffAt ℝ ∞ (chartOrbitEquation V p) ((t, extChartAt I p x), w) := by
  set φ := extChartAt I p
  have hx' : φ.symm (φ x) = x := φ.left_inv hx
  have hin : ContMDiffAt 𝓘(ℝ, (ℝ × E) × Λ) (𝓘(ℝ, Λ).prod (𝓘(ℝ).prod I)) ∞
      (fun z : (ℝ × E) × Λ ↦ (z.2, z.1.1, φ.symm z.1.2)) ((t, φ x), w) :=
    contDiff_snd.contMDiff.contMDiffAt.prodMk (contDiff_fst.fst.contMDiff.contMDiffAt.prodMk
      (((contMDiffOn_extChartAt_symm p).contMDiffAt
        (extChartAt_target_mem_nhds' (φ.map_source hx))).comp ((t, φ x), w)
        contDiff_fst.snd.contMDiff.contMDiffAt))
  have hfl := contMDiffAt_flowOf_param (n := ⊤) le_top hV (a₀ := w) (t := t)
    (x := φ.symm (φ x)) (by rwa [hx'])
  have hout : ContMDiffAt I 𝓘(ℝ, E) ∞ φ (flowOf (V w) t (φ.symm (φ x))) := by
    rw [hx']
    exact contMDiffAt_extChartAt' (by simpa [φ] using hfx)
  have h := hout.comp ((t, φ x), w) (hfl.comp ((t, φ x), w) hin)
  rw [contMDiffAt_iff_contDiffAt] at h
  exact h.sub contDiff_fst.snd.contDiffAt

/-- The derivative of the closed-orbit equation in `(t, y)` at a solution `((t, φ x), w)`: the
vector `(τ, η)` is sent to `τ • V w x + (DΦ_t - 1) ξ` read in the chart, where `ξ` is the tangent
vector at `x` read as `η` in the chart. -/
private theorem fderiv_chartOrbitEquation_add {w : Λ} {t : ℝ} {x : M}
    (hx : x ∈ (extChartAt I p).source) (hdom : (t, x) ∈ flowDomain (V w))
    (hfx : flowOf (V w) t x = x) (τ : ℝ) (η : E) :
    fderiv ℝ (chartOrbitEquation V p) ((t, extChartAt I p x), w) ((τ, η), 0) + η =
      mfderiv I 𝓘(ℝ, E) (extChartAt I p) x (τ • V w x) +
        mfderiv I 𝓘(ℝ, E) (extChartAt I p) x (mfderiv I I (flowOf (V w) t) x
          (mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm (extChartAt I p x) η)) := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  set φ := extChartAt I p
  have hx' : φ.symm (φ x) = x := φ.left_inv hx
  have hdom' : (t, φ.symm (φ x)) ∈ flowDomain (V w) := by rwa [hx']
  have hVw : CMDiff 1 (fun y ↦ (⟨y, V w y⟩ : TangentBundle I M)) :=
    (hV.apply_param w).of_le (by simp)
  have hsymm : MDifferentiableAt 𝓘(ℝ, E) I φ.symm (φ x) :=
    ((contMDiffOn_extChartAt_symm (n := 1) p).contMDiffAt
      (extChartAt_target_mem_nhds' (φ.map_source hx))).mdifferentiableAt (by simp)
  have hG : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, E)) I
      (fun q : ℝ × E ↦ flowOf (V w) q.1 (φ.symm q.2)) (t, φ x) :=
    (mdifferentiableAt_flowOf_prod hVw hdom').comp (t, φ x)
      (mdifferentiableAt_fst.prodMk (hsymm.comp (t, φ x) mdifferentiableAt_snd))
  have hφx : MDifferentiableAt I 𝓘(ℝ, E) φ (flowOf (V w) t (φ.symm (φ x))) := by
    rw [hx', hfx]
    exact mdifferentiableAt_extChartAt (by simpa [φ] using hx)
  have hval := mfderiv_flowOf_comp_apply hVw (f := φ.symm) (p := (t, φ x)) hsymm hdom'
    ((τ, η) : ℝ × E)
  -- The derivative of `φ ∘ G` for `G (t, y) = Φ_t (φ⁻¹ y)`, read as a linear map of the model
  -- spaces.
  set L : ℝ × E →L[ℝ] E := (mfderiv I 𝓘(ℝ, E) φ (flowOf (V w) t (φ.symm (φ x)))).comp
    (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) I (fun q : ℝ × E ↦ flowOf (V w) q.1 (φ.symm q.2)) (t, φ x))
  have h : HasMFDerivAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E)
      (φ ∘ fun q : ℝ × E ↦ flowOf (V w) q.1 (φ.symm q.2)) (t, φ x) L :=
    hφx.hasMFDerivAt.comp (t, φ x) hG.hasMFDerivAt
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  replace h := (hasMFDerivAt_iff_hasFDerivAt (E := ℝ × E) (E' := E)).1 h
  have hf := HasFDerivAt.comp (f := fun e : ℝ × E ↦ (e, w)) (t, φ x)
    ((contDiffAt_chartOrbitEquation hV hx hdom (by rwa [hfx])).differentiableAt
      (by simp)).hasFDerivAt
    (hasFDerivAt_prodMk_left (t, φ x) w)
  have heq := congrArg (· ((τ, η) : ℝ × E)) (hf.unique (h.sub hasFDerivAt_snd))
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, sub_apply,
    ContinuousLinearMap.coe_snd'] at heq
  rw [heq, sub_add_cancel]
  refine (congrArg (mfderiv I 𝓘(ℝ, E) φ (flowOf (V w) t (φ.symm (φ x)))) hval).trans ?_
  rw [hx', hfx, map_add, map_smul]

/-- At a solution `((t, φ x), w)` of the closed-orbit equation, if its derivative in `(t, y)` is
onto, the closed orbit of `V w` through `x` is nondegenerate. -/
private theorem not_hasEigenvalue_returnDerivative_of_surjective_fderiv_chartOrbitEquation
    {w : Λ} {t : ℝ} {x : M} {g : M → ℝ} (hx : x ∈ (extChartAt I p).source)
    (hdom : (t, x) ∈ flowDomain (V w)) (hfx : flowOf (V w) t x = x)
    (hg : ContMDiffAt I 𝓘(ℝ) 1 g x) (hgv : mvfderiv I g x (V w x) ≠ 0)
    (hsurj : Surjective ((fderiv ℝ (chartOrbitEquation V p) ((t, extChartAt I p x), w)).comp
      (ContinuousLinearMap.inl ℝ (ℝ × E) Λ))) :
    ¬(returnDerivative (V w) g t x).HasEigenvalue 1 := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  refine not_hasEigenvalue_returnDerivative_of_surjective ((hV.apply_param w).of_le (by simp))
    hdom hfx hg hgv fun u ↦ ?_
  -- The derivatives involved, and the vectors `u` and `V w x`, read in the model space.
  let A : E →L[ℝ] E := mfderiv I 𝓘(ℝ, E) (extChartAt I p) x
  let B : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm (extChartAt I p x)
  let Φ : E →L[ℝ] E := mfderiv I I (flowOf (V w) t) x
  let u' : E := u
  let v' : E := V w x
  have hAB (η : E) : A (B η) = η := by
    have h := DFunLike.congr_fun
      (mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm' (I := I) hx) η
    rwa [I.range_eq_univ, mfderivWithin_univ] at h
  have hA : Injective A := (isInvertible_mfderiv_extChartAt (I := I) hx).injective
  obtain ⟨⟨τ, η⟩, hτη⟩ := hsurj (A u)
  -- `hτη` evaluates the composite with `inl`, and its right side is `A u` in the tangent space of
  -- the model, which is `E` up to unfolding `TangentSpace`.
  have hτη' : fderiv ℝ (chartOrbitEquation V p) ((t, extChartAt I p x), w) ((τ, η), 0) = A u :=
    hτη
  have key : fderiv ℝ (chartOrbitEquation V p) ((t, extChartAt I p x), w) ((τ, η), 0) + η =
      A (τ • v') + A (Φ (B η)) :=
    fderiv_chartOrbitEquation_add hV hx hdom hfx τ η
  refine ⟨τ, B η, hA ?_⟩
  -- The goal, restated in the model space `E`: the tangent spaces of `M` are `E` only up to
  -- unfolding, and the algebra of `key` takes place in `E`.
  change A (Φ (B η)) = A (u' + B η - τ • v')
  rw [map_sub, map_add, hAB, map_smul, eq_sub_iff_add_eq, ← hτη', key, map_smul, add_comm]

/-- At a solution `((T₀, φ p), 0)`, the derivative of the closed-orbit equation in the parameter
is the derivative `D` of `w ↦ Φ^{V w}_{T₀}(p)` read in the chart. -/
private theorem fderiv_chartOrbitEquation_param {T₀ : ℝ}
    (hP : (T₀, p) ∈ flowDomain (V 0)) (hp : flowOf (V 0) T₀ p = p)
    {D : Λ →L[ℝ] TangentSpace I (flowOf (V 0) T₀ p)}
    (hD : HasMFDerivAt 𝓘(ℝ, Λ) I (fun w ↦ flowOf (V w) T₀ p) 0 D) (w' : Λ) :
    fderiv ℝ (chartOrbitEquation V p) ((T₀, extChartAt I p p), 0) (0, w') =
      mfderiv I 𝓘(ℝ, E) (extChartAt I p) (flowOf (V 0) T₀ p) (D w') := by
  set φ := extChartAt I p
  have hpφ : p ∈ φ.source := mem_extChartAt_source p
  have hφp : MDifferentiableAt I 𝓘(ℝ, E) φ (flowOf (V 0) T₀ p) := by
    rw [hp]
    exact mdifferentiableAt_extChartAt (by simp)
  -- `D`, read as a linear map of the model spaces.
  let D' : Λ →L[ℝ] E := D
  have h1 : HasMFDerivAt 𝓘(ℝ, Λ) 𝓘(ℝ, E) (φ ∘ fun w ↦ flowOf (V w) T₀ p) 0
      ((mfderiv I 𝓘(ℝ, E) φ (flowOf (V 0) T₀ p)).comp D') :=
    HasMFDerivAt.comp (g := φ) (f := fun w ↦ flowOf (V w) T₀ p) 0 hφp.hasMFDerivAt hD
  have h2 := HasFDerivAt.comp (f := fun w : Λ ↦ ((T₀, φ p), w)) (0 : Λ)
    ((contDiffAt_chartOrbitEquation hV hpφ hP (by rwa [hp])).differentiableAt
      (by simp)).hasFDerivAt
    (hasFDerivAt_prodMk_right (T₀, φ p) 0)
  have h3 : HasFDerivAt (chartOrbitEquation V p ∘ fun w : Λ ↦ ((T₀, φ p), w))
      ((mfderiv I 𝓘(ℝ, E) φ (flowOf (V 0) T₀ p)).comp D') 0 :=
    ((hasMFDerivAt_iff_hasFDerivAt.1 h1).sub_const (φ p)).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ by simp [chartOrbitEquation, φ])
  exact congrArg (· w') (h2.unique h3)

/-- At a closed orbit of `V 0` through `p` of period `T₀`, if the derivative `D` in the parameter
of the time-`T₀` image `w ↦ Φ^{V w}_{T₀}(p)` and the field span `T_p M`, the derivative of the
closed-orbit equation in `(t, w)` is onto. -/
private theorem surjective_fderiv_chartOrbitEquation {T₀ : ℝ}
    (hP : (T₀, p) ∈ flowDomain (V 0)) (hp : flowOf (V 0) T₀ p = p)
    {D : Λ →L[ℝ] TangentSpace I (flowOf (V 0) T₀ p)}
    (hD : HasMFDerivAt 𝓘(ℝ, Λ) I (fun w ↦ flowOf (V w) T₀ p) 0 D)
    (hDrange : LinearMap.range (D : Λ →ₗ[ℝ] TangentSpace I (flowOf (V 0) T₀ p)) ⊔
      (ℝ ∙ V 0 (flowOf (V 0) T₀ p)) = ⊤) :
    Surjective (fderiv ℝ (chartOrbitEquation V p) ((T₀, extChartAt I p p), 0)) := by
  set φ := extChartAt I p with hφ
  have hpφ : p ∈ φ.source := mem_extChartAt_source p
  -- The zero vector, read in the successive tangent spaces.
  have hB0 : mfderiv 𝓘(ℝ, E) I φ.symm (φ p) (0 : E) = 0 := map_zero _
  have hΦ0 : mfderiv I I (flowOf (V 0) T₀) p (0 : TangentSpace I (φ.symm (φ p))) = 0 :=
    map_zero _
  have hA0' : mfderiv I 𝓘(ℝ, E) φ p (0 : TangentSpace I (flowOf (V 0) T₀ p)) = 0 := map_zero _
  -- The chart at `p` has derivative the identity at `p = Φ_{T₀}(p)`.
  have hA0 (y : TangentSpace I p) : mfderiv I 𝓘(ℝ, E) φ p y = y := by
    rw [hφ, mfderiv_extChartAt_self]
    -- `ContinuousLinearMap.id_apply` does not fire: the codomain is the tangent space of the model
    -- at `φ p`, which is `E` only up to unfolding `TangentSpace`.
    rfl
  have hA1 (y : TangentSpace I (flowOf (V 0) T₀ p)) :
      mfderiv I 𝓘(ℝ, E) φ (flowOf (V 0) T₀ p) y = y := by
    rw [hp]
    exact hA0 y
  intro u
  -- Write `u` as `D w' + c • V 0 p`.
  let T := TangentSpace I (flowOf (V 0) T₀ p)
  have hu : u ∈ (⊤ : Submodule ℝ T) := Submodule.mem_top (M := T)
  rw [← hDrange] at hu
  obtain ⟨a, ⟨w', rfl⟩, b, hb, rfl⟩ := (Submodule.mem_sup (M := T)).1 hu
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_singleton (M := T)).1 hb
  refine ⟨((c, 0), w'), ?_⟩
  -- The derivative in the time is `dφ (V 0 p)`, and in the parameter it is `dφ ∘ D`.
  have htc := fderiv_chartOrbitEquation_add hV hpφ hP hp c 0
  rw [hB0, hΦ0, hA0', add_zero, add_zero] at htc
  have ht' : fderiv ℝ (chartOrbitEquation V p) ((T₀, φ p), 0) ((c, 0), 0) = c • V 0 p :=
    htc.trans (hA0 _)
  have hw' : fderiv ℝ (chartOrbitEquation V p) ((T₀, φ p), 0) (0, w') = D w' :=
    (fderiv_chartOrbitEquation_param hV hP hp hD w').trans (hA1 (D w'))
  rw [show (((c, 0), w') : (ℝ × E) × Λ) = ((c, 0), 0) + (0, w') by simp, map_add, ht', hw',
    add_comm, congrArg (V 0) hp]
  -- Both sides are `D w' + c • V 0 p`, the left one computed in `E` and the right one in the
  -- tangent space at `Φ_{T₀}(p)`; their addition and scalar multiplication agree by unfolding
  -- `TangentSpace` to the model space `E`.
  rfl

/-- **Generic parameters make a closed orbit nondegenerate.** Let `V` be a smooth family of
vector fields indexed by a finite-dimensional space `Λ`, and let `p` lie on a closed orbit of
`V 0` of period `T₀`. If the derivative `D` at `w = 0` of `w ↦ Φ^{V w}_{T₀}(p)` and the field
span `T_p M`, there is a neighbourhood `U` of `(0, T₀, p)` in `Λ × ℝ × M` such that for almost
every `w`, for additive Haar measure on `Λ`, every closed orbit of `V w` through a point `x` with
period `t` and `(w, t, x) ∈ U` is nondegenerate: `1` is not an eigenvalue of the linearized return
map of any section through `x` transverse to the field. -/
theorem exists_ae_not_hasEigenvalue_returnDerivative_flowOf_of_range_sup_span_eq_top
    [MeasurableSpace Λ] [BorelSpace Λ] (μ : Measure Λ) [μ.IsAddHaarMeasure] {T₀ : ℝ}
    (hP : (T₀, p) ∈ flowDomain (V 0)) (hp : flowOf (V 0) T₀ p = p)
    {D : Λ →L[ℝ] TangentSpace I (flowOf (V 0) T₀ p)}
    (hD : HasMFDerivAt 𝓘(ℝ, Λ) I (fun w ↦ flowOf (V w) T₀ p) 0 D)
    (hDrange : LinearMap.range (D : Λ →ₗ[ℝ] TangentSpace I (flowOf (V 0) T₀ p)) ⊔
      (ℝ ∙ V 0 (flowOf (V 0) T₀ p)) = ⊤) :
    ∃ U ∈ 𝓝 ((0 : Λ), T₀, p), ∀ᵐ w ∂μ, ∀ t x, (w, t, x) ∈ U →
      (t, x) ∈ flowDomain (V w) → flowOf (V w) t x = x →
      ∀ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x → mvfderiv I g x (V w x) ≠ 0 →
        ¬(returnDerivative (V w) g t x).HasEigenvalue 1 := by
  set φ := extChartAt I p
  have hpφ : p ∈ φ.source := mem_extChartAt_source p
  have hf0 : chartOrbitEquation V p ((T₀, φ p), 0) = 0 := by
    simp only [chartOrbitEquation, φ.left_inv hpφ, hp, sub_self, φ]
  -- Local parametric transversality for the closed-orbit equation read in the chart at `p`.
  obtain ⟨Q, hQ, hnull⟩ :=
    exists_mem_nhds_addHaar_setOf_exists_not_surjective_fderiv_comp_inl_eq_zero μ
      (contDiffAt_chartOrbitEquation hV hpφ hP (by rwa [hp]))
      (surjective_fderiv_chartOrbitEquation hV hP hp hD hDrange) hf0 (by simp)
  -- The solutions `(w, t, x)` near `(0, T₀, p)`, read in the chart, lie in `Q`.
  have hcQ : ContinuousAt (fun y : Λ × ℝ × M ↦ ((y.2.1, φ y.2.2), y.1)) (0, T₀, p) :=
    (continuousAt_snd.fst.prodMk ((continuousAt_extChartAt (I := I) p).comp
      (x := ((0 : Λ), T₀, p)) continuousAt_snd.snd)).prodMk continuousAt_fst
  refine ⟨{y | y.2.2 ∈ φ.source ∧ ((y.2.1, φ y.2.2), y.1) ∈ Q},
    inter_mem (continuous_snd.snd.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source p).mem_nhds hpφ)) (hcQ.preimage_mem_nhds hQ), ?_⟩
  rw [ae_iff]
  refine measure_mono_null (fun w hw ↦ ?_) hnull
  simp only [mem_ofPred_eq, not_forall] at hw
  obtain ⟨t, x, ⟨hx, hxQ⟩, hdom, hfx, g, hg, hgv, h1⟩ := hw
  exact ⟨(t, φ x), hxQ,
    by
      simp only [chartOrbitEquation, sub_eq_zero]
      rw [show (extChartAt I p).symm (φ x) = x from φ.left_inv hx]
      exact congrArg φ hfx,
    fun hsurj ↦ h1 (not_hasEigenvalue_returnDerivative_of_surjective_fderiv_chartOrbitEquation
      hV hx hdom hfx hg hgv hsurj)⟩

end ChartOrbitEquation

/-- **Generic flow-box perturbations make a closed orbit nondegenerate.** Let `v` be a smooth
vector field on a smooth manifold with finite-dimensional boundaryless model `E`, and let `p` lie
on a closed orbit of `v` of least period `T₀ > 0`. For every neighbourhood `N` of `p` there is a
linear family `W` of smooth vector fields, vanishing outside a compact subset of `N`, and a
neighbourhood `U` of `(0, T₀, p)` in `E × ℝ × M`, such that for almost every `w`, for additive Haar
measure on `E`, every closed orbit of `v + W · w` through a point `x` with period `t` and
`(w, t, x) ∈ U` is nondegenerate: `1` is not an eigenvalue of the linearized return map of any
section through `x` transverse to the field. -/
theorem exists_ae_not_hasEigenvalue_returnDerivative_flowOf_add [MeasurableSpace E]
    [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] {v : (x : M) → TangentSpace I x}
    {T₀ : ℝ} (hv : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (hT₀ : 0 < T₀) (hP : (T₀, p) ∈ flowDomain v) (hp : flowOf v T₀ p = p)
    (hmin : ∀ t ∈ Ioo 0 T₀, flowOf v t p ≠ p) {N : Set M} (hN : N ∈ 𝓝 p) :
    ∃ W : (x : M) → E →L[ℝ] TangentSpace I x,
      (∀ w : E, ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, W x w⟩ : TangentBundle I M))) ∧
      (∃ K ⊆ N, IsCompact K ∧ ∀ x ∉ K, W x = 0) ∧
      ∃ U ∈ 𝓝 ((0 : E), T₀, p), ∀ᵐ w ∂μ, ∀ t x, (w, t, x) ∈ U →
        (t, x) ∈ flowDomain (fun y ↦ v y + W y w) → flowOf (fun y ↦ v y + W y w) t x = x →
        ∀ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x → mvfderiv I g x (v x + W x w) ≠ 0 →
          ¬(returnDerivative (fun y ↦ v y + W y w) g t x).HasEigenvalue 1 := by
  obtain ⟨W, hW, hK, -, D, hD, hDrange⟩ :=
    exists_hasMFDerivAt_flowOf_add_range_sup_span_eq_top hv hT₀ hP hmin hN
  refine ⟨W, hW, hK, ?_⟩
  -- The perturbed fields form a smooth family indexed by `E`, which is `v` at `0`.
  set V : E → (x : M) → TangentSpace I x := fun w y ↦ v y + W y w
  have hVs : ContMDiff (𝓘(ℝ, E).prod I) I.tangent ∞
      (fun z : E × M ↦ (⟨z.2, V z.1 z.2⟩ : TangentBundle I M)) :=
    hv.add_clm_apply_param hW
  have hV0 : V 0 = v := by
    funext y
    simp [V]
  refine exists_ae_not_hasEigenvalue_returnDerivative_flowOf_of_range_sup_span_eq_top (V := V)
    hVs μ (by rwa [hV0]) (by rwa [hV0]) hD ?_
  rwa [hV0]

/-- **Nondegenerating parameters are dense.** In the situation of
`TauCeti.exists_ae_not_hasEigenvalue_returnDerivative_flowOf_add`, the parameters `w` for which
every closed orbit of `v + W · w` through a point `x` with period `t` and `(w, t, x) ∈ U` is
nondegenerate form a dense subset of `E`. -/
theorem exists_dense_not_hasEigenvalue_returnDerivative_flowOf_add {v : (x : M) → TangentSpace I x}
    {T₀ : ℝ} (hv : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (hT₀ : 0 < T₀) (hP : (T₀, p) ∈ flowDomain v) (hp : flowOf v T₀ p = p)
    (hmin : ∀ t ∈ Ioo 0 T₀, flowOf v t p ≠ p) {N : Set M} (hN : N ∈ 𝓝 p) :
    ∃ W : (x : M) → E →L[ℝ] TangentSpace I x,
      (∀ w : E, ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, W x w⟩ : TangentBundle I M))) ∧
      (∃ K ⊆ N, IsCompact K ∧ ∀ x ∉ K, W x = 0) ∧
      ∃ U ∈ 𝓝 ((0 : E), T₀, p), Dense {w : E | ∀ t x, (w, t, x) ∈ U →
        (t, x) ∈ flowDomain (fun y ↦ v y + W y w) → flowOf (fun y ↦ v y + W y w) t x = x →
        ∀ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x → mvfderiv I g x (v x + W x w) ≠ 0 →
          ¬(returnDerivative (fun y ↦ v y + W y w) g t x).HasEigenvalue 1} := by
  borelize E
  obtain ⟨W, hW, hK, U, hU, hae⟩ :=
    exists_ae_not_hasEigenvalue_returnDerivative_flowOf_add Measure.addHaar hv hT₀ hP hp hmin hN
  exact ⟨W, hW, hK, U, hU, Measure.dense_of_ae hae⟩

end TauCeti
