/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Return.Derivative
public import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Fredholm.LevelSet.FiniteDimensional
import TauCeti.Analysis.Normed.Operator.Surjective
import TauCeti.Geometry.Manifold.Boundary.Basic
import TauCeti.Geometry.Manifold.Flow.Monodromy
import TauCeti.Geometry.Manifold.Flow.Parametric
import TauCeti.Geometry.Manifold.Flow.ShiftPerturbation

/-!
# Generic perturbations make closed orbits nondegenerate

Let `v` be a smooth vector field on a smooth boundaryless manifold `M` with finite-dimensional
model `E`, and let `p` lie on a closed orbit of `v` of least period `T₀ > 0`. This file shows that
the flow-box translations of `TauCeti.Geometry.Manifold.Flow.ShiftPerturbation` make the closed
orbits near this one nondegenerate for almost every value of the parameter: this is the density
step of the Kupka–Smale theorem for one closed orbit. It then extends this to a compact family `S`
of closed orbits of least period: a single finite sum of flow-box translation families makes, for
almost every (and so for a dense set of) parameters, every closed orbit near `S` nondegenerate.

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

**Compact families of closed orbits.** Closed orbits need not be isolated: a field may have a
whole continuum of degenerate closed orbits, such as the rotation of a sphere. Let `S` be a compact
set of pairs `(T, x)`, each a closed orbit of `v` through `x` of least period `T > 0`. The closed
orbits near all of `S` are made nondegenerate by a single finite-dimensional family
(`TauCeti.exists_ae_not_hasEigenvalue_returnDerivative_flowOf_add_of_isCompact`), the sum
`v + ∑ᵢ Wᵢ · wᵢ` of flow-box translation families at finitely many closed orbits `(Tᵢ, pᵢ)` of `S`.
The point is that the derivative of the closed-orbit equation of the family at `pᵢ`, read in the
chart at `pᵢ`, stays onto at every point `((T, φ x), 0)` near `((Tᵢ, φ pᵢ), 0)`, since surjective
linear maps form an open set (`TauCeti.isOpen_setOf_surjective`); so each `(Tᵢ, pᵢ)` controls a
neighbourhood of itself in `S`, and finitely many of them cover `S`. Adding further parameters
keeps the derivative onto, so the summed family has an onto derivative at every closed orbit of
`S`, and the local theorem at the finitely many points of a cover of `{0} × S` gives a
neighbourhood of `{0} × S` on which, for almost every parameter, every closed orbit is
nondegenerate. The good parameters are dense
(`TauCeti.exists_dense_not_hasEigenvalue_returnDerivative_flowOf_add_of_isCompact`). Since there
are almost no bad parameters for every additive Haar measure, the statement does not depend on a
choice of measure on the parameter space, whose dimension depends on the cover.

The statements concern the closed orbits with period near the least periods of `S`; covers of
these orbits, with periods near multiples of the least periods, and the passage to all closed
orbits of bounded period in a compact window are not treated here. Openness of nondegeneracy is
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
* `TauCeti.exists_ae_not_hasEigenvalue_returnDerivative_flowOf_add_of_isCompact`: for a compact
  set `S` of closed orbits of least period, a finite-dimensional linear family `W` such that for
  almost every small `w`, every closed orbit of `v + W · w` near `S` is nondegenerate.
* `TauCeti.exists_dense_not_hasEigenvalue_returnDerivative_flowOf_add_of_isCompact`: the
  parameters with this property are dense.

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
  [T2Space M] [BoundarylessManifold I M] [IsManifold I ∞ M] {p : M}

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
        (ModelWithCorners.extChartAt_target_mem_nhds_of_isInteriorPoint (k := ∞)
          (by simp) p hx BoundarylessManifold.isInteriorPoint)).comp ((t, φ x), w)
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
      (ModelWithCorners.extChartAt_target_mem_nhds_of_isInteriorPoint (k := ∞)
        (by simp) p hx BoundarylessManifold.isInteriorPoint)).mdifferentiableAt (by simp)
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
  replace h : HasFDerivAt (φ ∘ fun q : ℝ × E ↦ flowOf (V w) q.1 (φ.symm q.2)) L (t, φ x) :=
    (hasMFDerivAt_iff_hasFDerivAt (E := ℝ × E) (E' := E)).1 h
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
    have hφ := ModelWithCorners.extChartAt_target_mem_nhds_of_isInteriorPoint (k := ∞)
      (by simp) p hx BoundarylessManifold.isInteriorPoint
    rwa [mfderivWithin_of_mem_nhds (mem_of_superset hφ (extChartAt_target_subset_range p))] at h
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

/-- **Parametric transversality at a submersive point of the closed-orbit equation.** Let `x` lie
in the chart at `p` on a closed orbit of `V 0` of period `T`. If the derivative of the closed-orbit
equation, read in the chart at `p`, is onto at `((T, φ x), 0)`, there is a neighbourhood `U` of
`(0, T, x)` such that for almost every `w`, every closed orbit of `V w` through a point `y` with
period `t` and `(w, t, y) ∈ U` is nondegenerate. -/
private theorem exists_ae_not_hasEigenvalue_returnDerivative_of_surjective_fderiv
    [MeasurableSpace Λ] [BorelSpace Λ] (μ : Measure Λ) [μ.IsAddHaarMeasure] {T : ℝ} {x : M}
    (hx : x ∈ (extChartAt I p).source) (hdom : (T, x) ∈ flowDomain (V 0))
    (hfx : flowOf (V 0) T x = x)
    (hsurj : Surjective (fderiv ℝ (chartOrbitEquation V p) ((T, extChartAt I p x), 0))) :
    ∃ U ∈ 𝓝 ((0 : Λ), T, x), ∀ᵐ w ∂μ, ∀ t y, (w, t, y) ∈ U →
      (t, y) ∈ flowDomain (V w) → flowOf (V w) t y = y →
      ∀ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g y → mvfderiv I g y (V w y) ≠ 0 →
        ¬(returnDerivative (V w) g t y).HasEigenvalue 1 := by
  set φ := extChartAt I p
  have hf0 : chartOrbitEquation V p ((T, φ x), 0) = 0 := by
    simp only [chartOrbitEquation, φ.left_inv hx, hfx, sub_self, φ]
  -- Local parametric transversality for the closed-orbit equation read in the chart at `p`.
  obtain ⟨Q, hQ, hnull⟩ :=
    exists_mem_nhds_addHaar_setOf_exists_not_surjective_fderiv_comp_inl_eq_zero μ
      (contDiffAt_chartOrbitEquation hV hx hdom (by rwa [hfx])) hsurj hf0 (by simp)
  -- The solutions `(w, t, y)` near `(0, T, x)`, read in the chart, lie in `Q`.
  have hcQ : ContinuousAt (fun z : Λ × ℝ × M ↦ ((z.2.1, φ z.2.2), z.1)) (0, T, x) :=
    (continuousAt_snd.fst.prodMk ((continuousAt_extChartAt' (I := I) hx).comp
      (x := ((0 : Λ), T, x)) continuousAt_snd.snd)).prodMk continuousAt_fst
  refine ⟨{z | z.2.2 ∈ φ.source ∧ ((z.2.1, φ z.2.2), z.1) ∈ Q},
    inter_mem (continuous_snd.snd.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source p).mem_nhds hx)) (hcQ.preimage_mem_nhds hQ), ?_⟩
  rw [ae_iff]
  refine measure_mono_null (fun w hw ↦ ?_) hnull
  simp only [mem_ofPred_eq, not_forall] at hw
  obtain ⟨t, y, ⟨hy, hyQ⟩, hdom', hfy, g, hg, hgv, h1⟩ := hw
  exact ⟨(t, φ y), hyQ,
    by
      simp only [chartOrbitEquation, sub_eq_zero]
      rw [show (extChartAt I p).symm (φ y) = y from φ.left_inv hy]
      exact congrArg φ hfy,
    fun hsurj ↦ h1 (not_hasEigenvalue_returnDerivative_of_surjective_fderiv_chartOrbitEquation
      hV hy hdom' hfy hg hgv hsurj)⟩

/-- **The closed-orbit equation stays submersive nearby.** If the derivative of the closed-orbit
equation, read in the chart at `p`, is onto at `((T, φ x), 0)`, it is onto at `((t, φ y), 0)` for
all `(t, y)` near `(T, x)`, since surjective linear maps onto the finite-dimensional model form an
open set. -/
private theorem eventually_surjective_fderiv_chartOrbitEquation {T : ℝ} {x : M}
    (hx : x ∈ (extChartAt I p).source) (hdom : (T, x) ∈ flowDomain (V 0))
    (hfx : flowOf (V 0) T x ∈ (extChartAt I p).source)
    (hsurj : Surjective (fderiv ℝ (chartOrbitEquation V p) ((T, extChartAt I p x), 0))) :
    ∀ᶠ z in 𝓝 (T, x), z.2 ∈ (extChartAt I p).source ∧
      Surjective (fderiv ℝ (chartOrbitEquation V p) ((z.1, extChartAt I p z.2), 0)) := by
  have hcont : ContinuousAt (fderiv ℝ (chartOrbitEquation V p)) ((T, extChartAt I p x), 0) :=
    ((contDiffAt_chartOrbitEquation hV hx hdom hfx).fderiv_right (m := 0) (by simp)).continuousAt
  have hc : ContinuousAt (fun z : ℝ × M ↦ ((z.1, extChartAt I p z.2), (0 : Λ))) (T, x) :=
    (continuousAt_fst.prodMk ((continuousAt_extChartAt' (I := I) hx).comp
      (x := (T, x)) continuousAt_snd)).prodMk continuousAt_const
  filter_upwards [continuousAt_snd.preimage_mem_nhds ((isOpen_extChartAt_source p).mem_nhds hx),
    (hcont.comp (x := (T, x)) hc).preimage_mem_nhds (isOpen_setOf_surjective.mem_nhds hsurj)]
    with z hz hz'
  exact ⟨hz, hz'⟩

/-- **More parameters keep the closed-orbit equation submersive.** If the family `u ↦ V (L u)`,
for a continuous linear map `L`, has an onto derivative of its closed-orbit equation at
`((t, φ x), 0)`, so does the family `V`: the closed-orbit equation of `u ↦ V (L u)` is that of `V`
composed with `L` in the parameter. -/
private theorem surjective_fderiv_chartOrbitEquation_of_comp {Λ' : Type*}
    [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] (L : Λ' →L[ℝ] Λ) {t : ℝ} {x : M}
    (hx : x ∈ (extChartAt I p).source) (hdom : (t, x) ∈ flowDomain (V 0))
    (hfx : flowOf (V 0) t x ∈ (extChartAt I p).source)
    (hsurj : Surjective (fderiv ℝ (chartOrbitEquation (fun u ↦ V (L u)) p)
      ((t, extChartAt I p x), 0))) :
    Surjective (fderiv ℝ (chartOrbitEquation V p) ((t, extChartAt I p x), 0)) := by
  set G : (ℝ × E) × Λ' →L[ℝ] (ℝ × E) × Λ := (ContinuousLinearMap.id ℝ (ℝ × E)).prodMap L
  have hG : chartOrbitEquation (fun u ↦ V (L u)) p = chartOrbitEquation V p ∘ G := by
    funext z
    simp [chartOrbitEquation, G]
  have hG0 : G ((t, extChartAt I p x), 0) = ((t, extChartAt I p x), 0) := by simp [G]
  have hd : DifferentiableAt ℝ (chartOrbitEquation V p) (G ((t, extChartAt I p x), 0)) := by
    rw [hG0]
    exact (contDiffAt_chartOrbitEquation hV hx hdom hfx).differentiableAt (by simp)
  rw [hG, fderiv_comp _ hd G.differentiableAt, G.fderiv, hG0] at hsurj
  exact Function.Surjective.of_comp (g := G) hsurj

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
        ¬(returnDerivative (V w) g t x).HasEigenvalue 1 :=
  exists_ae_not_hasEigenvalue_returnDerivative_of_surjective_fderiv hV μ
    (mem_extChartAt_source p) hP hp (surjective_fderiv_chartOrbitEquation hV hP hp hD hDrange)

end ChartOrbitEquation

/-- **Generic flow-box perturbations make a closed orbit nondegenerate.** Let `v` be a smooth
vector field on a smooth boundaryless manifold with finite-dimensional model `E`, and let `p` lie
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
    exists_hasMFDerivAt_flowOf_add_range_sup_span_eq_top (hv.of_le (by simp))
      hv.contMDiffOn univ_mem hT₀ hP hmin hN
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

/-- At a closed orbit through `p` of least period `T₀`, the flow-box translation family of
`TauCeti.exists_hasMFDerivAt_flowOf_add_range_sup_span_eq_top` has an onto derivative of its
closed-orbit equation, read in the chart at `p`, at every point `((t, φ x), 0)` with `(t, x)` near
`(T₀, p)`. -/
private theorem exists_eventually_surjective_fderiv_chartOrbitEquation_add
    {v : (x : M) → TangentSpace I x} {T₀ : ℝ}
    (hv : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (hT₀ : 0 < T₀) (hP : (T₀, p) ∈ flowDomain v) (hp : flowOf v T₀ p = p)
    (hmin : ∀ t ∈ Ioo 0 T₀, flowOf v t p ≠ p) {N : Set M} (hN : N ∈ 𝓝 p) :
    ∃ W : (x : M) → E →L[ℝ] TangentSpace I x,
      (∀ w : E, ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, W x w⟩ : TangentBundle I M))) ∧
      (∃ K ⊆ N, IsCompact K ∧ ∀ x ∉ K, W x = 0) ∧
      ∀ᶠ z in 𝓝 (T₀, p), z.2 ∈ (extChartAt I p).source ∧
        Surjective (fderiv ℝ (chartOrbitEquation (fun (w : E) y ↦ v y + W y w) p)
          ((z.1, extChartAt I p z.2), 0)) := by
  obtain ⟨W, hW, hK, -, D, hD, hDrange⟩ :=
    exists_hasMFDerivAt_flowOf_add_range_sup_span_eq_top (hv.of_le (by simp))
      hv.contMDiffOn univ_mem hT₀ hP hmin hN
  refine ⟨W, hW, hK, ?_⟩
  set V : E → (x : M) → TangentSpace I x := fun w y ↦ v y + W y w
  have hVs : ContMDiff (𝓘(ℝ, E).prod I) I.tangent ∞
      (fun z : E × M ↦ (⟨z.2, V z.1 z.2⟩ : TangentBundle I M)) :=
    hv.add_clm_apply_param hW
  have hV0 : V 0 = v := by
    funext y
    simp [V]
  have hpφ : p ∈ (extChartAt I p).source := mem_extChartAt_source p
  exact eventually_surjective_fderiv_chartOrbitEquation hVs hpφ (by rwa [hV0])
    (by rwa [hV0, hp])
    (surjective_fderiv_chartOrbitEquation hVs (by rwa [hV0]) (by rwa [hV0]) hD (by rwa [hV0]))

/-- **A summed family transverse along a compact family of closed orbits.** For a compact set `S`
of closed orbits of least period, there is a linear family `W` of smooth vector fields indexed by
some `Fin n → E`, vanishing outside a compact subset of `N`, such that at every closed orbit
`(T, x)` of `S` the closed-orbit equation of `v + W · w`, read in the chart at some point `p`, has
an onto derivative at `((T, φ x), 0)`. It is the sum of the flow-box translation families at
finitely many closed orbits of `S`. -/
private theorem exists_forall_surjective_fderiv_chartOrbitEquation_add
    {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    {S : Set (ℝ × M)} (hS : IsCompact S)
    (hSv : ∀ z ∈ S, 0 < z.1 ∧ z ∈ flowDomain v ∧ flowOf v z.1 z.2 = z.2 ∧
      ∀ t ∈ Ioo 0 z.1, flowOf v t z.2 ≠ z.2)
    {N : Set M} (hN : N ∈ 𝓝ˢ (Prod.snd '' S)) :
    ∃ (n : ℕ) (W : (x : M) → (Fin n → E) →L[ℝ] TangentSpace I x),
      (∀ w, ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, W x w⟩ : TangentBundle I M))) ∧
      (∃ K ⊆ N, IsCompact K ∧ ∀ x ∉ K, W x = 0) ∧
      ∀ z ∈ S, ∃ p : M, z.2 ∈ (extChartAt I p).source ∧
        Surjective (fderiv ℝ (chartOrbitEquation (fun (w : Fin n → E) y ↦ v y + W y w) p)
          ((z.1, extChartAt I p z.2), 0)) := by
  -- A flow-box translation family at each closed orbit of `S`, with an onto derivative of its
  -- closed-orbit equation near that orbit.
  choose! W₀ hW₀ hK₀ hO₀ using fun z (hz : z ∈ S) ↦
    exists_eventually_surjective_fderiv_chartOrbitEquation_add hv (hSv z hz).1 (hSv z hz).2.1
      (hSv z hz).2.2.1 (hSv z hz).2.2.2
      (mem_nhdsSet_iff_forall.1 hN _ (mem_image_of_mem Prod.snd hz))
  -- Finitely many of these neighbourhoods cover `S`; enumerate their centres as `σ i`.
  obtain ⟨t, htS, hcover⟩ := hS.elim_nhds_subcover _ hO₀
  set n := t.card
  set σ : Fin n → ℝ × M := fun i ↦ t.equivFin.symm i
  have hσS (i : Fin n) : σ i ∈ S := htS _ (t.equivFin.symm i).property
  -- The sum of these families, indexed by `Fin n → E`.
  set W : (x : M) → (Fin n → E) →L[ℝ] TangentSpace I x :=
    fun x ↦ ∑ i, (W₀ (σ i) x).comp (ContinuousLinearMap.proj i)
  have hWapply (x : M) (w : Fin n → E) : W x w = ∑ i, W₀ (σ i) x (w i) := by
    simp [W]
  have hW (w : Fin n → E) : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, W x w⟩ : TangentBundle I M)) := by
    simp_rw [hWapply]
    exact ContMDiff.sum_section fun i _ ↦ hW₀ _ (hσS i) (w i)
  refine ⟨n, W, hW, ?_, fun z hz ↦ ?_⟩
  · choose K hKN hKc hK using fun i ↦ hK₀ _ (hσS i)
    refine ⟨⋃ i, K i, iUnion_subset hKN, isCompact_iUnion hKc, fun x hx ↦ ?_⟩
    simp only [mem_iUnion, not_exists] at hx
    simp [W, hK _ x (hx _)]
  set V : (Fin n → E) → (x : M) → TangentSpace I x := fun w y ↦ v y + W y w
  have hV0 : V 0 = v := by
    funext y
    simp [V]
  obtain ⟨-, hzP, hzp, -⟩ := hSv z hz
  obtain ⟨z', hz't, hzz'⟩ := mem_iUnion₂.1 (hcover hz)
  set i := t.equivFin ⟨z', hz't⟩
  obtain ⟨hzi, hsurj⟩ : z.2 ∈ (extChartAt I (σ i).2).source ∧
      Surjective (fderiv ℝ (chartOrbitEquation (fun (w : E) y ↦ v y + W₀ (σ i) y w) (σ i).2)
        ((z.1, extChartAt I (σ i).2 z.2), 0)) := by
    simpa [σ, i] using hzz'
  -- Restricted to the `i`-th block of parameters, the sum is the `i`-th family.
  have hVi : (fun u : E ↦ V (ContinuousLinearMap.single ℝ (fun _ : Fin n ↦ E) i u)) =
      fun (u : E) y ↦ v y + W₀ (σ i) y u := by
    funext u y
    simp only [V, hWapply]
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]
    simp
  rw [← hVi] at hsurj
  exact ⟨(σ i).2, hzi, surjective_fderiv_chartOrbitEquation_of_comp
    (hv.add_clm_apply_param hW) _ hzi (by rwa [hV0]) (by rwa [hV0, hzp]) hsurj⟩

/-- **Generic flow-box perturbations make a compact family of closed orbits nondegenerate.** Let
`v` be a smooth vector field on a smooth boundaryless manifold with finite-dimensional model `E`,
and let `S` be a compact set of pairs `(T, x)`, each a closed orbit of `v` through `x` of least
period `T > 0`. For every neighbourhood `N` of the points `x` of `S` there is a linear family `W`
of smooth vector fields indexed by some `Fin n → E`, vanishing outside a compact subset of `N`,
and a neighbourhood `U` of `{0} × S` in `(Fin n → E) × ℝ × M`, such that for almost every `w`, for
every additive Haar measure, every closed orbit of `v + W · w` through a point `x` with period `t`
and `(w, t, x) ∈ U` is nondegenerate: `1` is not an eigenvalue of the linearized return map of any
section through `x` transverse to the field. -/
theorem exists_ae_not_hasEigenvalue_returnDerivative_flowOf_add_of_isCompact
    [MeasurableSpace E] [BorelSpace E] {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    {S : Set (ℝ × M)} (hS : IsCompact S)
    (hSv : ∀ z ∈ S, 0 < z.1 ∧ z ∈ flowDomain v ∧ flowOf v z.1 z.2 = z.2 ∧
      ∀ t ∈ Ioo 0 z.1, flowOf v t z.2 ≠ z.2)
    {N : Set M} (hN : N ∈ 𝓝ˢ (Prod.snd '' S)) :
    ∃ (n : ℕ) (W : (x : M) → (Fin n → E) →L[ℝ] TangentSpace I x),
      (∀ w, ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, W x w⟩ : TangentBundle I M))) ∧
      (∃ K ⊆ N, IsCompact K ∧ ∀ x ∉ K, W x = 0) ∧
      ∃ U ∈ 𝓝ˢ ({(0 : Fin n → E)} ×ˢ S), ∀ (μ : Measure (Fin n → E)) [μ.IsAddHaarMeasure],
        ∀ᵐ w ∂μ, ∀ t x, (w, t, x) ∈ U →
          (t, x) ∈ flowDomain (fun y ↦ v y + W y w) → flowOf (fun y ↦ v y + W y w) t x = x →
          ∀ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x → mvfderiv I g x (v x + W x w) ≠ 0 →
            ¬(returnDerivative (fun y ↦ v y + W y w) g t x).HasEigenvalue 1 := by
  obtain ⟨n, W, hW, hWK, hsurj⟩ :=
    exists_forall_surjective_fderiv_chartOrbitEquation_add hv hS hSv hN
  set V : (Fin n → E) → (x : M) → TangentSpace I x := fun w y ↦ v y + W y w
  have hV0 : V 0 = v := by
    funext y
    simp [V]
  -- The local theorem at each closed orbit of `S`, for a reference Haar measure `μ₀`.
  set μ₀ : Measure (Fin n → E) := Measure.addHaar
  have hU (z : ℝ × M) (hz : z ∈ S) : ∃ U ∈ 𝓝 ((0 : Fin n → E), z), ∀ᵐ w ∂μ₀, ∀ t x,
      (w, t, x) ∈ U → (t, x) ∈ flowDomain (V w) → flowOf (V w) t x = x →
      ∀ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x → mvfderiv I g x (V w x) ≠ 0 →
        ¬(returnDerivative (V w) g t x).HasEigenvalue 1 := by
    obtain ⟨-, hzP, hzp, -⟩ := hSv z hz
    obtain ⟨p, hzp', hz⟩ := hsurj z hz
    exact exists_ae_not_hasEigenvalue_returnDerivative_of_surjective_fderiv
      (hv.add_clm_apply_param hW) μ₀ hzp' (V := V) (by rwa [hV0]) (by rwa [hV0]) hz
  choose! U hUn hUae using hU
  -- Finitely many of these neighbourhoods cover `{0} × S`.
  obtain ⟨t, htS, htU⟩ := (isCompact_singleton.prod hS).elim_nhds_subcover_nhdsSet
    (U := fun a ↦ U a.2) fun a ha ↦ by
      obtain ⟨h0, hz⟩ := mem_prod.1 ha
      rw [show a = (0, a.2) from Prod.ext h0 rfl]
      exact hUn _ hz
  refine ⟨n, W, hW, hWK, ⋃ a ∈ t, U a.2, htU, fun μ _ ↦ ?_⟩
  have hae₀ := (eventually_all_finset t).2 fun a ha ↦ hUae _ (htS a ha).2
  -- Every additive Haar measure has the null sets of `μ₀`.
  filter_upwards [(Measure.absolutelyContinuous_isAddHaarMeasure μ μ₀).ae_le hae₀]
    with w hw t x hU' hdom hfx g hg hgv
  obtain ⟨a, ha, hwa⟩ := mem_iUnion₂.1 hU'
  exact hw a ha t x hwa hdom hfx g hg hgv

/-- **Nondegenerating parameters for a compact family are dense.** In the situation of
`TauCeti.exists_ae_not_hasEigenvalue_returnDerivative_flowOf_add_of_isCompact`, the parameters `w`
for which every closed orbit of `v + W · w` through a point `x` with period `t` and
`(w, t, x) ∈ U` is nondegenerate form a dense subset of `Fin n → E`. -/
theorem exists_dense_not_hasEigenvalue_returnDerivative_flowOf_add_of_isCompact
    {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    {S : Set (ℝ × M)} (hS : IsCompact S)
    (hSv : ∀ z ∈ S, 0 < z.1 ∧ z ∈ flowDomain v ∧ flowOf v z.1 z.2 = z.2 ∧
      ∀ t ∈ Ioo 0 z.1, flowOf v t z.2 ≠ z.2)
    {N : Set M} (hN : N ∈ 𝓝ˢ (Prod.snd '' S)) :
    ∃ (n : ℕ) (W : (x : M) → (Fin n → E) →L[ℝ] TangentSpace I x),
      (∀ w, ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, W x w⟩ : TangentBundle I M))) ∧
      (∃ K ⊆ N, IsCompact K ∧ ∀ x ∉ K, W x = 0) ∧
      ∃ U ∈ 𝓝ˢ ({(0 : Fin n → E)} ×ˢ S), Dense {w : Fin n → E | ∀ t x, (w, t, x) ∈ U →
        (t, x) ∈ flowDomain (fun y ↦ v y + W y w) → flowOf (fun y ↦ v y + W y w) t x = x →
        ∀ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x → mvfderiv I g x (v x + W x w) ≠ 0 →
          ¬(returnDerivative (fun y ↦ v y + W y w) g t x).HasEigenvalue 1} := by
  borelize E
  obtain ⟨n, W, hW, hK, U, hU, hae⟩ :=
    exists_ae_not_hasEigenvalue_returnDerivative_flowOf_add_of_isCompact hv hS hSv hN
  exact ⟨n, W, hW, hK, U, hU, Measure.dense_of_ae (hae Measure.addHaar)⟩

end TauCeti
