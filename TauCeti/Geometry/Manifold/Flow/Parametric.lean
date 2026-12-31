/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Return.FixedPoint
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
public import TauCeti.Geometry.Manifold.MFDeriv.Parametric.FixedPoint
public import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Normed.Operator.Surjective
import TauCeti.Dynamics.Flow.PeriodBound
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Manifold.ContMDiff.Defs
import TauCeti.Geometry.Manifold.Flow.Related
import TauCeti.Geometry.Manifold.IntegralCurve.Interval
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.RegularValue.Partial

/-!
# Flows of families of vector fields

Let `v a` be a family of vector fields on a manifold `M`, indexed by the points `a` of a
parameter manifold `N`. Adjoining the trivial equation `a' = 0` turns it into the single
*vertical* vector field `(a, x) ↦ (0, v a x)` on `N × M` (`TauCeti.verticalField J v`), which is
`C^n` when the family is jointly `C^n` (`TauCeti.contMDiff_verticalField`). Its trajectories keep
the parameter fixed and move in `M` along the field of that parameter: the maximal interval of the
vertical field through `(a, x)` is that of `v a` through `x`
(`TauCeti.maximalIntegralCurveInterval_verticalField`, which needs no regularity of the family),
and when `M` is Hausdorff and `v a` is `C¹`,
`flowOf (verticalField J v) t (a, x) = (a, flowOf (v a) t x)` for all `t`
(`TauCeti.flowOf_verticalField`, which needs no regularity in the parameter). So results about one
vector field, applied to the vertical field, become results about the family which are uniform in
the parameter.

A level function `G : N × M → ℝ` cuts out moving sections. At base parameter `a₀` and
endpoint `q`, a nearby trajectory at parameter `a` must solve `G (a, x) = G (a₀, q)`.
The comparison with individual fields uses the slice `curry G a`, that is, `x ↦ G (a, x)`.
For example, `G (a, x) = x - a` moves the target with the parameter. Taking `G = g ∘ Prod.snd`
recovers a fixed section.

The main application is the **continuation of nondegenerate closed orbits**
(`TauCeti.exists_contMDiffAt_closedOrbit_continuation`). Let `M` be a Hausdorff boundaryless
manifold modelled on a finite-dimensional space, `N` a Hausdorff boundaryless manifold modelled on
a Banach space, and `v` a jointly `C^n` family with `1 ≤ n ≤ ∞` (`n : ℕ∞`). Let `p` be a point on a
closed orbit of `v a₀` with return time `T₀` and `v a₀ p ≠ 0`. Suppose the defining function
`G` of the moving section is `C^n` at `(a₀, p)` and that `1` is not an
eigenvalue of the linearized return map. Then for parameters `a` near `a₀` the field `v a` has a
closed orbit through a point `c a` with `G (a, c a) = G (a₀, p)` and return time `τ a`. Both maps
are `C^n` at `a₀` with `c a₀ = p` and `τ a₀ = T₀`. This orbit is again nondegenerate, and it is the
only closed orbit through the section near `(T₀, p)`. The proof applies the hitting time of the
section to the vertical field: its transition map `flowTransition` is a `C^n` family of return
branches of the fields `v a`, and the continuation of nondegenerate fixed points of families of
maps (`TauCeti.IsNondegenerateFixedPt.exists_contMDiffAt_fixedPt_continuation`) continues the
fixed point `p` of the return branch of `v a₀`. The only additional point is that the transition
map of the vertical field restricts to the transition maps of the single fields `v a`, by the
local uniqueness of hitting times
(`TauCeti.eventually_eventuallyEq_snd_flowTransition_verticalField`).

In the Kupka–Smale theorem, continuation is the input to the proof that nondegeneracy of the closed
orbits of bounded period in a compact window is an open condition on the vector field.

## Main definitions

* `TauCeti.verticalField J v`: the vector field `(a, x) ↦ (0, v a x)` on `N × M`.

## Main results

* `TauCeti.contMDiffAt_verticalField`, `TauCeti.contMDiff_verticalField`: the vertical field of a
  `C^n` family is `C^n`.
* `IsMIntegralCurveOn.prodMk_verticalField`, `IsMIntegralCurveOn.fst_eq_of_verticalField`,
  `IsMIntegralCurveOn.snd_of_verticalField`: integral curves of the vertical field are integral
  curves of the fields of the family, paired with a constant parameter.
* `TauCeti.maximalIntegralCurveInterval_verticalField`, `TauCeti.mem_flowDomain_verticalField_iff`,
  `TauCeti.flowOf_verticalField`: the flow of the vertical field is the flow of the fields of the
  family, with the parameter fixed.
* `ContMDiff.apply_param`: the fields of a `C^n` family are `C^n`.
* `ContMDiff.add_clm_apply_param`: a field perturbed by a linear family of fields, indexed by a
  finite-dimensional space, is a `C^n` family.
* `ContMDiff.add_sum_param`: a field plus a finite sum of `C^n` families is a `C^n` family.
* `ContMDiff.add_smul_param`: the fields `v + a • w`, `a ∈ ℝ`, form a `C^n` family.
* `TauCeti.exists_pos_eventually_period_le_of_isCompact_param`: positive return times near a compact
  set where one field does not vanish have a uniform positive lower
  bound for nearby parameters, without completeness of the fields.
* `TauCeti.eventually_mem_flowDomain_param`, `TauCeti.contMDiffAt_flowOf_param`: the flow of a
  `C^n` family is defined on an open set of parameters, times and points, and is `C^n` there.
* `TauCeti.contMDiff_globalFlow_param`: the flow of a `C^n` family of complete fields is jointly
  `C^n` in the parameter, the time and the point.
* `ContMDiff.eventually_surjective_mfderiv_flowOf_param`: surjectivity of the endpoint
  derivative in parameter and time persists near the given interior parameter, time and
  initial point. Both manifolds can have infinite-dimensional Banach models.
* `ContMDiff.surjective_mfderiv_flowOf_param_iff` characterizes this surjectivity for parameters
  in a Banach space using the parameter derivative and the field at the endpoint.
* `TauCeti.hasFDerivAt_extChartAt_flowOf_param` computes the joint parameter and time derivative
  in the chart at the endpoint.
* `TauCeti.eventually_flowOf_ne`: inequality of the totalized flow and the initial point
  persists as the parameter, time and point vary. It implies flow-domain membership.
* `TauCeti.exists_eventually_flowOf_mem_level_and_tendsto`: nearby points flow into a transverse
  section, uniformly in the parameter.
* `TauCeti.eventually_flowOf_ne_self_of_ne_zero`: near a point of nonzero velocity there are no
  short nonzero returns, uniformly in the parameter.
* `TauCeti.eventually_contMDiffAt_curry_and_mvfderiv_apply_ne_zero`: a nonzero derivative along the
  field persists on nearby slices. For real-valued levels this expresses transversality.
* `TauCeti.flowTransition_verticalField` computes a vertical transition at a fixed parameter.
  `TauCeti.contMDiffAt_flowHittingTime_verticalField` and
  `TauCeti.contMDiffAt_flowTransition_verticalField` give joint regularity.
* `TauCeti.eventually_mem_flowDomain_flowHittingTime_verticalField` and
  `TauCeti.tendsto_flowOf_flowHittingTime_verticalField` give nearby domain membership and
  convergence to the base endpoint for any level function.
* At a transverse endpoint, `TauCeti.eventually_eq_flowHittingTime_verticalField_iff` and
  `TauCeti.eventually_flowHittingTime_verticalField` give local uniqueness and landing.
  `TauCeti.eventually_eventuallyEq_flowHittingTime_verticalField` and
  `TauCeti.eventually_eventuallyEq_snd_flowTransition_verticalField` identify the time and
  transition germs with those of the individual fields at nearby hits.
  `TauCeti.eventually_eventuallyEq_snd_flowTransition_verticalField_at_hittingTime` gives the
  transition germ at the chosen time.
* `TauCeti.exists_contMDiffAt_closedOrbit_continuation`: a nondegenerate closed orbit of `v a₀`
  continues to a unique `C^n` family of nondegenerate closed orbits of the fields `v a`.

## References

* J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*, Springer 1982, Chapter 3, §3
  (persistence of hyperbolic closed orbits) and §4 (the Kupka–Smale theorem).
* M. M. Peixoto, *On an approximation theorem of Kupka and Smale*, J. Differential Equations 3
  (1967), 214–227, §2.
-/

public section

noncomputable section

open Function Manifold Set Filter
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H M F H₁ N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H₁] {J : ModelWithCorners ℝ F H₁}
  [TopologicalSpace N] [ChartedSpace H₁ N]

/-! ### The vertical field of a family -/

variable (J) in
/-- The **vertical field** of a family `v` of vector fields on `M` indexed by `N`: the vector
field `(a, x) ↦ (0, v a x)` on `N × M`. Its trajectories keep the parameter `a` fixed and follow
the field `v a` in `M`. -/
def verticalField (v : N → (x : M) → TangentSpace I x) :
    (z : N × M) → TangentSpace (J.prod I) z :=
  fun z ↦ (0, v z.1 z.2)

/-- The vertical field at `(a, x)` is `(0, v a x)`. -/
theorem verticalField_apply (v : N → (x : M) → TangentSpace I x) (z : N × M) :
    verticalField J v z = (0, v z.1 z.2) :=
  (rfl)

/-- The parameter component of the vertical field is `0`. -/
@[simp]
theorem verticalField_fst (v : N → (x : M) → TangentSpace I x) (z : N × M) :
    (verticalField J v z).1 = 0 :=
  (rfl)

/-- The component of the vertical field at `(a, x)` along `M` is `v a x`. -/
@[simp]
theorem verticalField_snd (v : N → (x : M) → TangentSpace I x) (z : N × M) :
    (verticalField J v z).2 = v z.1 z.2 :=
  (rfl)

/-- The vertical field of a family which is `C^n` at `z` is `C^n` at `z`. -/
theorem contMDiffAt_verticalField [IsManifold J 1 N] [IsManifold I 1 M] {n : ℕ∞ω}
    {v : N → (x : M) → TangentSpace I x} {z : N × M}
    (hv : ContMDiffAt (J.prod I) I.tangent n
      (fun z : N × M ↦ (⟨z.2, v z.1 z.2⟩ : TangentBundle I M)) z) :
    ContMDiffAt (J.prod I) (J.prod I).tangent n
      (fun z : N × M ↦ (⟨z, verticalField J v z⟩ : TangentBundle (J.prod I) (N × M))) z := by
  -- The vertical field is the zero section of `TN` paired with `v`, read through
  -- `TangentBundle (J.prod I) (N × M) ≃ TangentBundle J N × TangentBundle I M`.
  have h : (fun z : N × M ↦ (⟨z, verticalField J v z⟩ : TangentBundle (J.prod I) (N × M))) =
      (equivTangentBundleProd J N I M).symm ∘
        fun z ↦ (Bundle.zeroSection F (TangentSpace J) z.1, ⟨z.2, v z.1 z.2⟩) :=
    funext fun _ ↦ rfl
  rw [h]
  exact contMDiff_equivTangentBundleProd_symm.contMDiffAt.comp z
    ((((Bundle.contMDiff_zeroSection ℝ (TangentSpace J (M := N))).comp contMDiff_fst).contMDiffAt
      ).prodMk hv)

/-- **The vertical field of a `C^n` family is `C^n`.** If the family `v` is jointly `C^n` on
`N × M`, the vertical field `(a, x) ↦ (0, v a x)` is a `C^n` vector field on `N × M`. -/
theorem contMDiff_verticalField [IsManifold J 1 N] [IsManifold I 1 M] {n : ℕ∞ω}
    {v : N → (x : M) → TangentSpace I x}
    (hv : ContMDiff (J.prod I) I.tangent n
      (fun z : N × M ↦ (⟨z.2, v z.1 z.2⟩ : TangentBundle I M))) :
    ContMDiff (J.prod I) (J.prod I).tangent n
      (fun z : N × M ↦ (⟨z, verticalField J v z⟩ : TangentBundle (J.prod I) (N × M))) :=
  fun z ↦ contMDiffAt_verticalField (hv z)

/-- Each field `v a` of a jointly `C^n` family of vector fields is a `C^n` vector field. This is
Mathlib's `ContMDiff.curry_right` for the sections `y ↦ (y, v a y)` of the tangent bundle, whose
uncurried form it cannot recover by unification. -/
theorem _root_.ContMDiff.apply_param [IsManifold I 1 M] {n : ℕ∞ω}
    {v : N → (x : M) → TangentSpace I x}
    (hv : ContMDiff (J.prod I) I.tangent n
      (fun z : N × M ↦ (⟨z.2, v z.1 z.2⟩ : TangentBundle I M))) (a : N) :
    CMDiff n (fun y ↦ (⟨y, v a y⟩ : TangentBundle I M)) :=
  ContMDiff.curry_right (f := fun a y ↦ (⟨y, v a y⟩ : TangentBundle I M)) hv

/-- **A field perturbed by a linear family of fields is a smooth family.** If `v` is a `C^n` vector
field and `w ↦ W · w` is a family of `C^n` vector fields depending linearly on `w` in a
finite-dimensional space `Λ`, then the fields `v + W · w` form a jointly `C^n` family indexed by
`Λ`. -/
theorem _root_.ContMDiff.add_clm_apply_param [IsManifold I 1 M] {n : ℕ∞ω} {Λ : Type*}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    {v : (x : M) → TangentSpace I x} {W : (x : M) → Λ →L[ℝ] TangentSpace I x}
    (hv : ContMDiff I I.tangent n (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (hW : ∀ w : Λ, ContMDiff I I.tangent n (fun x ↦ (⟨x, W x w⟩ : TangentBundle I M))) :
    ContMDiff (𝓘(ℝ, Λ).prod I) I.tangent n
      (fun z : Λ × M ↦ (⟨z.2, v z.2 + W z.2 z.1⟩ : TangentBundle I M)) := by
  intro z₀
  rw [Bundle.contMDiffAt_totalSpace_iff]
  refine ⟨contMDiffAt_snd, ?_⟩
  set e := trivializationAt E (TangentSpace I) z₀.2
  set b := Module.finBasis ℝ Λ
  have hv' : ContMDiffAt I 𝓘(ℝ, E) n (fun x ↦ (e ⟨x, v x⟩).2) z₀.2 :=
    (Bundle.contMDiffAt_section_iff z₀.2).1 (hv z₀.2)
  have hW' (i : Fin (Module.finrank ℝ Λ)) :
      ContMDiffAt I 𝓘(ℝ, E) n (fun x ↦ (e ⟨x, W x (b i)⟩).2) z₀.2 :=
    (Bundle.contMDiffAt_section_iff z₀.2).1 (hW (b i) z₀.2)
  have hc (i : Fin (Module.finrank ℝ Λ)) :
      ContMDiffAt (𝓘(ℝ, Λ).prod I) 𝓘(ℝ) n (fun z : Λ × M ↦ b.repr z.1 i) z₀ :=
    (LinearMap.toContinuousLinearMap (b.coord i)).contDiff.contMDiff.contMDiffAt.comp z₀
      contMDiffAt_fst
  -- Read in a trivialization of the tangent bundle, `W · w` is the linear combination of the
  -- fields `W · bᵢ` for the basis `b` of `Λ` with the coordinates of `w`, so the field is
  -- `e v + ∑ i, (b.repr w i) • e (W (b i))`.
  refine ((hv'.comp z₀ contMDiffAt_snd).add (contMDiffAt_finsetSum (t := Finset.univ) fun i _ ↦
    (hc i).smul ((hW' i).comp z₀ contMDiffAt_snd))).congr_of_eventuallyEq ?_
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
    (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' z₀.2))] with z hz
  simp only [Pi.add_apply, Pi.smul_apply', comp_apply]
  rw [← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hz,
    ← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hz, map_add]
  simp_rw [← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hz, ← map_smul, ← map_sum]
  -- It remains to expand `w` in the basis: `W z.2 z.1 = W z.2 (∑ i, b.repr z.1 i • b i)`.
  congr 2
  conv_lhs => rw [← b.sum_repr z.1]

/-- **A field plus a finite sum of smooth families is a smooth family.** If `v` is a `C^n` vector
field and the `w i`, `i ∈ s`, are jointly `C^n` families of vector fields indexed by `N`, then the
fields `v + ∑ i ∈ s, w i a` form a jointly `C^n` family indexed by `N`. -/
theorem _root_.ContMDiff.add_sum_param [IsManifold I 1 M] {n : ℕ∞ω} {ι : Type*} {s : Finset ι}
    {v : (x : M) → TangentSpace I x} {w : ι → N → (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent n (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (hw : ∀ i ∈ s, ContMDiff (J.prod I) I.tangent n
      (fun z : N × M ↦ (⟨z.2, w i z.1 z.2⟩ : TangentBundle I M))) :
    ContMDiff (J.prod I) I.tangent n
      (fun z : N × M ↦ (⟨z.2, v z.2 + ∑ i ∈ s, w i z.1 z.2⟩ : TangentBundle I M)) := by
  intro z₀
  rw [Bundle.contMDiffAt_totalSpace_iff]
  refine ⟨contMDiffAt_snd, ?_⟩
  set e := trivializationAt E (TangentSpace I) z₀.2
  have hv' : ContMDiffAt I 𝓘(ℝ, E) n (fun x ↦ (e ⟨x, v x⟩).2) z₀.2 :=
    (Bundle.contMDiffAt_section_iff z₀.2).1 (hv z₀.2)
  have hw' (i : ι) (hi : i ∈ s) :
      ContMDiffAt (J.prod I) 𝓘(ℝ, E) n (fun z : N × M ↦ (e ⟨z.2, w i z.1 z.2⟩).2) z₀ :=
    (Bundle.contMDiffAt_totalSpace_iff.1 (hw i hi z₀)).2
  -- Read in a trivialization of the tangent bundle, the family is the sum of the readings of its
  -- terms.
  refine ((hv'.comp z₀ contMDiffAt_snd).add (contMDiffAt_finsetSum hw')).congr_of_eventuallyEq ?_
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
    (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' z₀.2))] with z hz
  simp only [Pi.add_apply, comp_apply, ← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hz,
    map_add, map_sum]

/-- **The line of fields through a field in the direction of another is a smooth family.** If `v`
and `w` are `C^n` vector fields, then the fields `v + a • w`, `a ∈ ℝ`, form a jointly `C^n` family
indexed by `ℝ`. -/
theorem _root_.ContMDiff.add_smul_param [IsManifold I 1 M] {n : ℕ∞ω}
    {v w : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent n (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (hw : ContMDiff I I.tangent n (fun x ↦ (⟨x, w x⟩ : TangentBundle I M))) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent n
      (fun z : ℝ × M ↦ (⟨z.2, v z.2 + z.1 • w z.2⟩ : TangentBundle I M)) := by
  simpa only [ContinuousLinearMap.toSpanSingleton_apply] using
    hv.add_clm_apply_param (W := fun x ↦ ContinuousLinearMap.toSpanSingleton ℝ (w x)) fun a ↦ by
      simp only [ContinuousLinearMap.toSpanSingleton_apply]
      exact hw.const_smul_section

/-- The map `x ↦ (a, x)` carries `v a` to the vertical field. -/
theorem mfderiv_prodMk_apply_verticalField (v : N → (x : M) → TangentSpace I x) (a : N)
    (x : M) : mfderiv I (J.prod I) (Prod.mk a) x (v a x) = verticalField J v (a, x) := by
  rw [mfderiv_prod_right]
  -- `inr` sends `v a x` to `(0, v a x)` in `T_a N × T_x M = T_(a, x) (N × M)`.
  rfl

/-- An integral curve of `v a` on a set, paired with the constant parameter `a`, is an integral
curve of the vertical field on that set. -/
theorem _root_.IsMIntegralCurveOn.prodMk_verticalField {v : N → (x : M) → TangentSpace I x}
    {a : N} {γ : ℝ → M} {s : Set ℝ} (hγ : IsMIntegralCurveOn γ (v a) s) :
    IsMIntegralCurveOn (fun t ↦ (a, γ t)) (verticalField J v) s :=
  hγ.map_of_mfderiv_eq (fun _ _ ↦ mdifferentiableAt_const.prodMk mdifferentiableAt_id)
    (fun _ _ ↦ mfderiv_prodMk_apply_verticalField v a _)

/-- Along an integral curve of the vertical field on a preconnected set of times, the
parameter is constant. -/
theorem _root_.IsMIntegralCurveOn.fst_eq_of_verticalField [IsManifold J 1 N]
    {v : N → (x : M) → TangentSpace I x} {γ : ℝ → N × M} {s : Set ℝ}
    (hγ : IsMIntegralCurveOn γ (verticalField J v) s) (hs : IsPreconnected s)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) : (γ t).1 = (γ t₀).1 :=
  hγ.apply_eq_of_mfderiv_apply_eq_zero hs (fun _ _ ↦ mdifferentiableAt_fst)
    (fun _ _ ↦ by
      rw [mfderiv_fst]
      -- The first projection sends `(0, v a x)` to `0`.
      rfl) ht₀ ht

/-- Along an integral curve of the vertical field on a preconnected set of times, the
component in `M` is an integral curve of the field of the (constant) parameter. -/
theorem _root_.IsMIntegralCurveOn.snd_of_verticalField [IsManifold J 1 N]
    {v : N → (x : M) → TangentSpace I x} {γ : ℝ → N × M} {s : Set ℝ}
    (hγ : IsMIntegralCurveOn γ (verticalField J v) s) (hs : IsPreconnected s)
    {t₀ : ℝ} (ht₀ : t₀ ∈ s) : IsMIntegralCurveOn (fun t ↦ (γ t).2) (v (γ t₀).1) s :=
  hγ.map_of_mfderiv_eq (fun _ _ ↦ mdifferentiableAt_snd) fun t ht ↦ by
    rw [mfderiv_snd, ← hγ.fst_eq_of_verticalField hs ht₀ ht]
    -- The second projection sends `(0, v a x)` to `v a x`.
    rfl

/-- **The maximal interval of the vertical field** through `(a, x)` is the maximal interval of
`v a` through `x`. No regularity of the family is needed. -/
@[simp]
theorem maximalIntegralCurveInterval_verticalField [IsManifold J 1 N]
    (v : N → (x : M) → TangentSpace I x) (a : N) (x : M) :
    maximalIntegralCurveInterval (verticalField J v) (a, x) = maximalIntegralCurveInterval (v a) x
    := by
  ext t
  constructor
  · intro h
    obtain ⟨γ, α, β, hγ, hγ0, h0, ht, -⟩ := exists_isMIntegralCurveOn_maximalIntegralCurve_eq h
    have h2 := hγ.snd_of_verticalField isPreconnected_Ioo h0
    simp only [hγ0] at h2
    exact h2.subset_maximalIntegralCurveInterval h0 (by simp [hγ0]) ht
  · exact fun h ↦ (mdifferentiable_const.prodMk mdifferentiable_id
      ).maximalIntegralCurveInterval_subset (mfderiv_prodMk_apply_verticalField v a) x h

/-- **The domain of the flow of the vertical field.** The flow of the vertical field is defined at
`(t, (a, x))` exactly when the flow of `v a` is defined at `(t, x)`. No regularity of the family
is needed. -/
theorem mem_flowDomain_verticalField_iff [IsManifold J 1 N] {v : N → (x : M) → TangentSpace I x}
    {t : ℝ} {a : N} {x : M} :
    (t, (a, x)) ∈ flowDomain (verticalField J v) ↔ (t, x) ∈ flowDomain (v a) := by
  rw [mem_flowDomain, mem_flowDomain, maximalIntegralCurveInterval_verticalField]

/-- **The flow of the vertical field** keeps the parameter fixed and follows the flow of the
field of that parameter: if `M` is Hausdorff and `v a` is `C¹`, then
`flowOf (verticalField J v) t (a, x) = (a, flowOf (v a) t x)` for all `t` and `x`. No regularity
in the parameter is needed. -/
theorem flowOf_verticalField [T2Space M] [IsManifold I 1 M]
    [IsManifold J 1 N] {v : N → (x : M) → TangentSpace I x} {a : N}
    (hv : CMDiff 1 (fun y ↦ (⟨y, v a y⟩ : TangentBundle I M))) (t : ℝ) (x : M) :
    flowOf (verticalField J v) t (a, x) = (a, flowOf (v a) t x) := by
  by_cases h : t ∈ maximalIntegralCurveInterval (v a) x
  · rw [← maximalIntegralCurveInterval_verticalField (J := J)] at h
    obtain ⟨γ, α, β, hγ, hγ0, h0, ht, heq⟩ := exists_isMIntegralCurveOn_maximalIntegralCurve_eq h
    have h1 := hγ.fst_eq_of_verticalField isPreconnected_Ioo h0 ht
    have h2 := hγ.snd_of_verticalField isPreconnected_Ioo h0
    simp only [hγ0] at h1 h2
    rw [flowOf_apply, flowOf_apply, heq,
      h2.eqOn_maximalIntegralCurve (fun _ _ ↦ hv _) h0 (by simp [hγ0]) ht]
    exact Prod.ext h1 rfl
  · -- Outside the maximal intervals, both flows take the junk value at the initial point.
    rw [flowOf_apply, flowOf_apply, maximalIntegralCurve_eq_of_not_mem h,
      maximalIntegralCurve_eq_of_not_mem (by rwa [maximalIntegralCurveInterval_verticalField])]

/-- The derivative of a function of the second coordinate along the vertical field at `(a, x)` is
its derivative along `v a` at `x`. -/
theorem mvfderiv_comp_snd_verticalField {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {v : N → (x : M) → TangentSpace I x} {g : M → F'} {z : N × M} :
    mvfderiv (J.prod I) (g ∘ Prod.snd) z (verticalField J v z) = mvfderiv I g z.2 (v z.1 z.2) := by
  rw [mvfderiv_comp_snd_apply, verticalField_snd]

/-- A nonzero derivative of the slice along the field remains nonzero on nearby slices.
For a real-valued function this means transversality to the level persists. The field
need only be continuous at the base point in the product tangent bundle. -/
theorem eventually_contMDiffAt_curry_and_mvfderiv_apply_ne_zero
    [IsManifold I 1 M] [IsManifold J 1 N] {F' : Type*} [NormedAddCommGroup F']
    [NormedSpace ℝ F'] {v : N → (x : M) → TangentSpace I x} {G : N × M → F'} {a₀ : N} {q : M}
    (hv : ContinuousAt
      (fun z ↦ (⟨z, verticalField J v z⟩ : TangentBundle (J.prod I) (N × M))) (a₀, q))
    (hG : ContMDiffAt (J.prod I) 𝓘(ℝ, F') 1 G (a₀, q))
    (hGv : mvfderiv I (curry G a₀) q (v a₀ q) ≠ 0) :
    ∀ᶠ z in 𝓝 (a₀, q), ContMDiffAt I 𝓘(ℝ, F') 1 (curry G z.1) z.2 ∧
      mvfderiv I (curry G z.1) z.2 (v z.1 z.2) ≠ 0 := by
  rw [mvfderiv_curry_right _ _ (hG.mdifferentiableAt one_ne_zero)] at hGv
  filter_upwards [eventually_contMDiffAt_and_mvfderiv_apply_ne_zero hv hG hGv] with z hz
  refine ⟨ContMDiffAt.curry_right (f := curry G) hz.1, ?_⟩
  rw [mvfderiv_curry_right _ _ (hz.1.mdifferentiableAt one_ne_zero)]
  exact hz.2

/-! ### The flows of the fields of a family -/

section Flow

variable [T2Space M] [BoundarylessManifold I M] [CompleteSpace E] [CompleteSpace F] [T2Space N]
  [BoundarylessManifold J N] [IsManifold I 1 M] [IsManifold J 1 N]
  {v : N → (x : M) → TangentSpace I x} {a₀ : N} {t : ℝ} {x : M}

/-- Positive return times near a compact set are uniformly bounded
away from zero for nearby parameters of a jointly `C¹` family, provided the reference field
vanishes nowhere on the compact set. The fields need not be complete, and the compact set need
not be flow invariant. The bound also holds for the totalized flow. -/
theorem exists_pos_eventually_period_le_of_isCompact_param
    (hv : ContMDiff (J.prod I) I.tangent 1
      (fun z : N × M ↦ (⟨z.2, v z.1 z.2⟩ : TangentBundle I M)))
    {K : Set M} (hK : IsCompact K) (hmove : ∀ x ∈ K, v a₀ x ≠ 0) :
    ∃ ε > 0, ∀ᶠ a in 𝓝 a₀, ∀ᶠ x in 𝓝ˢ K, ∀ T > 0,
      flowOf (v a) T x = x → ε ≤ T := by
  have hV := contMDiff_verticalField hv
  have hmove' : ∀ z ∈ ({a₀} : Set N) ×ˢ K, verticalField J v z ≠ 0 := by
    intro z hz hzero
    have hsnd : v z.1 z.2 = 0 := by
      rw [← verticalField_snd (J := J) v z, hzero]
      rfl
    exact hmove z.2 hz.2 (hz.1 ▸ hsnd)
  obtain ⟨ε, hε, hbound⟩ := exists_pos_eventually_period_le_of_isCompact_of_locally
    (isCompact_singleton.prod hK)
    (P := fun z T ↦ flowOf (verticalField J v) T z = z)
    fun z hz ↦ exists_pos_period_le_nhds_flowOf hV (hmove' z hz)
  rw [isCompact_singleton.nhdsSet_prod_eq hK, nhdsSet_singleton] at hbound
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hbound.curry] with a ha
  filter_upwards [ha] with x hx T hT hfix
  exact hx T hT (by rw [flowOf_verticalField (hv.apply_param a), hfix])

/-- **The flow domain of a family is open.** If the flow of `v a₀` is defined at `(t, x)`,
then for `(a, t', x')` near `(a₀, t, x)` the flow of `v a` is defined at `(t', x')`, provided the
family `v` is jointly `C¹`. -/
theorem eventually_mem_flowDomain_param
    (hv : ContMDiff (J.prod I) I.tangent 1
      (fun z : N × M ↦ (⟨z.2, v z.1 z.2⟩ : TangentBundle I M)))
    (hP : (t, x) ∈ flowDomain (v a₀)) :
    ∀ᶠ y in 𝓝 (a₀, t, x), y.2 ∈ flowDomain (v y.1) := by
  -- Read `(a, t', x')` as the point `(t', (a, x'))` of the flow domain of the vertical field.
  have h := (isOpen_setOf_mem_flowDomain (contMDiff_verticalField hv)
    (τ := fun y : N × ℝ × M ↦ y.2.1) (f := fun y ↦ (y.1, y.2.2)) continuous_snd.fst
    (continuous_fst.prodMk continuous_snd.snd)).mem_nhds (x := (a₀, t, x))
    (mem_flowDomain_verticalField_iff.2 hP)
  filter_upwards [h] with y hy
  exact mem_flowDomain_verticalField_iff.1 hy

/-- **The flow of a family is `C^n` in the parameter, the time and the point.** If the family `v`
is jointly `C^n` with `1 ≤ n` and the flow of `v a₀` is defined at `(t, x)`, then
`(a, t', x') ↦ flowOf (v a) t' x'` is `C^n` at `(a₀, t, x)`. -/
theorem contMDiffAt_flowOf_param {n : ℕ∞} (hn : 1 ≤ n) [IsManifold I n M] [IsManifold J n N]
    (hv : ContMDiff (J.prod I) I.tangent n
      (fun z : N × M ↦ (⟨z.2, v z.1 z.2⟩ : TangentBundle I M)))
    (hP : (t, x) ∈ flowDomain (v a₀)) :
    ContMDiffAt (J.prod (𝓘(ℝ).prod I)) I n (fun y : N × ℝ × M ↦ flowOf (v y.1) y.2.1 y.2.2)
      (a₀, t, x) := by
  have hn1 : ((1 : ℕ∞) : WithTop ℕ∞) ≤ n := by exact_mod_cast hn
  -- The flow of the vertical field at `(t', (a, x'))` is `(a, flowOf (v a) t' x')`.
  refine (contMDiffAt_snd.comp _ (contMDiffAt_flowOf_comp hn (contMDiff_verticalField hv)
    contMDiffAt_snd.fst (contMDiffAt_fst.prodMk contMDiffAt_snd.snd)
    (mem_flowDomain_verticalField_iff.2 hP))).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ ?_)
  simp only [comp_apply, flowOf_verticalField ((hv.apply_param y.1).of_le hn1)]

/-- **The global flow of a family of complete fields is `C^n`** in the parameter, the time and the
point, if the family is jointly `C^n` with `1 ≤ n`. In particular it is jointly continuous. -/
theorem contMDiff_globalFlow_param {n : ℕ∞} (hn : 1 ≤ n) [IsManifold I n M] [IsManifold J n N]
    (hv : ContMDiff (J.prod I) I.tangent n
      (fun z : N × M ↦ (⟨z.2, v z.1 z.2⟩ : TangentBundle I M)))
    (hc : ∀ a, IsCompleteVectorField (v a)) :
    ContMDiff (J.prod (𝓘(ℝ).prod I)) I n (fun y : N × ℝ × M ↦
      globalFlow (v y.1) ((hv.apply_param y.1).of_le (by exact_mod_cast hn)) (hc y.1)
        y.2.1 y.2.2) := by
  intro y
  have h := contMDiffAt_flowOf_param hn hv ((hc y.1).mem_flowDomain y.2.1 y.2.2)
  simpa only [flowOf_eq_globalFlow ((hv.apply_param _).of_le (by exact_mod_cast hn)) (hc _)] using h

omit [T2Space N] [BoundarylessManifold J N] in
/-- For a jointly `C¹` family of fields on a Hausdorff boundaryless Banach manifold,
surjectivity of the endpoint derivative in parameter and time persists as the parameter,
time and initial point vary. The parameter manifold may have boundary and need not be
Hausdorff, provided the base parameter is an interior point. -/
theorem _root_.ContMDiff.eventually_surjective_mfderiv_flowOf_param
    (hv : ContMDiff (J.prod I) I.tangent 1
      (fun z : N × M ↦ (⟨z.2, v z.1 z.2⟩ : TangentBundle I M)))
    (ha₀ : J.IsInteriorPoint a₀) (hP : (t, x) ∈ flowDomain (v a₀))
    (hs : Surjective (mfderiv (J.prod 𝓘(ℝ)) I
      (fun q ↦ flowOf (v q.1) q.2 x) (a₀, t))) :
    ∀ᶠ z in 𝓝 (a₀, t, x), z.2 ∈ flowDomain (v z.1) ∧
      Surjective (mfderiv (J.prod 𝓘(ℝ)) I
        (fun q ↦ flowOf (v q.1) q.2 z.2.2) (z.1, z.2.1)) := by
  -- Restrict the parameter to a Hausdorff open subset of the interior.
  have : T2Space H₁ := J.isClosedEmbedding.toIsEmbedding.t2Space
  obtain ⟨W, haW, hW⟩ := ChartedSpace.exists_opens_mem_t2Space H₁ a₀
  let U : TopologicalSpace.Opens N := ⟨(W : Set N) ∩ J.interior N,
    W.isOpen.inter (J.isOpen_interior one_ne_zero)⟩
  have hU : (U : Set N) = (W : Set N) ∩ J.interior N := TopologicalSpace.Opens.coe_mk
  have ha : a₀ ∈ U := hU.symm.subset ⟨haW, ha₀⟩
  have hUW : (U : Set N) ⊆ W := hU.subset.trans inter_subset_left
  have : T2Space U := (Topology.IsEmbedding.inclusion hUW).t2Space
  have : BoundarylessManifold J U :=
    ⟨fun a ↦ J.isInteriorPoint_iff_isInteriorPoint_val.mpr (hU.subset a.property).2⟩
  let w (a : U) := v a.val
  have hv' : ContMDiff (J.prod I) I.tangent 1
      (fun z : U × M ↦ (⟨z.2, w z.1 z.2⟩ : TangentBundle I M)) :=
    hv.comp (contMDiff_subtypeVal.prodMap contMDiff_id)
  -- Since ι sends (a, s, y) to (a.val, s, y), pulling back the flow and its domain along ι
  -- gives the flow and domain of w by definition.
  let ι : U × ℝ × M → N × ℝ × M := Prod.map Subtype.val id
  have hι : IsLocalDiffeomorph (J.prod (𝓘(ℝ).prod I)) (J.prod (𝓘(ℝ).prod I)) 1 ι :=
    isLocalDiffeomorph_subtype_val.prodMap
      (Diffeomorph.refl (𝓘(ℝ).prod I) (ℝ × M) 1).isLocalDiffeomorph
  have hιa : ι (⟨a₀, ha⟩, t, x) = (a₀, t, x) := by simp [ι]
  have hd : ∀ᶠ z in 𝓝 (a₀, t, x), z.2 ∈ flowDomain (v z.1) := by
    rw [← hιa, ← hι.isLocalHomeomorph.map_nhds_eq, eventually_map]
    exact eventually_mem_flowDomain_param (v := w) (a₀ := ⟨a₀, ha⟩) hv' hP
  have hφ : ContMDiffAt (J.prod (𝓘(ℝ).prod I)) I 1
      (fun z : N × ℝ × M ↦ flowOf (v z.1) z.2.1 z.2.2) (a₀, t, x) := by
    rw [← hιa, ← (hι (⟨a₀, ha⟩, t, x)).contMDiffAt_comp_iff le_rfl]
    exact contMDiffAt_flowOf_param le_rfl (v := w) (a₀ := ⟨a₀, ha⟩) hv' hP
  have h := hφ.comp ((a₀, t), x) contMDiff_prod_assoc.contMDiffAt
  -- Adjoining the initial point converts partial surjectivity into regularity.
  have hreg := (isRegularPoint_prodMk_snd_iff (h.mdifferentiableAt one_ne_zero)).2 hs
  have ho := hreg.eventually_isRegularPoint_of_completeSpace (h.prodMk contMDiffAt_snd) le_rfl
  -- The inverse product associator groups the parameter and time for the partial derivative.
  have hc : ContinuousAt (fun z : N × ℝ × M ↦ ((z.1, z.2.1), z.2.2)) (a₀, t, x) :=
    (Homeomorph.prodAssoc N ℝ M).symm.continuous.continuousAt
  filter_upwards [hd, hc.eventually ho, hc.eventually (h.eventually_mdifferentiableAt one_ne_zero)]
    with z hz hzreg hf
  exact ⟨hz, (isRegularPoint_prodMk_snd_iff hf).1 hzreg⟩

/-- **Joint parameter and time derivative of the flow.** If the field at parameter `a`
carries `p` to `x` at time `T₀`, read the flow starting at `p` in the extended chart at `x`.
Its derivative in the direction `(w, s)` is `D w + s • V a x`, where `D` is the derivative
with respect to the parameter at fixed time. -/
theorem hasFDerivAt_extChartAt_flowOf_param {Λ : Type*} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] [CompleteSpace Λ] {V : Λ → (y : M) → TangentSpace I y}
    {a : Λ} {T₀ : ℝ} {p : M}
    (hV : ContMDiff (𝓘(ℝ, Λ).prod I) I.tangent 1
      (fun z : Λ × M ↦ (⟨z.2, V z.1 z.2⟩ : TangentBundle I M)))
    (hP : (T₀, p) ∈ flowDomain (V a)) (hx : flowOf (V a) T₀ p = x) {D : Λ →L[ℝ] E}
    (hD : HasMFDerivAt 𝓘(ℝ, Λ) I (fun w ↦ flowOf (V w) T₀ p) a D) :
    HasFDerivAt (fun q : Λ × ℝ ↦ extChartAt I x (flowOf (V q.1) q.2 p))
      (D.coprod (ContinuousLinearMap.toSpanSingleton ℝ (V a x))) (a, T₀) := by
  set Ψ : Λ × ℝ → E := fun q ↦ extChartAt I x (flowOf (V q.1) q.2 p)
  have hΨ : DifferentiableAt ℝ Ψ (a, T₀) := by
    have hin : ContMDiffAt 𝓘(ℝ, Λ × ℝ) (𝓘(ℝ, Λ).prod (𝓘(ℝ).prod I)) 1
        (fun q : Λ × ℝ ↦ (q.1, q.2, p)) (a, T₀) :=
      contDiff_fst.contMDiff.contMDiffAt.prodMk
        (contDiff_snd.contMDiff.contMDiffAt.prodMk contMDiffAt_const)
    have hfl := contMDiffAt_flowOf_param (n := 1) le_rfl hV hP
    have hfl' := hfl.comp (a, T₀) hin
    have h := (contMDiffAt_extChartAt (x := x)).comp_of_eq hfl' hx
    rw [contMDiffAt_iff_contDiffAt] at h
    exact h.differentiableAt (by simp)
  have hΨw : HasFDerivAt (fun w ↦ Ψ (w, T₀)) D a :=
    hD.hasFDerivAt_extChartAt_comp_of_eq hx
  have hΨt : HasFDerivAt (fun t ↦ Ψ (a, t)) (ContinuousLinearMap.toSpanSingleton ℝ (V a x)) T₀ := by
    subst x
    exact (isMIntegralCurveAt_flowOf (hV.apply_param a) hP).hasMFDerivAt
      |>.hasFDerivAt_extChartAt_comp_of_eq rfl
  rw [← hΨw.fderiv, ← hΨt.fderiv, fderiv_slice_left hΨ, fderiv_slice_right hΨ,
    ContinuousLinearMap.coprod_comp_inl_inr]
  exact hΨ.hasFDerivAt

/-- If `x` does not return to itself at time `t` under the flow of `v a₀`, then by continuity of
the flow, nearby points do not return to themselves at nearby times under nearby fields.
Here non-return means inequality for the totalized flow, which implies domain membership
since outside the domain the totalized flow fixes the initial point. -/
theorem eventually_flowOf_ne
    (hv : ContMDiff (J.prod I) I.tangent 1
      (fun z : N × M ↦ (⟨z.2, v z.1 z.2⟩ : TangentBundle I M)))
    (hper : flowOf (v a₀) t x ≠ x) :
    ∀ᶠ z : N × (ℝ × M) in 𝓝 (a₀, (t, x)), flowOf (v z.1) z.2.1 z.2.2 ≠ z.2.2 := by
  have hD : (t, x) ∈ flowDomain (v a₀) := by
    by_contra h
    exact hper (flowOf_of_notMem h)
  exact ((contMDiffAt_flowOf_param le_rfl hv hD).continuousAt.ne_iff_eventually_ne
    continuous_snd.snd.continuousAt).mp hper

/-- **No short returns near a point of nonzero velocity.** Let `v` be a jointly `C¹` family of
vector fields with `v a₀ x ≠ 0`. For `(a, t, x')` close to `(a₀, 0, x)` with `t ≠ 0`,
the point `x'` does not return to itself at time `t` under the flow of `v a`. -/
theorem eventually_flowOf_ne_self_of_ne_zero
    (hv : ContMDiff (J.prod I) I.tangent 1
      (fun z : N × M ↦ (⟨z.2, v z.1 z.2⟩ : TangentBundle I M)))
    (hx : v a₀ x ≠ 0) :
    ∀ᶠ z : N × (ℝ × M) in 𝓝 (a₀, ((0 : ℝ), x)), z.2.1 ≠ 0 →
      flowOf (v z.1) z.2.1 z.2.2 ≠ z.2.2 := by
  have hmove : verticalField J v (a₀, x) ≠ 0 := by
    intro h
    apply hx
    rw [← verticalField_snd (J := J) v (a₀, x), h]
    rfl
  obtain ⟨ε, hε, U, hU, hbound⟩ :=
    exists_pos_period_le_nhds_flowOf (contMDiff_verticalField hv) hmove
  filter_upwards [eventually_mem_flowDomain_param hv (mem_flowDomain_zero ((hv.apply_param a₀) x)),
    ((continuous_fst.prodMk continuous_snd.snd).tendsto _).eventually hU,
    (continuous_snd.fst.tendsto _).eventually (Ioo_mem_nhds (neg_neg_of_pos hε) hε)]
    with ⟨a, t, y⟩ hz hy ht hn hper
  have h (s : ℝ) (hs : 0 < s) (hfix : flowOf (v a) s y = y) : ε ≤ s :=
    hbound (a, y) hy s hs (by rw [flowOf_verticalField (hv.apply_param a), hfix])
  rcases hn.lt_or_gt with hneg | hpos
  · have hret := flowOf_neg_flowOf (hv.apply_param a) hz
    rw [hper] at hret
    exact (neg_lt.mp ht.1).not_ge (h (-t) (neg_pos.mpr hneg) hret)
  exact ht.2.not_ge (h t hpos hper)

end Flow

/-! ### The derivative in parameter and time -/

section ParameterTime

variable [T2Space M] [BoundarylessManifold I M] [IsManifold I 1 M] {p : M}
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  {V : Λ → (x : M) → TangentSpace I x} {a : Λ} {t : ℝ}
variable (hV : ContMDiff (𝓘(ℝ, Λ).prod I) I.tangent 1
    (fun z : Λ × M ↦ (⟨z.2, V z.1 z.2⟩ : TangentBundle I M)))
include hV

/-- For a fixed initial point in the flow domain, the time map is jointly differentiable
in parameter and time. -/
theorem _root_.ContMDiff.mdifferentiableAt_flowOf_param_time [CompleteSpace Λ] [CompleteSpace E]
    (hP : (t, p) ∈ flowDomain (V a)) :
    MDifferentiableAt (𝓘(ℝ, Λ).prod 𝓘(ℝ)) I (fun q ↦ flowOf (V q.1) q.2 p) (a, t) :=
  ((contMDiffAt_flowOf_param le_rfl hV hP).comp (a, t)
    (contMDiffAt_fst.prodMk (contMDiffAt_snd.prodMk contMDiffAt_const))).mdifferentiableAt
    one_ne_zero

/-- The derivative in parameter and time is onto precisely when the parameter derivative
and the field together span the tangent space at the endpoint. -/
theorem _root_.ContMDiff.surjective_mfderiv_flowOf_param_iff [CompleteSpace Λ] [CompleteSpace E]
    (hP : (t, p) ∈ flowDomain (V a))
    {D : Λ →L[ℝ] TangentSpace I (flowOf (V a) t p)}
    (hD : HasMFDerivAt 𝓘(ℝ, Λ) I (fun w ↦ flowOf (V w) t p) a D) :
    Surjective (mfderiv (𝓘(ℝ, Λ).prod 𝓘(ℝ)) I
      (fun q ↦ flowOf (V q.1) q.2 p) (a, t)) ↔
    LinearMap.range (D : Λ →ₗ[ℝ] TangentSpace I (flowOf (V a) t p)) ⊔
      (ℝ ∙ V a (flowOf (V a) t p)) = ⊤ := by
  have hf := (hV.mdifferentiableAt_flowOf_param_time hP).hasMFDerivAt
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hf ⊢
  have h := hasFDerivAt_extChartAt_flowOf_param hV hP rfl hD
  have heq := h.unique (hf.hasFDerivAt_extChartAt_comp_of_eq rfl)
  -- In the extended chart the endpoint tangent space is the model space `E`.
  have hs := ContinuousLinearMap.surjective_coprod_toSpanSingleton_iff (F := E)
    D (V a (flowOf (V a) t p))
  rw [heq] at hs
  exact hs

/-- If the endpoint derivative in parameter and time is onto at `(b, t)` after reparametrizing
by a map `L` differentiable at `b`, the original derivative is onto at `(L b, t)`. -/
theorem _root_.ContMDiff.surjective_mfderiv_flowOf_param_of_comp [CompleteSpace Λ] [CompleteSpace E]
    {Λ' : Type*} [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] {L : Λ' → Λ} {b : Λ'}
    (hL : DifferentiableAt ℝ L b)
    (hP : (t, p) ∈ flowDomain (V (L b)))
    (hs : Surjective (mfderiv (𝓘(ℝ, Λ').prod 𝓘(ℝ)) I
      (fun q ↦ flowOf (V (L q.1)) q.2 p) (b, t))) :
    Surjective (mfderiv (𝓘(ℝ, Λ).prod 𝓘(ℝ)) I
      (fun q ↦ flowOf (V q.1) q.2 p) (L b, t)) := by
  let F : Λ × ℝ → M := fun q ↦ flowOf (V q.1) q.2 p
  let G : Λ' × ℝ → Λ × ℝ := fun q ↦ (L q.1, q.2)
  have hG : MDifferentiableAt (𝓘(ℝ, Λ').prod 𝓘(ℝ)) (𝓘(ℝ, Λ).prod 𝓘(ℝ)) G (b, t) :=
    (hL.mdifferentiableAt.comp (b, t) mdifferentiableAt_fst).prodMk mdifferentiableAt_snd
  have hF : MDifferentiableAt (𝓘(ℝ, Λ).prod 𝓘(ℝ)) I F (G (b, t)) :=
    hV.mdifferentiableAt_flowOf_param_time hP
  have hr : IsRegularPoint (𝓘(ℝ, Λ').prod 𝓘(ℝ)) I (F ∘ G) (b, t) :=
    isRegularPoint_iff.2 hs
  exact isRegularPoint_iff.1 (hr.of_comp hF hG)

end ParameterTime

/-! ### Hitting times and transitions for families -/

section Continuation

variable [T2Space M] [BoundarylessManifold I M] [CompleteSpace F] [T2Space N]
  [BoundarylessManifold J N] {v : N → (x : M) → TangentSpace I x} {G : N × M → ℝ} {a₀ : N} {T₀ : ℝ}
  {p : M}

section VerticalTransition

variable [CompleteSpace E] [IsManifold I 1 M] [IsManifold J 1 N]

/-- At a parameter where the field is `C¹`, the vertical transition keeps that parameter
and follows its field for the chosen time. No joint regularity is required. -/
theorem flowTransition_verticalField {a : N}
    (ha : CMDiff 1 (fun y ↦ (⟨y, v a y⟩ : TangentBundle I M))) (x : M) :
    flowTransition (verticalField J v) G T₀ (a₀, p) (a, x) =
      (a, flowOf (v a)
        (flowHittingTime (verticalField J v) G T₀ (a₀, p) (a, x)) x) := by
  rw [flowTransition_apply, flowOf_verticalField ha]

section Smooth

variable {n : ℕ∞} [IsManifold I n M] [IsManifold J n N] (hn : 1 ≤ n)
  (hv : ContMDiff (J.prod I) I.tangent n
    (fun z : N × M ↦ (⟨z.2, v z.1 z.2⟩ : TangentBundle I M)))
  (hP : (T₀, p) ∈ flowDomain (v a₀))
  (hg : ContMDiffAt (J.prod I) 𝓘(ℝ) n G (a₀, flowOf (v a₀) T₀ p))

include hn hv hg

/-- The chosen time is jointly `C^n` in the parameter and initial point. Outside the
transverse hitting hypotheses it is constant. -/
theorem contMDiffAt_flowHittingTime_verticalField :
    ContMDiffAt (J.prod I) 𝓘(ℝ) n
      (flowHittingTime (verticalField J v) G T₀ (a₀, p)) (a₀, p) := by
  have hn1 : (1 : ℕ∞ω) ≤ n := by exact_mod_cast hn
  exact contMDiffAt_flowHittingTime hn (contMDiff_verticalField hv)
    (by rwa [flowOf_verticalField ((hv.apply_param a₀).of_le hn1)])

include hP in
/-- The vertical transition is jointly `C^n` at the base point when the flow is defined
and the level function is `C^n` at the endpoint, even in the constant-time case. -/
theorem contMDiffAt_flowTransition_verticalField :
    ContMDiffAt (J.prod I) (J.prod I) n
      (flowTransition (verticalField J v) G T₀ (a₀, p)) (a₀, p) := by
  have hn1 : (1 : ℕ∞ω) ≤ n := by exact_mod_cast hn
  exact contMDiffAt_flowTransition hn (contMDiff_verticalField hv)
    (mem_flowDomain_verticalField_iff.2 hP)
    (by rwa [flowOf_verticalField ((hv.apply_param a₀).of_le hn1)])

end Smooth

variable (hv : ContMDiff (J.prod I) I.tangent 1
    (fun z : N × M ↦ (⟨z.2, v z.1 z.2⟩ : TangentBundle I M)))
  (hP : (T₀, p) ∈ flowDomain (v a₀))
  (hg : ContMDiffAt (J.prod I) 𝓘(ℝ) 1 G (a₀, flowOf (v a₀) T₀ p))
  (hgv : mvfderiv I (curry G a₀) (flowOf (v a₀) T₀ p) (v a₀ (flowOf (v a₀) T₀ p)) ≠ 0)

include hv hP

/-- Nearby flows are defined at the chosen time, whether or not the level is transverse. -/
theorem eventually_mem_flowDomain_flowHittingTime_verticalField :
    ∀ᶠ z in 𝓝 (a₀, p),
      (flowHittingTime (verticalField J v) G T₀ (a₀, p) z, z.2) ∈
        flowDomain (v z.1) := by
  filter_upwards [eventually_mem_flowDomain_flowHittingTime (g := G)
    (contMDiff_verticalField hv) (mem_flowDomain_verticalField_iff.2 hP)] with z hz
  exact mem_flowDomain_verticalField_iff.1 hz

/-- The endpoint at the chosen time tends to the base endpoint even for an arbitrary level. -/
theorem tendsto_flowOf_flowHittingTime_verticalField :
    Tendsto (fun z : N × M ↦ flowOf (v z.1)
      (flowHittingTime (verticalField J v) G T₀ (a₀, p) z) z.2)
      (𝓝 (a₀, p)) (𝓝 (flowOf (v a₀) T₀ p)) := by
  have h := (continuousAt_flowTransition (g := G) (contMDiff_verticalField hv)
    (mem_flowDomain_verticalField_iff.2 hP)).tendsto
  rw [flowTransition_self, flowOf_verticalField (hv.apply_param a₀)] at h
  refine h.snd_nhds.congr fun ⟨a, x⟩ ↦ ?_
  rw [flowTransition_verticalField (hv.apply_param a)]

include hg hgv

/-- Near the base time, parameter and initial point, reaching the level through the base
endpoint is equivalent to using the hitting time of the vertical field. -/
theorem eventually_eq_flowHittingTime_verticalField_iff :
    ∀ᶠ y in 𝓝 (T₀, a₀, p), G (y.2.1, flowOf (v y.2.1) y.1 y.2.2) = G (a₀, flowOf (v a₀) T₀ p) ↔
      y.1 = flowHittingTime (verticalField J v) G T₀ (a₀, p) y.2 := by
  have ha := hv.apply_param a₀
  have huniq := eventually_eq_flowHittingTime_iff (g := G)
    (contMDiff_verticalField hv) (mem_flowDomain_verticalField_iff.2 hP)
    (by rwa [flowOf_verticalField ha])
    (by
      rw [flowOf_verticalField ha]
      rwa [mvfderiv_curry_right _ _ (hg.mdifferentiableAt one_ne_zero)] at hgv)
  filter_upwards [huniq] with ⟨t, a, x⟩ h
  rw [flowOf_verticalField (hv.apply_param a), flowOf_verticalField ha] at h
  exact h

/-- At the hitting time of the vertical field, nearby trajectories are defined and reach
the level through the base endpoint. -/
theorem eventually_flowHittingTime_verticalField :
    ∀ᶠ z in 𝓝 (a₀, p),
      let t := flowHittingTime (verticalField J v) G T₀ (a₀, p) z
      (t, z.2) ∈ flowDomain (v z.1) ∧
        G (z.1, flowOf (v z.1) t z.2) = G (a₀, flowOf (v a₀) T₀ p) := by
  have hτ := tendsto_flowHittingTime_prodMk (v := verticalField J v)
    (g := G) (T := T₀) (p := (a₀, p))
  filter_upwards [eventually_mem_flowDomain_flowHittingTime_verticalField (G := G) hv hP,
    hτ.eventually (eventually_eq_flowHittingTime_verticalField_iff hv hP hg hgv)] with z hz h
  exact ⟨hz, h.2 rfl⟩

/-- At each nearby hit, the vertical hitting time with parameter fixed agrees locally
with the hitting time of the individual field based at this hit. -/
theorem eventually_eventuallyEq_flowHittingTime_verticalField :
    ∀ᶠ y in 𝓝 (T₀, a₀, p), G (y.2.1, flowOf (v y.2.1) y.1 y.2.2) = G (a₀, flowOf (v a₀) T₀ p) →
      (fun x ↦ flowHittingTime (verticalField J v) G T₀ (a₀, p) (y.2.1, x))
        =ᶠ[𝓝 y.2.2] flowHittingTime (v y.2.1) (curry G y.2.1) y.1 y.2.2 := by
  set q₀ := flowOf (v a₀) T₀ p
  have hV := contMDiff_verticalField hv
  have hT : (T₀, (a₀, p)) ∈ flowDomain (verticalField J v) :=
    mem_flowDomain_verticalField_iff.2 hP
  have hflow : flowOf (verticalField J v) T₀ (a₀, p) = (a₀, q₀) :=
    flowOf_verticalField (hv.apply_param a₀) T₀ p
  have hgnear :=
    eventually_contMDiffAt_curry_and_mvfderiv_apply_ne_zero hV.continuous.continuousAt hg hgv
  have hflowNear : Tendsto (fun y : ℝ × N × M ↦ flowOf (verticalField J v) y.1 y.2)
      (𝓝 (T₀, (a₀, p))) (𝓝 (a₀, q₀)) := by
    rw [← hflow]
    exact (contMDiffAt_flowOf_comp le_rfl hV contMDiffAt_fst contMDiffAt_snd hT).continuousAt
  filter_upwards [(eventually_eq_flowHittingTime_verticalField_iff hv hP hg hgv).eventually_nhds,
    (isOpen_flowDomain hV).mem_nhds hT, hflowNear.eventually hgnear]
    with ⟨t, a, q⟩ huniq hdom hgq hlevel
  dsimp only at hdom hgq hlevel ⊢
  rw [mem_flowDomain_verticalField_iff] at hdom
  rw [flowOf_verticalField (hv.apply_param a)] at hgq
  -- Near `q`, the hitting time of the section along `v a` is the hitting time of the vertical
  -- field by local uniqueness, since it is continuous at `q` with value `t`.
  have hlev := eventually_flowHittingTime (hv.apply_param a) hdom hgq.1 hgq.2
  have hτ : Tendsto (fun x ↦ (flowHittingTime (v a) (curry G a) t q x, a, x))
      (𝓝 q) (𝓝 (t, a, q)) := by
    simpa only [flowHittingTime_self, id_eq] using
      ((continuousAt_flowHittingTime (v := v a) (g := curry G a) (T := t) (p := q)).prodMk
        ((continuousAt_const (y := a)).prodMk continuousAt_id)).tendsto
  filter_upwards [hlev, hτ.eventually huniq] with x hx h
  exact (h.1 (hx.2.trans hlevel)).symm

/-- At any nearby hit, the vertical transition with parameter fixed agrees locally with
the transition of the individual field based at this hit. -/
theorem eventually_eventuallyEq_snd_flowTransition_verticalField :
    ∀ᶠ y in 𝓝 (T₀, a₀, p), G (y.2.1, flowOf (v y.2.1) y.1 y.2.2) = G (a₀, flowOf (v a₀) T₀ p) →
      (fun x ↦ (flowTransition (verticalField J v) G T₀ (a₀, p) (y.2.1, x)).2)
        =ᶠ[𝓝 y.2.2] flowTransition (v y.2.1) (curry G y.2.1) y.1 y.2.2 := by
  filter_upwards [eventually_eventuallyEq_flowHittingTime_verticalField hv hP hg hgv]
    with ⟨t, a, q⟩ h hlevel
  filter_upwards [h hlevel] with x hx
  rw [flowTransition_verticalField (hv.apply_param a), flowTransition_apply, hx]

/-- At the chosen hitting time of each nearby initial condition, the vertical transition
with parameter fixed has the same germ as the transition of the individual field. -/
theorem eventually_eventuallyEq_snd_flowTransition_verticalField_at_hittingTime :
    ∀ᶠ z in 𝓝 (a₀, p),
      (fun x ↦ (flowTransition (verticalField J v) G T₀ (a₀, p) (z.1, x)).2)
        =ᶠ[𝓝 z.2] flowTransition (v z.1) (curry G z.1)
          (flowHittingTime (verticalField J v) G T₀ (a₀, p) z) z.2 := by
  have hτ := tendsto_flowHittingTime_prodMk (v := verticalField J v)
    (g := G) (T := T₀) (p := (a₀, p))
  filter_upwards [eventually_flowHittingTime_verticalField hv hP hg hgv,
    hτ.eventually (eventually_eventuallyEq_snd_flowTransition_verticalField hv hP hg hgv)]
    with z hz h
  exact h hz.2

end VerticalTransition

/-- **Flowing into a transverse section, uniformly in the parameter.** Let `v` be a jointly `C¹`
family of vector fields, and let `G` be `C¹` at `(a₀, p)` with transverse slice `curry G a₀`.
The level `{y | G (a, y) = G (a₀, p)}` moves with `a`. At `a₀` this level
is a local section through `p` transverse to `v a₀`. Then each `x` near `p` reaches the section
under the flow of each `v a` with `a` near `a₀`, at a time `σ (a, x)`, and the point reached tends
to `p` as `(a, x)` tends to `(a₀, p)`. -/
theorem exists_eventually_flowOf_mem_level_and_tendsto [CompleteSpace E]
    [IsManifold I 1 M] [IsManifold J 1 N]
    (hv : ContMDiff (J.prod I) I.tangent 1
      (fun z : N × M ↦ (⟨z.2, v z.1 z.2⟩ : TangentBundle I M)))
    (hg : ContMDiffAt (J.prod I) 𝓘(ℝ) 1 G (a₀, p)) (hgv : mvfderiv I (curry G a₀) p (v a₀ p) ≠ 0) :
    ∃ σ : N × M → ℝ, (∀ᶠ z in 𝓝 (a₀, p), (σ z, z.2) ∈ flowDomain (v z.1) ∧
      G (z.1, flowOf (v z.1) (σ z) z.2) = G (a₀, p)) ∧
      Tendsto (fun z : N × M ↦ flowOf (v z.1) (σ z) z.2) (𝓝 (a₀, p)) (𝓝 p) := by
  have h0 := mem_flowDomain_zero ((hv.apply_param a₀) p)
  have hlev := eventually_flowHittingTime_verticalField (G := G) hv h0
    (by rwa [flowOf_zero]) (by rwa [flowOf_zero])
  have hlim := tendsto_flowOf_flowHittingTime_verticalField (G := G) hv h0
  rw [flowOf_zero] at hlev hlim
  exact ⟨flowHittingTime (verticalField J v) G 0 (a₀, p), hlev, hlim⟩

/-! ### Continuation of nondegenerate closed orbits -/

/-- The joint transition data used for fixed-point continuation. The time and endpoint vary
smoothly, the individual transition germs agree at nearby hits, and the hitting equation
recognizes the chosen time. -/
private theorem exists_transitionData [CompleteSpace E] [IsManifold I 1 M]
    {n : ℕ∞} [IsManifold I n M] [IsManifold J n N] (hn : 1 ≤ n)
    (hv : ContMDiff (J.prod I) I.tangent n
      (fun z : N × M ↦ (⟨z.2, v z.1 z.2⟩ : TangentBundle I M)))
    (hP : (T₀, p) ∈ flowDomain (v a₀))
    (hg : ContMDiffAt (J.prod I) 𝓘(ℝ) n G (a₀, flowOf (v a₀) T₀ p))
    (hgv : mvfderiv I (curry G a₀) (flowOf (v a₀) T₀ p) (v a₀ (flowOf (v a₀) T₀ p)) ≠ 0) :
    ∃ (σ : N × M → ℝ) (f : N → M → M), σ (a₀, p) = T₀ ∧
      ContMDiffAt (J.prod I) 𝓘(ℝ) n σ (a₀, p) ∧ ContMDiffAt (J.prod I) I n (uncurry f) (a₀, p) ∧
      (∀ a x, f a x = flowOf (v a) (σ (a, x)) x) ∧
      (∀ᶠ z in 𝓝 (a₀, p), (σ z, z.2) ∈ flowDomain (v z.1) ∧
        G (z.1, f z.1 z.2) = G (a₀, flowOf (v a₀) T₀ p) ∧
        f z.1 =ᶠ[𝓝 z.2] flowTransition (v z.1) (curry G z.1) (σ z) z.2) ∧
      ∀ᶠ y in 𝓝 (a₀, T₀, p), G (y.1, flowOf (v y.1) y.2.1 y.2.2) = G (a₀, flowOf (v a₀) T₀ p) ↔
        y.2.1 = σ (y.1, y.2.2) := by
  have hn1 : (1 : ℕ∞ω) ≤ n := by exact_mod_cast hn
  have : IsManifold J 1 N := .of_le hn1
  have hva (a : N) := (hv.apply_param a).of_le hn1
  let σ := flowHittingTime (verticalField J v) G T₀ (a₀, p)
  let f := curry (Prod.snd ∘ flowTransition (verticalField J v) G T₀ (a₀, p))
  have hf (a : N) (x : M) : f a x = flowOf (v a) (σ (a, x)) x :=
    congrArg Prod.snd (flowTransition_verticalField (hva a) x)
  refine ⟨σ, f, flowHittingTime_self .., contMDiffAt_flowHittingTime_verticalField hn hv hg,
    contMDiffAt_snd.comp _ (contMDiffAt_flowTransition_verticalField hn hv hP hg), hf, ?_, ?_⟩
  · filter_upwards [eventually_flowHittingTime_verticalField (hv.of_le hn1) hP (hg.of_le hn1) hgv,
      eventually_eventuallyEq_snd_flowTransition_verticalField_at_hittingTime
        (hv.of_le hn1) hP (hg.of_le hn1) hgv] with z hz hagree
    exact ⟨hz.1, by rw [hf]; exact hz.2, hagree⟩
  · have hmap : Tendsto (fun y : N × ℝ × M ↦ (y.2.1, (y.1, y.2.2))) (𝓝 (a₀, T₀, p))
        (𝓝 (T₀, a₀, p)) :=
      (continuous_snd.fst.prodMk (continuous_fst.prodMk continuous_snd.snd)).tendsto _
    exact hmap.eventually
      (eventually_eq_flowHittingTime_verticalField_iff (hv.of_le hn1) hP (hg.of_le hn1) hgv)

/-- **Continuation of nondegenerate closed orbits.** Let `M` be a Hausdorff boundaryless manifold
modelled on a finite-dimensional space, `N` a Hausdorff boundaryless manifold modelled on a Banach
space, and `v` a jointly `C^n` family of vector fields on `M` indexed by `N`, with `1 ≤ n ≤ ∞`
(`n : ℕ∞`). Suppose `p` returns to itself at time `T₀` under the flow of `v a₀`, that `G` is
`C^n` at `(a₀, p)`, that `v a₀ p ≠ 0`, and that
the closed orbit is nondegenerate: `1` is not an eigenvalue of its
linearized return map. Then there are a return time `τ a` and a point `c a`, both `C^n` at `a₀`
with `τ a₀ = T₀` and `c a₀ = p`, such that for every parameter `a` near `a₀`:

* the flow of `v a` is defined at `(τ a, c a)`, and `c a` returns to itself at time `τ a` and lies
  on the section `{x | G (a, x) = G (a₀, p)}`, which is still transverse to `v a` there;
* this closed orbit of `v a` is nondegenerate.

Moreover, near `(a₀, T₀, p)` these are exactly the closed orbits through the section: for
`(a, t, x)` close to `(a₀, T₀, p)`, the point `x` lies on the section and returns to itself at
time `t` under the flow of `v a` if and only if `t = τ a` and `x = c a`. -/
theorem exists_contMDiffAt_closedOrbit_continuation [FiniteDimensional ℝ E] [IsManifold I 1 M]
    {n : ℕ∞} [IsManifold I n M] [IsManifold J n N] (hn : 1 ≤ n)
    (hv : ContMDiff (J.prod I) I.tangent n
      (fun z : N × M ↦ (⟨z.2, v z.1 z.2⟩ : TangentBundle I M)))
    (hP : (T₀, p) ∈ flowDomain (v a₀)) (hp : flowOf (v a₀) T₀ p = p)
    (hg : ContMDiffAt (J.prod I) 𝓘(ℝ) n G (a₀, p)) (hvp : v a₀ p ≠ 0)
    (hnd : ¬(returnDerivative (v a₀) (curry G a₀) T₀ p).HasEigenvalue 1) :
    ∃ (τ : N → ℝ) (c : N → M), τ a₀ = T₀ ∧ c a₀ = p ∧
      ContMDiffAt J 𝓘(ℝ) n τ a₀ ∧ ContMDiffAt J I n c a₀ ∧
      (∀ᶠ a in 𝓝 a₀, (τ a, c a) ∈ flowDomain (v a) ∧ flowOf (v a) (τ a) (c a) = c a ∧
        G (a, c a) = G (a₀, p) ∧ mvfderiv I (curry G a) (c a) (v a (c a)) ≠ 0 ∧
        ¬(returnDerivative (v a) (curry G a) (τ a) (c a)).HasEigenvalue 1) ∧
      ∀ᶠ y in 𝓝 (a₀, T₀, p), flowOf (v y.1) y.2.1 y.2.2 = y.2.2 ∧ G (y.1, y.2.2) = G (a₀, p) ↔
        y.2.1 = τ y.1 ∧ y.2.2 = c y.1 := by
  have hn1 : (1 : ℕ∞ω) ≤ n := by exact_mod_cast hn
  have hva (a : N) := (hv.apply_param a).of_le hn1
  have hgv := (transverse_of_not_hasEigenvalue_returnDerivative (hva a₀) hP hp hvp hnd).2
  obtain ⟨σ, f, hσ0, hσC, hf, hfV, hlev, huniq⟩ :=
    exists_transitionData (G := G) hn hv hP (by rwa [hp]) (by rwa [hp])
  rw [hp] at hlev huniq
  -- The fixed point `p` of `f a₀` is nondegenerate, so it continues to fixed points `c a` of
  -- `f a`, with return times `τ a`.
  have hnd₀ : IsNondegenerateFixedPt I (f a₀) p :=
    ((isNondegenerateFixedPt_flowTransition_iff (hva a₀) hP hp).2 hnd).congr_of_eventuallyEq
      (by simpa only [hσ0] using hlev.self_of_nhds.2.2)
  obtain ⟨c, hc0, hcC, hcnd, hcuniq⟩ :=
    hnd₀.exists_contMDiffAt_fixedPt_continuation (n := (n : ℕ∞ω))
      (by exact_mod_cast (zero_lt_one.trans_le hn).ne') hf
  let τ := fun a ↦ σ (a, c a)
  have hcpair : ContMDiffAt J (J.prod I) n (fun a ↦ (a, c a)) a₀ := contMDiffAt_id.prodMk hcC
  have hτC : ContMDiffAt J 𝓘(ℝ) n τ a₀ := hσC.comp_of_eq hcpair (by rw [hc0])
  have hpair : Tendsto (fun a ↦ (a, c a)) (𝓝 a₀) (𝓝 (a₀, p)) := by
    simpa only [hc0] using hcpair.continuousAt.tendsto
  have : IsManifold J 1 N := .of_le hn1
  have hgnear := eventually_contMDiffAt_curry_and_mvfderiv_apply_ne_zero
    (contMDiff_verticalField (hv.of_le hn1)).continuous.continuousAt (hg.of_le hn1) hgv
  -- Each `c a` is a closed orbit of `v a` through the section, where `f a` is the return branch
  -- of `v a`; so nondegeneracy as a fixed point of `f a` is nondegeneracy of the orbit.
  have horbit : ∀ᶠ a in 𝓝 a₀, (τ a, c a) ∈ flowDomain (v a) ∧
      flowOf (v a) (τ a) (c a) = c a ∧
      G (a, c a) = G (a₀, p) ∧ mvfderiv I (curry G a) (c a) (v a (c a)) ≠ 0 ∧
      ¬(returnDerivative (v a) (curry G a) (τ a) (c a)).HasEigenvalue 1 := by
    filter_upwards [hcnd, hpair.eventually hlev, hpair.eventually hgnear]
      with a hnda ⟨hdom, hgc, hagree⟩ hgna
    have hclosed : flowOf (v a) (τ a) (c a) = c a := (hfV a (c a)).symm.trans hnda.isFixedPt
    exact ⟨hdom, hclosed, (congrArg (curry G a) hnda.isFixedPt).symm.trans hgc, hgna.2,
      (isNondegenerateFixedPt_flowTransition_iff (hva a) hdom hclosed).1
        (hnda.congr_of_eventuallyEq hagree.symm)⟩
  refine ⟨τ, c, by simp only [τ, hc0, hσ0], hc0, hτC, hcC, horbit, ?_⟩
  -- A nearby return through the section occurs at the chosen hitting time,
  -- so its point is a fixed point of `f a`, which is `c a`; conversely the continued orbits are
  -- closed orbits through the section.
  have hmap : Tendsto (fun y : N × ℝ × M ↦ (y.1, y.2.2)) (𝓝 (a₀, T₀, p)) (𝓝 (a₀, p)) :=
    (continuous_fst.prodMk continuous_snd.snd).tendsto _
  filter_upwards [huniq, hmap.eventually hcuniq,
    (continuous_fst.tendsto _).eventually horbit] with y hu hcu hy
  refine ⟨fun ⟨hfix, hgy⟩ ↦ ?_, fun ⟨ht, hx⟩ ↦ ?_⟩
  · have ht : y.2.1 = σ (y.1, y.2.2) := hu.1 (by rw [hfix, hgy])
    have hfx : IsFixedPt (f y.1) y.2.2 := by
      rw [IsFixedPt, hfV, ← ht, hfix]
    have hcx : c y.1 = y.2.2 := hcu.1 hfx
    exact ⟨by simp only [τ, hcx, ht], hcx.symm⟩
  · rw [ht, hx]
    exact ⟨hy.2.1, hy.2.2.1⟩

end Continuation

end TauCeti
