/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Parametric
import TauCeti.Geometry.Manifold.Flow.RestPoint
import TauCeti.Topology.FiberBundle.Separation
import TauCeti.Topology.VectorBundle.ZeroSection

/-!
# Nondegeneracy of closed orbits is an open condition in families of vector fields

Let `v a` be a family of vector fields on a Hausdorff boundaryless finite-dimensional manifold `M`,
indexed by the points `a` of a Hausdorff boundaryless Banach manifold `N` and jointly `C¹`. A
closed orbit of `v a` through `p` with return time `T` is *nondegenerate* when, for some local
section `{g = g p}` transverse to `v a` at `p`, `1` is not an eigenvalue of the linearized return
map `TauCeti.returnDerivative (v a) g T p`; by `TauCeti.hasEigenvalue_returnDerivative_iff` this
does not depend on the section or on the point of the orbit. This file proves that nondegeneracy
of the closed orbits in a compact window is an open condition on the parameter.

* **Local persistence.** If the closed orbit of `v a₀` through `p` with return time `T₀` is
  nondegenerate for the section `{g = g p}`, then every closed orbit of `v a` through a point `x`
  with return time `t`, for `(a, t, x)` close to `(a₀, T₀, p)`, is nondegenerate for the section
  `{g = g x}` (`TauCeti.eventually_not_hasEigenvalue_returnDerivative_of_flowOf_eq`). Flowing `x`
  for a short time into the section through `p`
  (`TauCeti.exists_eventually_flowOf_mem_level_and_tendsto`) lands on a closed orbit of `v a`
  through that section with return time `t`. Near `(a₀, T₀, p)` these are the continued orbits of
  `TauCeti.exists_contMDiffAt_closedOrbit_continuation`, which are nondegenerate, and
  nondegeneracy moves back along the orbit to `x`.
* **Compact windows.** Let `S` be a compact set of pairs `(t, x)` in the flow domain of `v a₀`
  such that every closed-orbit solution `flowOf (v a₀) t x = x` in `S` is nondegenerate. Then for
  every `a` near `a₀` the set `S` lies in the flow domain of `v a` and every closed-orbit solution
  of `v a` in `S` is nondegenerate
  (`TauCeti.eventually_subset_flowDomain_and_forall_not_hasEigenvalue_returnDerivative`). The pairs
  of `S` that are not solutions for `v a₀` stay non-solutions nearby, since the flow depends
  continuously on the parameter, and the tube lemma assembles these local statements over `S`. So
  the parameters for which this holds form an open set
  (`TauCeti.isOpen_setOf_subset_flowDomain_and_forall_not_hasEigenvalue_returnDerivative`).
* **Velocity windows.** The field `v a₀` may have zeros. Rest points solve the closed-orbit
  equation at every time and are never nondegenerate, so the window is cut down by a closed set
  `L` of tangent vectors: if every closed orbit of `v a₀` with positive return time in `S` and
  velocity in `L` is nondegenerate, and no zero velocity of `v a₀` at a pair `(0, x) ∈ S` lies in
  `L`, the same holds for `v a` with `a` near `a₀`
  (`TauCeti.eventually_forall_velocity_mem_not_hasEigenvalue_returnDerivative`).
  Near a pair `(0, x)` with `v a₀ x ≠ 0`, short positive return times are excluded uniformly in
  the parameter (`TauCeti.eventually_flowOf_ne_self_of_ne_zero`, in
  `TauCeti.Geometry.Manifold.Flow.Parametric`).
* **Closed orbits contained in a compact set.** On a manifold that need not be compact, the flow
  of `v a₀` need not be defined on a fixed compact window, and a closed orbit through a compact set
  `K` may leave `K`. The windows are then the closed orbits with return time in `(0, A]` contained
  in `K` and with velocity in a closed set `L`: if all of them are nondegenerate for `v a₀`, the
  same holds for `v a` with `a` near `a₀`
  (`TauCeti.eventually_forall_mapsTo_velocity_mem_not_hasEigenvalue_returnDerivative`), with no
  condition on the flow domain or on the zeros of `v a₀`. A trajectory that stays in `K` is
  defined, by the escape lemma, and near a pair whose trajectory leaves `K` before its time the
  nearby trajectories leave `K` too. On a σ-compact manifold every closed orbit lies in a member of
  a compact exhaustion, so the parameters for which all nonstationary closed orbits are
  nondegenerate form a `Gδ` set
  (`TauCeti.isGδ_setOf_forall_ne_zero_not_hasEigenvalue_returnDerivative_param`).

This is the openness step for nondegenerate closed orbits (a weaker condition than the
hyperbolicity in the Kupka–Smale theorem), stated for families: for a family of perturbations of a
field, small perturbations keep the closed orbits in a compact window nondegenerate. By
`TauCeti.finite_image_fst_setOf_flowOf_eq`, the perturbed fields then have finitely many periods
of closed orbits in the window.

## Main results

* `TauCeti.exists_eventually_flowOf_mem_level_and_tendsto`: nearby points flow into a transverse
  section, uniformly in the parameter.
* `TauCeti.eventually_not_hasEigenvalue_returnDerivative_of_flowOf_eq`: closed orbits near a
  nondegenerate one, of nearby fields and with nearby return times, are nondegenerate.
* `TauCeti.eventually_fst_eq_and_exists_flowOf_eq_snd_param`: nondegenerate closed orbits are
  isolated, uniformly in the parameter.
* `TauCeti.eventually_mem_flowDomain_and_not_hasEigenvalue_returnDerivative`: membership in the flow
  domain and nondegeneracy of the closed orbit at one pair persist to nearby pairs and parameters.
* `TauCeti.eventually_subset_flowDomain_and_forall_not_hasEigenvalue_returnDerivative`: the closed
  orbits in a compact window stay nondegenerate under small changes of the parameter.
* `TauCeti.isOpen_setOf_subset_flowDomain_and_forall_not_hasEigenvalue_returnDerivative`: the
  parameters whose closed orbits in a compact window are nondegenerate form an open set.
* `TauCeti.eventually_forall_velocity_mem_not_hasEigenvalue_returnDerivative`: the closed orbits
  in a compact window with positive return time and velocity in a closed set stay nondegenerate
  under small changes of the parameter, also when the field has rest points.
* `TauCeti.eventually_forall_velocity_mem_flowOf_ne`: the absence of such closed orbits persists
  as well.
* `TauCeti.eventually_forall_mapsTo_velocity_mem_not_hasEigenvalue_returnDerivative`: the closed
  orbits contained in a compact set, with return time at most `A` and velocity in a closed set, stay
  nondegenerate under small changes of the parameter, on a manifold that need not be compact.
* `TauCeti.isOpen_setOf_forall_mapsTo_velocity_mem_not_hasEigenvalue_returnDerivative`: the
  parameters for which these closed orbits are nondegenerate form an open set.
* `TauCeti.eventually_forall_mapsTo_velocity_mem_flowOf_ne`: the absence of such closed orbits
  persists as well.
* `TauCeti.exists_isCompact_forall_ne_zero_iff_exists_mem`: the nonzero tangent vectors of a
  σ-compact manifold are a countable union of compact sets.
* `TauCeti.isGδ_setOf_forall_ne_zero_not_hasEigenvalue_returnDerivative_param`: on a σ-compact
  manifold, the parameters for which every nonstationary closed orbit is nondegenerate form a `Gδ`
  set.

## References

* J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*, Springer 1982, Chapter 3, §3
  (persistence of hyperbolic closed orbits) and §4 (the Kupka–Smale theorem, whose openness step
  for hyperbolic closed orbits is the compactness argument adapted here).
* M. M. Peixoto, *On an approximation theorem of Kupka and Smale*, J. Differential Equations 3
  (1967), 214–227, §2.
-/

public section

open Function Manifold Set Filter
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H M F G N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N] [T2Space N]
  [IsManifold J 1 N] [BoundarylessManifold J N]
  {v : N → (x : M) → TangentSpace I x} {a₀ : N}

variable (hv : ContMDiff (J.prod I) I.tangent 1
  (fun z : N × M ↦ (⟨z.2, v z.1 z.2⟩ : TangentBundle I M)))
include hv

/-- **Flowing into a transverse section, uniformly in the parameter.** Let `v` be a jointly `C¹`
family of vector fields, and let `g` be `C¹` at `p` with `dg_p (v a₀ p) ≠ 0`, so that `{g = g p}`
is a local section through `p` transverse to `v a₀`. Then each `x` near `p` reaches the section
under the flow of each `v a` with `a` near `a₀`, at a time `σ (a, x)`, and the point reached tends
to `p` as `(a, x)` tends to `(a₀, p)`. -/
theorem exists_eventually_flowOf_mem_level_and_tendsto [CompleteSpace E] {g : M → ℝ} {p : M}
    (hg : ContMDiffAt I 𝓘(ℝ) 1 g p) (hgv : mvfderiv I g p (v a₀ p) ≠ 0) :
    ∃ σ : N × M → ℝ, (∀ᶠ z in 𝓝 (a₀, p), (σ z, z.2) ∈ flowDomain (v z.1) ∧
      g (flowOf (v z.1) (σ z) z.2) = g p) ∧
      Tendsto (fun z : N × M ↦ flowOf (v z.1) (σ z) z.2) (𝓝 (a₀, p)) (𝓝 p) := by
  set V := verticalField J v
  have hV : CMDiff 1 (fun z : N × M ↦ (⟨z, V z⟩ : TangentBundle (J.prod I) (N × M))) :=
    contMDiff_verticalField hv
  -- The time is the hitting time of the vertical field, and the point reached is read off from
  -- the time-`0` transition of the vertical field onto the section `{g ∘ Prod.snd = g p}`.
  have h0 : ((0 : ℝ), (a₀, p)) ∈ flowDomain V := mem_flowDomain_zero (hV _)
  have hflow0 : flowOf V 0 (a₀, p) = (a₀, p) := flowOf_zero V _
  have hG : ContMDiffAt (J.prod I) 𝓘(ℝ) 1 (g ∘ Prod.snd) (flowOf V 0 (a₀, p)) := by
    rw [hflow0]
    exact hg.comp _ contMDiffAt_snd
  have hGV : mvfderiv (J.prod I) (g ∘ Prod.snd) (flowOf V 0 (a₀, p))
      (V (flowOf V 0 (a₀, p))) ≠ 0 := by
    rwa [hflow0, mvfderiv_comp_snd_verticalField]
  refine ⟨flowHittingTime V (g ∘ Prod.snd) 0 (a₀, p), ?_, ?_⟩
  · filter_upwards [eventually_flowHittingTime hV h0 hG hGV] with ⟨a, x⟩ ⟨hdom, hlev⟩
    rw [mem_flowDomain_verticalField_iff] at hdom
    rw [hflow0, comp_apply, comp_apply, flowOf_verticalField (hv.apply_param a)] at hlev
    exact ⟨hdom, hlev⟩
  · have h := (continuousAt_flowTransition hV h0 hG hGV).tendsto
    rw [flowTransition_self, hflow0] at h
    refine (continuous_snd.tendsto _).comp h |>.congr fun ⟨a, x⟩ ↦ ?_
    rw [comp_apply, flowTransition_apply, flowOf_verticalField (hv.apply_param a)]

variable [FiniteDimensional ℝ E]

omit hv in
/-- The pair `y = (t, x)` lies in the flow domain of `w`, and if `x` returns to itself at time `t`
under the flow of `w`, then the closed orbit through `x` is nondegenerate at return time `t` for
some transverse section. This is the window predicate of the persistence statements below. -/
private abbrev ReturnsNondegenerately (w : (x : M) → TangentSpace I x) (y : ℝ × M) : Prop :=
  y ∈ flowDomain w ∧ (flowOf w y.1 y.2 = y.2 → ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g y.2 ∧
    mvfderiv I g y.2 (w y.2) ≠ 0 ∧ ¬(returnDerivative w g y.1 y.2).HasEigenvalue 1)

/-- **Closed orbits near a nondegenerate closed orbit are nondegenerate.** Let `v` be a jointly
`C¹` family of vector fields, and let `p` return to itself at time `T₀` under the flow of `v a₀`.
Suppose that `g` is `C¹` at `p` with `dg_p (v a₀ p) ≠ 0`, and that `1` is not an eigenvalue of the
linearized return map of the section `{g = g p}`. Then for every `(a, t, x)` close to
`(a₀, T₀, p)` such that `x` returns to itself at time `t` under the flow of `v a`, the same
function `g` cuts out a section through `x` transverse to `v a`, and `1` is not an eigenvalue of
its linearized return map. -/
theorem eventually_not_hasEigenvalue_returnDerivative_of_flowOf_eq {g : M → ℝ} {T₀ : ℝ} {p : M}
    (hP : (T₀, p) ∈ flowDomain (v a₀)) (hp : flowOf (v a₀) T₀ p = p)
    (hg : ContMDiffAt I 𝓘(ℝ) 1 g p) (hgv : mvfderiv I g p (v a₀ p) ≠ 0)
    (hnd : ¬(returnDerivative (v a₀) g T₀ p).HasEigenvalue 1) :
    ∀ᶠ y in 𝓝 (a₀, T₀, p), flowOf (v y.1) y.2.1 y.2.2 = y.2.2 →
      ContMDiffAt I 𝓘(ℝ) 1 g y.2.2 ∧ mvfderiv I g y.2.2 (v y.1 y.2.2) ≠ 0 ∧
        ¬(returnDerivative (v y.1) g y.2.1 y.2.2).HasEigenvalue 1 := by
  obtain ⟨τ, c, -, -, -, -, horbit, huniq⟩ :=
    exists_contMDiffAt_closedOrbit_continuation (n := 1) le_rfl hv hP hp hg hgv hnd
  obtain ⟨σ, hlev, hπ⟩ := exists_eventually_flowOf_mem_level_and_tendsto hv hg hgv
  -- Pull every local statement back to `𝓝 (a₀, T₀, p)`, along the map flowing `x` into the
  -- section through `p`.
  have hpair : Tendsto (fun y : N × ℝ × M ↦ (y.1, y.2.2)) (𝓝 (a₀, T₀, p)) (𝓝 (a₀, p)) :=
    (continuous_fst.prodMk continuous_snd.snd).tendsto _
  have hproj : Tendsto (fun y : N × ℝ × M ↦ (y.1, y.2.1, flowOf (v y.1) (σ (y.1, y.2.2)) y.2.2))
      (𝓝 (a₀, T₀, p)) (𝓝 (a₀, T₀, p)) :=
    (continuous_fst.tendsto _).prodMk_nhds
      ((continuous_snd.fst.tendsto _).prodMk_nhds (hπ.comp hpair))
  -- Near `(a₀, p)`, `g` is still `C¹` and transverse to the fields of the family.
  have hgnear :=
    eventually_contMDiffAt_and_mvfderiv_apply_ne_zero hv.continuous.continuousAt hg hgv
  filter_upwards [hpair.eventually hlev, hproj.eventually huniq,
    (continuous_fst.tendsto _).eventually horbit,
    eventually_mem_flowDomain_param hv hP, hpair.eventually hgnear,
    (hpair.comp hproj).eventually hgnear]
    with ⟨a, t, x⟩ ⟨hσdom, hσg⟩ hu ⟨_, _, _, _, hndc⟩ htx ⟨hgx, hgvx⟩ ⟨hgx', hgvx'⟩ hper
  dsimp only [comp_apply] at hσdom hσg hu hndc hgx hgvx hgx' hgvx' hper ⊢
  -- The point `x' = flowOf (v a) (σ (a, x)) x` lies on the section through `p` and returns to
  -- itself at time `t`, so it is the continued orbit `c a`, with return time `τ a = t`.
  set x' := flowOf (v a) (σ (a, x)) x
  obtain ⟨-, hper'⟩ := flowOf_flowOf_of_flowOf_eq (hv.apply_param a) htx hper
  obtain ⟨ht, hx'⟩ := hu.1 ⟨hper', hσg⟩
  rw [← ht, ← hx'] at hndc
  refine ⟨hgx, hgvx, ?_⟩
  rwa [hasEigenvalue_returnDerivative_iff (hv.apply_param a) hσdom rfl htx hper hgx hgvx hgx' hgvx']

/-- **Nondegenerate closed orbits are isolated, uniformly in the parameter.** Let `v` be a jointly
`C¹` family of vector fields and let `p` return to itself at time `T₀` under the flow of `v a₀`,
with a nondegenerate closed orbit for the transverse section `{g = g p}`. For every `(a, t, x)`
close to `(a₀, T₀, p)` such that `p` still returns to itself at time `T₀` under the flow of `v a`
and `x` returns to itself at time `t`, the return time is `t = T₀` and `x` lies on the trajectory
of `p` under `v a`. -/
theorem eventually_fst_eq_and_exists_flowOf_eq_snd_param {g : M → ℝ} {T₀ : ℝ} {p : M}
    (hP : (T₀, p) ∈ flowDomain (v a₀)) (hp : flowOf (v a₀) T₀ p = p)
    (hg : ContMDiffAt I 𝓘(ℝ) 1 g p) (hgv : mvfderiv I g p (v a₀ p) ≠ 0)
    (hnd : ¬(returnDerivative (v a₀) g T₀ p).HasEigenvalue 1) :
    ∀ᶠ y in 𝓝 (a₀, T₀, p), flowOf (v y.1) T₀ p = p → y.2 ∈ flowDomain (v y.1) →
      flowOf (v y.1) y.2.1 y.2.2 = y.2.2 →
        y.2.1 = T₀ ∧ ∃ s, (s, p) ∈ flowDomain (v y.1) ∧ flowOf (v y.1) s p = y.2.2 := by
  obtain ⟨τ, c, -, -, -, -, -, huniq⟩ :=
    exists_contMDiffAt_closedOrbit_continuation (n := 1) le_rfl hv hP hp hg hgv hnd
  obtain ⟨σ, hlev, hπ⟩ := exists_eventually_flowOf_mem_level_and_tendsto hv hg hgv
  have hpair : Tendsto (fun y : N × ℝ × M ↦ (y.1, y.2.2)) (𝓝 (a₀, T₀, p)) (𝓝 (a₀, p)) :=
    (continuous_fst.prodMk continuous_snd.snd).tendsto _
  have hproj : Tendsto (fun y : N × ℝ × M ↦ (y.1, y.2.1, flowOf (v y.1) (σ (y.1, y.2.2)) y.2.2))
      (𝓝 (a₀, T₀, p)) (𝓝 (a₀, T₀, p)) :=
    (continuous_fst.tendsto _).prodMk_nhds
      ((continuous_snd.fst.tendsto _).prodMk_nhds (hπ.comp hpair))
  have hbase : Tendsto (fun y : N × ℝ × M ↦ (y.1, T₀, p)) (𝓝 (a₀, T₀, p)) (𝓝 (a₀, T₀, p)) :=
    (continuous_fst.tendsto _).prodMk_nhds tendsto_const_nhds
  filter_upwards [hpair.eventually hlev, hproj.eventually huniq, hbase.eventually huniq,
    hbase.eventually (eventually_mem_flowDomain_param hv hP)]
    with ⟨a, t, x⟩ ⟨hσdom, hσg⟩ hu hu₀ hPa hpa hdom hper
  dsimp only at hσdom hσg hu hu₀ hPa hpa hdom hper ⊢
  -- The closed orbit of `p` is the continued orbit through the section, and so is the point
  -- `x'` where the trajectory of `x` meets the section.
  obtain ⟨hτ, hc⟩ := hu₀.1 ⟨hpa, rfl⟩
  obtain ⟨-, hper'⟩ := flowOf_flowOf_of_flowOf_eq (hv.apply_param a) hdom hper
  obtain ⟨ht, hx'⟩ := hu.1 ⟨hper', hσg⟩
  have hx'p : flowOf (v a) (σ (a, x)) x = p := hx'.trans hc.symm
  refine ⟨ht.trans hτ.symm, -σ (a, x), ?_, ?_⟩
  · have h := neg_mem_flowDomain_flowOf (hv.apply_param a) hσdom
    rwa [hx'p] at h
  · have h := flowOf_neg_flowOf (hv.apply_param a) hσdom
    rwa [hx'p] at h

/-- If `x` does not return to itself at time `t` under the flow of `v a₀`, then by continuity of
the flow, nearby points do not return to themselves at nearby times under nearby fields. -/
private theorem eventually_flowOf_ne {t : ℝ} {x : M} (hD : (t, x) ∈ flowDomain (v a₀))
    (hper : flowOf (v a₀) t x ≠ x) :
    ∀ᶠ z : N × (ℝ × M) in 𝓝 (a₀, (t, x)), flowOf (v z.1) z.2.1 z.2.2 ≠ z.2.2 := by
  have hcont : ContinuousAt (fun z : N × (ℝ × M) ↦ (flowOf (v z.1) z.2.1 z.2.2, z.2.2))
      (a₀, (t, x)) :=
    (contMDiffAt_flowOf_param le_rfl hv hD).continuousAt.prodMk continuous_snd.snd.continuousAt
  filter_upwards [hcont.eventually ((isClosed_diagonal (X := M)).isOpen_compl.mem_nhds
    (mt mem_diagonal_iff.1 hper))] with z hz
  exact fun h ↦ hz (mem_diagonal_iff.2 h)

/-- **The per-point step of the persistence statements.** Let the pair `y = (t, x)` lie in the
flow domain of `v a₀`, and suppose that, if `x` returns to itself at time `t` under the flow of
`v a₀`, the closed orbit through `x` is nondegenerate at return time `t` for some transverse
section. Then the same holds for `v a` at every pair near `y`, for every `a` near `a₀`. -/
theorem eventually_mem_flowDomain_and_not_hasEigenvalue_returnDerivative {y : ℝ × M}
    (hD : y ∈ flowDomain (v a₀))
    (hnd : flowOf (v a₀) y.1 y.2 = y.2 → ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g y.2 ∧
      mvfderiv I g y.2 (v a₀ y.2) ≠ 0 ∧ ¬(returnDerivative (v a₀) g y.1 y.2).HasEigenvalue 1) :
    ∀ᶠ z : N × (ℝ × M) in 𝓝 (a₀, y), z.2 ∈ flowDomain (v z.1) ∧
      (flowOf (v z.1) z.2.1 z.2.2 = z.2.2 → ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g z.2.2 ∧
        mvfderiv I g z.2.2 (v z.1 z.2.2) ≠ 0 ∧
          ¬(returnDerivative (v z.1) g z.2.1 z.2.2).HasEigenvalue 1) := by
  obtain ⟨t, x⟩ := y
  have hdom := eventually_mem_flowDomain_param hv hD
  by_cases hper : flowOf (v a₀) t x = x
  · -- A closed orbit of `v a₀`: the nearby closed orbits are nondegenerate.
    obtain ⟨g, hg, hgv, hndg⟩ := hnd hper
    filter_upwards [hdom,
      eventually_not_hasEigenvalue_returnDerivative_of_flowOf_eq hv hD hper hg hgv hndg]
      with z hz hzg
    exact ⟨hz, fun hzper ↦ ⟨g, hzg hzper⟩⟩
  · -- Not a closed orbit of `v a₀`: by continuity of the flow, nor of the nearby fields.
    filter_upwards [hdom, eventually_flowOf_ne hv hD hper] with z hz hzper
    exact ⟨hz, fun h ↦ absurd h hzper⟩

variable {S : Set (ℝ × M)}

/-- **Nondegeneracy of the closed orbits in a compact window is an open condition.** Let `v` be a
jointly `C¹` family of vector fields and `S` a compact set of pairs `(t, x)` in the flow domain of
`v a₀` such that, whenever `x` returns to itself at time `t` under the flow of `v a₀` with
`(t, x) ∈ S`, the closed orbit through `x` is nondegenerate at return time `t` for some transverse
section. Then for every parameter `a` near `a₀` the set `S` lies in the flow domain of `v a`, and
every closed orbit of `v a` through a point `x` with return time `t`, with `(t, x) ∈ S`, is
nondegenerate at return time `t` for some transverse section. -/
theorem eventually_subset_flowDomain_and_forall_not_hasEigenvalue_returnDerivative
    (hS : IsCompact S) (hSD : S ⊆ flowDomain (v a₀))
    (hnd : ∀ x ∈ S, flowOf (v a₀) x.1 x.2 = x.2 → ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x.2 ∧
      mvfderiv I g x.2 (v a₀ x.2) ≠ 0 ∧ ¬(returnDerivative (v a₀) g x.1 x.2).HasEigenvalue 1) :
    ∀ᶠ a in 𝓝 a₀, S ⊆ flowDomain (v a) ∧ ∀ x ∈ S, flowOf (v a) x.1 x.2 = x.2 →
      ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x.2 ∧ mvfderiv I g x.2 (v a x.2) ≠ 0 ∧
        ¬(returnDerivative (v a) g x.1 x.2).HasEigenvalue 1 :=
  (hS.eventually_forall_of_forall_eventually (P := fun a y ↦ ReturnsNondegenerately (v a) y)
    fun y hy ↦
      eventually_mem_flowDomain_and_not_hasEigenvalue_returnDerivative hv (hSD hy) (hnd y hy)).mono
    fun _ ha ↦ ⟨fun y hy ↦ (ha y hy).1, fun y hy ↦ (ha y hy).2⟩

/-- **The parameters with nondegenerate closed orbits in a compact window form an open set.** For
a jointly `C¹` family of vector fields and a compact set `S` of pairs `(t, x)`, the parameters `a`
such that `S` lies in the flow domain of `v a` and every closed orbit of `v a` through a point `x`
with return time `t`, with `(t, x) ∈ S`, is nondegenerate at return time `t` for some transverse
section, form an open set. -/
theorem isOpen_setOf_subset_flowDomain_and_forall_not_hasEigenvalue_returnDerivative
    (hS : IsCompact S) :
    IsOpen {a | S ⊆ flowDomain (v a) ∧ ∀ x ∈ S, flowOf (v a) x.1 x.2 = x.2 →
      ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x.2 ∧ mvfderiv I g x.2 (v a x.2) ≠ 0 ∧
        ¬(returnDerivative (v a) g x.1 x.2).HasEigenvalue 1} :=
  isOpen_iff_mem_nhds.2 fun _ ha ↦
    eventually_subset_flowDomain_and_forall_not_hasEigenvalue_returnDerivative hv hS ha.1 ha.2

variable {L : Set (TangentBundle I M)}

/-- The per-point step of the statements on velocity windows. Let `y` be a pair in the flow domain
of `v a₀` such that `v a₀ y.2` does not vanish if `y.1 = 0` and the velocity lies in the closed
set `L`. If, when `y.1 > 0` and the velocity lies in `L`, the closed orbits of the nearby fields
through the nearby pairs satisfy a property `Q`, then so do the closed orbits of positive return
time with velocity in `L` through all the pairs near `y`, for all the fields near `v a₀`. -/
private theorem eventually_velocity_mem_imp {Q : N → ℝ × M → Prop} {y : ℝ × M}
    (hD : y ∈ flowDomain (v a₀)) (hL : IsClosed L)
    (h0 : y.1 = 0 → (⟨y.2, v a₀ y.2⟩ : TangentBundle I M) ∈ L → v a₀ y.2 ≠ 0)
    (hpos : 0 < y.1 → (⟨y.2, v a₀ y.2⟩ : TangentBundle I M) ∈ L →
      ∀ᶠ z : N × (ℝ × M) in 𝓝 (a₀, y), flowOf (v z.1) z.2.1 z.2.2 = z.2.2 → Q z.1 z.2) :
    ∀ᶠ z : N × (ℝ × M) in 𝓝 (a₀, y), 0 < z.2.1 → flowOf (v z.1) z.2.1 z.2.2 = z.2.2 →
      (⟨z.2.2, v z.1 z.2.2⟩ : TangentBundle I M) ∈ L → Q z.1 z.2 := by
  obtain ⟨t, x⟩ := y
  by_cases hxL : (⟨x, v a₀ x⟩ : TangentBundle I M) ∈ L
  swap
  · -- The velocity stays outside the closed set `L`.
    have hvel : ContinuousAt (fun z : N × (ℝ × M) ↦ (⟨z.2.2, v z.1 z.2.2⟩ : TangentBundle I M))
        (a₀, (t, x)) :=
      (hv.continuous.comp (continuous_fst.prodMk continuous_snd.snd)).continuousAt
    filter_upwards [hvel.eventually (hL.isOpen_compl.mem_nhds hxL)] with z hzL
    exact fun _ _ h ↦ absurd h hzL
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · -- Negative times stay negative.
    filter_upwards [(continuous_snd.fst.tendsto _).eventually (gt_mem_nhds ht)] with z hzt
    exact fun hpos ↦ absurd hzt hpos.not_gt
  · -- At time `0` the velocity is nonzero, so short positive return times do not occur nearby.
    filter_upwards [eventually_mem_flowDomain_param hv hD,
      eventually_flowOf_ne_self_of_ne_zero hv (h0 rfl hxL)] with z hz hzne
    exact fun hpos hper ↦ absurd hper (hzne hpos hz)
  · -- Positive times: the given property of nearby closed orbits.
    filter_upwards [hpos ht hxL] with z hz
    exact fun _ hper _ ↦ hz hper

/-- **Nondegeneracy of the closed orbits with velocity in a closed set is an open condition.** Let
`v` be a jointly `C¹` family of vector fields, `S` a compact set of pairs `(t, x)` in the flow
domain of `v a₀`, and `L` a closed set of tangent vectors. Suppose that whenever `x` returns to
itself at a positive time `t` under the flow of `v a₀`, with `(t, x) ∈ S` and velocity
`v a₀ x ∈ L`, the closed orbit through `x` is nondegenerate at return time `t` for some transverse
section, and that no pair `(0, x) ∈ S` has a zero velocity `v a₀ x = 0` lying in `L`. Then the
same holds for every parameter `a` near `a₀`: every closed orbit of `v a` through a point `x` with
positive return time `t`, with `(t, x) ∈ S` and `v a x ∈ L`, is nondegenerate at return time `t`
for some transverse section.

Unlike `TauCeti.eventually_subset_flowDomain_and_forall_not_hasEigenvalue_returnDerivative`, the
field `v a₀` may have zeros in `S`: rest points solve the closed-orbit equation at every time and
are never nondegenerate, and the condition on velocities only concerns the closed orbits whose
velocity lies in `L`. -/
theorem eventually_forall_velocity_mem_not_hasEigenvalue_returnDerivative
    (hS : IsCompact S) (hSD : S ⊆ flowDomain (v a₀)) (hL : IsClosed L)
    (h0 : ∀ x ∈ S, x.1 = 0 → (⟨x.2, v a₀ x.2⟩ : TangentBundle I M) ∈ L → v a₀ x.2 ≠ 0)
    (hnd : ∀ x ∈ S, 0 < x.1 → flowOf (v a₀) x.1 x.2 = x.2 →
      (⟨x.2, v a₀ x.2⟩ : TangentBundle I M) ∈ L → ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x.2 ∧
        mvfderiv I g x.2 (v a₀ x.2) ≠ 0 ∧ ¬(returnDerivative (v a₀) g x.1 x.2).HasEigenvalue 1) :
    ∀ᶠ a in 𝓝 a₀, ∀ x ∈ S, 0 < x.1 → flowOf (v a) x.1 x.2 = x.2 →
      (⟨x.2, v a x.2⟩ : TangentBundle I M) ∈ L → ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x.2 ∧
        mvfderiv I g x.2 (v a x.2) ≠ 0 ∧ ¬(returnDerivative (v a) g x.1 x.2).HasEigenvalue 1 :=
  hS.eventually_forall_of_forall_eventually fun y hy ↦
    eventually_velocity_mem_imp hv (Q := fun a y ↦ ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g y.2 ∧
      mvfderiv I g y.2 (v a y.2) ≠ 0 ∧ ¬(returnDerivative (v a) g y.1 y.2).HasEigenvalue 1)
      (hSD hy) hL (h0 y hy) fun ht hyL ↦
        (eventually_mem_flowDomain_and_not_hasEigenvalue_returnDerivative hv (hSD hy)
          fun hper ↦ hnd y hy ht hper hyL).mono fun _ hz ↦ hz.2

/-- **No closed orbits with velocity in a closed set is an open condition.** Let `v` be a jointly
`C¹` family of vector fields, `S` a compact set of pairs `(t, x)` in the flow domain of `v a₀` and
`L` a closed set of tangent vectors. Suppose that no point `x` returns to itself under the flow of
`v a₀` at a positive time `t` with `(t, x) ∈ S` and velocity `v a₀ x ∈ L`, and that no pair
`(0, x) ∈ S` has a zero velocity lying in `L`. Then the same holds for every parameter `a` near
`a₀`. -/
theorem eventually_forall_velocity_mem_flowOf_ne
    (hS : IsCompact S) (hSD : S ⊆ flowDomain (v a₀)) (hL : IsClosed L)
    (h0 : ∀ x ∈ S, x.1 = 0 → (⟨x.2, v a₀ x.2⟩ : TangentBundle I M) ∈ L → v a₀ x.2 ≠ 0)
    (hno : ∀ x ∈ S, 0 < x.1 → flowOf (v a₀) x.1 x.2 = x.2 →
      (⟨x.2, v a₀ x.2⟩ : TangentBundle I M) ∉ L) :
    ∀ᶠ a in 𝓝 a₀, ∀ x ∈ S, 0 < x.1 → flowOf (v a) x.1 x.2 = x.2 →
      (⟨x.2, v a x.2⟩ : TangentBundle I M) ∉ L :=
  hS.eventually_forall_of_forall_eventually fun y hy ↦
    eventually_velocity_mem_imp hv (Q := fun _ _ ↦ False) (hSD hy) hL (h0 y hy) fun ht hyL ↦
      (eventually_flowOf_ne hv (hSD hy) fun hper ↦ hno y hy ht hper hyL).mono fun _ hz h ↦ hz h

/-! ### Closed orbits contained in a compact set

On a noncompact manifold the flow of `v a` need not be defined on a fixed compact window of pairs
`(t, x)`, and the closed orbits through a compact set `K` may leave `K` and return through regions
over which a small change of the parameter gives no control. The windows below instead consist of
the closed orbits that stay in `K`. These can be controlled: a trajectory that stays in the compact
set `K` cannot escape in finite time, and limits of closed orbits contained in `K` are closed orbits
contained in `K`. -/

variable {K : Set M}

omit [CompleteSpace F] [T2Space N] [IsManifold J 1 N] [BoundarylessManifold J N] in
/-- If a pair `(t, x)` with `0 ≤ t` is not a trajectory of `v a₀` that is defined up to time `t`
and stays in the compact set `K` on `[0, t]`, then the flow of `v a₀` leaves `K` at some defined
time in `[0, t]`: a trajectory that stays in a compact set is defined, by the escape lemma. -/
private theorem exists_mem_Icc_mem_flowDomain_flowOf_notMem (hK : IsCompact K) {t : ℝ} {x : M}
    (ht : 0 ≤ t)
    (hbad : ¬((t, x) ∈ flowDomain (v a₀) ∧ MapsTo (fun s ↦ flowOf (v a₀) s x) (Icc 0 t) K)) :
    ∃ s ∈ Icc 0 t, (s, x) ∈ flowDomain (v a₀) ∧ flowOf (v a₀) s x ∉ K := by
  by_contra hno
  push Not at hno
  have hD : (t, x) ∈ flowDomain (v a₀) :=
    mem_flowDomain_of_isCompact_of_mapsTo (hv.apply_param a₀) hK ht fun s hs ↦
      hno s ⟨hs.2.1, hs.2.2.le⟩ hs.1
  exact hbad ⟨hD, fun s hs ↦
    hno s hs (uIcc_subset_setOf_mem_flowDomain hD (Icc_subset_uIcc hs))⟩

omit hv in
/-- If `y = (t, x)` with `t > 0` is a closed orbit of `w`, in its flow domain, contained in `K` on
`[0, t]` and with velocity in `L`, then it satisfies `Q`. This is the window predicate of the
statements on closed orbits contained in a compact set. -/
private abbrev ReturnsInImp (w : (x : M) → TangentSpace I x) (K : Set M)
    (L : Set (TangentBundle I M)) (Q : ℝ × M → Prop) (y : ℝ × M) : Prop :=
  0 < y.1 → y ∈ flowDomain w → flowOf w y.1 y.2 = y.2 →
    MapsTo (fun s ↦ flowOf w s y.2) (Icc 0 y.1) K → (⟨y.2, w y.2⟩ : TangentBundle I M) ∈ L → Q y

/-- The per-point step of the statements on closed orbits contained in a compact set. Suppose that
`v a₀` has no zero in `K` with velocity in the closed set `L`, and that near every closed orbit of
`v a₀` with return time in `(0, A]`, contained in the compact set `K` and with velocity in `L`, the
closed orbits of the nearby fields through the nearby pairs satisfy a property `Q`. Then for every
pair `y` of `[0, A] × K`, the closed orbits of positive return time contained in `K` and with
velocity in `L`, through the pairs near `y`, of the fields near `v a₀`, satisfy `Q`. -/
private theorem eventually_returnsInImp {Q : N → ℝ × M → Prop} (hK : IsCompact K)
    (hL : IsClosed L) {A : ℝ}
    (h0 : ∀ x ∈ K, (⟨x, v a₀ x⟩ : TangentBundle I M) ∈ L → v a₀ x ≠ 0)
    (hQ : ∀ x, ∀ t ∈ Ioc 0 A, (t, x) ∈ flowDomain (v a₀) → flowOf (v a₀) t x = x →
      MapsTo (fun s ↦ flowOf (v a₀) s x) (Icc 0 t) K → (⟨x, v a₀ x⟩ : TangentBundle I M) ∈ L →
        ∀ᶠ z : N × (ℝ × M) in 𝓝 (a₀, (t, x)), flowOf (v z.1) z.2.1 z.2.2 = z.2.2 → Q z.1 z.2)
    {y : ℝ × M} (hy : y ∈ Icc 0 A ×ˢ K) :
    ∀ᶠ z : N × (ℝ × M) in 𝓝 (a₀, y), ReturnsInImp (v z.1) K L (Q z.1) z.2 := by
  obtain ⟨t, x⟩ := y
  obtain ⟨⟨ht0, htA⟩, hxK⟩ : (0 ≤ t ∧ t ≤ A) ∧ x ∈ K := hy
  by_cases hgood : (t, x) ∈ flowDomain (v a₀) ∧ MapsTo (fun s ↦ flowOf (v a₀) s x) (Icc 0 t) K
  · -- The trajectory of `x` stays in `K` up to time `t`: this is the closed orbit case, with no
    -- short returns near a point of nonzero velocity.
    obtain ⟨hD, hmaps⟩ := hgood
    have hpos : 0 < t → (⟨x, v a₀ x⟩ : TangentBundle I M) ∈ L →
        ∀ᶠ z : N × (ℝ × M) in 𝓝 (a₀, (t, x)), flowOf (v z.1) z.2.1 z.2.2 = z.2.2 →
          Q z.1 z.2 := fun htpos hxL ↦ by
      by_cases hper : flowOf (v a₀) t x = x
      · exact hQ x t ⟨htpos, htA⟩ hD hper hmaps hxL
      · exact (eventually_flowOf_ne hv hD hper).mono fun _ hz h ↦ absurd h hz
    filter_upwards [eventually_velocity_mem_imp hv (y := (t, x)) (Q := Q) hD hL
      (fun _ ↦ h0 x hxK) hpos] with z hz hzpos _ hper _ hzL
    exact hz hzpos hper hzL
  · -- The trajectory of `x` leaves `K` at a defined time `s ≤ t`, and so do the trajectories of
    -- nearby points under nearby fields, before the nearby return times.
    obtain ⟨s, hs, hsD, hsK⟩ := exists_mem_Icc_mem_flowDomain_flowOf_notMem hv hK ht0 hgood
    have hout : ∀ᶠ w : N × (ℝ × M) in 𝓝 (a₀, (s, x)), flowOf (v w.1) w.2.1 w.2.2 ∉ K :=
      (contMDiffAt_flowOf_param le_rfl hv hsD).continuousAt.eventually
        (hK.isClosed.isOpen_compl.mem_nhds hsK)
    rcases hs.2.lt_or_eq with hst | rfl
    · -- Leaving `K` at the fixed time `s < t`, which stays below the nearby return times.
      have hφ : Tendsto (fun z : N × (ℝ × M) ↦ (z.1, (s, z.2.2))) (𝓝 (a₀, (t, x)))
          (𝓝 (a₀, (s, x))) :=
        (continuous_fst.prodMk (continuous_const.prodMk continuous_snd.snd)).tendsto _
      filter_upwards [hφ.eventually hout, (continuous_snd.fst.tendsto _).eventually
        (lt_mem_nhds hst)] with z hzK hzs _ _ _ hmaps
      exact absurd (hmaps ⟨hs.1, hzs.le⟩) hzK
    · -- Leaving `K` at the return time itself.
      filter_upwards [hout] with z hzK hzpos _ _ hmaps
      exact absurd (hmaps ⟨hzpos.le, le_rfl⟩) hzK

/-- The statements on closed orbits contained in a compact set, for a general property `Q` of the
closed orbits: the per-point step of `eventually_returnsInImp`, assembled over the compact set
`[0, A] × K` by the tube lemma. -/
private theorem eventually_forall_returnsInImp {Q : N → ℝ × M → Prop} (hK : IsCompact K)
    (hL : IsClosed L) {A : ℝ}
    (h0 : ∀ x ∈ K, (⟨x, v a₀ x⟩ : TangentBundle I M) ∈ L → v a₀ x ≠ 0)
    (hQ : ∀ x, ∀ t ∈ Ioc 0 A, (t, x) ∈ flowDomain (v a₀) → flowOf (v a₀) t x = x →
      MapsTo (fun s ↦ flowOf (v a₀) s x) (Icc 0 t) K → (⟨x, v a₀ x⟩ : TangentBundle I M) ∈ L →
        ∀ᶠ z : N × (ℝ × M) in 𝓝 (a₀, (t, x)), flowOf (v z.1) z.2.1 z.2.2 = z.2.2 → Q z.1 z.2) :
    ∀ᶠ a in 𝓝 a₀, ∀ x, ∀ t ∈ Ioc 0 A, (t, x) ∈ flowDomain (v a) → flowOf (v a) t x = x →
      MapsTo (fun s ↦ flowOf (v a) s x) (Icc 0 t) K →
      (⟨x, v a x⟩ : TangentBundle I M) ∈ L → Q a (t, x) := by
  filter_upwards [(isCompact_Icc.prod hK).eventually_forall_of_forall_eventually
    (P := fun a y ↦ ReturnsInImp (v a) K L (Q a) y)
    fun y hy ↦ eventually_returnsInImp hv hK hL h0 hQ hy]
    with a ha x t ht hD hper hmaps hxL
  have hxK : x ∈ K := by simpa only [flowOf_zero] using hmaps (left_mem_Icc.2 ht.1.le)
  exact ha (t, x) ⟨Ioc_subset_Icc_self ht, hxK⟩ ht.1 hD hper hmaps hxL

omit [CompleteSpace F] [T2Space N] [IsManifold J 1 N] [BoundarylessManifold J N]
  [FiniteDimensional ℝ E] in
/-- Let `A > 0`, and suppose that every closed orbit of `v a₀` with return time `t ∈ (0, A]`,
contained in `K` and with velocity in `L`, has a property `R t`, which no rest point has. Then
`v a₀` has no zero in `K` with velocity in `L`: a zero is a closed orbit of every return time,
contained in `K`. -/
private theorem ne_zero_of_forall_mapsTo {R : ℝ → M → Prop} {A : ℝ} (hA : 0 < A)
    (h : ∀ x, ∀ t ∈ Ioc 0 A, (t, x) ∈ flowDomain (v a₀) → flowOf (v a₀) t x = x →
      MapsTo (fun s ↦ flowOf (v a₀) s x) (Icc 0 t) K →
      (⟨x, v a₀ x⟩ : TangentBundle I M) ∈ L → R t x)
    (hR : ∀ t x, v a₀ x = 0 → ¬R t x) :
    ∀ x ∈ K, (⟨x, v a₀ x⟩ : TangentBundle I M) ∈ L → v a₀ x ≠ 0 := fun x hxK hxL hzero ↦
  hR A x hzero (h x A ⟨hA, le_rfl⟩ (mem_flowDomain_of_eq_zero hzero A)
    (flowOf_eq_self_of_eq_zero (hv.apply_param a₀) hzero A)
    (fun s _ ↦ by simpa only [flowOf_eq_self_of_eq_zero (hv.apply_param a₀) hzero s] using hxK)
    hxL)

/-- **Nondegeneracy of the closed orbits contained in a compact set is an open condition.** Let `v`
be a jointly `C¹` family of vector fields on a manifold `M` that need not be compact, `K` a compact
subset of `M`, `L` a closed set of tangent vectors and `A` a real number. Suppose that every closed
orbit of `v a₀` through a point `x` with return time `t ∈ (0, A]`, contained in `K` on `[0, t]` and
with velocity `v a₀ x ∈ L`, is nondegenerate at return time `t` for some transverse section. Then
the same holds for every parameter `a` near `a₀`.

No condition on the flow domain is needed, unlike
`TauCeti.eventually_forall_velocity_mem_not_hasEigenvalue_returnDerivative`, and the zeros of `v a₀`
are unrestricted: for `A > 0` a zero in `K` with velocity in `L` would be a degenerate closed orbit
contained in `K`. -/
theorem eventually_forall_mapsTo_velocity_mem_not_hasEigenvalue_returnDerivative
    (hK : IsCompact K) (hL : IsClosed L) {A : ℝ}
    (hnd : ∀ x, ∀ t ∈ Ioc 0 A, (t, x) ∈ flowDomain (v a₀) → flowOf (v a₀) t x = x →
      MapsTo (fun s ↦ flowOf (v a₀) s x) (Icc 0 t) K →
      (⟨x, v a₀ x⟩ : TangentBundle I M) ∈ L → ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x ∧
        mvfderiv I g x (v a₀ x) ≠ 0 ∧ ¬(returnDerivative (v a₀) g t x).HasEigenvalue 1) :
    ∀ᶠ a in 𝓝 a₀, ∀ x, ∀ t ∈ Ioc 0 A, (t, x) ∈ flowDomain (v a) → flowOf (v a) t x = x →
      MapsTo (fun s ↦ flowOf (v a) s x) (Icc 0 t) K →
      (⟨x, v a x⟩ : TangentBundle I M) ∈ L → ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x ∧
        mvfderiv I g x (v a x) ≠ 0 ∧ ¬(returnDerivative (v a) g t x).HasEigenvalue 1 := by
  rcases le_or_gt A 0 with hA | hA
  · exact Eventually.of_forall fun _ _ t ht ↦ absurd (ht.1.trans_le ht.2) hA.not_gt
  -- A rest point has no transverse section.
  have h0 := ne_zero_of_forall_mapsTo hv (R := fun t x ↦ ∃ g : M → ℝ,
    ContMDiffAt I 𝓘(ℝ) 1 g x ∧ mvfderiv I g x (v a₀ x) ≠ 0 ∧
      ¬(returnDerivative (v a₀) g t x).HasEigenvalue 1) hA hnd
    fun _ x hzero ⟨g, _, hgv, _⟩ ↦ hgv (by rw [hzero, map_zero])
  exact eventually_forall_returnsInImp hv (Q := fun a y ↦ ∃ g : M → ℝ,
    ContMDiffAt I 𝓘(ℝ) 1 g y.2 ∧ mvfderiv I g y.2 (v a y.2) ≠ 0 ∧
      ¬(returnDerivative (v a) g y.1 y.2).HasEigenvalue 1) hK hL h0
    fun x t ht hD hper hmaps hxL ↦
      (eventually_mem_flowDomain_and_not_hasEigenvalue_returnDerivative hv hD
        fun _ ↦ hnd x t ht hD hper hmaps hxL).mono fun _ hz ↦ hz.2

/-- **No closed orbits contained in a compact set is an open condition.** Let `v` be a jointly `C¹`
family of vector fields on a manifold that need not be compact, `K` a compact set, `L` a closed set
of tangent vectors and `A` a real number. Suppose that no closed orbit of `v a₀` with return time
`t ∈ (0, A]`, contained in `K` on `[0, t]`, has velocity in `L`. Then the same holds for every
parameter `a` near `a₀`. -/
theorem eventually_forall_mapsTo_velocity_mem_flowOf_ne (hK : IsCompact K) (hL : IsClosed L)
    {A : ℝ}
    (hno : ∀ x, ∀ t ∈ Ioc 0 A, (t, x) ∈ flowDomain (v a₀) → flowOf (v a₀) t x = x →
      MapsTo (fun s ↦ flowOf (v a₀) s x) (Icc 0 t) K →
      (⟨x, v a₀ x⟩ : TangentBundle I M) ∉ L) :
    ∀ᶠ a in 𝓝 a₀, ∀ x, ∀ t ∈ Ioc 0 A, (t, x) ∈ flowDomain (v a) → flowOf (v a) t x = x →
      MapsTo (fun s ↦ flowOf (v a) s x) (Icc 0 t) K →
      (⟨x, v a x⟩ : TangentBundle I M) ∉ L := by
  rcases le_or_gt A 0 with hA | hA
  · exact Eventually.of_forall fun _ _ t ht ↦ absurd (ht.1.trans_le ht.2) hA.not_gt
  have h0 := ne_zero_of_forall_mapsTo hv (R := fun _ _ ↦ False) hA hno fun _ _ _ h ↦ h
  filter_upwards [eventually_forall_returnsInImp hv (Q := fun _ _ ↦ False) hK hL h0
    fun x t ht hD hper hmaps hxL ↦ absurd hxL (hno x t ht hD hper hmaps)]
    with a ha x t ht hD hper hmaps hxL
  exact ha x t ht hD hper hmaps hxL

/-- **The parameters with nondegenerate closed orbits contained in a compact set form an open
set.** For a jointly `C¹` family of vector fields on a manifold that need not be compact, a compact
set `K`, a closed set `L` of tangent vectors and a real number `A`, the parameters `a` such that
every closed orbit of `v a` with return time `t ∈ (0, A]`, contained in `K` on `[0, t]` and with
velocity in `L`, is nondegenerate at return time `t` for some transverse section, form an open
set. -/
theorem isOpen_setOf_forall_mapsTo_velocity_mem_not_hasEigenvalue_returnDerivative
    (hK : IsCompact K) (hL : IsClosed L) (A : ℝ) :
    IsOpen {a | ∀ x, ∀ t ∈ Ioc 0 A, (t, x) ∈ flowDomain (v a) → flowOf (v a) t x = x →
      MapsTo (fun s ↦ flowOf (v a) s x) (Icc 0 t) K →
      (⟨x, v a x⟩ : TangentBundle I M) ∈ L → ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x ∧
        mvfderiv I g x (v a x) ≠ 0 ∧ ¬(returnDerivative (v a) g t x).HasEigenvalue 1} :=
  isOpen_iff_mem_nhds.2 fun _ ha ↦
    eventually_forall_mapsTo_velocity_mem_not_hasEigenvalue_returnDerivative hv hK hL ha

omit hv [T2Space M] [BoundarylessManifold I M] in
/-- **The nonzero tangent vectors of a σ-compact manifold form a σ-compact set.** On a σ-compact
manifold modelled on a finite-dimensional real space, there are countably many compact sets `L n`
of tangent vectors whose union is the set of nonzero tangent vectors. -/
theorem exists_isCompact_forall_ne_zero_iff_exists_mem [SigmaCompactSpace M] :
    ∃ L : ℕ → Set (TangentBundle I M), (∀ n, IsCompact (L n)) ∧
      ∀ x (w : TangentSpace I x), w ≠ 0 ↔ ∃ n, (⟨x, w⟩ : TangentBundle I M) ∈ L n := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  obtain ⟨L, hLc, hL⟩ := isSigmaCompact_zeroSectionCompl E (TangentSpace (M := M) I)
  refine ⟨L, hLc, fun x w ↦ ?_⟩
  rw [← mem_iUnion (s := L), hL]
  exact (mem_zeroSectionCompl (F := E) (E := TangentSpace (M := M) I) (v := ⟨x, w⟩)).symm

/-- **Nondegeneracy of all nonstationary closed orbits is a `Gδ` condition on the parameter.** Let
`v` be a jointly `C¹` family of vector fields on a σ-compact manifold `M`, which need not be
compact. The parameters `a` such that every closed orbit of `v a` through a point `x` with
`v a x ≠ 0`, at every positive return time `t` in the flow domain, so with all its multiple covers,
is nondegenerate at return time `t` for some transverse section form a `Gδ` set.

A closed orbit is compact, so it lies in some member `K n` of a compact exhaustion of `M`, and its
velocity lies in some member `L m` of a countable cover of the nonzero tangent vectors by compact
sets. The set is therefore the intersection of the countably many open windows of
`TauCeti.isOpen_setOf_forall_mapsTo_velocity_mem_not_hasEigenvalue_returnDerivative`. -/
theorem isGδ_setOf_forall_ne_zero_not_hasEigenvalue_returnDerivative_param [SigmaCompactSpace M] :
    IsGδ {a | ∀ x, v a x ≠ 0 → ∀ t > 0, (t, x) ∈ flowDomain (v a) → flowOf (v a) t x = x →
      ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x ∧ mvfderiv I g x (v a x) ≠ 0 ∧
        ¬(returnDerivative (v a) g t x).HasEigenvalue 1} := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  -- The nonzero tangent vectors are σ-compact, and `M` has a compact exhaustion.
  obtain ⟨L, hLc, hL⟩ := exists_isCompact_forall_ne_zero_iff_exists_mem (I := I) (M := M)
  let K := CompactExhaustion.choice M
  have hset : {a | ∀ x, v a x ≠ 0 → ∀ t > 0, (t, x) ∈ flowDomain (v a) →
      flowOf (v a) t x = x → ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x ∧
        mvfderiv I g x (v a x) ≠ 0 ∧ ¬(returnDerivative (v a) g t x).HasEigenvalue 1} =
      ⋂ p : ℕ × ℕ × ℕ, {a | ∀ x, ∀ t ∈ Ioc 0 (p.2.1 : ℝ), (t, x) ∈ flowDomain (v a) →
        flowOf (v a) t x = x → MapsTo (fun s ↦ flowOf (v a) s x) (Icc 0 t) (K p.1) →
        (⟨x, v a x⟩ : TangentBundle I M) ∈ L p.2.2 → ∃ g : M → ℝ,
          ContMDiffAt I 𝓘(ℝ) 1 g x ∧ mvfderiv I g x (v a x) ≠ 0 ∧
            ¬(returnDerivative (v a) g t x).HasEigenvalue 1} := by
    ext a
    simp only [mem_ofPred_eq, mem_iInter, Prod.forall]
    constructor
    · intro ha n A m x t ht hD hper _ hxL
      exact ha x ((hL x _).2 ⟨m, hxL⟩) t ht.1 hD hper
    · intro ha x hx t ht hD hper
      -- The velocity lies in some `L m`.
      obtain ⟨m, hm⟩ := (hL x _).1 hx
      -- The orbit is the compact image of `[0, t]`, so it lies in some `K n`.
      have hcont : ContinuousOn (fun s ↦ flowOf (v a) s x) (Icc 0 t) :=
        (isMIntegralCurveOn_flowOf (hv.apply_param a) x).continuousOn.mono fun s hs ↦
          uIcc_subset_setOf_mem_flowDomain hD (Icc_subset_uIcc hs)
      obtain ⟨n, hn⟩ := K.exists_superset_of_isCompact (isCompact_Icc.image_of_continuousOn hcont)
      exact ha n ⌈t⌉₊ m x t ⟨ht, Nat.le_ceil t⟩ hD hper
        (fun s hs ↦ hn (mem_image_of_mem _ hs)) hm
  rw [hset]
  exact IsGδ.iInter_of_isOpen fun p ↦
    isOpen_setOf_forall_mapsTo_velocity_mem_not_hasEigenvalue_returnDerivative hv
      (K.isCompact p.1) (hLc p.2.2).isClosed p.2.1

end TauCeti
