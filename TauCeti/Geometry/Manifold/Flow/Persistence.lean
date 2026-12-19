/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Parametric
public import TauCeti.Topology.VectorBundle.ZeroSection
import TauCeti.Geometry.Manifold.Flow.RestPoint
import TauCeti.Topology.FiberBundle.Separation
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.ZeroSectionCompl

/-!
# Nondegeneracy of closed orbits is an open condition in families of vector fields

Let `v a` be a family of vector fields on a Hausdorff boundaryless finite-dimensional manifold `M`,
indexed by the points `a` of a Hausdorff boundaryless Banach manifold `N` and jointly `C¹`. A
closed orbit of `v a` through `p` with return time `T` is *nondegenerate* when, for some local
section `{g = g p}` transverse to `v a` at `p`, `1` is not an eigenvalue of the linearized return
map `TauCeti.returnDerivative (v a) g T p`; by `TauCeti.hasEigenvalue_returnDerivative_iff` this
does not depend on the section or on the point of the orbit. This file proves that nondegeneracy
of the closed orbits in a compact window is an open condition on the parameter.
The results on excluding returns and transferring a local property of returns to a compact window
also work for Banach models of `M`.

* **Local persistence.** Suppose `G : N × M → ℝ` is jointly `C¹` at `(a₀, p)`. If the closed orbit
  of `v a₀` through `p` with return time `T₀` is nondegenerate for the section cut out by
  `curry G a₀`, then every closed orbit of `v a` through a point `x`
  with return time `t`, for `(a, t, x)` close to `(a₀, T₀, p)`, is nondegenerate for the section
  through `x` cut out by `curry G a`
  (`TauCeti.eventually_not_hasEigenvalue_returnDerivative_of_flowOf_eq`).
  Flowing `x` for a short time into the section `{y | G (a, y) = G (a₀, p)}`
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
  Only positive times in the velocity window require base flow-domain membership.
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

* `TauCeti.exists_eventually_flowOf_eq_continuation`: uniqueness on the moving section
  identifies every nearby return up to a flow time.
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
* `TauCeti.eventually_forall_velocity_mem_flowOf_ne`: inequality of the totalized flow and
  the initial point persists in the velocity window. Such inequality implies membership
  in the flow domain.
* `TauCeti.eventually_forall_mapsTo_velocity_mem_imp`: a local property of nearby returns
  holds uniformly for returns contained in a compact set and meeting the velocity condition.
* `TauCeti.eventually_forall_mapsTo_velocity_mem_not_hasEigenvalue_returnDerivative`: the closed
  orbits contained in a compact set, with return time at most `A` and velocity in a closed set, stay
  nondegenerate under small changes of the parameter, on a manifold that need not be compact.
* `TauCeti.isOpen_setOf_forall_mapsTo_velocity_mem_not_hasEigenvalue_returnDerivative_param`: the
  parameters for which these closed orbits are nondegenerate form an open set.
* `TauCeti.eventually_forall_mapsTo_velocity_mem_flowOf_ne`: the absence of such closed orbits
  persists as well.
* `TauCeti.forall_ne_zero_not_hasEigenvalue_returnDerivative_iff_forall_mapsTo_velocity_mem`: all
  nonstationary closed orbits of a `C¹` field are nondegenerate if and only if those in each
  compact window are.
* `TauCeti.exists_isCompact_forall_ne_zero_not_hasEigenvalue_returnDerivative_iff`: on a
  σ-compact manifold, nondegeneracy of all nonstationary closed orbits of a `C¹` field is
  nondegeneracy in countably many fixed compact windows.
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

variable {E H M F H' N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace N] [ChartedSpace H' N] [T2Space N]
  [IsManifold J 1 N] [BoundarylessManifold J N]
  {v : N → (x : M) → TangentSpace I x} {a₀ : N}

variable (hv : ContMDiff (J.prod I) I.tangent 1
  (fun z : N × M ↦ (⟨z.2, v z.1 z.2⟩ : TangentBundle I M)))
include hv

omit hv in
/-- The pair `y = (t, x)` lies in the flow domain of `w`, and if `x` returns to itself at time `t`
under the flow of `w`, then the closed orbit through `x` is nondegenerate at return time `t` for
some transverse section. This is the window predicate of the persistence statements below. -/
private abbrev ReturnsNondegenerately [CompleteSpace E] (w : (x : M) → TangentSpace I x)
    (y : ℝ × M) : Prop :=
  y ∈ flowDomain w ∧ (flowOf w y.1 y.2 = y.2 → ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g y.2 ∧
    mvfderiv I g y.2 (w y.2) ≠ 0 ∧ ¬(returnDerivative w g y.1 y.2).HasEigenvalue 1)

section Local

/-- **Identifying returns by a moving section.** Let `G` be `C¹` at `(a₀, p)` with slice
transverse to `v a₀` at `p`. Suppose every return near `(a₀, T₀, p)` on the section
`G (a, x) = G (a₀, p)` has time `τ a` and point `c a`. Then every nearby return has that time
and flows to `c a` at a defined entry time `σ (a, x)`. Both assertions concern returns in
the flow domain. The models may be Banach and `τ` and `c` need no regularity. -/
theorem exists_eventually_flowOf_eq_continuation [CompleteSpace E] {G : N × M → ℝ}
    {T₀ : ℝ} {p : M} {τ : N → ℝ} {c : N → M}
    (hg : ContMDiffAt (J.prod I) 𝓘(ℝ) 1 G (a₀, p)) (hgv : mvfderiv I (curry G a₀) p (v a₀ p) ≠ 0)
    (huniq : ∀ᶠ y in 𝓝 (a₀, T₀, p), y.2 ∈ flowDomain (v y.1) →
      flowOf (v y.1) y.2.1 y.2.2 = y.2.2 ∧ G (y.1, y.2.2) = G (a₀, p) →
      y.2.1 = τ y.1 ∧ y.2.2 = c y.1) :
    ∃ σ : N × M → ℝ, ∀ᶠ y in 𝓝 (a₀, T₀, p), y.2 ∈ flowDomain (v y.1) →
      flowOf (v y.1) y.2.1 y.2.2 = y.2.2 → y.2.1 = τ y.1 ∧
        (σ (y.1, y.2.2), y.2.2) ∈ flowDomain (v y.1) ∧
        flowOf (v y.1) (σ (y.1, y.2.2)) y.2.2 = c y.1 := by
  obtain ⟨σ, hlev, hπ⟩ := exists_eventually_flowOf_mem_level_and_tendsto hv hg hgv
  -- Pull every local statement back to `𝓝 (a₀, T₀, p)`, along the map flowing `x` into the
  -- moving section.
  have hpair : Tendsto (fun y : N × ℝ × M ↦ (y.1, y.2.2)) (𝓝 (a₀, T₀, p)) (𝓝 (a₀, p)) :=
    (continuous_fst.prodMk continuous_snd.snd).tendsto _
  have hproj : Tendsto (fun y : N × ℝ × M ↦ (y.1, y.2.1, flowOf (v y.1) (σ (y.1, y.2.2)) y.2.2))
      (𝓝 (a₀, T₀, p)) (𝓝 (a₀, T₀, p)) :=
    (continuous_fst.tendsto _).prodMk_nhds
      ((continuous_snd.fst.tendsto _).prodMk_nhds (hπ.comp hpair))
  refine ⟨σ, ?_⟩
  filter_upwards [hpair.eventually hlev, hproj.eventually huniq]
    with ⟨a, t, x⟩ ⟨hσdom, hσg⟩ hu hdom hper
  -- The entry point returns at time `t`, so uniqueness on the section applies.
  set x' := flowOf (v a) (σ (a, x)) x
  have hret : (t, x') ∈ flowDomain (v a) ∧ flowOf (v a) t x' = x' :=
    flowOf_flowOf_of_flowOf_eq (hv.apply_param a) hdom hper
  obtain ⟨ht, hx'⟩ := hu hret.1 ⟨hret.2, hσg⟩
  exact ⟨ht, hσdom, hx'⟩

variable [FiniteDimensional ℝ E]

/-- **Closed orbits near a nondegenerate closed orbit are nondegenerate.** Let `v` be a jointly
`C¹` family of vector fields, and let `p` return to itself at time `T₀` under the flow of `v a₀`.
Suppose that `G` is `C¹` at `(a₀, p)`, `v a₀ p ≠ 0`, and `1` is not an eigenvalue of the
linearized return map of the section at `a₀`. Then for every `(a, t, x)` close to
`(a₀, T₀, p)` such that `x` returns to itself at time `t` under the flow of `v a`, the same
family of sections gives a level through `x` transverse to `v a`, and `1` is not an eigenvalue of
its linearized return map. -/
theorem eventually_not_hasEigenvalue_returnDerivative_of_flowOf_eq {G : N × M → ℝ} {T₀ : ℝ} {p : M}
    (hP : (T₀, p) ∈ flowDomain (v a₀)) (hp : flowOf (v a₀) T₀ p = p)
    (hg : ContMDiffAt (J.prod I) 𝓘(ℝ) 1 G (a₀, p)) (hvp : v a₀ p ≠ 0)
    (hnd : ¬(returnDerivative (v a₀) (curry G a₀) T₀ p).HasEigenvalue 1) :
    ∀ᶠ y in 𝓝 (a₀, T₀, p), flowOf (v y.1) y.2.1 y.2.2 = y.2.2 →
      ContMDiffAt I 𝓘(ℝ) 1 (curry G y.1) y.2.2 ∧
      mvfderiv I (curry G y.1) y.2.2 (v y.1 y.2.2) ≠ 0 ∧
        ¬(returnDerivative (v y.1) (curry G y.1) y.2.1 y.2.2).HasEigenvalue 1 := by
  have hgv := (transverse_of_not_hasEigenvalue_returnDerivative (hv.apply_param a₀) hP hp hvp hnd).2
  obtain ⟨τ, c, -, hc, -, hcc, horbit, huniq⟩ :=
    exists_contMDiffAt_closedOrbit_continuation (n := 1) le_rfl hv hP hp hg hvp hnd
  obtain ⟨σ, hentry⟩ := exists_eventually_flowOf_eq_continuation hv hg hgv
    (huniq.mono fun _ hu _ ↦ hu.mp)
  have hpair : Tendsto (fun y : N × ℝ × M ↦ (y.1, y.2.2)) (𝓝 (a₀, T₀, p)) (𝓝 (a₀, p)) :=
    (continuous_fst.prodMk continuous_snd.snd).tendsto _
  have hcont : Tendsto (fun a ↦ (a, c a)) (𝓝 a₀) (𝓝 (a₀, p)) :=
    tendsto_id.prodMk_nhds (hc ▸ hcc.continuousAt)
  -- Near `(a₀, p)`, the slice is still `C¹` and transverse to the fields of the family.
  have hgnear :=
    eventually_contMDiffAt_curry_and_mvfderiv_apply_ne_zero
      (contMDiff_verticalField hv).continuous.continuousAt hg hgv
  filter_upwards [hentry,
    (continuous_fst.tendsto _).eventually horbit,
    eventually_mem_flowDomain_param hv hP, hpair.eventually hgnear,
    (continuous_fst.tendsto _).eventually (hcont.eventually hgnear)]
    with ⟨a, t, x⟩ hu ⟨_, _, _, _, hndc⟩ htx ⟨hgx, hgvx⟩ ⟨hgx', hgvx'⟩ hper
  obtain ⟨ht, -, hx'⟩ := hu htx hper
  rw [← ht] at hndc
  refine ⟨hgx, hgvx, ?_⟩
  rwa [hasEigenvalue_returnDerivative_iff (hv.apply_param a) hx' htx hper hgx hgvx hgx' hgvx']

/-- **Nondegenerate closed orbits are isolated, uniformly in the parameter.** Let `v` be a jointly
`C¹` family of vector fields and let `p` return to itself at time `T₀` under the flow of `v a₀`,
with a nondegenerate closed orbit for the transverse section `{g = g p}`. For every `(a, t, x)`
close to `(a₀, T₀, p)` such that `p` still returns to itself at time `T₀` under the flow of `v a`
and `x` returns to itself at time `t`, the return time is `t = T₀` and `x` lies on the trajectory
of `p` under `v a`. -/
theorem eventually_fst_eq_and_exists_flowOf_eq_snd_param {g : M → ℝ} {T₀ : ℝ} {p : M}
    (hP : (T₀, p) ∈ flowDomain (v a₀)) (hp : flowOf (v a₀) T₀ p = p)
    (hvp : v a₀ p ≠ 0)
    (hnd : ¬(returnDerivative (v a₀) g T₀ p).HasEigenvalue 1) :
    ∀ᶠ y in 𝓝 (a₀, T₀, p), flowOf (v y.1) T₀ p = p →
      flowOf (v y.1) y.2.1 y.2.2 = y.2.2 →
        y.2.1 = T₀ ∧ ∃ s, (s, p) ∈ flowDomain (v y.1) ∧ flowOf (v y.1) s p = y.2.2 := by
  obtain ⟨hg, hgv⟩ :=
    transverse_of_not_hasEigenvalue_returnDerivative (hv.apply_param a₀) hP hp hvp hnd
  have hG := hg.comp (a₀, p) (contMDiffAt_snd (I := J))
  obtain ⟨τ, c, -, -, -, -, -, huniq⟩ :=
    exists_contMDiffAt_closedOrbit_continuation (n := 1) le_rfl hv hP hp hG hvp hnd
  obtain ⟨σ, hentry⟩ := exists_eventually_flowOf_eq_continuation hv hG hgv
    (huniq.mono fun _ hu _ ↦ hu.mp)
  have hbase : Tendsto (fun y : N × ℝ × M ↦ (y.1, T₀, p)) (𝓝 (a₀, T₀, p)) (𝓝 (a₀, T₀, p)) :=
    (continuous_fst.tendsto _).prodMk_nhds tendsto_const_nhds
  filter_upwards [hentry, hbase.eventually huniq, eventually_mem_flowDomain_param hv hP]
    with ⟨a, t, x⟩ hu hu₀ hdom hpa hper
  -- The closed orbit of `p` is the continued orbit through the section, and so is the point
  -- `x'` where the trajectory of `x` meets the section.
  obtain ⟨hτ, hc⟩ := hu₀.1 ⟨hpa, rfl⟩
  obtain ⟨ht, hσdom, hx'⟩ := hu hdom hper
  have hx'p : flowOf (v a) (σ (a, x)) x = p := hx'.trans hc.symm
  refine ⟨ht.trans hτ.symm, -σ (a, x), ?_, ?_⟩
  · have h := neg_mem_flowDomain_flowOf (hv.apply_param a) hσdom
    rwa [hx'p] at h
  · have h := flowOf_neg_flowOf (hv.apply_param a) hσdom
    rwa [hx'p] at h

end Local

variable {S : Set (ℝ × M)}

section CompactWindow

variable [FiniteDimensional ℝ E]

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
      eventually_not_hasEigenvalue_returnDerivative_of_flowOf_eq (G := g ∘ Prod.snd)
        hv hD hper (hg.comp (a₀, x) contMDiffAt_snd) (fun h ↦ hgv (by rw [h, map_zero])) hndg]
      with z hz hzg
    exact ⟨hz, fun hzper ↦ ⟨g, hzg hzper⟩⟩
  · -- Not a closed orbit of `v a₀`: by continuity of the flow, nor of the nearby fields.
    filter_upwards [hdom, eventually_flowOf_ne hv hper] with z hz hzper
    exact ⟨hz, fun h ↦ absurd h hzper⟩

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

end CompactWindow

variable {L : Set (TangentBundle I M)}

/-- The per-point step of the statements on velocity windows. Let `y` be a pair such
that `v a₀ y.2` does not vanish if `y.1 = 0` and the velocity lies in the closed
set `L`. If, when `y.1 > 0` and the velocity lies in `L`, the closed orbits of the nearby fields
through the nearby pairs satisfy a property `Q`, then so do the closed orbits of positive return
time with velocity in `L` through all the pairs near `y`, for all the fields near `v a₀`. -/
private theorem eventually_velocity_mem_imp [CompleteSpace E] {Q : N → ℝ × M → Prop} {y : ℝ × M}
    (hL : IsClosed L)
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
    filter_upwards [eventually_flowOf_ne_self_of_ne_zero hv (h0 rfl hxL)] with z hzne
    exact fun hpos hper ↦ absurd hper (hzne hpos.ne')
  · -- Positive times: the given property of nearby closed orbits.
    filter_upwards [hpos ht hxL] with z hz
    exact fun _ hper _ ↦ hz hper

/-- **Nondegeneracy of the closed orbits with velocity in a closed set is an open condition.** Let
`v` be a jointly `C¹` family of vector fields, `S` a compact set of pairs `(t, x)`, and `L` a closed
set of tangent vectors. Assume that the flow of `v a₀` is defined on pairs in `S` with positive
time and velocity in `L`. Suppose that whenever `x` returns to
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
theorem eventually_forall_velocity_mem_not_hasEigenvalue_returnDerivative [FiniteDimensional ℝ E]
    (hS : IsCompact S) (hSD : ∀ y ∈ S, 0 < y.1 →
      (⟨y.2, v a₀ y.2⟩ : TangentBundle I M) ∈ L → y ∈ flowDomain (v a₀)) (hL : IsClosed L)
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
      hL (h0 y hy) fun ht hyL ↦
        (eventually_mem_flowDomain_and_not_hasEigenvalue_returnDerivative hv (hSD y hy ht hyL)
          fun hper ↦ hnd y hy ht hper hyL).mono fun _ hz ↦ hz.2

/-- **Non-return in a velocity window is an open condition.** Let `v` be a jointly
`C¹` family of vector fields, `S` a compact set of pairs `(t, x)` and `L` a closed set of tangent
vectors. Suppose that no point `x` returns to itself under the totalized flow of
`v a₀` at a positive time `t` with `(t, x) ∈ S` and velocity `v a₀ x ∈ L`, and that no pair
`(0, x) ∈ S` has a zero velocity lying in `L`. Then the same holds for every parameter `a` near
`a₀`. Non-return at a relevant positive time implies that the flow is defined there, since
the totalized flow fixes its initial point outside the domain. -/
theorem eventually_forall_velocity_mem_flowOf_ne [CompleteSpace E]
    (hS : IsCompact S) (hL : IsClosed L)
    (h0 : ∀ x ∈ S, x.1 = 0 → (⟨x.2, v a₀ x.2⟩ : TangentBundle I M) ∈ L → v a₀ x.2 ≠ 0)
    (hno : ∀ x ∈ S, 0 < x.1 → flowOf (v a₀) x.1 x.2 = x.2 →
      (⟨x.2, v a₀ x.2⟩ : TangentBundle I M) ∉ L) :
    ∀ᶠ a in 𝓝 a₀, ∀ x ∈ S, 0 < x.1 → flowOf (v a) x.1 x.2 = x.2 →
      (⟨x.2, v a x.2⟩ : TangentBundle I M) ∉ L :=
  hS.eventually_forall_of_forall_eventually fun y hy ↦
    eventually_velocity_mem_imp hv (Q := fun _ _ ↦ False) hL (h0 y hy) fun ht hyL ↦
      (eventually_flowOf_ne hv fun hper ↦ hno y hy ht hper hyL).mono fun _ hz h ↦ hz h

/-! ### Closed orbits contained in a compact set

On a noncompact manifold the flow of `v a` need not be defined on a fixed compact window of pairs
`(t, x)`, and the closed orbits through a compact set `K` may leave `K` and return through regions
over which a small change of the parameter gives no control. The windows below instead consist of
the closed orbits that stay in `K`. These can be controlled: a trajectory that stays in the compact
set `K` cannot escape in finite time, and limits of closed orbits contained in `K` are closed orbits
contained in `K`. -/

variable {K : Set M}

section CompactTrajectories

variable [CompleteSpace E]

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
/-- If `y = (t, x)` with `t > 0` is a closed orbit of `w` contained in `K` on
`[0, t]` and with velocity in `L`, then it satisfies `Q`. This is the window predicate of the
statements on closed orbits contained in a compact set. -/
private abbrev ReturnsInImp (w : (x : M) → TangentSpace I x) (K : Set M)
    (L : Set (TangentBundle I M)) (Q : ℝ × M → Prop) (y : ℝ × M) : Prop :=
  0 < y.1 → flowOf w y.1 y.2 = y.2 →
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
      · exact (eventually_flowOf_ne hv hper).mono fun _ hz h ↦ absurd h hz
    filter_upwards [eventually_velocity_mem_imp hv (y := (t, x)) (Q := Q) hL
      (fun _ ↦ h0 x hxK) hpos] with z hz hzpos hper _ hzL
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
        (lt_mem_nhds hst)] with z hzK hzs _ _ hmaps
      exact absurd (hmaps ⟨hs.1, hzs.le⟩) hzK
    · -- Leaving `K` at the return time itself.
      filter_upwards [hout] with z hzK hzpos _ hmaps
      exact absurd (hmaps ⟨hzpos.le, le_rfl⟩) hzK

/-- Suppose no rest point in the compact set `K` has velocity in the closed set `L`. If `Q`
holds for nearby returns around each return in `(0, A]` contained in `K` with velocity in `L`,
then for all nearby parameters it holds simultaneously for all such returns. Compact containment
ensures the flow is defined up to the return time, so the local hypothesis receives this fact
and the conclusion does not require it as input. -/
theorem eventually_forall_mapsTo_velocity_mem_imp {Q : N → ℝ × M → Prop} (hK : IsCompact K)
    (hL : IsClosed L) {A : ℝ}
    (h0 : ∀ x ∈ K, (⟨x, v a₀ x⟩ : TangentBundle I M) ∈ L → v a₀ x ≠ 0)
    (hQ : ∀ x, ∀ t ∈ Ioc 0 A, (t, x) ∈ flowDomain (v a₀) → flowOf (v a₀) t x = x →
      MapsTo (fun s ↦ flowOf (v a₀) s x) (Icc 0 t) K → (⟨x, v a₀ x⟩ : TangentBundle I M) ∈ L →
        ∀ᶠ z : N × (ℝ × M) in 𝓝 (a₀, (t, x)), flowOf (v z.1) z.2.1 z.2.2 = z.2.2 → Q z.1 z.2) :
    ∀ᶠ a in 𝓝 a₀, ∀ x, ∀ t ∈ Ioc 0 A, flowOf (v a) t x = x →
      MapsTo (fun s ↦ flowOf (v a) s x) (Icc 0 t) K →
      (⟨x, v a x⟩ : TangentBundle I M) ∈ L → Q a (t, x) := by
  filter_upwards [(isCompact_Icc.prod hK).eventually_forall_of_forall_eventually
    (P := fun a y ↦ ReturnsInImp (v a) K L (Q a) y)
    fun y hy ↦ eventually_returnsInImp hv hK hL h0 hQ hy]
    with a ha x t ht hper hmaps hxL
  have hxK : x ∈ K := by simpa only [flowOf_zero] using hmaps (left_mem_Icc.2 ht.1.le)
  exact ha (t, x) ⟨Ioc_subset_Icc_self ht, hxK⟩ ht.1 hper hmaps hxL

end CompactTrajectories

omit [CompleteSpace F] [T2Space N] [IsManifold J 1 N] [BoundarylessManifold J N] in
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
    [FiniteDimensional ℝ E] (hK : IsCompact K) (hL : IsClosed L) {A : ℝ}
    (hnd : ∀ x, ∀ t ∈ Ioc 0 A, (t, x) ∈ flowDomain (v a₀) → flowOf (v a₀) t x = x →
      MapsTo (fun s ↦ flowOf (v a₀) s x) (Icc 0 t) K →
      (⟨x, v a₀ x⟩ : TangentBundle I M) ∈ L → ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x ∧
        mvfderiv I g x (v a₀ x) ≠ 0 ∧ ¬(returnDerivative (v a₀) g t x).HasEigenvalue 1) :
    ∀ᶠ a in 𝓝 a₀, ∀ x, ∀ t ∈ Ioc 0 A, flowOf (v a) t x = x →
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
  exact eventually_forall_mapsTo_velocity_mem_imp hv (Q := fun a y ↦ ∃ g : M → ℝ,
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
theorem eventually_forall_mapsTo_velocity_mem_flowOf_ne [CompleteSpace E]
    (hK : IsCompact K) (hL : IsClosed L)
    {A : ℝ}
    (hno : ∀ x, ∀ t ∈ Ioc 0 A, (t, x) ∈ flowDomain (v a₀) → flowOf (v a₀) t x = x →
      MapsTo (fun s ↦ flowOf (v a₀) s x) (Icc 0 t) K →
      (⟨x, v a₀ x⟩ : TangentBundle I M) ∉ L) :
    ∀ᶠ a in 𝓝 a₀, ∀ x, ∀ t ∈ Ioc 0 A, flowOf (v a) t x = x →
      MapsTo (fun s ↦ flowOf (v a) s x) (Icc 0 t) K →
      (⟨x, v a x⟩ : TangentBundle I M) ∉ L := by
  rcases le_or_gt A 0 with hA | hA
  · exact Eventually.of_forall fun _ _ t ht ↦ absurd (ht.1.trans_le ht.2) hA.not_gt
  have h0 := ne_zero_of_forall_mapsTo hv (R := fun _ _ ↦ False) hA hno fun _ _ _ h ↦ h
  exact eventually_forall_mapsTo_velocity_mem_imp hv (Q := fun _ _ ↦ False) hK hL h0
    fun x t ht hD hper hmaps hxL ↦ absurd hxL (hno x t ht hD hper hmaps)

variable [FiniteDimensional ℝ E]

/-- **The parameters with nondegenerate closed orbits contained in a compact set form an open
set.** For a jointly `C¹` family of vector fields on a manifold that need not be compact, a compact
set `K`, a closed set `L` of tangent vectors and a real number `A`, the parameters `a` such that
every closed orbit of `v a` with return time `t ∈ (0, A]`, contained in `K` on `[0, t]` and with
velocity in `L`, is nondegenerate at return time `t` for some transverse section, form an open
set. -/
theorem isOpen_setOf_forall_mapsTo_velocity_mem_not_hasEigenvalue_returnDerivative_param
    (hK : IsCompact K) (hL : IsClosed L) (A : ℝ) :
    IsOpen {a | ∀ x, ∀ t ∈ Ioc 0 A, flowOf (v a) t x = x →
      MapsTo (fun s ↦ flowOf (v a) s x) (Icc 0 t) K →
      (⟨x, v a x⟩ : TangentBundle I M) ∈ L → ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x ∧
        mvfderiv I g x (v a x) ≠ 0 ∧ ¬(returnDerivative (v a) g t x).HasEigenvalue 1} :=
  isOpen_iff_mem_nhds.2 fun _ ha ↦
    eventually_forall_mapsTo_velocity_mem_not_hasEigenvalue_returnDerivative hv hK hL
      fun x t ht _ ↦ ha x t ht

omit hv in
/-- **Nonstationary closed orbits lie in compact windows.** Let `X` be a `C¹` vector field, `K` a
compact exhaustion of `M` and `L m` compact sets covering exactly the nonzero tangent vectors. Every
closed orbit of `X` through a point `x` with `X x ≠ 0`, at every positive return time in the flow
domain, is nondegenerate if and only if, for all `n`, `A` and `m`, every closed orbit of return
time `t ∈ (0, A]`, contained in `K n` on `[0, t]` and with velocity in `L m`, is nondegenerate.

A closed orbit is compact, so it lies in some `K n`, and a trajectory contained in a compact set is
defined. -/
theorem forall_ne_zero_not_hasEigenvalue_returnDerivative_iff_forall_mapsTo_velocity_mem
    {X : (x : M) → TangentSpace I x} (hX : CMDiff 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (K : CompactExhaustion M) {L : ℕ → Set (TangentBundle I M)}
    (hL : ∀ x (w : TangentSpace I x), w ≠ 0 ↔ ∃ m, (⟨x, w⟩ : TangentBundle I M) ∈ L m) :
    (∀ x, X x ≠ 0 → ∀ t > 0, (t, x) ∈ flowDomain X → flowOf X t x = x → ∃ g : M → ℝ,
      ContMDiffAt I 𝓘(ℝ) 1 g x ∧ mvfderiv I g x (X x) ≠ 0 ∧
        ¬(returnDerivative X g t x).HasEigenvalue 1) ↔
      ∀ n A m : ℕ, ∀ x, ∀ t ∈ Ioc 0 (A : ℝ), flowOf X t x = x →
        MapsTo (fun s ↦ flowOf X s x) (Icc 0 t) (K n) → (⟨x, X x⟩ : TangentBundle I M) ∈ L m →
          ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x ∧ mvfderiv I g x (X x) ≠ 0 ∧
            ¬(returnDerivative X g t x).HasEigenvalue 1 := by
  constructor
  · intro hX' n A m x t ht hper hmaps hxL
    exact hX' x ((hL x _).2 ⟨m, hxL⟩) t ht.1 (mem_flowDomain_of_mapsTo hX (K.isCompact n) ht.1.le
      hmaps) hper
  · intro hX' x hx t ht hD hper
    -- The velocity lies in some `L m`.
    obtain ⟨m, hm⟩ := (hL x _).1 hx
    -- The orbit is the compact image of `[0, t]`, so it lies in some `K n`.
    have hcont : ContinuousOn (fun s ↦ flowOf X s x) (Icc 0 t) :=
      (isMIntegralCurveOn_flowOf hX x).continuousOn.mono fun s hs ↦
        uIcc_subset_setOf_mem_flowDomain hD (Icc_subset_uIcc hs)
    obtain ⟨n, hn⟩ := K.exists_superset_of_isCompact (isCompact_Icc.image_of_continuousOn hcont)
    exact hX' n ⌈t⌉₊ m x t ⟨ht, Nat.le_ceil t⟩ hper (fun s hs ↦ hn (mem_image_of_mem _ hs)) hm

omit hv in
/-- **Closed orbits lie in countably many compact windows.** On a σ-compact manifold there are
compact sets `K n` and compact sets `L m` of nonzero tangent vectors with the following property.
For every `C¹` vector field `w`, every closed orbit of `w` through a point of nonzero velocity is
nondegenerate at every positive return time in the flow domain exactly when, for all `n`, `A` and
`m`, every closed orbit with return time in `(0, A]`, contained in `K n` and with velocity in
`L m`, is nondegenerate.

A closed orbit is compact, so it lies in some member `K n` of a compact exhaustion of `M`, and its
velocity lies in some member `L m` of a countable cover of the nonzero tangent vectors by compact
sets. -/
theorem exists_isCompact_forall_ne_zero_not_hasEigenvalue_returnDerivative_iff
    [SigmaCompactSpace M] :
    ∃ (K : ℕ → Set M) (L : ℕ → Set (TangentBundle I M)), (∀ n, IsCompact (K n)) ∧
      (∀ m, IsCompact (L m)) ∧ (∀ m, L m ⊆ zeroSectionCompl E (TangentSpace (M := M) I)) ∧
      ∀ w : (x : M) → TangentSpace I x,
        ContMDiff I I.tangent 1 (fun x ↦ (⟨x, w x⟩ : TangentBundle I M)) →
        ((∀ x, w x ≠ 0 → ∀ t > 0, (t, x) ∈ flowDomain w → flowOf w t x = x →
          ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x ∧ mvfderiv I g x (w x) ≠ 0 ∧
            ¬(returnDerivative w g t x).HasEigenvalue 1) ↔
        ∀ (n A m : ℕ), ∀ x, ∀ t ∈ Ioc 0 (A : ℝ), flowOf w t x = x →
          MapsTo (fun s ↦ flowOf w s x) (Icc 0 t) (K n) →
          (⟨x, w x⟩ : TangentBundle I M) ∈ L m → ∃ g : M → ℝ,
            ContMDiffAt I 𝓘(ℝ) 1 g x ∧ mvfderiv I g x (w x) ≠ 0 ∧
              ¬(returnDerivative w g t x).HasEigenvalue 1) := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  -- The nonzero tangent vectors are σ-compact, and `M` has a compact exhaustion.
  obtain ⟨L, hLc, hL⟩ := exists_isCompact_tangentBundle_ne_zero_iff_exists_mem (I := I) (M := M)
  let K := CompactExhaustion.choice M
  exact ⟨K, L, K.isCompact, hLc, fun m w hw ↦
    (mem_zeroSectionCompl (F := E) (E := TangentSpace (M := M) I)).2 ((hL w.proj w.snd).2 ⟨m, hw⟩),
    fun _ hw ↦
      forall_ne_zero_not_hasEigenvalue_returnDerivative_iff_forall_mapsTo_velocity_mem hw K hL⟩

/-- **Nondegeneracy of all nonstationary closed orbits is a `Gδ` condition on the parameter.** Let
`v` be a jointly `C¹` family of vector fields on a σ-compact manifold `M`, which need not be
compact. The parameters `a` such that every closed orbit of `v a` through a point `x` with
`v a x ≠ 0`, at every positive return time `t` in the flow domain, so with all its multiple covers,
is nondegenerate at return time `t` for some transverse section form a `Gδ` set: by
`TauCeti.exists_isCompact_forall_ne_zero_not_hasEigenvalue_returnDerivative_iff`, it is the
intersection of the countably many open windows of
`TauCeti.isOpen_setOf_forall_mapsTo_velocity_mem_not_hasEigenvalue_returnDerivative_param`. -/
theorem isGδ_setOf_forall_ne_zero_not_hasEigenvalue_returnDerivative_param [SigmaCompactSpace M] :
    IsGδ {a | ∀ x, v a x ≠ 0 → ∀ t > 0, (t, x) ∈ flowDomain (v a) → flowOf (v a) t x = x →
      ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x ∧ mvfderiv I g x (v a x) ≠ 0 ∧
        ¬(returnDerivative (v a) g t x).HasEigenvalue 1} := by
  obtain ⟨K, L, hK, hL, -, hiff⟩ :=
    exists_isCompact_forall_ne_zero_not_hasEigenvalue_returnDerivative_iff (I := I) (M := M)
  have hset : {a | ∀ x, v a x ≠ 0 → ∀ t > 0, (t, x) ∈ flowDomain (v a) →
      flowOf (v a) t x = x → ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x ∧
        mvfderiv I g x (v a x) ≠ 0 ∧ ¬(returnDerivative (v a) g t x).HasEigenvalue 1} =
      ⋂ p : ℕ × ℕ × ℕ, {a | ∀ x, ∀ t ∈ Ioc 0 (p.2.1 : ℝ),
        flowOf (v a) t x = x → MapsTo (fun s ↦ flowOf (v a) s x) (Icc 0 t) (K p.1) →
        (⟨x, v a x⟩ : TangentBundle I M) ∈ L p.2.2 → ∃ g : M → ℝ,
          ContMDiffAt I 𝓘(ℝ) 1 g x ∧ mvfderiv I g x (v a x) ≠ 0 ∧
            ¬(returnDerivative (v a) g t x).HasEigenvalue 1} := by
    ext a
    simp only [mem_ofPred_eq, mem_iInter, Prod.forall]
    exact hiff (v a) (hv.apply_param a)
  rw [hset]
  exact IsGδ.iInter_of_isOpen fun p ↦
    isOpen_setOf_forall_mapsTo_velocity_mem_not_hasEigenvalue_returnDerivative_param hv
      (hK p.1) (hL p.2.2).isClosed p.2.1

end TauCeti
