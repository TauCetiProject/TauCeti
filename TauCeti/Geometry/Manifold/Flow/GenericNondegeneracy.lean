/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Complete
public import TauCeti.Geometry.Manifold.Flow.VectorFieldSpace
import TauCeti.Geometry.Manifold.Flow.IteratePerturbation
import TauCeti.Geometry.Manifold.Flow.KupkaSmale
import TauCeti.Geometry.Manifold.Flow.RestPoint
import TauCeti.Geometry.Manifold.VectorBundle.Section.CompletelyMetrizable
import TauCeti.Geometry.Manifold.VectorBundle.Section.Smoothing
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Generic vector fields have nondegenerate closed orbits

Let `M` be a compact Hausdorff boundaryless smooth manifold modelled on a finite-dimensional real
space, `k ≥ 1`, and give the `C^k` vector fields on `M` the frame topology of any covering system of
smooth frames. This file proves the **Kupka–Smale theorem for closed orbits**: the `C^k` vector
fields all of whose nonstationary closed orbits are nondegenerate, at every positive return time and
so with all their multiple covers, form a residual and dense set
(`TauCeti.setOf_forall_ne_zero_not_hasEigenvalue_returnDerivative_mem_residual`,
`TauCeti.dense_setOf_forall_ne_zero_not_hasEigenvalue_returnDerivative`). A closed orbit through
`x` with return time `t` is nondegenerate when `1` is not an eigenvalue of the linearized return
map of a section through `x` transverse to the field; this does not depend on the section or on the
point of the orbit.

By `TauCeti.setOf_forall_ne_zero_not_hasEigenvalue_returnDerivative_mem_residual_iff` it suffices
to show that for every closed set `L` of nonzero tangent vectors and every `A`, the fields whose
closed orbits of return time in `(0, A]` through points with velocity in `L` are nondegenerate form
a dense set (`TauCeti.dense_setOf_forall_velocity_mem_not_hasEigenvalue_returnDerivative`). Since
smooth fields are dense (`ContMDiffSection.dense_setOf_contMDiff`), it suffices to approximate a
smooth field. This follows Peixoto's induction on the period bound.

* **Short periods.** The return times through the compact set of points with velocity in `L`, where
  the field does not vanish, are bounded below by some `ε > 0`, so every closed orbit of return time
  at most `ε / 2` with velocity in `L` is vacuously nondegenerate.
* **Doubling the bound.** Suppose that the closed orbits of a smooth field `X` of return time at
  most `T` with velocity in `L` are nondegenerate. A return time `t ∈ (T, 2 T]` is either the least
  period of its closed orbit, or a multiple of a least period at most `T`.
  - *Covers.* The closed orbits of `X` of return time at most `T` with velocity in `L` lie on
    finitely many trajectories (`TauCeti.exists_finset_forall_fst_eq_and_exists_flowOf_eq_snd`). A
    generic flow-box dilation along each of them, vanishing along all of them
    (`TauCeti.exists_contMDiff_eventually_not_hasEigenvalue_returnDerivative_add_smul`), makes all
    its returns up to time `2 T` nondegenerate. Since nondegenerate closed orbits are isolated
    uniformly in the field (`TauCeti.eventually_fst_eq_and_exists_flowOf_eq_snd_param`) and no new
    short closed orbits appear in a small perturbation
    (`TauCeti.eventually_forall_velocity_mem_flowOf_ne`), the short closed orbits of the perturbed
    field are still these trajectories.
  - *Least periods.* The remaining degenerate closed orbits, of return time in `[T, 2 T]`, form a
    compact set of closed orbits of least period, which a generic flow-box translation family makes
    nondegenerate at once
    (`TauCeti.exists_dense_not_hasEigenvalue_returnDerivative_flowOf_add_of_isCompact`), while the
    other closed orbits stay nondegenerate by persistence.

Along the way, the file proves some general facts on flows: the existence of least periods
(`TauCeti.exists_mem_Ioc_flowOf_eq_and_forall_mem_Ioo_flowOf_ne`), the independence of
nondegeneracy from the point of the orbit
(`TauCeti.exists_not_hasEigenvalue_returnDerivative_flowOf`), and the two statements on families of
fields used above.

## Main results

* `TauCeti.dense_setOf_forall_velocity_mem_not_hasEigenvalue_returnDerivative`: for a closed set `L`
  of nonzero tangent vectors, the `C^k` fields whose closed orbits of return time in `(0, A]` with
  velocity in `L` are nondegenerate are dense.
* `TauCeti.setOf_forall_ne_zero_not_hasEigenvalue_returnDerivative_mem_residual`: **the Kupka–Smale
  theorem for closed orbits**, the `C^k` fields all of whose nonstationary closed orbits are
  nondegenerate form a residual set.
* `TauCeti.dense_setOf_forall_ne_zero_not_hasEigenvalue_returnDerivative`: this set is dense.
* `TauCeti.eventually_fst_eq_and_exists_flowOf_eq_snd_param`: nondegenerate closed orbits are
  isolated, uniformly in the parameter of a family of fields.
* `TauCeti.eventually_forall_velocity_mem_flowOf_ne`: the absence of closed orbits with velocity in
  a closed set, in a compact window, persists in families of fields.

## References

* M. M. Peixoto, *On an approximation theorem of Kupka and Smale*, J. Differential Equations 3
  (1967), 214–227, §2.
* J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*, Springer 1982, Chapter 3, §§3–4
  (the Kupka–Smale theorem).
-/

public section

noncomputable section

open Bundle Manifold Set Filter TopologicalSpace ContMDiffSection
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M]

section Field

variable [IsManifold I 1 M] [BoundarylessManifold I M] {v : (x : M) → TangentSpace I x}

/-- **Least periods.** A point of nonzero velocity that returns to itself at a positive time `t`
has a least positive return time `τ ≤ t`. -/
theorem exists_mem_Ioc_flowOf_eq_and_forall_mem_Ioo_flowOf_ne [FiniteDimensional ℝ E]
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) {t : ℝ} {x : M} (ht : 0 < t)
    (hx : (t, x) ∈ flowDomain v) (hper : flowOf v t x = x) (hvx : v x ≠ 0) :
    ∃ τ ∈ Ioc 0 t, flowOf v τ x = x ∧ ∀ s ∈ Ioo 0 τ, flowOf v s x ≠ x := by
  obtain ⟨ε, hε, U, hU, hbound⟩ := exists_pos_period_le_nhds_flowOf hv hvx
  have hbx := hbound x (mem_of_mem_nhds hU)
  -- The trajectory through `x` is defined for all time, so it is continuous.
  have hdom (s : ℝ) : (s, x) ∈ flowDomain v :=
    mem_flowDomain_of_flowOf_eq_of_ne_zero hv hx hper ht.ne' s
  have hcont : Continuous fun s : ℝ ↦ flowOf v s x :=
    continuous_iff_continuousAt.2 fun s ↦
      ContinuousAt.comp (f := fun s : ℝ ↦ (s, x)) (g := fun q : ℝ × M ↦ flowOf v q.1 q.2)
        ((contMDiffOn_flowOf le_rfl hv).continuousOn.continuousAt
          ((isOpen_flowDomain hv).mem_nhds (hdom s)))
        (continuous_id.prodMk continuous_const).continuousAt
  -- The least return time is the least element of the closed set of returns in `[ε, t]`.
  set R := Icc ε t ∩ {s | flowOf v s x = x}
  have hR : IsClosed R := isClosed_Icc.inter (isClosed_eq hcont continuous_const)
  have htR : t ∈ R := ⟨⟨hbx t ht hx hper, le_rfl⟩, hper⟩
  have hbdd : BddBelow R := ⟨ε, fun s hs ↦ hs.1.1⟩
  have hτ := hR.csInf_mem ⟨t, htR⟩ hbdd
  refine ⟨sInf R, ⟨hε.trans_le hτ.1.1, csInf_le hbdd htR⟩, hτ.2, fun s hs hsx ↦ ?_⟩
  have hsR : s ∈ R := ⟨⟨hbx s hs.1 (hdom s) hsx, hs.2.le.trans hτ.1.2⟩, hsx⟩
  exact (csInf_le hbdd hsR).not_gt hs.2

/-- **Nondegeneracy does not depend on the point of the orbit.** If the closed orbit through `y`
is nondegenerate at return time `t` for some transverse section, then so is the closed orbit
through every point `flowOf v r y` of its trajectory, for a complete field. -/
theorem exists_not_hasEigenvalue_returnDerivative_flowOf [FiniteDimensional ℝ E]
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) (hc : IsCompleteVectorField v)
    {t : ℝ} {y : M} (hy : flowOf v t y = y)
    (hnd : ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g y ∧ mvfderiv I g y (v y) ≠ 0 ∧
      ¬(returnDerivative v g t y).HasEigenvalue 1) (r : ℝ) :
    ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g (flowOf v r y) ∧
      mvfderiv I g (flowOf v r y) (v (flowOf v r y)) ≠ 0 ∧
        ¬(returnDerivative v g t (flowOf v r y)).HasEigenvalue 1 := by
  obtain ⟨g, hg, hgv, hndg⟩ := hnd
  -- A rest point is fixed by the flow, so the velocity along the orbit does not vanish.
  have hvx : v (flowOf v r y) ≠ 0 := by
    intro h0
    have hback := flowOf_neg_flowOf hv (hc.mem_flowDomain r y)
    rw [flowOf_eq_self_of_eq_zero hv h0] at hback
    exact hgv (by rw [← hback, h0, map_zero])
  obtain ⟨g', hg', hg'v⟩ := exists_contMDiffAt_mvfderiv_ne_zero (I := I) hvx 1
  refine ⟨g', hg', hg'v, fun h ↦ hndg ?_⟩
  exact (hasEigenvalue_returnDerivative_iff hv (hc.mem_flowDomain r y) rfl
    (hc.mem_flowDomain t y) hy hg hgv hg' hg'v 1).2 h

end Field

section Family

variable {F G N : Type*} [FiniteDimensional ℝ E] [IsManifold I 1 M] [BoundarylessManifold I M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N] [T2Space N]
  [IsManifold J 1 N] [BoundarylessManifold J N]
  {v : N → (x : M) → TangentSpace I x} {a₀ : N}

variable (hv : ContMDiff (J.prod I) I.tangent 1
  (fun z : N × M ↦ (⟨z.2, v z.1 z.2⟩ : TangentBundle I M)))
include hv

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

variable {S : Set (ℝ × M)} {L : Set (TangentBundle I M)}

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
    ∀ᶠ a in 𝓝 a₀, ∀ x ∈ S, 0 < x.1 → x ∈ flowDomain (v a) → flowOf (v a) x.1 x.2 = x.2 →
      (⟨x.2, v a x.2⟩ : TangentBundle I M) ∉ L := by
  refine hS.eventually_forall_of_forall_eventually (P := fun a y ↦ 0 < y.1 →
    y ∈ flowDomain (v a) → flowOf (v a) y.1 y.2 = y.2 →
      (⟨y.2, v a y.2⟩ : TangentBundle I M) ∉ L) fun y hy ↦ ?_
  obtain ⟨t, x⟩ := y
  by_cases hxL : (⟨x, v a₀ x⟩ : TangentBundle I M) ∈ L
  swap
  · -- The velocity stays outside the closed set `L`.
    have hvel : ContinuousAt (fun z : N × (ℝ × M) ↦ (⟨z.2.2, v z.1 z.2.2⟩ : TangentBundle I M))
        (a₀, (t, x)) :=
      (hv.continuous.comp (continuous_fst.prodMk continuous_snd.snd)).continuousAt
    filter_upwards [hvel.eventually (hL.isOpen_compl.mem_nhds hxL)] with z hzL
    exact fun _ _ _ ↦ hzL
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · -- Negative times stay negative.
    filter_upwards [(continuous_snd.fst.tendsto _).eventually (gt_mem_nhds ht)] with z hzt
    exact fun hpos ↦ absurd hzt hpos.not_gt
  · -- At time `0` the velocity is nonzero, so short positive return times do not occur nearby.
    filter_upwards [eventually_flowOf_ne_self_of_ne_zero hv (h0 _ hy rfl hxL)] with z hzne
    exact fun hpos hz hper ↦ absurd hper (hzne hpos hz)
  · -- Positive times: `x` does not return at time `t`, and by continuity of the flow neither do
    -- the nearby points under the nearby fields.
    have hper : flowOf (v a₀) t x ≠ x := fun h ↦ hno _ hy ht h hxL
    have hcont : ContinuousAt (fun z : N × (ℝ × M) ↦ (flowOf (v z.1) z.2.1 z.2.2, z.2.2))
        (a₀, (t, x)) :=
      (contMDiffAt_flowOf_param le_rfl hv (hSD hy)).continuousAt.prodMk
        continuous_snd.snd.continuousAt
    filter_upwards [hcont.eventually ((isClosed_diagonal (X := M)).isOpen_compl.mem_nhds
      (mt mem_diagonal_iff.1 hper))] with z hz
    exact fun _ _ h ↦ absurd (mem_diagonal_iff.2 h) hz

end Family

section VectorFieldSpace

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [CompactSpace M]

/-- The closed orbit of `X` through `x` is nondegenerate at return time `t` for some transverse
section `{g = g x}`. -/
private abbrev IsNondegenerateReturn (X : (x : M) → TangentSpace I x) (t : ℝ) (x : M) : Prop :=
  ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x ∧ mvfderiv I g x (X x) ≠ 0 ∧
    ¬(returnDerivative X g t x).HasEigenvalue 1

/-- The closed orbits of a smooth field through a closed orbit that is nondegenerate at return
time `t` are nondegenerate nearby: the pairs `(t', x')` near `(t, x)` either do not solve the
closed-orbit equation or are nondegenerate. -/
private theorem eventually_isNondegenerateReturn {X : (x : M) → TangentSpace I x}
    (hX : CMDiff 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) {t : ℝ} {x : M}
    (hper : flowOf X t x = x) (hnd : IsNondegenerateReturn X t x) :
    ∀ᶠ y in 𝓝 (t, x), flowOf X y.1 y.2 = y.2 → IsNondegenerateReturn X y.1 y.2 := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  obtain ⟨g, hg, hgv, hndg⟩ := hnd
  -- Read the single field as a constant family indexed by `ℝ`.
  have hfam : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun z : ℝ × M ↦ (⟨z.2, X z.2⟩ : TangentBundle I M)) :=
    hX.comp contMDiff_snd
  have h := eventually_not_hasEigenvalue_returnDerivative_of_flowOf_eq (J := 𝓘(ℝ, ℝ))
    (v := fun _ ↦ X) hfam (a₀ := 0)
    ((isCompleteVectorField_of_compactSpace hX).mem_flowDomain t x) hper hg hgv hndg
  have hslice : Tendsto (fun y : ℝ × M ↦ ((0 : ℝ), y)) (𝓝 (t, x)) (𝓝 (0, t, x)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [hslice.eventually h] with y hy hyper
  exact ⟨g, hy hyper⟩

/-- The degenerate closed orbits of a `C¹` field with velocity in a closed set form a closed set
of pairs `(t, x)`. -/
private theorem isClosed_setOf_not_isNondegenerateReturn {X : (x : M) → TangentSpace I x}
    (hX : CMDiff 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) {L : Set (TangentBundle I M)}
    (hL : IsClosed L) :
    IsClosed {y : ℝ × M | flowOf X y.1 y.2 = y.2 ∧ (⟨y.2, X y.2⟩ : TangentBundle I M) ∈ L ∧
      ¬IsNondegenerateReturn X y.1 y.2} := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have hc := isCompleteVectorField_of_compactSpace hX
  have hflow : Continuous fun y : ℝ × M ↦ flowOf X y.1 y.2 := by
    have h := (contMDiffOn_flowOf le_rfl hX).continuousOn
    rwa [hc.flowDomain_eq_univ, continuousOn_univ] at h
  have hsec : Continuous fun y : ℝ × M ↦ (⟨y.2, X y.2⟩ : TangentBundle I M) :=
    hX.continuous.comp continuous_snd
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun y hy ↦ ?_)
  simp only [mem_compl_iff, mem_ofPred_eq, not_and, not_not] at hy
  by_cases hper : flowOf X y.1 y.2 = y.2
  · by_cases hyL : (⟨y.2, X y.2⟩ : TangentBundle I M) ∈ L
    · filter_upwards [eventually_isNondegenerateReturn hX hper (hy hper hyL)] with z hz
      exact fun ⟨hzper, _, hzn⟩ ↦ hzn (hz hzper)
    · filter_upwards [hsec.continuousAt.eventually (hL.isOpen_compl.mem_nhds hyL)] with z hz
      exact fun ⟨_, hzL, _⟩ ↦ hz hzL
  · filter_upwards [(hflow.prodMk continuous_snd).continuousAt.eventually
      ((isClosed_diagonal (X := M)).isOpen_compl.mem_nhds (mt mem_diagonal_iff.1 hper))] with z hz
    exact fun ⟨hzper, _⟩ ↦ hz (mem_diagonal_iff.2 hzper)

/-- **No short closed orbits with velocity in `L`.** A `C¹` vector field has no closed orbit of
small positive return time through a point with velocity in a closed set `L` of nonzero vectors,
so all such closed orbits are vacuously nondegenerate. -/
private theorem exists_pos_forall_isNondegenerateReturn {X : (x : M) → TangentSpace I x}
    (hX : CMDiff 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) {L : Set (TangentBundle I M)}
    (hL : IsClosed L) (hL0 : L ⊆ zeroSectionCompl E (TangentSpace (M := M) I)) :
    ∃ ε > 0, ∀ x, ∀ t ∈ Ioc 0 ε, flowOf X t x = x → (⟨x, X x⟩ : TangentBundle I M) ∈ L →
      IsNondegenerateReturn X t x := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  -- Read the single field as a constant family indexed by `ℝ`.
  have hfam : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun z : ℝ × M ↦ (⟨z.2, X z.2⟩ : TangentBundle I M)) :=
    hX.comp contMDiff_snd
  obtain ⟨ε, hε, hεev⟩ := exists_pos_eventually_period_le_of_isCompact_param (J := 𝓘(ℝ, ℝ))
    (v := fun _ ↦ X) hfam (a₀ := 0) (K := {x | (⟨x, X x⟩ : TangentBundle I M) ∈ L})
    (hL.preimage hX.continuous).isCompact
    fun x hx ↦ (mem_zeroSectionCompl (F := E) (E := TangentSpace (M := M) I)).1 (hL0 hx)
  refine ⟨ε / 2, half_pos hε, fun x t ht hper hxL ↦ absurd ht.2 (not_le.2 ?_)⟩
  exact (half_lt_self hε).trans_le (hεev.self_of_nhds.self_of_nhdsSet x hxL t ht.1
    ((isCompleteVectorField_of_compactSpace hX).mem_flowDomain t x) hper)

variable {k : ℕ} {ι : Type*} [Fintype ι]
  {e : ι → Trivialization E (π E (TangentSpace (M := M) I))}
  [∀ i, MemTrivializationAtlas (e i)]
  {U : ι → Opens M} {hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet}
  {c : ∀ i, U i} {K : ∀ i, Compacts (extChartAt I (c i)).target}
  (hK : ∀ y : M, ∃ i, ∃ hyU : y ∈ U i,
    ∃ hy : (⟨y, hyU⟩ : U i) ∈ (extChartAt I (c i)).source,
      (⟨extChartAt I (c i) ⟨y, hyU⟩, (extChartAt I (c i)).map_source hy⟩ :
        (extChartAt I (c i)).target) ∈ interior (K i : Set (extChartAt I (c i)).target))
  {L : Set (TangentBundle I M)}

include hK

/-- **The step for closed orbits of least period.** Let `Y` be a smooth vector field whose closed
orbits through points with velocity in the closed set `L` of nonzero vectors, of return time at
most `T`, are nondegenerate at all their returns up to time `2 T`. Then arbitrarily close to `Y`
in the `C^k` topology there is a smooth field all of whose closed orbits of return time at most
`2 T` through points with velocity in `L` are nondegenerate. The remaining degenerate closed
orbits of `Y` have return times in `[T, 2 T]` and least period equal to their return time, and a
generic flow-box perturbation makes all of them nondegenerate at once. -/
private theorem exists_smooth_forall_isNondegenerateReturn_two_mul
    (hL : IsClosed L) (hL0 : L ⊆ zeroSectionCompl E (TangentSpace (M := M) I)) {T : ℝ}
    (hT : 0 < T) {Y : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯}
    (hY : ContMDiff I I.tangent ∞ fun x ↦ (⟨x, Y x⟩ : TangentBundle I M))
    (hcov : ∀ x, ∀ s ∈ Ioc 0 T, flowOf Y s x = x → (⟨x, Y x⟩ : TangentBundle I M) ∈ L →
      ∀ t ∈ Ioc 0 (2 * T), flowOf Y t x = x → IsNondegenerateReturn Y t x) :
    letI := finiteAtlasNormedAddCommGroup (𝕜 := ℝ) k e U hU hK
    ∀ 𝒰 ∈ 𝓝 Y, ∃ Z ∈ 𝒰, (ContMDiff I I.tangent ∞ fun x ↦ (⟨x, Z x⟩ : TangentBundle I M)) ∧
      ∀ x, ∀ t ∈ Ioc 0 (2 * T), flowOf Z t x = x → (⟨x, Z x⟩ : TangentBundle I M) ∈ L →
        IsNondegenerateReturn Z t x := by
  let := finiteAtlasNormedAddCommGroup (𝕜 := ℝ) k e U hU hK
  let := finiteAtlasNormedSpace (𝕜 := ℝ) k e U hU hK
  intro 𝒰 h𝒰
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have hL0' {x : M} {w : TangentSpace I x} (h : (⟨x, w⟩ : TangentBundle I M) ∈ L) : w ≠ 0 :=
    (mem_zeroSectionCompl (F := E) (E := TangentSpace (M := M) I)).1 (hL0 h)
  have hY1 : CMDiff 1 (fun x ↦ (⟨x, Y x⟩ : TangentBundle I M)) := hY.of_le (by simp)
  have hYc := isCompleteVectorField_of_compactSpace hY1
  -- The degenerate closed orbits of `Y` with return time in `[T, 2 T]` and velocity in `L`.
  set S : Set (ℝ × M) := Icc T (2 * T) ×ˢ univ ∩ {y | flowOf Y y.1 y.2 = y.2 ∧
    (⟨y.2, Y y.2⟩ : TangentBundle I M) ∈ L ∧ ¬IsNondegenerateReturn Y y.1 y.2}
  have hS : IsCompact S := (isCompact_Icc.prod isCompact_univ).inter_right
    (isClosed_setOf_not_isNondegenerateReturn hY1 hL)
  -- They have least period equal to their return time: a shorter return would make them covers
  -- of a closed orbit of return time at most `T`, which are nondegenerate.
  have hSv : ∀ z ∈ S, 0 < z.1 ∧ z ∈ flowDomain Y ∧ flowOf Y z.1 z.2 = z.2 ∧
      ∀ t ∈ Ioo 0 z.1, flowOf Y t z.2 ≠ z.2 := by
    rintro ⟨t, x⟩ ⟨⟨⟨hTt, ht2⟩, -⟩, hper, hxL, hdeg⟩
    refine ⟨hT.trans_le hTt, hYc.mem_flowDomain t x, hper, fun s hs hs' ↦ hdeg ?_⟩
    rcases le_or_gt s T with hsT | hsT
    · exact hcov x s ⟨hs.1, hsT⟩ hs' hxL t ⟨hT.trans_le hTt, ht2⟩ hper
    · -- Then `t - s ∈ (0, T]` is a return time as well.
      have hneg : flowOf Y (-s) x = x := by
        have h := flowOf_neg_flowOf hY1 (hYc.mem_flowDomain s x)
        rwa [hs'] at h
      have hts : flowOf Y (t - s) x = x := by
        have h := (flowOf_add hY1 (hYc.mem_flowDomain t x) (hYc.mem_flowDomain (-s) _)).2
        rw [hper, hneg] at h
        rw [sub_eq_add_neg, ← h]
      exact hcov x (t - s) ⟨by linarith [hs.2], by linarith⟩ hts hxL t
        ⟨hT.trans_le hTt, ht2⟩ hper
  obtain ⟨n, W, hW, -, U', hU', hdense⟩ :=
    exists_dense_not_hasEigenvalue_returnDerivative_flowOf_add_of_isCompact hY hS hSv
      (N := univ) univ_mem
  -- A product neighbourhood `B × V` of `{0} × S` inside `U'`.
  rw [isCompact_singleton.nhdsSet_prod_eq hS, nhdsSet_singleton] at hU'
  obtain ⟨B, hB, V, hV, hBV⟩ := mem_prod_iff.1 hU'
  have hSV : S ⊆ interior V := subset_interior_iff_mem_nhdsSet.2 hV
  -- Outside `interior V`, the closed orbits of `Y` with velocity in `L` and return time in
  -- `(0, 2 T]` are nondegenerate, and this persists along the family `w ↦ Y + W · w`.
  set Q : Set (ℝ × M) := Icc 0 (2 * T) ×ˢ univ \ interior V
  have hQ : IsCompact Q := (isCompact_Icc.prod isCompact_univ).diff isOpen_interior
  have hfam : ContMDiff (𝓘(ℝ, Fin n → E).prod I) I.tangent 1
      (fun z : (Fin n → E) × M ↦ (⟨z.2, Y z.2 + W z.2 z.1⟩ : TangentBundle I M)) :=
    (hY.add_clm_apply_param hW).of_le (by simp)
  have hpersist := eventually_forall_velocity_mem_not_hasEigenvalue_returnDerivative
    (v := fun (w : Fin n → E) y ↦ Y y + W y w) hfam (a₀ := 0) hQ
    (fun z _ ↦ (isCompleteVectorField_of_compactSpace
      (hfam.apply_param (v := fun (w : Fin n → E) y ↦ Y y + W y w) 0)).mem_flowDomain z.1 z.2)
    hL (fun z _ _ hzL ↦ by simp only [map_zero, add_zero] at hzL ⊢; exact hL0' hzL)
    (fun z hz hpos hper hzL ↦ by
      simp only [map_zero, add_zero] at hper hzL ⊢
      rcases le_or_gt z.1 T with hzT | hzT
      · exact hcov z.2 z.1 ⟨hpos, hzT⟩ hper hzL z.1 ⟨hpos, by linarith⟩ hper
      · by_contra hdeg
        exact hz.2 (hSV ⟨⟨⟨hzT.le, hz.1.1.2⟩, mem_univ _⟩, hper, hzL, hdeg⟩))
  -- The perturbations `W · w` as `C^k` sections, depending linearly and so continuously on `w`.
  let Wsec : (Fin n → E) →ₗ[ℝ] Cₛ^k⟮I; E, TangentSpace (M := M) I⟯ :=
    { toFun w := ⟨fun x ↦ W x w, (hW w).of_le (by simp)⟩
      map_add' w w' := by ext x; simp
      map_smul' a w := by ext x; simp }
  have hWsec : Tendsto (fun w ↦ Y + Wsec w) (𝓝 0) (𝓝 Y) := by
    have h : Tendsto (fun w ↦ Y + Wsec w) (𝓝 0) (𝓝 (Y + Wsec 0)) :=
      (continuous_const.add Wsec.continuous_of_finiteDimensional).tendsto 0
    rwa [map_zero, add_zero] at h
  obtain ⟨O, hOG, hO, h0O⟩ := mem_nhds_iff.1 (inter_mem (inter_mem hpersist (hWsec h𝒰)) hB)
  obtain ⟨w, hwO, hwD⟩ := hdense.inter_open_nonempty O hO ⟨0, h0O⟩
  obtain ⟨⟨hwQ, hw𝒰⟩, hwB⟩ := hOG hwO
  have hZ : ⇑(Y + Wsec w) = fun y ↦ Y y + W y w := by
    ext y
    simp [Wsec]
  refine ⟨Y + Wsec w, hw𝒰, hZ ▸ hY.add_section (hW w), fun x t ht hper hxL ↦ ?_⟩
  rw [hZ] at hper hxL ⊢
  by_cases htx : (t, x) ∈ interior V
  · -- Near the degenerate orbits of `Y`, the parameter `w` is generic.
    obtain ⟨g, hg, hgv⟩ := exists_contMDiffAt_mvfderiv_ne_zero (I := I) (hL0' hxL) 1
    exact ⟨g, hg, hgv, hwD t x (hBV ⟨hwB, interior_subset htx⟩)
      ((isCompleteVectorField_of_compactSpace
        (hfam.apply_param (v := fun (w : Fin n → E) y ↦ Y y + W y w) w)).mem_flowDomain t x) hper g
      hg hgv⟩
  · exact hwQ (t, x) ⟨⟨⟨ht.1.le, ht.2⟩, mem_univ x⟩, htx⟩ ht.1 hper hxL

/-- **The step for covers of short closed orbits.** Let `X` be a smooth vector field whose closed
orbits of return time at most `T` through points with velocity in the closed set `L` of nonzero
vectors are nondegenerate. Then arbitrarily close to `X` in the `C^k` topology there is a smooth
field `Y` for which the closed orbits of return time at most `T` through points with velocity in
`L` are nondegenerate at all their returns up to time `2 T`. There are finitely many such closed
orbits of `X`; a generic flow-box dilation along each of them makes all its returns up to time
`2 T` nondegenerate without moving it, and since nondegenerate closed orbits are isolated
uniformly in the field, the corresponding closed orbits of `Y` are these orbits. -/
private theorem exists_smooth_forall_isNondegenerateReturn_cover (hk : 1 ≤ k)
    (hL : IsClosed L) (hL0 : L ⊆ zeroSectionCompl E (TangentSpace (M := M) I)) {T : ℝ}
    {X : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯}
    (hX : ContMDiff I I.tangent ∞ fun x ↦ (⟨x, X x⟩ : TangentBundle I M))
    (hXT : ∀ x, ∀ t ∈ Ioc 0 T, flowOf X t x = x → (⟨x, X x⟩ : TangentBundle I M) ∈ L →
      IsNondegenerateReturn X t x) :
    letI := finiteAtlasNormedAddCommGroup (𝕜 := ℝ) k e U hU hK
    ∀ 𝒰 ∈ 𝓝 X, ∃ Y ∈ 𝒰, (ContMDiff I I.tangent ∞ fun x ↦ (⟨x, Y x⟩ : TangentBundle I M)) ∧
      ∀ x, ∀ s ∈ Ioc 0 T, flowOf Y s x = x → (⟨x, Y x⟩ : TangentBundle I M) ∈ L →
        ∀ t ∈ Ioc 0 (2 * T), flowOf Y t x = x → IsNondegenerateReturn Y t x := by
  classical
  let := finiteAtlasNormedAddCommGroup (𝕜 := ℝ) k e U hU hK
  let := finiteAtlasNormedSpace (𝕜 := ℝ) k e U hU hK
  have := completeSpace_finiteAtlas (𝕜 := ℝ) k e U hU hK
  intro 𝒰 h𝒰
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have hL0' {x : M} {w : TangentSpace I x} (h : (⟨x, w⟩ : TangentBundle I M) ∈ L) : w ≠ 0 :=
    (mem_zeroSectionCompl (F := E) (E := TangentSpace (M := M) I)).1 (hL0 h)
  have h1 (Z : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯) :
      CMDiff 1 (fun x ↦ (⟨x, Z x⟩ : TangentBundle I M)) :=
    Z.contMDiff.of_le (by exact_mod_cast hk)
  have hc (Z : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯) := isCompleteVectorField_of_compactSpace (h1 Z)
  -- The `C^k` vector fields form a jointly `C¹` family, indexed by themselves.
  have hev : ContMDiff (𝓘(ℝ, Cₛ^k⟮I; E, TangentSpace (M := M) I⟯).prod I) I.tangent 1
      (fun z : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯ × M ↦ (⟨z.2, z.1 z.2⟩ : TangentBundle I M)) :=
    (contMDiff_totalSpace_eval_finiteAtlas k e U hU hK).of_le (by exact_mod_cast hk)
  have hflowX : Continuous fun y : ℝ × M ↦ flowOf X y.1 y.2 := by
    have h := (contMDiffOn_flowOf le_rfl (h1 X)).continuousOn
    rwa [(hc X).flowDomain_eq_univ, continuousOn_univ] at h
  -- The points with velocity in `L` form a compact set on which `X` does not vanish, so the
  -- return times of `X` through them are bounded below by some `ε > 0`.
  set KL : Set M := {x | (⟨x, X x⟩ : TangentBundle I M) ∈ L}
  have hKL : IsCompact KL := (hL.preimage (h1 X).continuous).isCompact
  obtain ⟨ε, hε, hεev⟩ := exists_pos_eventually_period_le_of_isCompact_param
    (v := fun (Z : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯) x ↦ Z x) hev hKL (a₀ := X)
    fun x hx ↦ hL0' hx
  have hεX : ∀ x ∈ KL, ∀ t > 0, flowOf X t x = x → ε ≤ t := fun x hx t ht hper ↦
    hεev.self_of_nhds.self_of_nhdsSet x hx t ht ((hc X).mem_flowDomain t x) hper
  -- The closed orbits of `X` of return time in `[ε, T]` through `KL` are nondegenerate, hence
  -- lie on finitely many trajectories, of points `y.2` with return time `y.1` and least period
  -- `τ y`.
  set Csh : Set (ℝ × M) := Icc ε T ×ˢ KL
  have hCsh : IsCompact Csh := isCompact_Icc.prod hKL
  obtain ⟨F, hFS, hF⟩ := exists_finset_forall_fst_eq_and_exists_flowOf_eq_snd (h1 X) hCsh
    (fun z _ ↦ (hc X).mem_flowDomain z.1 z.2)
    fun z hz hper ↦ hXT z.2 z.1 ⟨hε.trans_le hz.1.1, hz.1.2⟩ hper hz.2
  have hτex : ∀ y ∈ F, ∃ τ ∈ Ioc 0 y.1, flowOf X τ y.2 = y.2 ∧
      ∀ s ∈ Ioo 0 τ, flowOf X s y.2 ≠ y.2 := fun y hy ↦
    exists_mem_Ioc_flowOf_eq_and_forall_mem_Ioo_flowOf_ne (h1 X)
      (hε.trans_le (hFS y hy).1.1.1) ((hc X).mem_flowDomain _ _) (hFS y hy).2
      (hL0' (hFS y hy).1.2)
  choose! τ hτ hτper hτmin using hτex
  -- A field `Z` agreeing with `X` along these trajectories has the same trajectories there.
  have htraj {Z : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯} {y : ℝ × M} (hy : y ∈ F)
      (hZ : ∀ s ∈ Icc 0 (τ y), Z (flowOf X s y.2) = X (flowOf X s y.2)) (r : ℝ) :
      flowOf Z r y.2 = flowOf X r y.2 :=
    (flowOf_eq_of_forall_mem_Icc_eq (h1 X) (h1 Z) (hτ y hy).1 ((hc X).mem_flowDomain _ _)
      (hτper y hy) hZ r).2
  -- **Isolation.** For every field `Z` near `X` agreeing with `X` along these trajectories,
  -- the closed orbits of `Z` near those of `X` lie on these trajectories.
  set CX : Set (ℝ × M) := {y ∈ Csh | flowOf X y.1 y.2 = y.2}
  have hCX : IsCompact CX := hCsh.inter_right (isClosed_eq hflowX continuous_snd)
  have hiso : ∀ᶠ w : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯ × (ℝ × M) in
      𝓝ˢ (({X} : Set Cₛ^k⟮I; E, TangentSpace (M := M) I⟯) ×ˢ CX),
      (∀ y ∈ F, ∀ s ∈ Icc 0 (τ y), w.1 (flowOf X s y.2) = X (flowOf X s y.2)) →
      flowOf w.1 w.2.1 w.2.2 = w.2.2 → ∃ y ∈ F, ∃ r, flowOf w.1 r y.2 = w.2.2 := by
    refine eventually_nhdsSet_iff_forall.2 ?_
    rintro ⟨Z₀, t, x⟩ ⟨hZ₀, ⟨⟨htε, htT⟩, hxL⟩, hper⟩
    rw [show Z₀ = X from hZ₀]
    obtain ⟨y, hyF, rfl, r, -, hr⟩ := hF (t, x) ⟨⟨htε, htT⟩, hxL⟩ hper
    dsimp only at hr
    obtain ⟨g, hg, hgv, hnd⟩ := hXT x y.1 ⟨hε.trans_le htε, htT⟩ hper hxL
    filter_upwards [eventually_fst_eq_and_exists_flowOf_eq_snd_param hev
      (v := fun (Z : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯) x ↦ Z x) (a₀ := X)
      ((hc X).mem_flowDomain _ _) hper hg hgv hnd] with ⟨Z, t', x'⟩ hZ hagree hper'
    dsimp only at hZ hper' ⊢
    -- The trajectory of `y.2` under `Z` is that under `X`, so `x` returns at time `y.1`.
    have hZr (s : ℝ) : flowOf Z s y.2 = flowOf X s y.2 := htraj hyF (hagree y hyF) s
    have hxZ : flowOf Z r y.2 = x := (hZr r).trans hr
    have hperZ : flowOf Z y.1 x = x :=
      calc flowOf Z y.1 x = flowOf Z y.1 (flowOf Z r y.2) := by rw [hxZ]
        _ = flowOf Z (r + y.1) y.2 :=
          (flowOf_add (h1 Z) ((hc Z).mem_flowDomain _ _) ((hc Z).mem_flowDomain _ _)).2
        _ = flowOf X (r + y.1) y.2 := hZr _
        _ = flowOf X y.1 (flowOf X r y.2) :=
          (flowOf_add (h1 X) ((hc X).mem_flowDomain _ _) ((hc X).mem_flowDomain _ _)).2.symm
        _ = x := by rw [hr, hper]
    obtain ⟨-, s, -, hs⟩ := hZ hperZ ((hc Z).mem_flowDomain _ _) hper'
    refine ⟨y, hyF, r + s, ?_⟩
    rw [← (flowOf_add (h1 Z) ((hc Z).mem_flowDomain _ _) ((hc Z).mem_flowDomain _ _)).2, hxZ, hs]
  rw [isCompact_singleton.nhdsSet_prod_eq hCX, nhdsSet_singleton] at hiso
  obtain ⟨pa, hpa, pb, hpb, hpab⟩ := Filter.eventually_prod_iff.1 hiso
  set V : Set (ℝ × M) := interior {z | pb z}
  have hCXV : CX ⊆ V := subset_interior_iff_mem_nhdsSet.2 hpb
  -- **No other short closed orbits.** For fields near `X`, the closed orbits of return time at
  -- most `T` through points with velocity in `L` lie in `V`.
  set Q : Set (ℝ × M) := Icc 0 T ×ˢ univ \ V
  have hQ : IsCompact Q := (isCompact_Icc.prod isCompact_univ).diff isOpen_interior
  have husc := eventually_forall_velocity_mem_flowOf_ne hev
    (v := fun (Z : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯) x ↦ Z x) (a₀ := X) hQ
    (fun z _ ↦ (hc X).mem_flowDomain z.1 z.2) hL (fun z _ _ hzL ↦ hL0' hzL)
    fun z hz hpos hper hzL ↦ hz.2 (hCXV ⟨⟨⟨hεX z.2 hzL z.1 hpos hper, hz.1.1.2⟩, hzL⟩, hper⟩)
  -- **The perturbation**, one trajectory at a time.
  set γ : ℝ × M → Set M := fun y ↦ (fun s ↦ flowOf X s y.2) '' Icc 0 (τ y)
  have hγ (y : ℝ × M) : IsClosed (γ y) :=
    (isCompact_Icc.image (hflowX.comp (continuous_id.prodMk continuous_const))).isClosed
  set Win : ℝ × M → Set Cₛ^k⟮I; E, TangentSpace (M := M) I⟯ := fun y ↦
    {Z | Icc (τ y) (2 * T) ×ˢ {y.2} ⊆ flowDomain Z ∧ ∀ z ∈ Icc (τ y) (2 * T) ×ˢ {y.2},
      flowOf Z z.1 z.2 = z.2 → IsNondegenerateReturn Z z.1 z.2}
  have hWin (y : ℝ × M) : IsOpen (Win y) :=
    isOpen_setOf_subset_flowDomain_and_forall_not_hasEigenvalue_returnDerivative hev
      (v := fun (Z : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯) x ↦ Z x)
      (isCompact_Icc.prod isCompact_singleton)
  have hind : ∀ F' : Finset (ℝ × M), F' ⊆ F → ∀ 𝒱 ∈ 𝓝 X,
      ∃ Y ∈ 𝒱, (ContMDiff I I.tangent ∞ fun x ↦ (⟨x, Y x⟩ : TangentBundle I M)) ∧
        (∀ y ∈ F, ∀ s ∈ Icc 0 (τ y), Y (flowOf X s y.2) = X (flowOf X s y.2)) ∧
        ∀ y ∈ F', Y ∈ Win y := by
    intro F'
    induction F' using Finset.induction_on with
    | empty => exact fun _ 𝒱 h𝒱 ↦ ⟨X, mem_of_mem_nhds h𝒱, hX, fun _ _ _ _ ↦ rfl, by simp⟩
    | insert i F' hi ih =>
      intro hsub 𝒱 h𝒱
      have hiF := hsub (Finset.mem_insert_self i F')
      obtain ⟨Y, hY𝒱, hY, hYa, hYw⟩ :=
        ih ((Finset.subset_insert _ _).trans hsub) (interior 𝒱) (interior_mem_nhds.2 h𝒱)
      -- The point `i.2` has least period `τ i` under `Y`, as under `X`.
      have hYi (r : ℝ) := htraj hiF (hYa i hiF) r
      have hYper : flowOf Y (τ i) i.2 = i.2 := (hYi _).trans (hτper i hiF)
      have hYmin : ∀ s ∈ Ioo 0 (τ i), flowOf Y s i.2 ≠ i.2 := fun s hs ↦
        (hYi s).symm ▸ hτmin i hiF s hs
      -- Perturb away from the trajectories not through `i.2`.
      set N : Set M := {q | ∀ y ∈ F, i.2 ∉ γ y → q ∉ γ y}
      have hN : N ∈ 𝓝 i.2 := by
        refine (Filter.eventually_all_finset F).2 fun y _ ↦ ?_
        by_cases hiy : i.2 ∈ γ y
        · exact Filter.Eventually.of_forall fun _ h ↦ absurd hiy h
        · filter_upwards [(hγ y).isOpen_compl.mem_nhds hiy] with q hq _ using hq
      obtain ⟨W, hW, ⟨KW, hKWN, -, hWK⟩, hWorb, C, hC, hgood⟩ :=
        exists_contMDiff_eventually_not_hasEigenvalue_returnDerivative_add_smul hY (hτ i hiF).1
          ((hc Y).mem_flowDomain _ _) hYper hYmin hN
      let Wsec : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯ := ⟨W, hW.of_le (by simp)⟩
      -- A generic small multiple keeps the field in `𝒱` and the windows already obtained.
      set 𝒲 := interior 𝒱 ∩ ⋂ y ∈ F', Win y
      have h𝒲 : IsOpen 𝒲 := isOpen_interior.inter (isOpen_biInter_finset fun y _ ↦ hWin y)
      have hA : IsOpen {a : ℝ | Y + a • Wsec ∈ 𝒲} :=
        h𝒲.preimage (continuous_const.add (continuous_id.smul continuous_const))
      obtain ⟨a, haA, haC⟩ := (hC.dense_compl ℝ).inter_open_nonempty _ hA
        ⟨0, by simpa using ⟨hY𝒱, mem_iInter₂.2 hYw⟩⟩
      obtain ⟨ha𝒱, haW⟩ := haA
      have hYa' : ⇑(Y + a • Wsec) = ⇑Y + a • W := by
        ext x
        simp [Wsec]
      -- The perturbation vanishes along all the trajectories.
      have hW0 : ∀ y ∈ F, ∀ s ∈ Icc 0 (τ y), W (flowOf X s y.2) = 0 := by
        intro y hy s hs
        by_cases hiy : i.2 ∈ γ y
        · -- The trajectory through `i.2`, along which `W` vanishes.
          obtain ⟨r₀, -, hr₀⟩ := hiy
          obtain ⟨r, hr, hrs⟩ := (periodic_flowOf_of_flowOf_eq (h1 X) ((hc X).mem_flowDomain _ _)
            (hτper i hiF)).exists_mem_Ico₀ (hτ i hiF).1 (s - r₀)
          have hs' : flowOf X (s - r₀) i.2 = flowOf X s y.2 := by
            rw [← hr₀, (flowOf_add (h1 X) ((hc X).mem_flowDomain _ _)
              ((hc X).mem_flowDomain _ _)).2, add_sub_cancel]
          rw [← hs', hrs, ← hYi r]
          exact hWorb r (Ico_subset_Icc_self hr)
        · exact hWK _ fun hK ↦ hKWN hK y hy hiy ⟨s, hs, rfl⟩
      refine ⟨Y + a • Wsec, interior_subset ha𝒱, hYa' ▸ hY.add_section hW.const_smul_section,
        fun y hy s hs ↦ ?_, fun y hy ↦ ?_⟩
      · rw [hYa', Pi.add_apply, Pi.smul_apply, hW0 y hy s hs, smul_zero, add_zero, hYa y hy s hs]
      rcases Finset.mem_insert.1 hy with rfl | hy
      · -- The new window, from the generic dilation along the trajectory of `i.2`.
        refine ⟨fun z _ ↦ (hc _).mem_flowDomain z.1 z.2, ?_⟩
        rintro ⟨t, x⟩ ⟨⟨hτt, ht2⟩, rfl⟩ hper
        rw [hYa'] at hper ⊢
        have hvx : (⇑Y + a • W) y.2 ≠ 0 := by
          have h0 := hW0 y hiF 0 ⟨le_rfl, (hτ y hiF).1.le⟩
          rw [flowOf_zero] at h0
          rw [Pi.add_apply, Pi.smul_apply, h0, smul_zero, add_zero,
            ← flowOf_zero (⇑X) y.2, hYa y hiF 0 ⟨le_rfl, (hτ y hiF).1.le⟩, flowOf_zero]
          exact hL0' (hFS y hiF).1.2
        obtain ⟨g, hg, hgv⟩ := exists_contMDiffAt_mvfderiv_ne_zero (I := I) hvx 1
        exact ⟨g, hg, hgv, (hgood a haC (2 * T)).self_of_nhds t
          ⟨(hτ y hiF).1.trans_le hτt, ht2⟩ ((isCompleteVectorField_of_compactSpace
            (hYa' ▸ h1 (Y + a • Wsec))).mem_flowDomain _ _) hper g hg hgv⟩
      · exact mem_iInter₂.1 haW y hy
  -- **Conclusion.** The returns up to `2 T` of the short closed orbits of the perturbed field are
  -- returns of the points `y.2`, where the windows apply.
  obtain ⟨Y, ⟨⟨hY𝒰, hYpa⟩, hYusc⟩, hY, hYa, hYw⟩ :=
    hind F subset_rfl _ (inter_mem (inter_mem h𝒰 hpa) husc)
  refine ⟨Y, hY𝒰, hY, fun x s hs hpers hxL t ht hper ↦ ?_⟩
  have hsV : (s, x) ∈ V := by
    by_contra hsV
    exact hYusc (s, x) ⟨⟨⟨hs.1.le, hs.2⟩, mem_univ x⟩, hsV⟩ hs.1 ((hc Y).mem_flowDomain _ _)
      hpers hxL
  obtain ⟨y, hyF, r, hr⟩ := hpab hYpa (interior_subset hsV) hYa hpers
  dsimp only at hr
  have hyper : flowOf Y t y.2 = y.2 := by
    have hback := flowOf_neg_flowOf (h1 Y) ((hc Y).mem_flowDomain r y.2)
    rw [hr] at hback
    rw [← hback]
    exact (flowOf_flowOf_of_flowOf_eq (h1 Y) ((hc Y).mem_flowDomain t x) hper).2
  have hτt : τ y ≤ t := by
    by_contra hlt
    exact hτmin y hyF t ⟨ht.1, not_le.1 hlt⟩ ((htraj hyF (hYa y hyF) t).symm.trans hyper)
  rw [← hr]
  exact exists_not_hasEigenvalue_returnDerivative_flowOf (h1 Y) (hc Y) hyper
    ((hYw y hyF).2 (t, y.2) ⟨⟨hτt, ht.2⟩, rfl⟩ hyper) r

/-- **Doubling the period bound.** A smooth vector field whose closed orbits of return time at most
`T` through points with velocity in `L` are nondegenerate is a limit of smooth vector fields whose
closed orbits of return time at most `2 T` through points with velocity in `L` are
nondegenerate. -/
private theorem mem_closure_setOf_forall_isNondegenerateReturn_two_mul (hk : 1 ≤ k)
    (hL : IsClosed L) (hL0 : L ⊆ zeroSectionCompl E (TangentSpace (M := M) I)) {T : ℝ}
    (hT : 0 < T) {X : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯}
    (hX : ContMDiff I I.tangent ∞ fun x ↦ (⟨x, X x⟩ : TangentBundle I M))
    (hXT : ∀ x, ∀ t ∈ Ioc 0 T, flowOf X t x = x → (⟨x, X x⟩ : TangentBundle I M) ∈ L →
      IsNondegenerateReturn X t x) :
    letI := finiteAtlasNormedAddCommGroup (𝕜 := ℝ) k e U hU hK
    X ∈ closure {Z : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯ |
      (ContMDiff I I.tangent ∞ fun x ↦ (⟨x, Z x⟩ : TangentBundle I M)) ∧
        ∀ x, ∀ t ∈ Ioc 0 (2 * T), flowOf Z t x = x → (⟨x, Z x⟩ : TangentBundle I M) ∈ L →
          IsNondegenerateReturn Z t x} := by
  let := finiteAtlasNormedAddCommGroup (𝕜 := ℝ) k e U hU hK
  refine mem_closure_iff_nhds.2 fun 𝒰 h𝒰 ↦ ?_
  obtain ⟨Y, hY𝒰, hY, hYcov⟩ := exists_smooth_forall_isNondegenerateReturn_cover hK hk hL hL0 hX
    hXT (interior 𝒰) (interior_mem_nhds.2 h𝒰)
  obtain ⟨Z, hZ𝒰, hZ, hZT⟩ := exists_smooth_forall_isNondegenerateReturn_two_mul hK hL hL0 hT hY
    hYcov (interior 𝒰) (isOpen_interior.mem_nhds hY𝒰)
  exact ⟨Z, interior_subset hZ𝒰, hZ, hZT⟩

/-- Every smooth vector field is a limit of `C^k` vector fields whose closed orbits of return
time at most `A` through points with velocity in `L` are nondegenerate: start from the period bound
of `TauCeti.exists_pos_forall_isNondegenerateReturn` and double it until it exceeds `A`. -/
private theorem mem_closure_setOf_forall_isNondegenerateReturn (hk : 1 ≤ k) (hL : IsClosed L)
    (hL0 : L ⊆ zeroSectionCompl E (TangentSpace (M := M) I))
    {X : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯}
    (hX : ContMDiff I I.tangent ∞ fun x ↦ (⟨x, X x⟩ : TangentBundle I M)) (A : ℝ) :
    letI := finiteAtlasNormedAddCommGroup (𝕜 := ℝ) k e U hU hK
    X ∈ closure {Z : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯ |
      ∀ x, ∀ t ∈ Ioc 0 A, flowOf Z t x = x → (⟨x, Z x⟩ : TangentBundle I M) ∈ L →
        IsNondegenerateReturn Z t x} := by
  let := finiteAtlasNormedAddCommGroup (𝕜 := ℝ) k e U hU hK
  obtain ⟨ε, hε, hXε⟩ := exists_pos_forall_isNondegenerateReturn (hX.of_le (by simp)) hL hL0
  set S : ℕ → Set Cₛ^k⟮I; E, TangentSpace (M := M) I⟯ := fun n ↦ {Z |
    (ContMDiff I I.tangent ∞ fun x ↦ (⟨x, Z x⟩ : TangentBundle I M)) ∧
      ∀ x, ∀ t ∈ Ioc 0 (2 ^ n * ε), flowOf Z t x = x → (⟨x, Z x⟩ : TangentBundle I M) ∈ L →
        IsNondegenerateReturn Z t x}
  have hS : ∀ n, X ∈ closure (S n) := by
    intro n
    induction n with
    | zero => exact subset_closure ⟨hX, by simpa using hXε⟩
    | succ n ih =>
      refine closure_minimal (s := S n) ?_ isClosed_closure ih
      rintro Z ⟨hZs, hZw⟩
      have h := mem_closure_setOf_forall_isNondegenerateReturn_two_mul (e := e) (hU := hU) hK hk
        hL hL0 (mul_pos (pow_pos two_pos n) hε) hZs hZw
      rwa [← mul_assoc, ← pow_succ'] at h
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (A / ε) one_lt_two
  have hA : A ≤ 2 ^ n * ε := ((div_lt_iff₀ hε).1 hn).le
  refine closure_mono (s := S n) ?_ (hS n)
  rintro Z ⟨-, hZw⟩ x t ht
  exact hZw x t ⟨ht.1, ht.2.trans hA⟩

end VectorFieldSpace

section Dense

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [CompactSpace M]
  (k : ℕ) {κ : Type*} (e : κ → Trivialization E (π E (TangentSpace (M := M) I)))
  [∀ j, MemTrivializationAtlas (e j)]
  (U : κ → Opens M) (hU : ∀ j, (U j : Set M) ⊆ (e j).baseSet)

/-- **Closed orbits with velocity in a closed set are generically nondegenerate.** Let `M` be a
compact Hausdorff boundaryless smooth manifold modelled on a finite-dimensional real space,
`k ≥ 1`, and give the `C^k` vector fields on `M` the frame topology of any covering system of
smooth frames. For every closed set `L` of nonzero tangent vectors and every `A`, the `C^k` vector
fields all of whose closed orbits with return time in `(0, A]`, multiple covers included, through a
point with velocity in `L` are nondegenerate form a dense set. It is also open
(`TauCeti.isOpen_setOf_forall_velocity_mem_not_hasEigenvalue_returnDerivative`). -/
theorem dense_setOf_forall_velocity_mem_not_hasEigenvalue_returnDerivative (hk : 1 ≤ k)
    (hcover : ∀ y : M, ∃ j, y ∈ U j) {L : Set (TangentBundle I M)} (hL : IsClosed L)
    (hL0 : L ⊆ zeroSectionCompl E (TangentSpace (M := M) I)) (A : ℝ) :
    letI := frameTopology (I := I) (n := k) e U hU
    Dense {X : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯ | ∀ x, ∀ t ∈ Ioc 0 A, flowOf X t x = x →
      (⟨x, X x⟩ : TangentBundle I M) ∈ L → ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x ∧
        mvfderiv I g x (X x) ≠ 0 ∧ ¬(returnDerivative X g t x).HasEigenvalue 1} := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  -- The frame topology is that of the norm of a finite chart-frame atlas, in which the smooth
  -- fields are dense.
  obtain ⟨N, r, c, K, hK⟩ := exists_finite_compact_chart_cover_of_opens_cover (I := I) U hcover
  rw [← frameTopology_eq_of_extChartAt_interior_cover (n := k) (fun i ↦ e (r i))
    (fun i ↦ U (r i)) (fun i ↦ hU (r i)) hK e U hU hcover]
  let := finiteAtlasNormedAddCommGroup (𝕜 := ℝ) k (fun i ↦ e (r i)) (fun i ↦ U (r i))
    (fun i ↦ hU (r i)) hK
  have hsmooth := dense_setOf_contMDiff (I := I) (N := k) (fun i ↦ e (r i)) (fun i ↦ U (r i))
    (fun i ↦ hU (r i))
  exact dense_closure.1 (hsmooth.mono fun X hX ↦
    mem_closure_setOf_forall_isNondegenerateReturn (e := fun i ↦ e (r i))
      (hU := fun i ↦ hU (r i)) hK hk hL hL0 hX A)

/-- **The Kupka–Smale theorem for closed orbits.** Let `M` be a compact Hausdorff boundaryless
smooth manifold modelled on a finite-dimensional real space, `k ≥ 1`, and give the `C^k` vector
fields on `M` the frame topology of any covering system of smooth frames. The `C^k` vector fields
all of whose nonstationary closed orbits are nondegenerate at every positive return time, multiple
covers included, form a residual set. -/
theorem setOf_forall_ne_zero_not_hasEigenvalue_returnDerivative_mem_residual (hk : 1 ≤ k)
    (hcover : ∀ y : M, ∃ j, y ∈ U j) :
    letI := frameTopology (I := I) (n := k) e U hU
    {X : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯ | ∀ x, X x ≠ 0 → ∀ t > 0, flowOf X t x = x →
      ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x ∧ mvfderiv I g x (X x) ≠ 0 ∧
        ¬(returnDerivative X g t x).HasEigenvalue 1} ∈
        residual Cₛ^k⟮I; E, TangentSpace (M := M) I⟯ :=
  (setOf_forall_ne_zero_not_hasEigenvalue_returnDerivative_mem_residual_iff k e U hU hk hcover).2
    fun _ hL hL0 A ↦
      dense_setOf_forall_velocity_mem_not_hasEigenvalue_returnDerivative k e U hU hk hcover hL hL0 A

/-- **Generic vector fields have nondegenerate closed orbits.** Let `M` be a compact Hausdorff
boundaryless smooth manifold modelled on a finite-dimensional real space, `k ≥ 1`, and give the
`C^k` vector fields on `M` the frame topology of any covering system of smooth frames. The `C^k`
vector fields all of whose nonstationary closed orbits are nondegenerate at every positive return
time, multiple covers included, form a dense set. -/
theorem dense_setOf_forall_ne_zero_not_hasEigenvalue_returnDerivative (hk : 1 ≤ k)
    (hcover : ∀ y : M, ∃ j, y ∈ U j) :
    letI := frameTopology (I := I) (n := k) e U hU
    Dense {X : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯ | ∀ x, X x ≠ 0 → ∀ t > 0, flowOf X t x = x →
      ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x ∧ mvfderiv I g x (X x) ≠ 0 ∧
        ¬(returnDerivative X g t x).HasEigenvalue 1} := by
  let := frameTopology (I := I) (n := k) e U hU
  have := baireSpace_frameTopology (I := I) (n := k) e U hU hcover
  exact dense_of_mem_residual
    (setOf_forall_ne_zero_not_hasEigenvalue_returnDerivative_mem_residual k e U hU hk hcover)

end Dense

end TauCeti
