/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Persistence
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Evaluation
public import TauCeti.Topology.VectorBundle.ZeroSection
import TauCeti.Geometry.Manifold.Flow.Complete
import TauCeti.Geometry.Manifold.Flow.RestPoint
import TauCeti.Geometry.Manifold.VectorBundle.Section.CompletelyMetrizable
import TauCeti.Topology.FiberBundle.Countable
import TauCeti.Topology.FiberBundle.LocallyCompact
import TauCeti.Topology.FiberBundle.Separation

/-!
# Nondegenerate closed orbits are an open and `Gδ` condition on `C^k` vector fields

Let `M` be a compact Hausdorff boundaryless smooth manifold modelled on a finite-dimensional real
space, and `k ≥ 1`. The `C^k` vector fields on `M` are the `C^k` sections
`Cₛ^k⟮I; E, TangentSpace I⟯` of the tangent bundle, with the frame topology
`ContMDiffSection.frameTopology` of any covering system of smooth frames. On a compact manifold
this topology does not depend on the frame system
(`ContMDiffSection.frameTopology_eq_of_extChartAt_interior_cover`), and it is the topology of the
Banach norm of any finite chart-frame atlas (`ContMDiffSection.finiteAtlasNormedAddCommGroup`,
`ContMDiffSection.completeSpace_finiteAtlas`). For such a norm, evaluation `(X, x) ↦ X x` is
jointly `C^k` (`ContMDiffSection.contMDiff_totalSpace_eval_finiteAtlas`), so the tautological
family `X ↦ X`, indexed by the space of all `C^k` vector fields, is a jointly `C¹` family of vector
fields indexed by a Banach space, to which the persistence results of
`TauCeti.Geometry.Manifold.Flow.Persistence` apply. Every `C¹` vector field on a compact manifold
is complete, so no flow-domain conditions remain.

A closed orbit of `X` through `x` with return time `t` is *nondegenerate* when, for some local
section `{g = g x}` transverse to `X` at `x`, `1` is not an eigenvalue of the linearized return map
`TauCeti.returnDerivative X g t x`; by `TauCeti.hasEigenvalue_returnDerivative_iff` this does not
depend on the section or on the point of the orbit. A zero of `X` solves `Φ_t(x) = x` for every `t`
and has no transverse section, so it is never nondegenerate.

* **Compact windows.** For every compact set `S` of pairs `(t, x)`, the `C^k` vector fields all of
  whose closed-orbit solutions `Φ_t(x) = x` in `S` are nondegenerate form an open set
  (`TauCeti.isOpen_setOf_forall_not_hasEigenvalue_returnDerivative`). A window
  `S = [a, b] × K` contains the multiple covers of a closed orbit whose return times lie in
  `[a, b]`, so iterates are included.
* **Bounded periods.** For every compact set `K ⊆ M` and every `A`, the `C^k` vector fields all of
  whose closed orbits through `K` with return time in `(0, A]` are nondegenerate form an open set
  (`TauCeti.isOpen_setOf_forall_not_hasEigenvalue_returnDerivative_period_le`). For
  `A > 0` such a field has no zero on `K`, so near it the positive return times through `K` are
  bounded below by some `ε > 0` (`TauCeti.exists_pos_eventually_period_le_of_isCompact_param`),
  which reduces this to the window `[ε, A] × K`.
* **Velocity windows.** For every closed set `L` of tangent vectors and every `A`, the `C^k`
  vector fields `X` all of whose closed orbits with return time in `(0, A]` through a point `x`
  with velocity `X x ∈ L` are nondegenerate form an open set
  (`TauCeti.isOpen_setOf_forall_velocity_mem_not_hasEigenvalue_returnDerivative`). Here `X` may
  have zeros anywhere. A zero of `X` is a closed orbit of every return time with no transverse
  section, so for `A > 0` a field of this set has no zero velocity in `L`, and near a point of
  nonzero velocity short positive return times do not occur
  (`TauCeti.eventually_forall_velocity_mem_not_hasEigenvalue_returnDerivative`).
* **The `Gδ` set of closed-return nondegenerate fields.** The `C^k` vector fields all of whose
  nonstationary closed orbits are nondegenerate at every positive return time, multiple covers
  included, form a `Gδ` set
  (`TauCeti.isGδ_setOf_forall_ne_zero_not_hasEigenvalue_returnDerivative`). The nonzero tangent
  vectors are a countable union of compact sets `L m` (`TauCeti.isSigmaCompact_zeroSectionCompl`),
  and the set is the intersection of the velocity windows of `L m` and return times at most `n`,
  over all `m` and `n`.
* **Reduction to density.** Since the space of `C^k` vector fields is a Baire space
  (`ContMDiffSection.baireSpace_frameTopology`), that set is residual if and only if every velocity
  window of a closed set of nonzero tangent vectors is dense
  (`TauCeti.setOf_forall_ne_zero_not_hasEigenvalue_returnDerivative_mem_residual_iff`). This
  density is the perturbation half of the Kupka–Smale theorem for closed orbits, and it is not
  proved here.

These are the openness statements of the Kupka–Smale argument for closed orbits, stated on the
space of all `C^k` vector fields rather than for a finite-dimensional family of perturbations.

## Main results

* `TauCeti.isOpen_setOf_forall_not_hasEigenvalue_returnDerivative`: the `C^k` vector
  fields whose closed orbits in a compact window are nondegenerate form an open set.
* `TauCeti.isOpen_setOf_forall_not_hasEigenvalue_returnDerivative_period_le`: the `C^k`
  vector fields whose closed orbits through a compact set with return time at most `A` are
  nondegenerate form an open set.
* `TauCeti.isOpen_setOf_forall_velocity_mem_not_hasEigenvalue_returnDerivative`: the `C^k`
  vector fields whose closed orbits with return time at most `A` and velocity in a closed set are
  nondegenerate form an open set.
* `TauCeti.isGδ_setOf_forall_ne_zero_not_hasEigenvalue_returnDerivative`: the `C^k` vector fields
  whose nonstationary closed orbits are all nondegenerate form a `Gδ` set.
* `TauCeti.setOf_forall_ne_zero_not_hasEigenvalue_returnDerivative_mem_residual_iff`: that set is
  residual if and only if every velocity window is dense.

## References

* M. M. Peixoto, *On an approximation theorem of Kupka and Smale*, J. Differential Equations 3
  (1967), 214–227, §2.
* J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*, Springer 1982, Chapter 3, §§3–4
  (persistence of closed orbits and the Kupka–Smale theorem).
-/

public section

noncomputable section

open Bundle Manifold Set Filter TopologicalSpace ContMDiffSection
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] [CompactSpace M]

section FiniteAtlas

variable {k : ℕ} {ι : Type*} [Fintype ι]
  {e : ι → Trivialization E (π E (TangentSpace (M := M) I))}
  [∀ i, MemTrivializationAtlas (e i)]
  {U : ι → Opens M} {hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet}
  {c : ∀ i, U i} {K : ∀ i, Compacts (extChartAt I (c i)).target}
  (hK : ∀ y : M, ∃ i, ∃ hyU : y ∈ U i,
    ∃ hy : (⟨y, hyU⟩ : U i) ∈ (extChartAt I (c i)).source,
      (⟨extChartAt I (c i) ⟨y, hyU⟩, (extChartAt I (c i)).map_source hy⟩ :
        (extChartAt I (c i)).target) ∈ interior (K i : Set (extChartAt I (c i)).target))

include hK

/-- The closed-orbit solutions of `X₀` in a compact window `S` that are all nondegenerate stay
nondegenerate for every `C^k` vector field `X` near `X₀` (`k ≥ 1`) in a finite-atlas `C^k`
norm. -/
private theorem eventually_forall_not_hasEigenvalue_returnDerivative_finiteAtlas (hk : 1 ≤ k)
    {S : Set (ℝ × M)} (hS : IsCompact S) {X₀ : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯}
    (hX₀ : ∀ x ∈ S, flowOf X₀ x.1 x.2 = x.2 → ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x.2 ∧
      mvfderiv I g x.2 (X₀ x.2) ≠ 0 ∧ ¬(returnDerivative X₀ g x.1 x.2).HasEigenvalue 1) :
    letI := finiteAtlasNormedAddCommGroup (𝕜 := ℝ) k e U hU hK
    ∀ᶠ X : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯ in 𝓝 X₀, ∀ x ∈ S, flowOf X x.1 x.2 = x.2 →
      ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x.2 ∧ mvfderiv I g x.2 (X x.2) ≠ 0 ∧
        ¬(returnDerivative X g x.1 x.2).HasEigenvalue 1 := by
  let := finiteAtlasNormedAddCommGroup (𝕜 := ℝ) k e U hU hK
  let := finiteAtlasNormedSpace (𝕜 := ℝ) k e U hU hK
  have := completeSpace_finiteAtlas (𝕜 := ℝ) k e U hU hK
  filter_upwards [eventually_subset_flowDomain_and_forall_not_hasEigenvalue_returnDerivative
    (v := fun (X : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯) x ↦ X x)
    ((contMDiff_totalSpace_eval_finiteAtlas k e U hU hK).of_le (by exact_mod_cast hk)) hS
    (fun z _ ↦ (isCompleteVectorField_of_compactSpace
      (X₀.contMDiff.of_le (by exact_mod_cast hk))).mem_flowDomain z.1 z.2) hX₀] with X hX
  exact hX.2

/-- If the `C^k` vector field `X₀` (`k ≥ 1`) has no zero on a compact set `K'`, there is `ε > 0`
such that, for every `C^k` vector field `X` near `X₀` in a finite-atlas `C^k` norm, no point of
`K'` returns to itself under the flow of `X` at a positive time less than `ε`. -/
private theorem exists_pos_eventually_period_le_finiteAtlas (hk : 1 ≤ k) {K' : Set M}
    (hK' : IsCompact K') {X₀ : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯}
    (hmove : ∀ x ∈ K', X₀ x ≠ 0) :
    letI := finiteAtlasNormedAddCommGroup (𝕜 := ℝ) k e U hU hK
    ∃ ε > 0, ∀ᶠ X : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯ in 𝓝 X₀, ∀ x ∈ K', ∀ T > 0,
      flowOf X T x = x → ε ≤ T := by
  let := finiteAtlasNormedAddCommGroup (𝕜 := ℝ) k e U hU hK
  let := finiteAtlasNormedSpace (𝕜 := ℝ) k e U hU hK
  have := completeSpace_finiteAtlas (𝕜 := ℝ) k e U hU hK
  obtain ⟨ε, hε, hbound⟩ := exists_pos_eventually_period_le_of_isCompact_param
    (v := fun (X : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯) x ↦ X x)
    ((contMDiff_totalSpace_eval_finiteAtlas k e U hU hK).of_le (by exact_mod_cast hk)) hK' hmove
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hbound] with X hX x hx T hT hfix
  exact (hX.self_of_nhdsSet x hx) T hT ((isCompleteVectorField_of_compactSpace
    (X.contMDiff.of_le (by exact_mod_cast hk))).mem_flowDomain T x) hfix

/-- The closed orbits of `X₀` of return time in `(0, A]` whose velocity lies in the closed set `L`
stay nondegenerate for every `C^k` vector field `X` near `X₀` (`k ≥ 1`) in a finite-atlas `C^k`
norm. -/
private theorem eventually_forall_velocity_mem_not_hasEigenvalue_returnDerivative_finiteAtlas
    (hk : 1 ≤ k) {L : Set (TangentBundle I M)} (hL : IsClosed L) {A : ℝ}
    {X₀ : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯}
    (hX₀ : ∀ x, ∀ t ∈ Ioc 0 A, flowOf X₀ t x = x → (⟨x, X₀ x⟩ : TangentBundle I M) ∈ L →
      ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x ∧ mvfderiv I g x (X₀ x) ≠ 0 ∧
        ¬(returnDerivative X₀ g t x).HasEigenvalue 1) :
    letI := finiteAtlasNormedAddCommGroup (𝕜 := ℝ) k e U hU hK
    ∀ᶠ X : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯ in 𝓝 X₀, ∀ x, ∀ t ∈ Ioc 0 A, flowOf X t x = x →
      (⟨x, X x⟩ : TangentBundle I M) ∈ L → ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x ∧
        mvfderiv I g x (X x) ≠ 0 ∧ ¬(returnDerivative X g t x).HasEigenvalue 1 := by
  let := finiteAtlasNormedAddCommGroup (𝕜 := ℝ) k e U hU hK
  let := finiteAtlasNormedSpace (𝕜 := ℝ) k e U hU hK
  have := completeSpace_finiteAtlas (𝕜 := ℝ) k e U hU hK
  rcases le_or_gt A 0 with hA | hA
  · -- No return time lies in `(0, A]`.
    exact Filter.Eventually.of_forall fun X x t ht ↦ absurd (ht.1.trans_le ht.2) hA.not_gt
  have hX₀s : ContMDiff I I.tangent 1 fun x ↦ (⟨x, X₀ x⟩ : TangentBundle I M) :=
    X₀.contMDiff.of_le (by exact_mod_cast hk)
  -- Apply persistence to the window `[0, A] × M`. A zero of `X₀` is a closed orbit of return
  -- time `A` with no transverse section, so its zero velocity does not lie in `L`.
  filter_upwards [eventually_forall_velocity_mem_not_hasEigenvalue_returnDerivative
    (v := fun (X : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯) x ↦ X x)
    ((contMDiff_totalSpace_eval_finiteAtlas k e U hU hK).of_le (by exact_mod_cast hk))
    (S := Icc 0 A ×ˢ univ) (isCompact_Icc.prod isCompact_univ)
    (fun z _ ↦ (isCompleteVectorField_of_compactSpace hX₀s).mem_flowDomain z.1 z.2) hL
    (fun z _ _ hzL h0 ↦ by
      obtain ⟨g, -, hgv, -⟩ := hX₀ z.2 A ⟨hA, le_rfl⟩ (flowOf_eq_self_of_eq_zero hX₀s h0 A) hzL
      exact hgv (by rw [h0, map_zero]))
    (fun z hz hpos hper hzL ↦ hX₀ z.2 z.1 ⟨hpos, hz.1.2⟩ hper hzL)] with X hX x t ht hper hxL
  exact hX (t, x) ⟨⟨ht.1.le, ht.2⟩, mem_univ x⟩ ht.1 hper hxL

end FiniteAtlas

variable (k : ℕ) {κ : Type*} (e : κ → Trivialization E (π E (TangentSpace (M := M) I)))
  [∀ j, MemTrivializationAtlas (e j)]
  (U : κ → Opens M) (hU : ∀ j, (U j : Set M) ⊆ (e j).baseSet)

/-- **Nondegeneracy of the closed orbits in a compact window is open in the space of `C^k` vector
fields.** Let `M` be a compact Hausdorff boundaryless smooth manifold modelled on a
finite-dimensional real space, `k ≥ 1`, and give the `C^k` vector fields on `M` the frame topology
of any covering system of smooth frames, which is the topology of every finite-atlas `C^k` norm.
For every compact set `S` of pairs `(t, x)`, the `C^k` vector fields `X` such that every
closed-orbit solution `flowOf X t x = x` with `(t, x) ∈ S` is nondegenerate at return time `t` for
some transverse section form an open set. -/
theorem isOpen_setOf_forall_not_hasEigenvalue_returnDerivative (hk : 1 ≤ k)
    (hcover : ∀ y : M, ∃ j, y ∈ U j) {S : Set (ℝ × M)} (hS : IsCompact S) :
    letI := frameTopology (I := I) (n := k) e U hU
    IsOpen {X : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯ | ∀ x ∈ S, flowOf X x.1 x.2 = x.2 →
      ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x.2 ∧ mvfderiv I g x.2 (X x.2) ≠ 0 ∧
        ¬(returnDerivative X g x.1 x.2).HasEigenvalue 1} := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  -- The frame topology is that of the norm of a finite chart-frame atlas.
  obtain ⟨N, r, c, K, hK⟩ := exists_finite_compact_chart_cover_of_opens_cover (I := I) U hcover
  rw [← frameTopology_eq_of_extChartAt_interior_cover (n := k) (fun i ↦ e (r i))
    (fun i ↦ U (r i)) (fun i ↦ hU (r i)) hK e U hU hcover, @isOpen_iff_mem_nhds]
  exact fun _ hX₀ ↦ eventually_forall_not_hasEigenvalue_returnDerivative_finiteAtlas hK hk hS hX₀

/-- **Nondegeneracy of the closed orbits of bounded period is open in the space of `C^k` vector
fields.** Let `M` be a compact Hausdorff boundaryless smooth manifold modelled on a
finite-dimensional real space, `k ≥ 1`, and give the `C^k` vector fields on `M` the frame topology
of any covering system of smooth frames. For every compact set `K ⊆ M` and every `A`, the `C^k`
vector fields `X` such that every closed orbit through a point of `K` with return time in `(0, A]`,
multiple covers included, is nondegenerate form an open set. For `A > 0` such a field has no zero
on `K`. -/
theorem isOpen_setOf_forall_not_hasEigenvalue_returnDerivative_period_le (hk : 1 ≤ k)
    (hcover : ∀ y : M, ∃ j, y ∈ U j) {K : Set M} (hK : IsCompact K) (A : ℝ) :
    letI := frameTopology (I := I) (n := k) e U hU
    IsOpen {X : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯ | ∀ x ∈ K, ∀ t ∈ Ioc 0 A,
      flowOf X t x = x → ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x ∧ mvfderiv I g x (X x) ≠ 0 ∧
        ¬(returnDerivative X g t x).HasEigenvalue 1} := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  -- The frame topology is that of the norm of a finite chart-frame atlas.
  obtain ⟨N, r, c, L, hL⟩ := exists_finite_compact_chart_cover_of_opens_cover (I := I) U hcover
  rw [← frameTopology_eq_of_extChartAt_interior_cover (n := k) (fun i ↦ e (r i))
    (fun i ↦ U (r i)) (fun i ↦ hU (r i)) hL e U hU hcover, @isOpen_iff_mem_nhds]
  intro X₀ hX₀
  rcases le_or_gt A 0 with hA | hA
  · -- No return time lies in `(0, A]`.
    exact Filter.Eventually.of_forall fun X x _ t ht ↦ absurd (ht.1.trans_le ht.2) hA.not_gt
  -- A zero of `X₀` in `K` would be a closed orbit of return time `A` with no transverse section.
  have hmove : ∀ x ∈ K, X₀ x ≠ 0 := fun x hx h0 ↦ by
    obtain ⟨g, -, hgv, -⟩ := hX₀ x hx A ⟨hA, le_rfl⟩ (flowOf_eq_self_of_eq_zero
      (X₀.contMDiff.of_le (by exact_mod_cast hk)) h0 A)
    exact hgv (by rw [h0, map_zero])
  -- Near `X₀`, return times in `(0, ε)` do not occur, and the window `[ε, A] × K` persists.
  obtain ⟨ε, hε, hbound⟩ := exists_pos_eventually_period_le_finiteAtlas
    (e := fun i ↦ e (r i)) (hU := fun i ↦ hU (r i)) hL hk hK hmove
  filter_upwards [hbound, eventually_forall_not_hasEigenvalue_returnDerivative_finiteAtlas
    (e := fun i ↦ e (r i)) (hU := fun i ↦ hU (r i)) hL hk (isCompact_Icc.prod hK) (X₀ := X₀)
    fun z hz hfix ↦ hX₀ z.2 hz.2 z.1 ⟨hε.trans_le hz.1.1, hz.1.2⟩ hfix]
    with X hX hwin x hx t ht hfix
  exact hwin (t, x) ⟨⟨hX x hx t ht.1 hfix, ht.2⟩, hx⟩ hfix

/-- **Nondegeneracy of the closed orbits with velocity in a closed set is open in the space of
`C^k` vector fields.** Let `M` be a compact Hausdorff boundaryless smooth manifold modelled on a
finite-dimensional real space, `k ≥ 1`, and give the `C^k` vector fields on `M` the frame topology
of any covering system of smooth frames. For every closed set `L` of tangent vectors and every `A`,
the `C^k` vector fields `X` such that every closed orbit of `X` with return time in `(0, A]`,
multiple covers included, through a point `x` with velocity `X x ∈ L` is nondegenerate form an open
set. No condition on the zeros of `X` is imposed. -/
theorem isOpen_setOf_forall_velocity_mem_not_hasEigenvalue_returnDerivative (hk : 1 ≤ k)
    (hcover : ∀ y : M, ∃ j, y ∈ U j) {L : Set (TangentBundle I M)} (hL : IsClosed L) (A : ℝ) :
    letI := frameTopology (I := I) (n := k) e U hU
    IsOpen {X : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯ | ∀ x, ∀ t ∈ Ioc 0 A, flowOf X t x = x →
      (⟨x, X x⟩ : TangentBundle I M) ∈ L → ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x ∧
        mvfderiv I g x (X x) ≠ 0 ∧ ¬(returnDerivative X g t x).HasEigenvalue 1} := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  -- The frame topology is that of the norm of a finite chart-frame atlas.
  obtain ⟨N, r, c, K, hK⟩ := exists_finite_compact_chart_cover_of_opens_cover (I := I) U hcover
  rw [← frameTopology_eq_of_extChartAt_interior_cover (n := k) (fun i ↦ e (r i))
    (fun i ↦ U (r i)) (fun i ↦ hU (r i)) hK e U hU hcover, @isOpen_iff_mem_nhds]
  exact fun _ hX₀ ↦ eventually_forall_velocity_mem_not_hasEigenvalue_returnDerivative_finiteAtlas
    (e := fun i ↦ e (r i)) (hU := fun i ↦ hU (r i)) hK hk hL hX₀

/-- The vector fields all of whose nonstationary closed orbits are nondegenerate are those whose
closed orbits with return time at most `n` and velocity in `L m` are nondegenerate, for all `m` and
`n`, for some compact sets `L m` covering the nonzero tangent vectors. -/
private theorem exists_isCompact_setOf_forall_ne_zero_eq_iInter :
    ∃ L : ℕ → Set (TangentBundle I M), (∀ n, IsCompact (L n)) ∧
      (∀ n, L n ⊆ zeroSectionCompl E (TangentSpace (M := M) I)) ∧
      {X : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯ | ∀ x, X x ≠ 0 → ∀ t > 0, flowOf X t x = x →
        ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x ∧ mvfderiv I g x (X x) ≠ 0 ∧
          ¬(returnDerivative X g t x).HasEigenvalue 1} =
        ⋂ p : ℕ × ℕ, {X : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯ | ∀ x, ∀ t ∈ Ioc 0 (p.2 : ℝ),
          flowOf X t x = x → (⟨x, X x⟩ : TangentBundle I M) ∈ L p.1 → ∃ g : M → ℝ,
            ContMDiffAt I 𝓘(ℝ) 1 g x ∧ mvfderiv I g x (X x) ≠ 0 ∧
              ¬(returnDerivative X g t x).HasEigenvalue 1} := by
  -- The nonzero tangent vectors are σ-compact.
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  obtain ⟨L, hLc, hL⟩ := isSigmaCompact_zeroSectionCompl E (TangentSpace (M := M) I)
  refine ⟨L, hLc, fun n ↦ hL ▸ subset_iUnion L n, ?_⟩
  ext X
  simp only [mem_ofPred_eq, mem_iInter, Prod.forall]
  constructor
  · intro hX m n x t ht hper hxL
    have hx : (⟨x, X x⟩ : TangentBundle I M) ∈ zeroSectionCompl E (TangentSpace (M := M) I) :=
      hL ▸ mem_iUnion_of_mem m hxL
    exact hX x ((mem_zeroSectionCompl (F := E) (E := TangentSpace (M := M) I)).1 hx) t ht.1 hper
  · intro hX x hx t ht hper
    have hx' : (⟨x, X x⟩ : TangentBundle I M) ∈ ⋃ n, L n :=
      hL ▸ (mem_zeroSectionCompl (F := E) (E := TangentSpace (M := M) I)).2 hx
    obtain ⟨m, hm⟩ := mem_iUnion.1 hx'
    exact hX m ⌈t⌉₊ x t ⟨ht, Nat.le_ceil t⟩ hper hm

/-- **Nondegeneracy of all nonstationary closed orbits is a `Gδ` condition on `C^k` vector
fields.** Let `M` be a compact Hausdorff boundaryless smooth manifold modelled on a
finite-dimensional real space, `k ≥ 1`, and give the `C^k` vector fields on `M` the frame topology
of any covering system of smooth frames. The `C^k` vector fields `X` such that every closed orbit
of `X` through a point `x` with `X x ≠ 0`, at every positive return time, so with all its multiple
covers, is nondegenerate form a `Gδ` set. The zeros of `X` are unrestricted. -/
theorem isGδ_setOf_forall_ne_zero_not_hasEigenvalue_returnDerivative (hk : 1 ≤ k)
    (hcover : ∀ y : M, ∃ j, y ∈ U j) :
    letI := frameTopology (I := I) (n := k) e U hU
    IsGδ {X : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯ | ∀ x, X x ≠ 0 → ∀ t > 0, flowOf X t x = x →
      ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x ∧ mvfderiv I g x (X x) ≠ 0 ∧
        ¬(returnDerivative X g t x).HasEigenvalue 1} := by
  let := frameTopology (I := I) (n := k) e U hU
  obtain ⟨L, hLc, -, hL⟩ :=
    exists_isCompact_setOf_forall_ne_zero_eq_iInter (I := I) (M := M) k
  rw [hL]
  exact IsGδ.iInter_of_isOpen fun p ↦
    isOpen_setOf_forall_velocity_mem_not_hasEigenvalue_returnDerivative k e U hU hk hcover
      (hLc p.1).isClosed p.2

/-- **The closed-return genericity theorem reduces to the density of velocity windows.** Let `M`
be a compact Hausdorff boundaryless smooth manifold modelled on a finite-dimensional real space,
`k ≥ 1`, and give the `C^k` vector fields on `M` the frame topology of any covering system of smooth
frames. The `C^k` vector fields all of whose nonstationary closed orbits, multiple covers included,
are nondegenerate form a residual set if and only if, for every closed set `L` of nonzero tangent
vectors and every `A`, the vector fields whose closed orbits of return time in `(0, A]` with
velocity in `L` are nondegenerate form a dense set. -/
theorem setOf_forall_ne_zero_not_hasEigenvalue_returnDerivative_mem_residual_iff (hk : 1 ≤ k)
    (hcover : ∀ y : M, ∃ j, y ∈ U j) :
    letI := frameTopology (I := I) (n := k) e U hU
    {X : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯ | ∀ x, X x ≠ 0 → ∀ t > 0, flowOf X t x = x →
      ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x ∧ mvfderiv I g x (X x) ≠ 0 ∧
        ¬(returnDerivative X g t x).HasEigenvalue 1} ∈
        residual Cₛ^k⟮I; E, TangentSpace (M := M) I⟯ ↔
      ∀ L : Set (TangentBundle I M), IsClosed L → L ⊆ zeroSectionCompl E (TangentSpace (M := M) I) →
        ∀ A : ℝ, Dense {X : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯ | ∀ x, ∀ t ∈ Ioc 0 A,
          flowOf X t x = x → (⟨x, X x⟩ : TangentBundle I M) ∈ L → ∃ g : M → ℝ,
            ContMDiffAt I 𝓘(ℝ) 1 g x ∧ mvfderiv I g x (X x) ≠ 0 ∧
              ¬(returnDerivative X g t x).HasEigenvalue 1} := by
  let := frameTopology (I := I) (n := k) e U hU
  constructor
  · -- Each window contains the residual set, and the space of sections is a Baire space.
    intro h L _ hL0 A
    have := baireSpace_frameTopology (I := I) (n := k) e U hU hcover
    refine dense_of_mem_residual (mem_of_superset h fun X hX x t ht hper hxL ↦ ?_)
    exact hX x ((mem_zeroSectionCompl (F := E) (E := TangentSpace (M := M) I)).1 (hL0 hxL)) t
      ht.1 hper
  · -- Countably many open dense windows cut out the set.
    intro h
    obtain ⟨L, hLc, hL0, hL⟩ :=
      exists_isCompact_setOf_forall_ne_zero_eq_iInter (I := I) (M := M) k
    rw [hL]
    exact countable_iInter_mem.2 fun p ↦ residual_of_dense_open
      (isOpen_setOf_forall_velocity_mem_not_hasEigenvalue_returnDerivative k e U hU hk hcover
        (hLc p.1).isClosed p.2)
      (h _ (hLc p.1).isClosed (hL0 p.1) p.2)

end TauCeti
