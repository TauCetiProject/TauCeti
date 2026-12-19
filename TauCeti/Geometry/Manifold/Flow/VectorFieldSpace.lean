/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Persistence
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Evaluation
public import TauCeti.Topology.VectorBundle.ZeroSection
import TauCeti.Analysis.LocallyConvex.NullSequence
import TauCeti.Geometry.Manifold.Flow.Complete
import TauCeti.Geometry.Manifold.VectorBundle.Section.CompletelyMetrizable
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.ZeroSectionCompl
import TauCeti.Topology.FiberBundle.Separation

/-!
# Nondegenerate closed orbits are an open and `Gδ` condition on `C^k` vector fields

Let `M` be a Hausdorff boundaryless smooth manifold modelled on a finite-dimensional real space,
and `k ≥ 1`. The `C^k` vector fields on `M` are the `C^k` sections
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

**Noncompact manifolds.** On a Lindelöf manifold, which need not be compact, the frame topology is
not normable, but it is metrizable and complete, and the windows are the closed orbits contained in
a compact set `K`. For every compact `K`, closed set `L` of tangent vectors and `A`, the `C^k`
vector fields all of whose closed orbits with return time in `(0, A]`, contained in `K` and with
velocity in `L`, are nondegenerate form an open set
(`TauCeti.isOpen_setOf_forall_mapsTo_velocity_mem_not_hasEigenvalue_returnDerivative`). It
suffices to test a sequence `X n → X₀`. Rescaled by scalars `r n → ∞`, the differences
`r n • (X n - X₀)` still tend to `0`
(`TauCeti.exists_tendsto_atTop_and_tendsto_smul_nhds_zero`), so their `ℓ¹` sums define a
continuous linear map `T` from `ℓ¹` to the `C^k` vector fields (`WithSeminorms.lpOneTsumCLM`).
The family `a ↦ X₀ + T a` is jointly `C^k`
(`ContMDiffSection.contMDiff_totalSpace_eval_of_continuous`), passes through `X₀` at `a = 0` and
through `X n` at the parameters `lp.single 1 n (r n)⁻¹ → 0`, and the persistence of nondegenerate
closed orbits in families
(`TauCeti.eventually_forall_mapsTo_velocity_mem_not_hasEigenvalue_returnDerivative`) applies to
it.

A closed orbit of `X` through `x` with return time `t` is *nondegenerate* when, for some local
section `{g = g x}` transverse to `X` at `x`, `1` is not an eigenvalue of the linearized return map
`TauCeti.returnDerivative X g t x`; by `TauCeti.hasEigenvalue_returnDerivative_iff` this does not
depend on the section or on the point of the orbit. A zero of `X` solves `Φ_t(x) = x` for every `t`
and has no transverse section, so it is never nondegenerate.

On a compact manifold:

* **Compact windows.** For every compact set `S` of pairs `(t, x)`, the `C^k` vector fields all of
  whose closed-orbit solutions `Φ_t(x) = x` in `S` are nondegenerate form an open set
  (`TauCeti.isOpen_setOf_forall_not_hasEigenvalue_returnDerivative`). A window
  `S = [a, b] × K` contains the multiple covers of a closed orbit whose return times lie in
  `[a, b]`, so iterates are included.
* **Bounded periods.** For every compact set `K ⊆ M` and every `A`, the `C^k` vector fields all of
  whose closed orbits through `K` with return time in `(0, A]` are nondegenerate form an open set
  (`TauCeti.isOpen_setOf_forall_not_hasEigenvalue_returnDerivative_period_le`). For
  `A > 0` such a field has no zero on `K`. This is the velocity window, below, of the closed set
  of tangent vectors based at points of `K`.
* **Velocity windows.** For every closed set `L` of tangent vectors and every `A`, the `C^k`
  vector fields `X` all of whose closed orbits with return time in `(0, A]` through a point `x`
  with velocity `X x ∈ L` are nondegenerate form an open set
  (`TauCeti.isOpen_setOf_forall_velocity_mem_not_hasEigenvalue_returnDerivative`). Here `X` may
  have zeros anywhere. A zero of `X` is a closed orbit of every return time with no transverse
  section, so for `A > 0` a field of this set has no zero velocity in `L`, and near a point of
  nonzero velocity short positive return times do not occur
  (`TauCeti.eventually_forall_mapsTo_velocity_mem_not_hasEigenvalue_returnDerivative`).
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
  density is the perturbation half of the Kupka–Smale theorem for closed orbits, proved in
  `TauCeti.Geometry.Manifold.Flow.GenericNondegeneracy`.

These are the openness and Baire-category steps of the Kupka–Smale argument for closed orbits,
stated on the space of all `C^k` vector fields rather than for a finite-dimensional family of
perturbations.

## Main results

* `TauCeti.isOpen_setOf_forall_mapsTo_velocity_mem_not_hasEigenvalue_returnDerivative`: on a
  Lindelöf manifold, the `C^k` vector fields whose closed orbits with return time at most `A`,
  contained in a compact set and with velocity in a closed set, are nondegenerate form an open set.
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
  residual if and only if every velocity window of a closed set of nonzero tangent vectors is
  dense.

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
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

section FiniteAtlas

variable [CompactSpace M] {k : ℕ} {ι : Type*} [Fintype ι]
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
  filter_upwards [eventually_forall_mapsTo_velocity_mem_not_hasEigenvalue_returnDerivative
    (v := fun (X : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯) x ↦ X x) (a₀ := X₀) (A := A)
    ((contMDiff_totalSpace_eval_finiteAtlas k e U hU hK).of_le (by exact_mod_cast hk))
    isCompact_univ hL (fun x t ht _ hp _ ↦ hX₀ x t ht hp)] with X hX x t ht hper
  exact hX x t ht hper (mapsTo_univ _ _)

end FiniteAtlas

variable (k : ℕ) {κ : Type*} (e : κ → Trivialization E (π E (TangentSpace (M := M) I)))
  [∀ j, MemTrivializationAtlas (e j)]
  (U : κ → Opens M) (hU : ∀ j, (U j : Set M) ⊆ (e j).baseSet)

section Noncompact

/-- **Nondegeneracy of the closed orbits contained in a compact set is open in the space of `C^k`
vector fields.** Let `M` be a Lindelöf (for instance σ-compact) Hausdorff boundaryless smooth
manifold modelled on a finite-dimensional real space, which need not be compact, let `k ≥ 1`, and
give the `C^k` vector fields on `M` the frame topology of any covering system of smooth frames. For
every compact set `K`, every closed set `L` of tangent vectors and every `A`, the `C^k` vector
fields `X` all of whose closed orbits with return time `t ∈ (0, A]`, contained in `K` on `[0, t]`
and through a point with velocity in `L`, are nondegenerate at return time `t` for some transverse
section form an open set. -/
theorem isOpen_setOf_forall_mapsTo_velocity_mem_not_hasEigenvalue_returnDerivative
    [LindelofSpace M] (hk : 1 ≤ k) (hcover : ∀ y : M, ∃ j, y ∈ U j) {K : Set M}
    (hK : IsCompact K) {L : Set (TangentBundle I M)} (hL : IsClosed L) (A : ℝ) :
    letI := frameTopology (I := I) (n := k) e U hU
    IsOpen {X : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯ | ∀ x, ∀ t ∈ Ioc 0 A, flowOf X t x = x →
      MapsTo (fun s ↦ flowOf X s x) (Icc 0 t) K → (⟨x, X x⟩ : TangentBundle I M) ∈ L →
        ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x ∧ mvfderiv I g x (X x) ≠ 0 ∧
          ¬(returnDerivative X g t x).HasEigenvalue 1} := by
  let := frameUniformSpace (I := I) (n := k) e U hU
  have := isUniformAddGroup_frameUniformSpace (I := I) (n := k) e U hU
  have := completeSpace_frameTopology (I := I) (n := k) e U hU hcover
  have := metrizableSpace_frameTopology (I := I) (n := k) e U hU hcover
  have hp := withSeminorms_frameSeminormFamily (I := I) (n := k) e U hU
  have := hp.continuousSMul
  refine isOpen_iff_mem_nhds.2 fun X₀ hX₀ ↦ ?_
  -- The frame topology is metrizable, so it suffices to test sequences `X n → X₀`.
  refine Filter.eventually_iff_seq_eventually.2 fun X hX ↦ ?_
  -- Rescale `X n - X₀ → 0` by scalars `r n → ∞`, keeping a null sequence `r n • (X n - X₀)`.
  have hy : Tendsto (fun n ↦ X n - X₀) atTop (𝓝 0) := by
    simpa using hX.sub_const X₀
  obtain ⟨r, hr, hry⟩ := exists_tendsto_atTop_and_tendsto_smul_nhds_zero hy
  -- The `ℓ¹` sums of this bounded sequence, shifted by `X₀`, form a Banach family of fields
  -- through `X₀` at `0` and through `X n` at the parameters `lp.single 1 n (r n)⁻¹ → 0`.
  let T := hp.lpOneTsumCLM (hry.isVonNBounded_range (𝕜 := ℝ))
  let S : ℝ × lp (fun _ : ℕ ↦ ℝ) 1 →ₗ[ℝ] Cₛ^k⟮I; E, TangentSpace (M := M) I⟯ :=
    (LinearMap.toSpanSingleton ℝ _ X₀).coprod T.toLinearMap
  have hS : Continuous S := (continuous_fst.smul continuous_const).add (T.continuous.comp
    continuous_snd)
  let v (a : lp (fun _ : ℕ ↦ ℝ) 1) (x : M) : TangentSpace I x := S (1, a) x
  have hv : ContMDiff (𝓘(ℝ, lp (fun _ : ℕ ↦ ℝ) 1).prod I) I.tangent 1
      (fun z : lp (fun _ : ℕ ↦ ℝ) 1 × M ↦ (⟨z.2, v z.1 z.2⟩ : TangentBundle I M)) :=
    ((ContMDiffSection.contMDiff_totalSpace_eval_of_continuous k e U hU hcover S hS).of_le
      (by exact_mod_cast hk)).comp
      ((contMDiff_const.prodMk_space contMDiff_fst).prodMk contMDiff_snd)
  have hv₀ : v 0 = ⇑X₀ := by
    funext x
    simp [v, S]
  have hvn : ∀ᶠ n in atTop, v (lp.single 1 n (r n)⁻¹) = ⇑(X n) := by
    filter_upwards [hr.eventually_gt_atTop 0] with n hn
    have hSn : S (1, lp.single 1 n (r n)⁻¹) = X n := by
      simp only [S, T, LinearMap.coprod_apply, LinearMap.toSpanSingleton_apply, one_smul,
        ContinuousLinearMap.coe_coe, WithSeminorms.lpOneTsumCLM_single, smul_smul,
        inv_mul_cancel₀ hn.ne', add_sub_cancel]
    funext x
    exact congrArg (fun Y : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯ ↦ Y x) hSn
  have hb : Tendsto (fun n ↦ lp.single 1 n (r n)⁻¹) atTop (𝓝 (0 : lp (fun _ : ℕ ↦ ℝ) 1)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [lp.norm_single] using hr.inv_tendsto_atTop.norm
  -- The persistence of nondegenerate closed orbits in families gives a neighbourhood of `0`.
  have hev := eventually_forall_mapsTo_velocity_mem_not_hasEigenvalue_returnDerivative
    (a₀ := (0 : lp (fun _ : ℕ ↦ ℝ) 1)) hv hK hL fun x t ht _ ↦ by rw [hv₀]; exact hX₀ x t ht
  filter_upwards [hb.eventually hev, hvn] with n hn hvn
  rw [hvn] at hn
  exact hn

end Noncompact

section Compact

variable [CompactSpace M]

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
  -- This is the velocity window of the tangent vectors based in `K`.
  convert isOpen_setOf_forall_velocity_mem_not_hasEigenvalue_returnDerivative k e U hU hk hcover
    (hK.isClosed.preimage (FiberBundle.continuous_proj E (TangentSpace (M := M) I))) A using 1
  ext X
  exact ⟨fun h x t ht hper hxK ↦ h x hxK t ht hper, fun h x hxK t ht hper ↦ h x t ht hper hxK⟩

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
  obtain ⟨L, hLc, hL⟩ := exists_isCompact_tangentBundle_ne_zero_iff_exists_mem (I := I) (M := M)
  refine ⟨L, hLc, fun n w hw ↦ (mem_zeroSectionCompl (F := E) (E := TangentSpace (M := M) I)).2
    ((hL w.proj w.snd).2 ⟨n, hw⟩), ?_⟩
  ext X
  simp only [mem_ofPred_eq, mem_iInter, Prod.forall]
  constructor
  · intro hX m n x t ht hper hxL
    exact hX x ((hL x _).2 ⟨m, hxL⟩) t ht.1 hper
  · intro hX x hx t ht hper
    obtain ⟨m, hm⟩ := (hL x _).1 hx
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

end Compact

end TauCeti
