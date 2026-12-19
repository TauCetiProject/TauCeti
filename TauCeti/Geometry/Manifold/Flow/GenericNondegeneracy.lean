/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.VectorFieldSpace
public import TauCeti.Topology.VectorBundle.ZeroSection
import TauCeti.Geometry.Manifold.Flow.IteratePerturbation
import TauCeti.Geometry.Manifold.Flow.KupkaSmale
import TauCeti.Geometry.Manifold.Flow.LeastPeriod
import TauCeti.Geometry.Manifold.Flow.Locality
import TauCeti.Geometry.Manifold.Flow.Return.Derivative
import TauCeti.Geometry.Manifold.VectorBundle.Section.ChartLocalization
import TauCeti.Geometry.Manifold.VectorBundle.Section.CompletelyMetrizable
import TauCeti.Geometry.Manifold.VectorBundle.Section.Smoothing
import TauCeti.Geometry.Manifold.VectorBundle.Section.TestFunction.Banach
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.ZeroSectionCompl
import TauCeti.Topology.FiberBundle.Separation
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Generic vector fields have nondegenerate closed orbits

Let `M` be a σ-compact Hausdorff boundaryless smooth manifold modelled on a finite-dimensional real
space, which need not be compact, and give the `C^k` vector fields on `M` the frame topology of any
system of smooth frames, the topology of compact convergence of all coordinate derivatives up to
order `k` in the frame domains (when the frames cover `M`, this is the `C^k` compact-open topology).
A closed orbit through `x` with return time `t` is nondegenerate when `1` is not an eigenvalue of
the linearized return map of a section through `x` transverse to the field; this does not depend on
the section or on the point of the orbit.

On a noncompact manifold the flow need not be complete, and a small change of the field far away
may move closed orbits through a compact set arbitrarily. The windows are therefore the closed
orbits contained in a compact set `K`, as in
`TauCeti.isOpen_setOf_forall_mapsTo_velocity_mem_not_hasEigenvalue_returnDerivative_param`. This
file proves that for every compact set `K`, every closed set `L` of nonzero tangent vectors and
every `A`, the `C^k` vector fields whose closed orbits of return time in `(0, A]`, contained in
`K` and through a point with velocity in `L`, are nondegenerate, multiple covers included, form a
dense set (`TauCeti.dense_setOf_forall_mapsTo_velocity_mem_not_hasEigenvalue_returnDerivative`).
This is the perturbation half of the Kupka–Smale theorem for closed orbits. Since smooth fields are
dense (`ContMDiffSection.dense_setOf_contMDiff`), it suffices to approximate a smooth field. The
perturbations are smooth fields supported in compact sets, and the proof follows Peixoto's
induction on the period bound.

* **Short periods.** The return times of the closed orbits contained in `K` through points with
  velocity in `L`, where the field does not vanish, are bounded below by some `ε > 0`, so every such
  closed orbit of return time at most `ε / 2` is vacuously nondegenerate.
* **Doubling the bound.** Suppose that the closed orbits of a smooth field `X` of return time at
  most `T` in the window are nondegenerate. A return time `t ∈ (T, 2 T]` is either the least
  period of its closed orbit, or a multiple of a least period at most `T`.
  - *Covers.* The points on the short closed orbits of `X` in the window form a compact set. A
    single generic dilation vanishes on all these orbits and makes all their returns up to time
    `2 T` nondegenerate, by
    `TauCeti.exists_contMDiff_eventually_not_hasEigenvalue_returnDerivative_add_smul_of_isCompact`.
    Uniform isolation of nondegenerate closed orbits
    (`TauCeti.eventually_fst_eq_and_exists_flowOf_eq_snd_param`), applied to the line of dilated
    fields through all closed orbits contained in `K`
    (`TauCeti.eventually_forall_mapsTo_velocity_mem_imp`), ensures that every short closed orbit of
    the perturbed field in the window still lies on one of these trajectories.
  - *Least periods.* The remaining degenerate closed orbits in the window, of return time in
    `[T, 2 T]`, form a compact set of closed orbits of least period, which a generic flow-box
    translation family makes nondegenerate at once
    (`TauCeti.exists_dense_not_hasEigenvalue_returnDerivative_flowOf_add_of_isCompact`), while the
    other closed orbits in the window stay nondegenerate by persistence.

Both perturbations are finite-dimensional smooth families of fields, which depend continuously on
their parameters in the frame topology (`ContMDiffSection.continuous_frameTopology_of_contMDiff`).
Nondegeneracy transfers along each orbit by
`TauCeti.exists_not_hasEigenvalue_returnDerivative_flowOf`.

**Openness.** The window of a compact set `K`, a closed set `L` and a bound `A` is also open in
the frame topology of a covering frame system, for `k ≥ 1`
(`TauCeti.isOpen_setOf_forall_mapsTo_velocity_mem_not_hasEigenvalue_returnDerivative`).
The frame topology is not normable on a noncompact manifold, so the openness of windows in
families indexed by Banach manifolds does not apply to the space of all fields directly. Instead,
near a field `X₀` of the window, choose a compact neighbourhood `K'` of `K` and the finitely many
chart cutoffs `ρᵢ` meeting it. Every field `X` agrees on `K'` with `X₀ + ∑ᵢ ρᵢ (X - X₀)`, a member
of a jointly `C¹` family of fields indexed by a Banach space of tuples of `C^k` maps supported in
the compact sets `cᵢ '' tsupport ρᵢ`
(`Bundle.Trivialization.contMDiff_chartTestSection_ofSupportedIn`), whose parameter, the tuple of
chart localizations of `ρᵢ (X - X₀)`, depends continuously on `X`
(`Bundle.Trivialization.continuous_chartLocalization`). The closed orbits contained in `K` and
their linearized return maps depend only on the field near `K`
(`TauCeti.flowOf_eq_of_eqOn`, `TauCeti.returnDerivative_eq_of_eqOn`). On a compact manifold,
taking `K = M` gives the openness of the velocity windows
(`TauCeti.isOpen_setOf_forall_velocity_mem_not_hasEigenvalue_returnDerivative`) and of the windows
of closed orbits of bounded period through a compact set
(`TauCeti.isOpen_setOf_forall_not_hasEigenvalue_returnDerivative_period_le`).

**The Kupka–Smale theorem for closed orbits.** A closed orbit is compact, so it lies in a member of
a compact exhaustion of `M`, and its velocity in a member of a countable cover of the nonzero
tangent vectors by compact sets. Hence the `C^k` fields, `k ≥ 1`, all of whose nonstationary closed
orbits are nondegenerate at every positive return time in the flow domain are the intersection of
countably many open windows, a `Gδ` set
(`TauCeti.isGδ_setOf_forall_ne_zero_not_hasEigenvalue_returnDerivative`), which is residual if and
only if every window is dense
(`TauCeti.setOf_forall_ne_zero_not_hasEigenvalue_returnDerivative_mem_residual_iff`). Since the
windows are dense, they form a residual and, the frame topology being Baire, dense
set (`TauCeti.setOf_forall_ne_zero_not_hasEigenvalue_returnDerivative_mem_residual`,
`TauCeti.dense_setOf_forall_ne_zero_not_hasEigenvalue_returnDerivative`). The return times are
restricted to the flow domain because, outside it, the totalized flow `TauCeti.flowOf` returns the
initial point; on a compact manifold every trajectory is defined for all time.

## Main results

* `TauCeti.dense_setOf_forall_mapsTo_velocity_mem_not_hasEigenvalue_returnDerivative`: on a
  σ-compact manifold, for a compact set `K` and a closed set `L` of nonzero tangent vectors, the
  `C^k` fields whose closed orbits of return time in `(0, A]` contained in `K` with velocity in `L`
  are nondegenerate are dense.
* `TauCeti.dense_setOf_forall_velocity_mem_not_hasEigenvalue_returnDerivative`: on a compact
  manifold, for a closed set `L` of nonzero tangent vectors, the `C^k` fields whose closed orbits of
  return time in `(0, A]` with velocity in `L` are nondegenerate are dense.
* `TauCeti.isOpen_setOf_forall_mapsTo_velocity_mem_not_hasEigenvalue_returnDerivative`: on
  a σ-compact manifold, for `k ≥ 1`, a compact set `K` and a closed set `L` of tangent vectors, the
  `C^k` fields whose closed orbits of return time in `(0, A]` contained in `K` with velocity in `L`
  are nondegenerate form an open set.
* `TauCeti.isOpen_setOf_forall_velocity_mem_not_hasEigenvalue_returnDerivative`: on a compact
  manifold, for `k ≥ 1` and a closed set `L` of tangent vectors, the `C^k` fields whose closed
  orbits of return time in `(0, A]` with velocity in `L` are nondegenerate form an open set.
* `TauCeti.isGδ_setOf_forall_ne_zero_not_hasEigenvalue_returnDerivative`: on a σ-compact manifold,
  the `C^k` fields all of whose nonstationary closed orbits are nondegenerate form a `Gδ` set.
* `TauCeti.setOf_forall_ne_zero_not_hasEigenvalue_returnDerivative_mem_residual_iff`: that set is
  residual if and only if every window of a compact set and a closed set of nonzero tangent vectors
  is dense.
* `TauCeti.setOf_forall_ne_zero_not_hasEigenvalue_returnDerivative_mem_residual`: **the Kupka–Smale
  theorem for closed orbits** on a σ-compact manifold, the `C^k` fields all of whose nonstationary
  closed orbits are nondegenerate form a residual set.
* `TauCeti.dense_setOf_forall_ne_zero_not_hasEigenvalue_returnDerivative`: this set is dense.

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

section VectorFieldSpace

/-- The closed orbit of `X` through `x` is nondegenerate at return time `t` for some transverse
section `{g = g x}`. -/
private abbrev IsNondegenerateReturn [IsManifold I 1 M] [BoundarylessManifold I M]
    [CompleteSpace E] (X : (x : M) → TangentSpace I x) (t : ℝ) (x : M) : Prop :=
  ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x ∧ mvfderiv I g x (X x) ≠ 0 ∧
    ¬(returnDerivative X g t x).HasEigenvalue 1

/-- The closed orbits of `X` with return time in `(0, A]`, contained in `K` and through a point with
velocity in `L`, are nondegenerate. -/
private abbrev IsNondegenerateWindow [IsManifold I 1 M] [BoundarylessManifold I M]
    [CompleteSpace E] (X : (x : M) → TangentSpace I x) (K : Set M) (L : Set (TangentBundle I M))
    (A : ℝ) : Prop :=
  ∀ x, ∀ t ∈ Ioc 0 A, flowOf X t x = x → MapsTo (fun s ↦ flowOf X s x) (Icc 0 t) K →
    (⟨x, X x⟩ : TangentBundle I M) ∈ L → IsNondegenerateReturn X t x

omit [T2Space M] in
/-- A vector in a set `L` of nonzero tangent vectors is nonzero. -/
private theorem ne_zero_of_mem_of_subset_zeroSectionCompl {L : Set (TangentBundle I M)}
    (hL0 : L ⊆ zeroSectionCompl E (TangentSpace (M := M) I)) {x : M} {w : TangentSpace I x}
    (h : (⟨x, w⟩ : TangentBundle I M) ∈ L) : w ≠ 0 :=
  (mem_zeroSectionCompl (F := E) (E := TangentSpace (M := M) I)).1 (hL0 h)

section VelocityWindow

variable [IsManifold I 1 M]

omit [T2Space M] in
/-- A single `C¹` field, read as a constant family indexed by `ℝ`. -/
private theorem contMDiff_totalSpace_comp_snd {X : (x : M) → TangentSpace I x}
    (hX : CMDiff 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1 (fun z : ℝ × M ↦ (⟨z.2, X z.2⟩ : TangentBundle I M)) :=
  hX.comp contMDiff_snd

variable [BoundarylessManifold I M] [CompleteSpace E] {X : (x : M) → TangentSpace I x}
  {K : Set M} {L : Set (TangentBundle I M)}

/-- The degenerate closed orbits contained in the compact set `K` and through points with velocity
in the closed set `L` form a closed set of pairs `(t, x)`. -/
private theorem isClosed_setOf_mapsTo_not_isNondegenerateReturn [FiniteDimensional ℝ E]
    (hX : CMDiff 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) (hK : IsCompact K)
    (hL : IsClosed L) :
    IsClosed {y : ℝ × M | (0 ≤ y.1 ∧ MapsTo (fun s ↦ flowOf X s y.2) (Icc 0 y.1) K ∧
      flowOf X y.1 y.2 = y.2 ∧ (⟨y.2, X y.2⟩ : TangentBundle I M) ∈ L) ∧
        ¬IsNondegenerateReturn X y.1 y.2} := by
  set D := {y : ℝ × M | (0 ≤ y.1 ∧ MapsTo (fun s ↦ flowOf X s y.2) (Icc 0 y.1) K ∧
    flowOf X y.1 y.2 = y.2 ∧ (⟨y.2, X y.2⟩ : TangentBundle I M) ∈ L) ∧
      ¬IsNondegenerateReturn X y.1 y.2}
  refine isClosed_of_closure_subset fun y hy ↦ ?_
  have hy' := (isClosed_setOf_mapsTo_flowOf_eq hX hK hL).closure_subset
    (closure_mono (s := D) (fun _ hz ↦ hz.1) hy)
  refine ⟨hy', fun hnd ↦ ?_⟩
  -- Nondegeneracy at `y` persists to the nearby closed orbits.
  have h := eventually_mem_flowDomain_and_not_hasEigenvalue_returnDerivative (J := 𝓘(ℝ, ℝ))
    (v := fun _ ↦ X) (contMDiff_totalSpace_comp_snd hX) (a₀ := 0)
    (mem_flowDomain_of_mapsTo hX hK hy'.1 hy'.2.1) fun _ ↦ hnd
  have hslice : Tendsto (fun z : ℝ × M ↦ ((0 : ℝ), z)) (𝓝 y) (𝓝 (0, y)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have : (𝓝[D] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hy
  obtain ⟨z, hz, hzD⟩ := (((hslice.eventually h).filter_mono nhdsWithin_le_nhds).and
    (eventually_mem_nhdsWithin (s := D))).exists
  exact hzD.2 (hz.2 hzD.1.2.2.1)

/-- **No short closed orbits in the window.** The closed orbits of a `C¹` field contained in the
compact set `K` and through points with velocity in the closed set `L` of nonzero vectors have
return times bounded below by some `ε > 0`. -/
private theorem exists_pos_forall_le_of_mapsTo
    (hX : CMDiff 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) (hK : IsCompact K)
    (hL : IsClosed L) (hL0 : L ⊆ zeroSectionCompl E (TangentSpace (M := M) I)) :
    ∃ ε > 0, ∀ x, ∀ t > 0, flowOf X t x = x → MapsTo (fun s ↦ flowOf X s x) (Icc 0 t) K →
      (⟨x, X x⟩ : TangentBundle I M) ∈ L → ε ≤ t := by
  obtain ⟨ε, hε, hεev⟩ := exists_pos_eventually_period_le_of_isCompact_param (J := 𝓘(ℝ, ℝ))
    (v := fun _ ↦ X) (contMDiff_totalSpace_comp_snd hX) (a₀ := 0)
    (K := K ∩ {x | (⟨x, X x⟩ : TangentBundle I M) ∈ L})
    (hK.inter_right (hL.preimage hX.continuous))
    fun _ hx ↦ ne_zero_of_mem_of_subset_zeroSectionCompl hL0 hx.2
  refine ⟨ε, hε, fun x t ht hper hmaps hxL ↦ ?_⟩
  have hxK : x ∈ K := by simpa only [flowOf_zero] using hmaps (left_mem_Icc.2 ht.le)
  exact hεev.self_of_nhds.self_of_nhdsSet x ⟨hxK, hxL⟩ t ht hper

/-- The closed orbits of small positive return time in the window are vacuously
nondegenerate. -/
private theorem exists_pos_isNondegenerateWindow
    (hX : CMDiff 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) (hK : IsCompact K)
    (hL : IsClosed L) (hL0 : L ⊆ zeroSectionCompl E (TangentSpace (M := M) I)) :
    ∃ ε > 0, IsNondegenerateWindow X K L ε := by
  obtain ⟨ε, hε, hle⟩ := exists_pos_forall_le_of_mapsTo hX hK hL hL0
  exact ⟨ε / 2, half_pos hε, fun x t ht hper hmaps hxL ↦
    absurd ((hle x t ht.1 hper hmaps hxL).trans ht.2) (not_le.2 (half_lt_self hε))⟩

/-- The points on the closed orbits of return time in `(0, T]`, contained in the compact set `K`
and through points with velocity in the closed set `L` of nonzero vectors, form a compact set. -/
private theorem isCompact_setOf_exists_mapsTo
    (hX : CMDiff 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) (hK : IsCompact K)
    (hL : IsClosed L) (hL0 : L ⊆ zeroSectionCompl E (TangentSpace (M := M) I)) (T : ℝ) :
    IsCompact {x | ∃ t ∈ Ioc 0 T, flowOf X t x = x ∧
      MapsTo (fun s ↦ flowOf X s x) (Icc 0 t) K ∧ (⟨x, X x⟩ : TangentBundle I M) ∈ L} := by
  obtain ⟨ε, hε, hle⟩ := exists_pos_forall_le_of_mapsTo hX hK hL hL0
  convert ((isCompact_Icc (a := ε) (b := T)).prod hK).inter_right
    (isClosed_setOf_mapsTo_flowOf_eq hX hK hL) |>.image continuous_snd using 1
  ext x
  constructor
  · rintro ⟨t, ht, hper, hmaps, hxL⟩
    have hxK : x ∈ K := by simpa only [flowOf_zero] using hmaps (left_mem_Icc.2 ht.1.le)
    exact ⟨(t, x), ⟨⟨⟨hle x t ht.1 hper hmaps hxL, ht.2⟩, hxK⟩, ht.1.le, hmaps, hper, hxL⟩, rfl⟩
  · rintro ⟨⟨t, x⟩, ⟨⟨⟨hεt, htT⟩, -⟩, -, hmaps, hper, hxL⟩, rfl⟩
    exact ⟨t, ⟨hε.trans_le hεt, htT⟩, hper, hmaps, hxL⟩

/-- When the short covers in the window are nondegenerate, all remaining degenerate returns up to
`2 T` in the window lie in a compact set of least-period returns. -/
private theorem exists_isCompact_leastPeriod [FiniteDimensional ℝ E]
    (hX : CMDiff 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) (hK : IsCompact K)
    (hL : IsClosed L) {T : ℝ}
    (hcov : ∀ x, ∀ s ∈ Ioc 0 T, flowOf X s x = x → MapsTo (fun r ↦ flowOf X r x) (Icc 0 s) K →
      (⟨x, X x⟩ : TangentBundle I M) ∈ L →
        ∀ t ∈ Ioc 0 (2 * T), flowOf X t x = x → IsNondegenerateReturn X t x) :
    ∃ S : Set (ℝ × M), IsCompact S ∧
      (∀ z ∈ S, 0 < z.1 ∧ z ∈ flowDomain X ∧ flowOf X z.1 z.2 = z.2 ∧
        ∀ t ∈ Ioo 0 z.1, flowOf X t z.2 ≠ z.2) ∧
      ∀ x, ∀ t ∈ Ioc 0 (2 * T), flowOf X t x = x → MapsTo (fun s ↦ flowOf X s x) (Icc 0 t) K →
        (⟨x, X x⟩ : TangentBundle I M) ∈ L → ¬IsNondegenerateReturn X t x → (t, x) ∈ S := by
  rcases le_or_gt T 0 with hT | hT
  · refine ⟨∅, isCompact_empty, by simp, fun _ t ht ↦ ?_⟩
    linarith [ht.1, ht.2]
  set S : Set (ℝ × M) := Icc T (2 * T) ×ˢ K ∩
    {y | (0 ≤ y.1 ∧ MapsTo (fun s ↦ flowOf X s y.2) (Icc 0 y.1) K ∧ flowOf X y.1 y.2 = y.2 ∧
      (⟨y.2, X y.2⟩ : TangentBundle I M) ∈ L) ∧ ¬IsNondegenerateReturn X y.1 y.2}
  have hS : IsCompact S := (isCompact_Icc.prod hK).inter_right
    (isClosed_setOf_mapsTo_not_isNondegenerateReturn hX hK hL)
  -- They have least period equal to their return time: a shorter return would make them covers
  -- of a closed orbit of return time at most `T`, which are nondegenerate.
  have hSv : ∀ z ∈ S, 0 < z.1 ∧ z ∈ flowDomain X ∧ flowOf X z.1 z.2 = z.2 ∧
      ∀ t ∈ Ioo 0 z.1, flowOf X t z.2 ≠ z.2 := by
    rintro ⟨t, x⟩ ⟨⟨⟨hTt, ht2⟩, -⟩, ⟨-, hmaps, hper, hxL⟩, hdeg⟩
    have ht : 0 < t := hT.trans_le hTt
    have hD := mem_flowDomain_of_mapsTo hX hK ht.le hmaps
    refine ⟨ht, hD, hper, fun s hs hs' ↦ hdeg ?_⟩
    rcases le_or_gt s T with hsT | hsT
    · exact hcov x s ⟨hs.1, hsT⟩ hs' (hmaps.mono_left (Icc_subset_Icc_right hs.2.le)) hxL t
        ⟨ht, ht2⟩ hper
    · -- Then `t - s ∈ (0, T]` is a return time as well.
      have hsD := uIcc_subset_setOf_mem_flowDomain hD (Icc_subset_uIcc ⟨hs.1.le, hs.2.le⟩)
      have hts : flowOf X (t - s) x = x :=
        ((periodic_flowOf_of_flowOf_eq hX hsD hs').sub_eq t).trans hper
      exact hcov x (t - s) ⟨by linarith [hs.2], by linarith⟩ hts
        (hmaps.mono_left (Icc_subset_Icc_right (by linarith [hs.1]))) hxL t ⟨ht, ht2⟩ hper
  refine ⟨S, hS, hSv, fun x t ht hper hmaps hxL hdeg ↦ ?_⟩
  have hTt : T ≤ t := le_of_not_gt fun htT ↦
    hdeg (hcov x t ⟨ht.1, htT.le⟩ hper hmaps hxL t ht hper)
  have hxK : x ∈ K := by simpa only [flowOf_zero] using hmaps (left_mem_Icc.2 ht.1.le)
  exact ⟨⟨⟨hTt, ht.2⟩, hxK⟩, ⟨ht.1.le, hmaps, hper, hxL⟩, hdeg⟩

/-- A point on a closed orbit of return time in `(0, T]` in the window of `K` and `L` has a
trajectory defined at all times, and its returns of time at most `T` are nondegenerate when the
window is. -/
private theorem forall_mem_flowDomain_and_isNondegenerateReturn
    (hX : CMDiff 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) (hK : IsCompact K) {T : ℝ}
    (hXT : IsNondegenerateWindow X K L T) {x : M}
    (hx : ∃ t ∈ Ioc 0 T, flowOf X t x = x ∧ MapsTo (fun s ↦ flowOf X s x) (Icc 0 t) K ∧
      (⟨x, X x⟩ : TangentBundle I M) ∈ L) :
    (∀ s, (s, x) ∈ flowDomain X) ∧
      ∀ t ∈ Ioc 0 T, flowOf X t x = x → IsNondegenerateReturn X t x := by
  obtain ⟨τ, hτ, hτper, hτmaps, hxL⟩ := hx
  have hτD := mem_flowDomain_of_mapsTo hX hK hτ.1.le hτmaps
  exact ⟨mem_flowDomain_of_flowOf_eq_of_ne_zero hX hτD hτper hτ.1.ne',
    fun t ht hper ↦ hXT x t ht hper
      ((mapsTo_flowOf_univ hX hτ.1 hτD hτper hτmaps).mono_left (subset_univ _)) hxL⟩

/-- **Uniform isolation in the window.** Let `v` be a `C¹` line of vector fields such that the
closed orbits of `v 0` of return time at most `T` in the window of `K` and `L` are nondegenerate,
and every `v a` agrees with `v 0` along them. Then for `a` near `0`, every closed orbit of `v a` of
return time at most `T` in the window lies on the trajectory of a point of one of these closed
orbits of `v 0`. -/
private theorem eventually_exists_flowOf_eq_of_isNondegenerateWindow [FiniteDimensional ℝ E]
    {v : ℝ → (x : M) → TangentSpace I x}
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun z : ℝ × M ↦ (⟨z.2, v z.1 z.2⟩ : TangentBundle I M)))
    (hK : IsCompact K) (hL : IsClosed L) (hL0 : L ⊆ zeroSectionCompl E (TangentSpace (M := M) I))
    {T : ℝ} (hT : IsNondegenerateWindow (v 0) K L T)
    (hagree : ∀ x, ∀ t ∈ Ioc 0 T, flowOf (v 0) t x = x →
      MapsTo (fun s ↦ flowOf (v 0) s x) (Icc 0 t) K → (⟨x, v 0 x⟩ : TangentBundle I M) ∈ L →
        ∀ a s, v a (flowOf (v 0) s x) = v 0 (flowOf (v 0) s x)) :
    ∀ᶠ a in 𝓝 (0 : ℝ), ∀ z, ∀ s ∈ Ioc 0 T, flowOf (v a) s z = z →
      MapsTo (fun r ↦ flowOf (v a) r z) (Icc 0 s) K → (⟨z, v a z⟩ : TangentBundle I M) ∈ L →
        ∃ x, (∃ t ∈ Ioc 0 T, flowOf (v 0) t x = x ∧
          MapsTo (fun s ↦ flowOf (v 0) s x) (Icc 0 t) K ∧ (⟨x, v 0 x⟩ : TangentBundle I M) ∈ L) ∧
            ∃ r, flowOf (v a) r x = z := by
  refine eventually_forall_mapsTo_velocity_mem_imp hv (Q := fun a y ↦ ∃ x, (∃ t ∈ Ioc 0 T,
      flowOf (v 0) t x = x ∧ MapsTo (fun s ↦ flowOf (v 0) s x) (Icc 0 t) K ∧
        (⟨x, v 0 x⟩ : TangentBundle I M) ∈ L) ∧ ∃ r, flowOf (v a) r x = y.2) hK hL
    (fun x _ hxL ↦ ne_zero_of_mem_of_subset_zeroSectionCompl hL0 hxL) ?_
  intro x t ht hD hper hmaps hxL
  obtain ⟨g, -, hgv, hnd⟩ := hT x t ht hper hmaps hxL
  filter_upwards [eventually_fst_eq_and_exists_flowOf_eq_snd_param hv (a₀ := 0) hD hper
    (fun h ↦ hgv (by rw [h, map_zero])) hnd] with ⟨a, s, z⟩ hz hret
  -- `x` is still a closed orbit of `v a`, since `v a` agrees with `v 0` along it.
  have hpera : flowOf (v a) t x = x :=
    ((flowOf_eq_of_forall_mem_Icc_eq (hv.apply_param 0) (hv.apply_param a) ht.1 hD hper
      (fun r _ ↦ hagree x t ht hper hmaps hxL a r) t).2).trans hper
  obtain ⟨-, r, -, hr⟩ := hz hpera hret
  exact ⟨x, ⟨t, ht, hper, hmaps, hxL⟩, r, hr⟩

/-- Let the trajectory of `x` be a closed orbit of `X` of return time `τ > 0` contained in `K`, and
let `Y` agree with `X` along it. If the closed orbit of `Y` through `x` is nondegenerate at return
time `t` for every transverse section, then so is the closed orbit of `Y` through every point
`flowOf Y r x` that returns to itself at time `t`. -/
private theorem isNondegenerateReturn_flowOf_of_eq {Y : (x : M) → TangentSpace I x}
    (hX : CMDiff 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (hY : CMDiff 1 (fun y ↦ (⟨y, Y y⟩ : TangentBundle I M))) (hK : IsCompact K) {τ t r : ℝ}
    {x : M} (hτ : 0 < τ) (hτper : flowOf X τ x = x)
    (hτmaps : MapsTo (fun s ↦ flowOf X s x) (Icc 0 τ) K)
    (hagree : ∀ s, Y (flowOf X s x) = X (flowOf X s x)) (hvx : Y x ≠ 0)
    (hnd : flowOf Y t x = x → ∀ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x →
      mvfderiv I g x (Y x) ≠ 0 → ¬(returnDerivative Y g t x).HasEigenvalue 1)
    (hper : flowOf Y t (flowOf Y r x) = flowOf Y r x) :
    IsNondegenerateReturn Y t (flowOf Y r x) := by
  -- The trajectory of `x` under `Y` is its closed trajectory under `X`, defined at all times.
  have hτD := mem_flowDomain_of_mapsTo hX hK hτ.le hτmaps
  have hYx (u : ℝ) : (u, x) ∈ flowDomain Y :=
    (flowOf_eq_of_forall_mem_Icc_eq hX hY hτ hτD hτper (fun s _ ↦ hagree s) u).1
  have hYτ : flowOf Y τ x = x :=
    (flowOf_eq_of_forall_mem_Icc_eq hX hY hτ hτD hτper (fun s _ ↦ hagree s) τ).2.trans hτper
  have hyper := flowOf_eq_self_of_flowOf_flowOf_eq hY (hYx τ) hYτ hτ.ne' hper
  obtain ⟨g, hg, hgv⟩ := exists_contMDiffAt_mvfderiv_ne_zero (I := I) hvx 1
  exact exists_not_hasEigenvalue_returnDerivative_flowOf hY (hYx t) hyper
    ⟨g, hg, hgv, hnd hyper g hg hgv⟩

/-- **Persistence away from the degenerate closed orbits.** Let `v` be a `C¹` family of vector
fields indexed by a Banach space, such that the closed orbits of `v 0` of return time in `(0, A]`
in the window of `K` and `L` are nondegenerate outside an open set `V` of pairs `(t, x)`. Then the
same holds for `v w` with `w` near `0`. -/
private theorem eventually_forall_isNondegenerateReturn_of_notMem [FiniteDimensional ℝ E]
    {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
    {v : Λ → (x : M) → TangentSpace I x}
    (hv : ContMDiff (𝓘(ℝ, Λ).prod I) I.tangent 1
      (fun z : Λ × M ↦ (⟨z.2, v z.1 z.2⟩ : TangentBundle I M)))
    (hK : IsCompact K) (hL : IsClosed L) (hL0 : L ⊆ zeroSectionCompl E (TangentSpace (M := M) I))
    {A : ℝ} {V : Set (ℝ × M)} (hV : IsOpen V)
    (h0 : ∀ x, ∀ t ∈ Ioc 0 A, flowOf (v 0) t x = x →
      MapsTo (fun s ↦ flowOf (v 0) s x) (Icc 0 t) K → (⟨x, v 0 x⟩ : TangentBundle I M) ∈ L →
        (t, x) ∉ V → IsNondegenerateReturn (v 0) t x) :
    ∀ᶠ w in 𝓝 (0 : Λ), ∀ x, ∀ t ∈ Ioc 0 A, flowOf (v w) t x = x →
      MapsTo (fun s ↦ flowOf (v w) s x) (Icc 0 t) K → (⟨x, v w x⟩ : TangentBundle I M) ∈ L →
        (t, x) ∉ V → IsNondegenerateReturn (v w) t x := by
  refine eventually_forall_mapsTo_velocity_mem_imp hv
    (Q := fun w y ↦ y ∉ V → IsNondegenerateReturn (v w) y.1 y.2) hK hL
    (fun x _ hxL ↦ ne_zero_of_mem_of_subset_zeroSectionCompl hL0 hxL) ?_
  intro x t ht hD hper hmaps hxL
  by_cases htx : (t, x) ∈ V
  · filter_upwards [(continuous_snd.tendsto ((0 : Λ), (t, x))).eventually (hV.mem_nhds htx)]
      with z hz _ hzV
    exact absurd hz hzV
  · filter_upwards [eventually_mem_flowDomain_and_not_hasEigenvalue_returnDerivative hv
      (a₀ := 0) (y := (t, x)) hD fun _ ↦ h0 x t ht hper hmaps hxL htx] with z hz hzper _
    exact hz.2 hzper

/-- **Windows depend only on the field near `K`.** If `Y` agrees with `X` on an open set
containing the compact set `K`, and the closed orbits of `Y` in the window of `K` and `L` are
nondegenerate, then so are those of `X`. -/
private theorem isNondegenerateWindow_of_eqOn {Y : (x : M) → TangentSpace I x}
    (hX : CMDiff 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (hY : CMDiff 1 (fun y ↦ (⟨y, Y y⟩ : TangentBundle I M))) (hK : IsCompact K) {W : Set M}
    (hW : IsOpen W) (hKW : K ⊆ W) (hYX : EqOn Y X W) {A : ℝ}
    (hYw : IsNondegenerateWindow Y K L A) : IsNondegenerateWindow X K L A := by
  intro x t ht hper hmaps hxL
  have hD := mem_flowDomain_of_mapsTo hX hK ht.1.le hmaps
  -- Up to time `t` the trajectory of `x` under `X` stays in `K ⊆ W`, where `Y = X`.
  have hmapsW (s : ℝ) (hs : s ∈ Icc 0 t) : MapsTo (fun r ↦ flowOf X r x) (uIcc 0 s) W := by
    rw [uIcc_of_le hs.1]
    exact (hmaps.mono_left (Icc_subset_Icc_right hs.2)).mono_right hKW
  have hflow (s : ℝ) (hs : s ∈ Icc 0 t) : flowOf Y s x = flowOf X s x :=
    (flowOf_eq_of_eqOn hX hY hW hYX (uIcc_subset_setOf_mem_flowDomain hD (Icc_subset_uIcc hs))
      (hmapsW s hs)).2
  have hYx : Y x = X x :=
    hYX (hKW (by simpa only [flowOf_zero] using hmaps (left_mem_Icc.2 ht.1.le)))
  obtain ⟨g, hg, hgv, hnd⟩ := hYw x t ht (by rw [hflow t (right_mem_Icc.2 ht.1.le), hper])
    (fun s hs ↦ by simpa only [hflow s hs] using hmaps hs) (by rwa [hYx])
  refine ⟨g, hg, by rwa [← hYx], ?_⟩
  rwa [← returnDerivative_eq_of_eqOn hX hY hW hYX hD (hmapsW t (right_mem_Icc.2 ht.1.le))]

end VelocityWindow

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
  {k : ℕ} {κ : Type*} {e : κ → Trivialization E (π E (TangentSpace (M := M) I))}
  [∀ j, MemTrivializationAtlas (e j)]
  {U : κ → Opens M} {hU : ∀ j, (U j : Set M) ⊆ (e j).baseSet}
  {K : Set M} {L : Set (TangentBundle I M)}

/-- **The step for covers of short closed orbits.** Let `X` be a smooth vector field whose closed
orbits of return time at most `T`, contained in the compact set `K` and through points with
velocity in the closed set `L` of nonzero vectors, are nondegenerate. Then arbitrarily close to
`X` in the `C^k` frame topology there is a smooth field `Y` for which these closed orbits are
nondegenerate at all their returns up to time `2 T`. The points on the short closed orbits of `X`
in the window form a compact set; a generic dilation along them makes all their returns up to time
`2 T` nondegenerate without moving them, and since nondegenerate closed orbits are isolated
uniformly in the field, the short closed orbits of `Y` in the window are these orbits. -/
private theorem exists_smooth_forall_isNondegenerateReturn_cover (hK : IsCompact K)
    (hL : IsClosed L) (hL0 : L ⊆ zeroSectionCompl E (TangentSpace (M := M) I)) {T : ℝ}
    {X : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯}
    (hX : ContMDiff I I.tangent ∞ fun x ↦ (⟨x, X x⟩ : TangentBundle I M))
    (hXT : IsNondegenerateWindow X K L T) :
    letI := frameTopology (I := I) (n := k) e U hU
    ∀ 𝒰 ∈ 𝓝 X, ∃ Y ∈ 𝒰, (ContMDiff I I.tangent ∞ fun x ↦ (⟨x, Y x⟩ : TangentBundle I M)) ∧
      ∀ x, ∀ s ∈ Ioc 0 T, flowOf Y s x = x → MapsTo (fun r ↦ flowOf Y r x) (Icc 0 s) K →
        (⟨x, Y x⟩ : TangentBundle I M) ∈ L →
          ∀ t ∈ Ioc 0 (2 * T), flowOf Y t x = x → IsNondegenerateReturn Y t x := by
  let := frameTopology (I := I) (n := k) e U hU
  intro 𝒰 h𝒰
  have hX1 : CMDiff 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)) := hX.of_le (by simp)
  -- The points on the short closed orbits in the window form a compact set.
  set KL : Set M := {x | ∃ t ∈ Ioc 0 T, flowOf X t x = x ∧
    MapsTo (fun s ↦ flowOf X s x) (Icc 0 t) K ∧ (⟨x, X x⟩ : TangentBundle I M) ∈ L}
  have hKL : IsCompact KL := isCompact_setOf_exists_mapsTo hX1 hK hL hL0 T
  have horb := fun x (hx : x ∈ KL) ↦ forall_mem_flowDomain_and_isNondegenerateReturn hX1 hK hXT hx
  obtain ⟨W, hW, -, hWorb, C, hC, hgood⟩ :=
    exists_contMDiff_eventually_not_hasEigenvalue_returnDerivative_add_smul_of_isCompact
      (A := T) (N := univ) hX hKL (fun x hx t _ ↦ (horb x hx).1 t)
      (fun x hx t ht hp ↦ (horb x hx).2 t ht hp) (fun _ _ _ _ _ ↦ univ_mem)
  -- The line of dilated fields `v a = X + a • W`, and a generic small `a`.
  obtain ⟨v, hv⟩ : ∃ v : ℝ → (x : M) → TangentSpace I x, v = fun a x ↦ X x + a • W x := ⟨_, rfl⟩
  have hline : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun z : ℝ × M ↦ (⟨z.2, v z.1 z.2⟩ : TangentBundle I M)) :=
    hv ▸ hX.add_smul_param hW
  have hline1 := hline.of_le (m := 1) (by simp)
  have hv0 : v 0 = ⇑X := by ext x; simp [hv]
  have hvX : ∀ x ∈ KL, ∀ a s, v a (flowOf X s x) = X (flowOf X s x) := by
    intro x hx a s
    obtain ⟨τ, hτ, hτper, -, -⟩ := id hx
    simp [hv, hWorb x hx τ hτ hτper s]
  have hiso := eventually_exists_flowOf_eq_of_isNondegenerateWindow hline1 hK hL hL0
    (by rwa [hv0]) (by rw [hv0]; exact fun x t ht hp hm hxL ↦ hvX x ⟨t, ht, hp, hm, hxL⟩)
  rw [hv0] at hiso
  let Wsec : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯ := ⟨W, hW.of_le (by simp)⟩
  have hva (a : ℝ) : v a = ⇑(X + a • Wsec) := by ext x; simp [hv, Wsec]
  have hcont : Continuous fun a : ℝ ↦ X + a • Wsec :=
    continuous_frameTopology_of_contMDiff e U hU <| (hline.of_le (by simp)).congr fun _ ↦ by
      rw [← hva]
  obtain ⟨O, hOiso, hO, h0O⟩ := mem_nhds_iff.1 hiso
  obtain ⟨a, ⟨haO, ha𝒰⟩, haC⟩ := (hC.dense_compl ℝ).inter_open_nonempty
    (O ∩ (fun a : ℝ ↦ X + a • Wsec) ⁻¹' interior 𝒰) (hO.inter (isOpen_interior.preimage hcont))
    ⟨0, h0O, by simpa using mem_interior_iff_mem_nhds.2 h𝒰⟩
  set Y := X + a • Wsec
  have hY : ⇑Y = ⇑X + a • W := by ext x; simp [Y, Wsec]
  have hY1 : CMDiff 1 (fun x ↦ (⟨x, Y x⟩ : TangentBundle I M)) := hva a ▸ hline1.apply_param a
  refine ⟨Y, interior_subset ha𝒰, hY.symm ▸ hX.add_section hW.const_smul_section,
    fun z s hs hpers hmaps hzL t ht hper ↦ ?_⟩
  have hiso' := hOiso haO
  simp only [mem_ofPred_eq, hva] at hiso'
  obtain ⟨x, hxKL, r, rfl⟩ := hiso' z s hs hpers hmaps hzL
  obtain ⟨τ, hτ, hτper, hτmaps, hxL⟩ := id hxKL
  have hagree (u : ℝ) : Y (flowOf X u x) = X (flowOf X u x) := hva a ▸ hvX x hxKL a u
  have hvx : Y x ≠ 0 := by
    rw [← flowOf_zero X x, hagree, flowOf_zero]
    exact ne_zero_of_mem_of_subset_zeroSectionCompl hL0 hxL
  have hnd := hY ▸ (hgood a haC (2 * T) x hxKL τ hτ hτper).self_of_nhds t ht
  exact isNondegenerateReturn_flowOf_of_eq hX1 hY1 hK hτ.1 hτper hτmaps hagree hvx hnd hper

/-- **The step for closed orbits of least period.** Let `Y` be a smooth vector field whose closed
orbits of return time at most `T`, contained in the compact set `K` and through points with
velocity in the closed set `L` of nonzero vectors, are nondegenerate at all their returns up to
time `2 T`. Then arbitrarily close to `Y` in the `C^k` frame topology there is a smooth field all of
whose closed orbits of return time at most `2 T` in this window are nondegenerate. The remaining
degenerate closed orbits of `Y` in the window have return times in `[T, 2 T]` and least period
equal to their return time, and a generic flow-box perturbation makes all of them nondegenerate at
once. -/
private theorem exists_smooth_isNondegenerateWindow_two_mul (hK : IsCompact K)
    (hL : IsClosed L) (hL0 : L ⊆ zeroSectionCompl E (TangentSpace (M := M) I)) {T : ℝ}
    {Y : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯}
    (hY : ContMDiff I I.tangent ∞ fun x ↦ (⟨x, Y x⟩ : TangentBundle I M))
    (hcov : ∀ x, ∀ s ∈ Ioc 0 T, flowOf Y s x = x → MapsTo (fun r ↦ flowOf Y r x) (Icc 0 s) K →
      (⟨x, Y x⟩ : TangentBundle I M) ∈ L →
        ∀ t ∈ Ioc 0 (2 * T), flowOf Y t x = x → IsNondegenerateReturn Y t x) :
    letI := frameTopology (I := I) (n := k) e U hU
    ∀ 𝒰 ∈ 𝓝 Y, ∃ Z ∈ 𝒰, (ContMDiff I I.tangent ∞ fun x ↦ (⟨x, Z x⟩ : TangentBundle I M)) ∧
      IsNondegenerateWindow Z K L (2 * T) := by
  let := frameTopology (I := I) (n := k) e U hU
  intro 𝒰 h𝒰
  obtain ⟨S, hS, hSv, hdeg⟩ := exists_isCompact_leastPeriod (hY.of_le (by simp)) hK hL hcov
  obtain ⟨n, W, hW, -, U', hU', hdense⟩ :=
    exists_dense_not_hasEigenvalue_returnDerivative_flowOf_add_of_isCompact hY hS hSv
      (N := univ) univ_mem
  rw [isCompact_singleton.nhdsSet_prod_eq hS, nhdsSet_singleton] at hU'
  obtain ⟨B, hB, V, hV, hBV⟩ := mem_prod_iff.1 hU'
  have hSV : S ⊆ interior V := subset_interior_iff_mem_nhdsSet.2 hV
  have hfam : ContMDiff (𝓘(ℝ, Fin n → E).prod I) I.tangent ∞
      (fun z : (Fin n → E) × M ↦ (⟨z.2, Y z.2 + W z.2 z.1⟩ : TangentBundle I M)) :=
    hY.add_clm_apply_param hW
  have hfam1 := hfam.of_le (m := 1) (by simp)
  -- Away from the degenerate closed orbits of `Y`, nondegeneracy in the window persists.
  have hpersist := eventually_forall_isNondegenerateReturn_of_notMem hfam1
    (v := fun (w : Fin n → E) y ↦ Y y + W y w) hK hL hL0 (A := 2 * T) isOpen_interior
    fun x t ht hper hmaps hxL htx ↦ by
      simp only [map_zero, add_zero] at hper hmaps hxL ⊢
      exact of_not_not fun h ↦ htx (hSV (hdeg x t ht hper hmaps hxL h))
  -- The perturbations `W · w` as `C^k` sections, depending linearly and continuously on `w`.
  let Wsec : (Fin n → E) →ₗ[ℝ] Cₛ^k⟮I; E, TangentSpace (M := M) I⟯ :=
    { toFun w := ⟨fun x ↦ W x w, (hW w).of_le (by simp)⟩
      map_add' w w' := by ext x; simp
      map_smul' a w := by ext x; simp }
  have hWsec : Tendsto (fun w ↦ Y + Wsec w) (𝓝 0) (𝓝 Y) := by
    have hc : Continuous fun w ↦ Y + Wsec w :=
      continuous_frameTopology_of_contMDiff e U hU <| (hfam.of_le (by simp)).congr fun z ↦ by
        simp [Wsec]
    simpa [map_zero, add_zero] using hc.tendsto 0
  obtain ⟨O, hOG, hO, h0O⟩ := mem_nhds_iff.1 (inter_mem (inter_mem hpersist (hWsec h𝒰)) hB)
  obtain ⟨w, hwO, hwD⟩ := hdense.inter_open_nonempty O hO ⟨0, h0O⟩
  obtain ⟨⟨hwQ, hw𝒰⟩, hwB⟩ := hOG hwO
  have hZ : ⇑(Y + Wsec w) = fun y ↦ Y y + W y w := by
    ext y
    simp [Wsec]
  refine ⟨Y + Wsec w, hw𝒰, hZ ▸ hY.add_section (hW w), fun x t ht hper hmaps hxL ↦ ?_⟩
  rw [hZ] at hper hmaps hxL ⊢
  by_cases htx : (t, x) ∈ interior V
  · -- Near the degenerate orbits of `Y`, the parameter `w` is generic.
    obtain ⟨g, hg, hgv⟩ := exists_contMDiffAt_mvfderiv_ne_zero (I := I)
      (ne_zero_of_mem_of_subset_zeroSectionCompl hL0 hxL) 1
    exact ⟨g, hg, hgv, hwD t x (hBV ⟨hwB, interior_subset htx⟩)
      (mem_flowDomain_of_mapsTo (hfam1.apply_param (v := fun (w : Fin n → E) y ↦ Y y + W y w) w)
        hK ht.1.le hmaps) hper g hg hgv⟩
  · exact hwQ x t ht hper hmaps hxL htx

/-- **Doubling the period bound.** A smooth vector field whose closed orbits of return time at most
`T` in the window of `K` and `L` are nondegenerate is a limit of smooth vector fields whose closed
orbits of return time at most `2 T` in this window are nondegenerate. -/
private theorem mem_closure_setOf_isNondegenerateWindow_two_mul (hK : IsCompact K)
    (hL : IsClosed L) (hL0 : L ⊆ zeroSectionCompl E (TangentSpace (M := M) I)) {T : ℝ}
    {X : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯}
    (hX : ContMDiff I I.tangent ∞ fun x ↦ (⟨x, X x⟩ : TangentBundle I M))
    (hXT : IsNondegenerateWindow X K L T) :
    letI := frameTopology (I := I) (n := k) e U hU
    X ∈ closure {Z : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯ |
      (ContMDiff I I.tangent ∞ fun x ↦ (⟨x, Z x⟩ : TangentBundle I M)) ∧
        IsNondegenerateWindow Z K L (2 * T)} := by
  let := frameTopology (I := I) (n := k) e U hU
  refine mem_closure_iff_nhds.2 fun 𝒰 h𝒰 ↦ ?_
  obtain ⟨Y, hY𝒰, hY, hYcov⟩ := exists_smooth_forall_isNondegenerateReturn_cover (e := e)
    (hU := hU) hK hL hL0 hX hXT (interior 𝒰) (interior_mem_nhds.2 h𝒰)
  obtain ⟨Z, hZ𝒰, hZ, hZT⟩ := exists_smooth_isNondegenerateWindow_two_mul (e := e) (hU := hU)
    hK hL hL0 hY hYcov (interior 𝒰) (isOpen_interior.mem_nhds hY𝒰)
  exact ⟨Z, interior_subset hZ𝒰, hZ, hZT⟩

/-- Every smooth vector field is a limit of `C^k` vector fields whose closed orbits of return time
at most `A` in the window of `K` and `L` are nondegenerate: start from the period bound of
`TauCeti.exists_pos_isNondegenerateWindow` and double it until it exceeds `A`. -/
private theorem mem_closure_setOf_isNondegenerateWindow (hK : IsCompact K) (hL : IsClosed L)
    (hL0 : L ⊆ zeroSectionCompl E (TangentSpace (M := M) I))
    {X : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯}
    (hX : ContMDiff I I.tangent ∞ fun x ↦ (⟨x, X x⟩ : TangentBundle I M)) (A : ℝ) :
    letI := frameTopology (I := I) (n := k) e U hU
    X ∈ closure {Z : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯ | IsNondegenerateWindow Z K L A} := by
  let := frameTopology (I := I) (n := k) e U hU
  obtain ⟨ε, hε, hXε⟩ := exists_pos_isNondegenerateWindow (hX.of_le (by simp)) hK hL hL0
  set S : ℕ → Set Cₛ^k⟮I; E, TangentSpace (M := M) I⟯ := fun n ↦ {Z |
    (ContMDiff I I.tangent ∞ fun x ↦ (⟨x, Z x⟩ : TangentBundle I M)) ∧
      IsNondegenerateWindow Z K L (2 ^ n * ε)}
  have hS : ∀ n, X ∈ closure (S n) := by
    intro n
    induction n with
    | zero => exact subset_closure ⟨hX, by simpa using hXε⟩
    | succ n ih =>
      refine closure_minimal (s := S n) ?_ isClosed_closure ih
      rintro Z ⟨hZs, hZw⟩
      have h := mem_closure_setOf_isNondegenerateWindow_two_mul (e := e) (hU := hU) hK hL hL0
        hZs hZw
      rwa [← mul_assoc, ← pow_succ'] at h
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (A / ε) one_lt_two
  have hA : A ≤ 2 ^ n * ε := ((div_lt_iff₀ hε).1 hn).le
  refine closure_mono (s := S n) ?_ (hS n)
  rintro Z ⟨-, hZw⟩ x t ht
  exact hZw x t ⟨ht.1, ht.2.trans hA⟩

end VectorFieldSpace

section CutoffFamily

variable [IsManifold I ∞ M] {k : ℕ}

open NormedContDiffMapSupportedIn

/- The chart cutoffs `Ac` and the spaces `NormedContDiffMapSupportedIn` come from private imports,
so the helpers below take them as explicit binders rather than as section variables. -/

/-- The perturbation of `X₀` by the chart extensions of a tuple of `C^k` maps, the map of index
`i ∈ S` being supported in the chart image `cᵢ '' tsupport ρᵢ` of the support of the cutoff `ρᵢ`
and read in the trivialization at `i`. -/
private def cutoffFamily (Ac : ChartCutoffs I M k M)
    (hAc : ∀ x, (Ac.chart x).source ⊆ (trivializationAt E (TangentSpace (M := M) I) x).baseSet)
    (S : Finset M) (X₀ : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯)
    (a : (i : S) → NormedContDiffMapSupportedIn E E k (Ac.chartSupport i)) (x : M) :
    TangentSpace I x :=
  X₀ x + ∑ i : S, ((trivializationAt E (TangentSpace (M := M) I) i).chartTestSection (I := I)
    (Ac.chart i) (Ac.contMDiffOn_chart i) (hAc i)
      (TestFunction.ofSupportedIn (Ac.chartSupport_subset_target i)
        (toContDiffMapSupportedIn (a i)))).val x

/-- The perturbations of `X₀` by chart extensions form a jointly `C¹` family indexed by the Banach
space of tuples of `C^k` maps supported in the compact sets `cᵢ '' tsupport ρᵢ`. -/
private theorem contMDiff_cutoffFamily (Ac : ChartCutoffs I M k M)
    (hAc : ∀ x, (Ac.chart x).source ⊆ (trivializationAt E (TangentSpace (M := M) I) x).baseSet)
    (S : Finset M) (X₀ : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯)
    (hk : 1 ≤ k) :
    ContMDiff (𝓘(ℝ, (i : S) → NormedContDiffMapSupportedIn E E k (Ac.chartSupport i)).prod I)
      I.tangent 1 (fun z : ((i : S) → NormedContDiffMapSupportedIn E E k (Ac.chartSupport i)) × M ↦
        (⟨z.2, cutoffFamily Ac hAc S X₀ z.1 z.2⟩ : TangentBundle I M)) := by
  have hk' : ((1 : ℕ) : ℕ∞ω) ≤ ((k : ℕ∞) : ℕ∞ω) := by exact_mod_cast hk
  refine ContMDiff.add_sum_param (n := 1)
    (J := 𝓘(ℝ, (i : S) → NormedContDiffMapSupportedIn E E k (Ac.chartSupport i)))
    (s := Finset.univ)
    (w := fun (i : S) (a : (i : S) → NormedContDiffMapSupportedIn E E k (Ac.chartSupport i)) x ↦
      ((trivializationAt E (TangentSpace (M := M) I) i).chartTestSection (I := I) (Ac.chart i)
        (Ac.contMDiffOn_chart i) (hAc i) (TestFunction.ofSupportedIn
          (Ac.chartSupport_subset_target i) (toContDiffMapSupportedIn (a i)))).val x)
    (X₀.contMDiff.of_le (by exact_mod_cast hk)) fun i _ ↦ ?_
  -- Each term is the chart-extension family, composed with the projection to the factor `i`.
  exact (((trivializationAt E (TangentSpace (M := M) I) i).contMDiff_chartTestSection_ofSupportedIn
    (Ac.chart i) (Ac.contMDiffOn_chart i) (hAc i) (Ac.chartSupport_subset_target i)).of_le
      hk').comp ((((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun i : S ↦ NormedContDiffMapSupportedIn E E k (Ac.chartSupport i)) i).contDiff
          ).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)

/-- The tuple of chart localizations `(ρᵢ (X - X₀)) ∘ cᵢ⁻¹`, `i ∈ S`, read in the trivializations
at the indices. -/
private def cutoffLocalization (Ac : ChartCutoffs I M k M)
    (hAc : ∀ x, (Ac.chart x).source ⊆ (trivializationAt E (TangentSpace (M := M) I) x).baseSet)
    (S : Finset M) (X₀ : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯)
    (X : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯) :
    (i : S) → NormedContDiffMapSupportedIn E E k (Ac.chartSupport i) := fun i ↦
  ofContDiffMapSupportedIn ((trivializationAt E (TangentSpace (M := M) I) i).chartLocalization
    (Ac.chart i) (Ac.contMDiffOn_chart_symm i) (hAc i) (Ac.cutoff i) (Ac.chartSupport i)
    (Ac.chartSupport_subset_target i) (Ac.mapsTo_chartSupport i) (X - X₀))

omit [T2Space M] in
/-- The chart localizations depend continuously on the field, for the frame topology of any
covering system of smooth frames. -/
private theorem continuous_cutoffLocalization [FiniteDimensional ℝ E] (Ac : ChartCutoffs I M k M)
    (hAc : ∀ x, (Ac.chart x).source ⊆ (trivializationAt E (TangentSpace (M := M) I) x).baseSet)
    (S : Finset M) (X₀ : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯)
    {κ : Type*}
    (e : κ → Trivialization E (π E (TangentSpace (M := M) I))) [∀ j, MemTrivializationAtlas (e j)]
    (U : κ → Opens M) (hU : ∀ j, (U j : Set M) ⊆ (e j).baseSet)
    (hcover : ∀ y : M, ∃ j, y ∈ U j) :
    letI := frameTopology (I := I) (n := k) e U hU
    Continuous (cutoffLocalization Ac hAc S X₀) := by
  let := frameTopology (I := I) (n := k) e U hU
  let _ := isTopologicalAddGroup_frameTopology (I := I) (n := k) e U hU
  -- Each component is the chart localization of `X - X₀`, read in the normed space.
  refine continuous_pi fun i ↦ (((continuousLinearEquiv ℝ E E k
    (Ac.chartSupport i)).symm.continuous.comp (((trivializationAt E (TangentSpace (M := M) I)
      i).continuous_chartLocalization (Ac.chart i) (Ac.contMDiffOn_chart_symm i) (hAc i)
        (Ac.cutoff i) (Ac.chartSupport i) (Ac.chartSupport_subset_target i)
          (Ac.mapsTo_chartSupport i) e U hU hcover).comp
            (continuous_id.sub (continuous_const (y := X₀)))))).congr fun X ↦ ?_
  simp [cutoffLocalization]

omit [T2Space M] in
/-- The chart localizations of `X₀` itself vanish. -/
private theorem cutoffLocalization_self (Ac : ChartCutoffs I M k M)
    (hAc : ∀ x, (Ac.chart x).source ⊆ (trivializationAt E (TangentSpace (M := M) I) x).baseSet)
    (S : Finset M) (X₀ : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯)
    :
    cutoffLocalization Ac hAc S X₀ X₀ = 0 := by
  funext i
  simp only [cutoffLocalization, sub_self, map_zero, ofContDiffMapSupportedIn_zero, Pi.zero_apply]

/-- On a compact set `K'`, the perturbation of `X₀` by the chart localizations of `X` along the
cutoffs meeting `K'` is `X₀ + ∑ᵢ ρᵢ (X - X₀) = X`, since these cutoffs sum to `1` on `K'`. -/
private theorem eqOn_cutoffFamily_cutoffLocalization (Ac : ChartCutoffs I M k M)
    (hAc : ∀ x, (Ac.chart x).source ⊆ (trivializationAt E (TangentSpace (M := M) I) x).baseSet)
    (X₀ : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯)
    {K' : Set M} (hK' : IsCompact K')
    (X : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯) :
    EqOn (cutoffFamily Ac hAc (Ac.meeting K' hK') X₀
      (cutoffLocalization Ac hAc (Ac.meeting K' hK') X₀ X)) X K' := by
  intro x hx
  -- On `K'`, the sum over the cutoffs meeting `K'` recovers `X - X₀`.
  have h := Ac.sum_chartTestSection_chartLocalization_apply_of_mem
    (fun i ↦ trivializationAt E (TangentSpace (M := M) I) i) hAc hK' (X - X₀) hx
  rw [ContMDiffSection.coe_sum, Finset.sum_apply, ← Finset.sum_coe_sort] at h
  simp only [cutoffFamily, cutoffLocalization, toContDiffMapSupportedIn_ofContDiffMapSupportedIn, h]
  rw [ContMDiffSection.coe_sub, Pi.sub_apply, add_sub_cancel]

end CutoffFamily

section Dense

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
  (k : ℕ) {κ : Type*} (e : κ → Trivialization E (π E (TangentSpace (M := M) I)))
  [∀ j, MemTrivializationAtlas (e j)]
  (U : κ → Opens M) (hU : ∀ j, (U j : Set M) ⊆ (e j).baseSet)

/-- **Closed orbits contained in a compact set are generically nondegenerate.** Let `M` be a
σ-compact Hausdorff boundaryless smooth manifold modelled on a finite-dimensional real space, which
need not be compact, and give the `C^k` vector fields on `M` the frame topology of any system of
smooth frames. For every compact set `K`, every closed set `L` of nonzero tangent vectors and every
`A`, the `C^k` vector fields all of whose closed orbits with return time `t ∈ (0, A]`, multiple
covers included, contained in `K` on `[0, t]` and through a point with velocity in `L`, are
nondegenerate form a dense set. For `k ≥ 1` and a covering frame system it is also open
(`TauCeti.isOpen_setOf_forall_mapsTo_velocity_mem_not_hasEigenvalue_returnDerivative`). -/
theorem dense_setOf_forall_mapsTo_velocity_mem_not_hasEigenvalue_returnDerivative
    [SigmaCompactSpace M] {K : Set M} (hK : IsCompact K) {L : Set (TangentBundle I M)}
    (hL : IsClosed L) (hL0 : L ⊆ zeroSectionCompl E (TangentSpace (M := M) I)) (A : ℝ) :
    letI := frameTopology (I := I) (n := k) e U hU
    Dense {X : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯ | ∀ x, ∀ t ∈ Ioc 0 A, flowOf X t x = x →
      MapsTo (fun s ↦ flowOf X s x) (Icc 0 t) K → (⟨x, X x⟩ : TangentBundle I M) ∈ L →
        ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x ∧ mvfderiv I g x (X x) ≠ 0 ∧
          ¬(returnDerivative X g t x).HasEigenvalue 1} := by
  let := frameTopology (I := I) (n := k) e U hU
  have hsmooth := dense_setOf_contMDiff (I := I) (N := k) e U hU
  exact dense_closure.1 (hsmooth.mono fun X hX ↦
    mem_closure_setOf_isNondegenerateWindow (e := e) (hU := hU) hK hL hL0 hX A)

/-- **Closed orbits with velocity in a closed set are generically nondegenerate.** Let `M` be a
compact Hausdorff boundaryless smooth manifold modelled on a finite-dimensional real space, and give
the `C^k` vector fields on `M` the frame topology of any system of smooth frames. For every closed
set `L` of nonzero tangent vectors and every `A`, the `C^k` vector fields all of whose closed orbits
with return time in `(0, A]`, multiple covers included, through a point with velocity in `L` are
nondegenerate form a dense set. For `k ≥ 1` and a covering frame system it is also open
(`TauCeti.isOpen_setOf_forall_velocity_mem_not_hasEigenvalue_returnDerivative`). -/
theorem dense_setOf_forall_velocity_mem_not_hasEigenvalue_returnDerivative [CompactSpace M]
    {L : Set (TangentBundle I M)} (hL : IsClosed L)
    (hL0 : L ⊆ zeroSectionCompl E (TangentSpace (M := M) I)) (A : ℝ) :
    letI := frameTopology (I := I) (n := k) e U hU
    Dense {X : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯ | ∀ x, ∀ t ∈ Ioc 0 A, flowOf X t x = x →
      (⟨x, X x⟩ : TangentBundle I M) ∈ L → ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x ∧
        mvfderiv I g x (X x) ≠ 0 ∧ ¬(returnDerivative X g t x).HasEigenvalue 1} := by
  let := frameTopology (I := I) (n := k) e U hU
  refine (dense_setOf_forall_mapsTo_velocity_mem_not_hasEigenvalue_returnDerivative k e U hU
    isCompact_univ hL hL0 A).mono ?_
  intro X hX x t ht hper hxL
  exact hX x t ht hper (mapsTo_univ _ _) hxL

open NormedContDiffMapSupportedIn in
/-- **Nondegeneracy of the closed orbits contained in a compact set is an open condition.** Let `M`
be a σ-compact Hausdorff boundaryless smooth manifold modelled on a finite-dimensional real space,
which need not be compact, `k ≥ 1`, and give the `C^k` vector fields on `M` the frame topology of
any covering system of smooth frames. For every compact set `K`, every closed set `L` of tangent
vectors and every `A`, the `C^k` vector fields all of whose closed orbits with return time
`t ∈ (0, A]`, contained in `K` on `[0, t]` and through a point with velocity in `L`, are
nondegenerate form an open set. For families of fields indexed by a Banach manifold this is
`TauCeti.isOpen_setOf_forall_mapsTo_velocity_mem_not_hasEigenvalue_returnDerivative_param`. -/
theorem isOpen_setOf_forall_mapsTo_velocity_mem_not_hasEigenvalue_returnDerivative
    [SigmaCompactSpace M] (hk : 1 ≤ k) (hcover : ∀ y : M, ∃ j, y ∈ U j) {K : Set M}
    (hK : IsCompact K) {L : Set (TangentBundle I M)} (hL : IsClosed L) (A : ℝ) :
    letI := frameTopology (I := I) (n := k) e U hU
    IsOpen {X : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯ | ∀ x, ∀ t ∈ Ioc 0 A, flowOf X t x = x →
      MapsTo (fun s ↦ flowOf X s x) (Icc 0 t) K → (⟨x, X x⟩ : TangentBundle I M) ∈ L →
        ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x ∧ mvfderiv I g x (X x) ≠ 0 ∧
          ¬(returnDerivative X g t x).HasEigenvalue 1} := by
  let := frameTopology (I := I) (n := k) e U hU
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have hC1 (X : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯) :
      CMDiff 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)) :=
    X.contMDiff.of_le (by exact_mod_cast hk)
  refine isOpen_iff_mem_nhds.2 fun X₀ hX₀ ↦ ?_
  -- Near `X₀`, every field agrees on a neighbourhood of `K` with a member of a jointly `C¹` family
  -- indexed by a Banach space, built from the finitely many chart cutoffs meeting a compact
  -- neighbourhood `K'` of `K`.
  obtain ⟨K', hK'c, hKK'⟩ := exists_compact_superset hK
  obtain ⟨Ac, hAc⟩ := ChartCutoffs.exists_source_subset_baseSet (I := I) (F := E)
    (V := TangentSpace (M := M) I) (n := (k : ℕ∞))
  set S := Ac.meeting K' hK'c
  have hv := contMDiff_cutoffFamily Ac hAc S X₀ hk
  have hloc := continuous_cutoffLocalization Ac hAc S X₀ e U hU hcover
  have hloc0 := cutoffLocalization_self Ac hAc S X₀
  have hvloc := eqOn_cutoffFamily_cutoffLocalization Ac hAc X₀ hK'c
  -- Near `K`, `X₀` is the member of the family at `0`, so its window stays nondegenerate for the
  -- members near `0`; and `X` agrees near `K` with the member at its localization, which tends to
  -- `0` as `X → X₀`.
  have h0 : IsNondegenerateWindow (cutoffFamily Ac hAc S X₀ 0) K L A :=
    isNondegenerateWindow_of_eqOn (hv.apply_param 0) (hC1 X₀) hK isOpen_interior hKK'
      (fun x hx ↦ (hloc0 ▸ hvloc X₀ (interior_subset hx)).symm) hX₀
  have hev := eventually_forall_mapsTo_velocity_mem_not_hasEigenvalue_returnDerivative hv
    (a₀ := 0) hK hL fun x t ht _ ↦ h0 x t ht
  filter_upwards [(hloc.tendsto X₀).eventually (by rw [hloc0]; exact hev)] with X hX
  exact isNondegenerateWindow_of_eqOn (hC1 X) (hv.apply_param _) hK isOpen_interior hKK'
    ((hvloc X).mono interior_subset) hX

/-- **Nondegeneracy of the closed orbits with velocity in a closed set is open in the space of
`C^k` vector fields.** Let `M` be a compact Hausdorff boundaryless smooth manifold modelled on a
finite-dimensional real space, `k ≥ 1`, and give the `C^k` vector fields on `M` the frame topology
of any covering system of smooth frames. For every closed set `L` of tangent vectors and every `A`,
the `C^k` vector fields `X` such that every closed orbit of `X` with return time in `(0, A]`,
multiple covers included, through a point `x` with velocity `X x ∈ L` is nondegenerate form an open
set. No condition on the zeros of `X` is imposed. -/
theorem isOpen_setOf_forall_velocity_mem_not_hasEigenvalue_returnDerivative [CompactSpace M]
    (hk : 1 ≤ k) (hcover : ∀ y : M, ∃ j, y ∈ U j) {L : Set (TangentBundle I M)} (hL : IsClosed L)
    (A : ℝ) :
    letI := frameTopology (I := I) (n := k) e U hU
    IsOpen {X : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯ | ∀ x, ∀ t ∈ Ioc 0 A, flowOf X t x = x →
      (⟨x, X x⟩ : TangentBundle I M) ∈ L → ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x ∧
        mvfderiv I g x (X x) ≠ 0 ∧ ¬(returnDerivative X g t x).HasEigenvalue 1} := by
  -- Every closed orbit is contained in the compact set `M`.
  convert isOpen_setOf_forall_mapsTo_velocity_mem_not_hasEigenvalue_returnDerivative k e U hU hk
    hcover isCompact_univ hL A using 1
  ext X
  exact ⟨fun h x t ht hper _ hxL ↦ h x t ht hper hxL,
    fun h x t ht hper hxL ↦ h x t ht hper (mapsTo_univ _ _) hxL⟩

/-- **Nondegeneracy of the closed orbits of bounded period is open in the space of `C^k` vector
fields.** Let `M` be a compact Hausdorff boundaryless smooth manifold modelled on a
finite-dimensional real space, `k ≥ 1`, and give the `C^k` vector fields on `M` the frame topology
of any covering system of smooth frames. For every compact set `K ⊆ M` and every `A`, the `C^k`
vector fields `X` such that every closed orbit through a point of `K` with return time in `(0, A]`,
multiple covers included, is nondegenerate form an open set. For `A > 0` such a field has no zero
on `K`. -/
theorem isOpen_setOf_forall_not_hasEigenvalue_returnDerivative_period_le [CompactSpace M]
    (hk : 1 ≤ k) (hcover : ∀ y : M, ∃ j, y ∈ U j) {K : Set M} (hK : IsCompact K) (A : ℝ) :
    letI := frameTopology (I := I) (n := k) e U hU
    IsOpen {X : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯ | ∀ x ∈ K, ∀ t ∈ Ioc 0 A,
      flowOf X t x = x → ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x ∧ mvfderiv I g x (X x) ≠ 0 ∧
        ¬(returnDerivative X g t x).HasEigenvalue 1} := by
  -- This is the velocity window of the tangent vectors based in `K`.
  convert isOpen_setOf_forall_velocity_mem_not_hasEigenvalue_returnDerivative k e U hU hk hcover
    (hK.isClosed.preimage (FiberBundle.continuous_proj E (TangentSpace (M := M) I))) A using 1
  ext X
  exact ⟨fun h x t ht hper hxK ↦ h x hxK t ht hper, fun h x hxK t ht hper ↦ h x t ht hper hxK⟩

/-- The vector fields all of whose nonstationary closed orbits in the flow domain are nondegenerate
are those whose closed orbits with return time at most `A`, contained in `K n` and with velocity in
`L m`, are nondegenerate, for all `n`, `A` and `m`, for some compact sets `K n` and some compact
sets `L m` of nonzero tangent vectors. -/
private theorem exists_isCompact_setOf_forall_ne_zero_eq_iInter [SigmaCompactSpace M]
    (hk : 1 ≤ k) :
    ∃ K : ℕ → Set M, (∀ n, IsCompact (K n)) ∧ ∃ L : ℕ → Set (TangentBundle I M),
      (∀ m, IsCompact (L m)) ∧ (∀ m, L m ⊆ zeroSectionCompl E (TangentSpace (M := M) I)) ∧
      {X : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯ | ∀ x, X x ≠ 0 → ∀ t > 0, (t, x) ∈ flowDomain X →
        flowOf X t x = x → ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x ∧
          mvfderiv I g x (X x) ≠ 0 ∧ ¬(returnDerivative X g t x).HasEigenvalue 1} =
        ⋂ p : ℕ × ℕ × ℕ, {X : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯ | ∀ x,
          ∀ t ∈ Ioc 0 (p.2.1 : ℝ), flowOf X t x = x →
            MapsTo (fun s ↦ flowOf X s x) (Icc 0 t) (K p.1) →
              (⟨x, X x⟩ : TangentBundle I M) ∈ L p.2.2 → ∃ g : M → ℝ,
                ContMDiffAt I 𝓘(ℝ) 1 g x ∧ mvfderiv I g x (X x) ≠ 0 ∧
                  ¬(returnDerivative X g t x).HasEigenvalue 1} := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  -- The nonzero tangent vectors are σ-compact, and `M` has a compact exhaustion.
  obtain ⟨L, hLc, hL⟩ := exists_isCompact_tangentBundle_ne_zero_iff_exists_mem (I := I) (M := M)
  let K := CompactExhaustion.choice M
  refine ⟨K, K.isCompact, L, hLc, fun m p hp ↦
    (mem_zeroSectionCompl (F := E) (E := TangentSpace (M := M) I)).2
      ((hL p.proj p.snd).2 ⟨m, hp⟩), ?_⟩
  ext X
  simp only [mem_ofPred_eq, mem_iInter, Prod.forall]
  exact forall_ne_zero_not_hasEigenvalue_returnDerivative_iff_forall_mapsTo_velocity_mem
    (X.contMDiff.of_le (by exact_mod_cast hk)) K hL

/-- **Nondegeneracy of all nonstationary closed orbits is a `Gδ` condition on `C^k` vector
fields.** Let `M` be a σ-compact Hausdorff boundaryless smooth manifold modelled on a
finite-dimensional real space, which need not be compact, `k ≥ 1`, and give the `C^k` vector fields
on `M` the frame topology of any covering system of smooth frames. The `C^k` vector fields `X` such
that every closed orbit of `X` through a point `x` with `X x ≠ 0`, at every positive return time in
the flow domain, so with all its multiple covers, is nondegenerate form a `Gδ` set. The zeros of `X`
are unrestricted. -/
theorem isGδ_setOf_forall_ne_zero_not_hasEigenvalue_returnDerivative [SigmaCompactSpace M]
    (hk : 1 ≤ k) (hcover : ∀ y : M, ∃ j, y ∈ U j) :
    letI := frameTopology (I := I) (n := k) e U hU
    IsGδ {X : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯ | ∀ x, X x ≠ 0 → ∀ t > 0,
      (t, x) ∈ flowDomain X → flowOf X t x = x → ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x ∧
        mvfderiv I g x (X x) ≠ 0 ∧ ¬(returnDerivative X g t x).HasEigenvalue 1} := by
  let := frameTopology (I := I) (n := k) e U hU
  obtain ⟨K, hK, L, hLc, -, hKL⟩ :=
    exists_isCompact_setOf_forall_ne_zero_eq_iInter (I := I) (M := M) k hk
  rw [hKL]
  exact IsGδ.iInter_of_isOpen fun p ↦
    isOpen_setOf_forall_mapsTo_velocity_mem_not_hasEigenvalue_returnDerivative k e U hU hk hcover
      (hK p.1) (hLc p.2.2).isClosed p.2.1

/-- **The closed-return genericity theorem reduces to the density of the windows.** Let `M` be a
σ-compact Hausdorff boundaryless smooth manifold modelled on a finite-dimensional real space, which
need not be compact, `k ≥ 1`, and give the `C^k` vector fields on `M` the frame topology of any
covering system of smooth frames. The `C^k` vector fields all of whose nonstationary closed orbits
are nondegenerate at every positive return time in the flow domain, multiple covers included, form
a residual set if and only if, for every compact set `K`, every closed set `L` of nonzero tangent
vectors and every `A`, the vector fields whose closed orbits of return time in `(0, A]`, contained
in `K` and with velocity in `L`, are nondegenerate form a dense set. -/
theorem setOf_forall_ne_zero_not_hasEigenvalue_returnDerivative_mem_residual_iff
    [SigmaCompactSpace M] (hk : 1 ≤ k) (hcover : ∀ y : M, ∃ j, y ∈ U j) :
    letI := frameTopology (I := I) (n := k) e U hU
    {X : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯ | ∀ x, X x ≠ 0 → ∀ t > 0, (t, x) ∈ flowDomain X →
      flowOf X t x = x → ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x ∧ mvfderiv I g x (X x) ≠ 0 ∧
        ¬(returnDerivative X g t x).HasEigenvalue 1} ∈
        residual Cₛ^k⟮I; E, TangentSpace (M := M) I⟯ ↔
      ∀ K : Set M, IsCompact K → ∀ L : Set (TangentBundle I M), IsClosed L →
        L ⊆ zeroSectionCompl E (TangentSpace (M := M) I) → ∀ A : ℝ,
          Dense {X : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯ | ∀ x, ∀ t ∈ Ioc 0 A,
            flowOf X t x = x → MapsTo (fun s ↦ flowOf X s x) (Icc 0 t) K →
              (⟨x, X x⟩ : TangentBundle I M) ∈ L → ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x ∧
                mvfderiv I g x (X x) ≠ 0 ∧ ¬(returnDerivative X g t x).HasEigenvalue 1} := by
  let := frameTopology (I := I) (n := k) e U hU
  constructor
  · -- Each window contains the residual set, and the space of sections is a Baire space.
    intro h K hK L _ hL0 A
    have := baireSpace_frameTopology (I := I) (n := k) e U hU hcover
    refine dense_of_mem_residual (mem_of_superset h fun X hX x t ht hper hmaps hxL ↦ ?_)
    exact hX x ((mem_zeroSectionCompl (F := E) (E := TangentSpace (M := M) I)).1 (hL0 hxL)) t
      ht.1 (mem_flowDomain_of_mapsTo (X.contMDiff.of_le (by exact_mod_cast hk)) hK ht.1.le hmaps)
      hper
  · -- Countably many open dense windows cut out the set.
    intro h
    obtain ⟨K, hK, L, hLc, hL0, hKL⟩ :=
      exists_isCompact_setOf_forall_ne_zero_eq_iInter (I := I) (M := M) k hk
    rw [hKL]
    exact countable_iInter_mem.2 fun p ↦ residual_of_dense_open
      (isOpen_setOf_forall_mapsTo_velocity_mem_not_hasEigenvalue_returnDerivative k e U hU hk
        hcover (hK p.1) (hLc p.2.2).isClosed p.2.1)
      (h _ (hK p.1) _ (hLc p.2.2).isClosed (hL0 p.2.2) p.2.1)

/-- **The Kupka–Smale theorem for closed orbits.** Let `M` be a σ-compact Hausdorff boundaryless
smooth manifold modelled on a finite-dimensional real space, which need not be compact, `k ≥ 1`,
and give the `C^k` vector fields on `M` the frame topology of any covering system of smooth frames.
The `C^k` vector fields all of whose nonstationary closed orbits are nondegenerate at every
positive return time in the flow domain, multiple covers included, form a residual set. The
flow-domain condition only matters on a noncompact manifold: on a compact manifold every trajectory
is defined for all time (`TauCeti.isCompleteVectorField_of_compactSpace`). -/
theorem setOf_forall_ne_zero_not_hasEigenvalue_returnDerivative_mem_residual [SigmaCompactSpace M]
    (hk : 1 ≤ k) (hcover : ∀ y : M, ∃ j, y ∈ U j) :
    letI := frameTopology (I := I) (n := k) e U hU
    {X : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯ | ∀ x, X x ≠ 0 → ∀ t > 0, (t, x) ∈ flowDomain X →
      flowOf X t x = x → ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x ∧ mvfderiv I g x (X x) ≠ 0 ∧
        ¬(returnDerivative X g t x).HasEigenvalue 1} ∈
        residual Cₛ^k⟮I; E, TangentSpace (M := M) I⟯ :=
  (setOf_forall_ne_zero_not_hasEigenvalue_returnDerivative_mem_residual_iff k e U hU hk hcover).2
    fun _ hK _ hL hL0 A ↦
      dense_setOf_forall_mapsTo_velocity_mem_not_hasEigenvalue_returnDerivative k e U hU hK hL hL0 A

/-- **Generic vector fields have nondegenerate closed orbits.** Let `M` be a σ-compact Hausdorff
boundaryless smooth manifold modelled on a finite-dimensional real space, which need not be compact,
`k ≥ 1`, and give the `C^k` vector fields on `M` the frame topology of any covering system of
smooth frames. The `C^k` vector fields all of whose nonstationary closed orbits are nondegenerate at
every positive return time in the flow domain, multiple covers included, form a dense set. -/
theorem dense_setOf_forall_ne_zero_not_hasEigenvalue_returnDerivative [SigmaCompactSpace M]
    (hk : 1 ≤ k) (hcover : ∀ y : M, ∃ j, y ∈ U j) :
    letI := frameTopology (I := I) (n := k) e U hU
    Dense {X : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯ | ∀ x, X x ≠ 0 → ∀ t > 0,
      (t, x) ∈ flowDomain X → flowOf X t x = x → ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x ∧
        mvfderiv I g x (X x) ≠ 0 ∧ ¬(returnDerivative X g t x).HasEigenvalue 1} := by
  let := frameTopology (I := I) (n := k) e U hU
  have := baireSpace_frameTopology (I := I) (n := k) e U hU hcover
  exact dense_of_mem_residual
    (setOf_forall_ne_zero_not_hasEigenvalue_returnDerivative_mem_residual k e U hU hk hcover)

end Dense

end TauCeti
