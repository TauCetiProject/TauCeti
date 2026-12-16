/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.VectorFieldSpace
import TauCeti.Geometry.Manifold.Flow.Complete
import TauCeti.Geometry.Manifold.Flow.FlowOut
import TauCeti.Geometry.Manifold.Flow.IteratePerturbation
import TauCeti.Geometry.Manifold.Flow.KupkaSmale
import TauCeti.Geometry.Manifold.Flow.RestPoint
import TauCeti.Geometry.Manifold.VectorBundle.Section.CompletelyMetrizable
import TauCeti.Geometry.Manifold.VectorBundle.Section.Smoothing
import Mathlib.Topology.Algebra.Module.Cardinality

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
  - *Covers.* A single generic dilation vanishes on all short closed orbits of `X` with velocity
    in `L` and makes all their returns up to time `2 T` nondegenerate
    by
    `TauCeti.exists_contMDiff_eventually_not_hasEigenvalue_returnDerivative_add_smul_of_isCompact`.
    Uniform isolation (`TauCeti.eventually_fst_eq_and_exists_flowOf_eq_snd_param`) and compactness
    (`TauCeti.eventually_forall_mapsTo_velocity_mem_imp`) ensure that every short closed orbit of
    the perturbed field with velocity in `L` still lies on one of these trajectories.
  - *Least periods.* The remaining degenerate closed orbits, of return time in `[T, 2 T]`, form a
    compact set of closed orbits of least period, which a generic flow-box translation family makes
    nondegenerate at once
    (`TauCeti.exists_dense_not_hasEigenvalue_returnDerivative_flowOf_add_of_isCompact`), while the
    other closed orbits stay nondegenerate by persistence.

Nondegeneracy transfers along each orbit by
`TauCeti.exists_not_hasEigenvalue_returnDerivative_flowOf`.

## Main results

* `TauCeti.dense_setOf_forall_velocity_mem_not_hasEigenvalue_returnDerivative`: for a closed set `L`
  of nonzero tangent vectors, the `C^k` fields whose closed orbits of return time in `(0, A]` with
  velocity in `L` are nondegenerate are dense.
* `TauCeti.setOf_forall_ne_zero_not_hasEigenvalue_returnDerivative_mem_residual`: **the Kupka–Smale
  theorem for closed orbits**, the `C^k` fields all of whose nonstationary closed orbits are
  nondegenerate form a residual set.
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

variable [BoundarylessManifold I M] [CompleteSpace E] [CompactSpace M]

/-- The degenerate closed orbits of a `C¹` field with velocity in a closed set form a closed set
of pairs `(t, x)`. -/
private theorem isClosed_setOf_not_isNondegenerateReturn {X : (x : M) → TangentSpace I x}
    (hX : CMDiff 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) {L : Set (TangentBundle I M)}
    (hL : IsClosed L) :
    IsClosed {y : ℝ × M | flowOf X y.1 y.2 = y.2 ∧ (⟨y.2, X y.2⟩ : TangentBundle I M) ∈ L ∧
      ¬IsNondegenerateReturn X y.1 y.2} := by
  have hc := isCompleteVectorField_of_compactSpace hX
  have hsec : Continuous fun y : ℝ × M ↦ (⟨y.2, X y.2⟩ : TangentBundle I M) :=
    hX.continuous.comp continuous_snd
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun y hy ↦ ?_)
  simp only [mem_compl_iff, mem_ofPred_eq, not_and, not_not] at hy
  by_cases hyL : (⟨y.2, X y.2⟩ : TangentBundle I M) ∈ L
  · have : Nonempty M := ⟨y.2⟩
    have := FiniteDimensional.of_locallyCompact_manifold M I
    have h := eventually_mem_flowDomain_and_not_hasEigenvalue_returnDerivative (J := 𝓘(ℝ, ℝ))
      (v := fun _ ↦ X) (contMDiff_totalSpace_comp_snd hX) (a₀ := 0) (hc.mem_flowDomain y.1 y.2)
      fun hper ↦ hy hper hyL
    have hslice : Tendsto (fun z : ℝ × M ↦ ((0 : ℝ), z)) (𝓝 y) (𝓝 (0, y)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [hslice.eventually h] with z hz
    exact fun ⟨hzper, _, hzn⟩ ↦ hzn (hz.2 hzper)
  · filter_upwards [hsec.continuousAt.eventually (hL.isOpen_compl.mem_nhds hyL)] with z hz
    exact fun ⟨_, hzL, _⟩ ↦ hz hzL

/-- When the short covers are nondegenerate, all remaining degenerate returns up to `2 T`
in the velocity window lie in a compact set of least-period returns. -/
private theorem exists_isCompact_leastPeriod_of_nondegenerate_covers
    {Y : (x : M) → TangentSpace I x} (hY1 : CMDiff 1 (fun x ↦ (⟨x, Y x⟩ : TangentBundle I M)))
    {L : Set (TangentBundle I M)} (hL : IsClosed L) {T : ℝ}
    (hcov : ∀ x, ∀ s ∈ Ioc 0 T, flowOf Y s x = x → (⟨x, Y x⟩ : TangentBundle I M) ∈ L →
      ∀ t ∈ Ioc 0 (2 * T), flowOf Y t x = x → IsNondegenerateReturn Y t x) :
    ∃ S : Set (ℝ × M), IsCompact S ∧
      (∀ z ∈ S, 0 < z.1 ∧ z ∈ flowDomain Y ∧ flowOf Y z.1 z.2 = z.2 ∧
        ∀ t ∈ Ioo 0 z.1, flowOf Y t z.2 ≠ z.2) ∧
      ∀ x, ∀ t ∈ Ioc 0 (2 * T), flowOf Y t x = x → (⟨x, Y x⟩ : TangentBundle I M) ∈ L →
        ¬IsNondegenerateReturn Y t x → (t, x) ∈ S := by
  rcases le_or_gt T 0 with hT | hT
  · refine ⟨∅, isCompact_empty, by simp, fun _ t ht ↦ ?_⟩
    linarith [ht.1, ht.2]
  have hYc := isCompleteVectorField_of_compactSpace hY1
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
      have hts : flowOf Y (t - s) x = x :=
        ((periodic_flowOf_of_flowOf_eq hY1 (hYc.mem_flowDomain s x) hs').sub_eq t).trans hper
      exact hcov x (t - s) ⟨by linarith [hs.2], by linarith⟩ hts hxL t
        ⟨hT.trans_le hTt, ht2⟩ hper
  refine ⟨S, hS, hSv, fun x t ht hper hxL hdeg ↦ ?_⟩
  have hTt : T ≤ t := le_of_not_gt fun htT ↦
    hdeg (hcov x t ⟨ht.1, htT.le⟩ hper hxL t ht hper)
  exact ⟨⟨⟨hTt, ht.2⟩, mem_univ _⟩, hper, hxL, hdeg⟩

/-- **No short closed orbits with velocity in `L`.** A `C¹` vector field has no closed orbit of
small positive return time through a point with velocity in a closed set `L` of nonzero vectors,
so all such closed orbits are vacuously nondegenerate. -/
private theorem exists_pos_forall_isNondegenerateReturn {X : (x : M) → TangentSpace I x}
    (hX : CMDiff 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) {L : Set (TangentBundle I M)}
    (hL : IsClosed L) (hL0 : L ⊆ zeroSectionCompl E (TangentSpace (M := M) I)) :
    ∃ ε > 0, ∀ x, ∀ t ∈ Ioc 0 ε, flowOf X t x = x → (⟨x, X x⟩ : TangentBundle I M) ∈ L →
      IsNondegenerateReturn X t x := by
  obtain ⟨ε, hε, hεev⟩ := exists_pos_eventually_period_le_of_isCompact_param (J := 𝓘(ℝ, ℝ))
    (v := fun _ ↦ X) (contMDiff_totalSpace_comp_snd hX) (a₀ := 0)
    (K := {x | (⟨x, X x⟩ : TangentBundle I M) ∈ L})
    (hL.preimage hX.continuous).isCompact
    fun _ hx ↦ ne_zero_of_mem_of_subset_zeroSectionCompl hL0 hx
  refine ⟨ε / 2, half_pos hε, fun x t ht hper hxL ↦ absurd ht.2 (not_le.2 ?_)⟩
  exact (half_lt_self hε).trans_le (hεev.self_of_nhds.self_of_nhdsSet x hxL t ht.1 hper)

end VelocityWindow

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [CompactSpace M]
  {k : ℕ} {ι : Type*} [Fintype ι]
  {e : ι → Trivialization E (π E (TangentSpace (M := M) I))}
  [∀ i, MemTrivializationAtlas (e i)]
  {U : ι → Opens M} {hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet}
  {c : ∀ i, U i} {K : ∀ i, Compacts (extChartAt I (c i)).target}
  (hK : ∀ y : M, ∃ i, ∃ hyU : y ∈ U i,
    ∃ hy : (⟨y, hyU⟩ : U i) ∈ (extChartAt I (c i)).source,
      (⟨extChartAt I (c i) ⟨y, hyU⟩, (extChartAt I (c i)).map_source hy⟩ :
        (extChartAt I (c i)).target) ∈ interior (K i : Set (extChartAt I (c i)).target))
  {L : Set (TangentBundle I M)}

omit [T2Space M] [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- A `C^k` vector field, `k ≥ 1`, is `C¹`. -/
private theorem contMDiff_one_of_one_le (hk : 1 ≤ k) (Z : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯) :
    CMDiff 1 (fun x ↦ (⟨x, Z x⟩ : TangentBundle I M)) :=
  Z.contMDiff.of_le (by exact_mod_cast hk)

omit [FiniteDimensional ℝ E] in
/-- A `C^k` vector field, `k ≥ 1`, on a compact manifold is complete. -/
private theorem isCompleteVectorField_of_one_le (hk : 1 ≤ k)
    (Z : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯) : IsCompleteVectorField ⇑Z :=
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  isCompleteVectorField_of_compactSpace (contMDiff_one_of_one_le hk Z)

include hK

omit [T2Space M] [CompactSpace M] in
/-- The `C^k` vector fields, `k ≥ 1`, form a jointly `C¹` family, indexed by themselves. -/
private theorem contMDiff_totalSpace_eval_one (hk : 1 ≤ k) :
    letI := finiteAtlasNormedAddCommGroup (𝕜 := ℝ) k e U hU hK
    letI := finiteAtlasNormedSpace (𝕜 := ℝ) k e U hU hK
    ContMDiff (𝓘(ℝ, Cₛ^k⟮I; E, TangentSpace (M := M) I⟯).prod I) I.tangent 1
      (fun z : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯ × M ↦ (⟨z.2, z.1 z.2⟩ : TangentBundle I M)) := by
  let := finiteAtlasNormedAddCommGroup (𝕜 := ℝ) k e U hU hK
  let := finiteAtlasNormedSpace (𝕜 := ℝ) k e U hU hK
  exact (contMDiff_totalSpace_eval_finiteAtlas k e U hU hK).of_le (by exact_mod_cast hk)

/-- **The step for closed orbits of least period.** Let `Y` be a smooth vector field whose closed
orbits through points with velocity in the closed set `L` of nonzero vectors, of return time at
most `T`, are nondegenerate at all their returns up to time `2 T`. Then arbitrarily close to `Y`
in the `C^k` topology there is a smooth field all of whose closed orbits of return time at most
`2 T` through points with velocity in `L` are nondegenerate. The remaining degenerate closed
orbits of `Y` have return times in `[T, 2 T]` and least period equal to their return time, and a
generic flow-box perturbation makes all of them nondegenerate at once. -/
private theorem exists_smooth_forall_isNondegenerateReturn_two_mul
    (hL : IsClosed L) (hL0 : L ⊆ zeroSectionCompl E (TangentSpace (M := M) I)) {T : ℝ}
    {Y : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯}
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
  obtain ⟨S, hS, hSv, hdeg⟩ :=
    exists_isCompact_leastPeriod_of_nondegenerate_covers (hY.of_le (by simp)) hL hcov
  obtain ⟨n, W, hW, -, U', hU', hdense⟩ :=
    exists_dense_not_hasEigenvalue_returnDerivative_flowOf_add_of_isCompact hY hS hSv
      (N := univ) univ_mem
  rw [isCompact_singleton.nhdsSet_prod_eq hS, nhdsSet_singleton] at hU'
  obtain ⟨B, hB, V, hV, hBV⟩ := mem_prod_iff.1 hU'
  have hSV : S ⊆ interior V := subset_interior_iff_mem_nhdsSet.2 hV
  -- Outside `interior V`, nondegeneracy persists along the family `w ↦ Y + W · w`.
  set Q : Set (ℝ × M) := Icc 0 (2 * T) ×ˢ univ \ interior V
  have hQ : IsCompact Q := (isCompact_Icc.prod isCompact_univ).diff isOpen_interior
  have hfam : ContMDiff (𝓘(ℝ, Fin n → E).prod I) I.tangent 1
      (fun z : (Fin n → E) × M ↦ (⟨z.2, Y z.2 + W z.2 z.1⟩ : TangentBundle I M)) :=
    (hY.add_clm_apply_param hW).of_le (by simp)
  have hc (w : Fin n → E) := isCompleteVectorField_of_compactSpace
    (hfam.apply_param (v := fun (w : Fin n → E) y ↦ Y y + W y w) w)
  have hpersist := eventually_forall_velocity_mem_not_hasEigenvalue_returnDerivative
    (v := fun (w : Fin n → E) y ↦ Y y + W y w) hfam (a₀ := 0) hQ
    (fun z _ _ _ ↦ (hc 0).mem_flowDomain z.1 z.2) hL (fun z _ _ hzL ↦ by
      simp only [map_zero, add_zero] at hzL ⊢
      exact ne_zero_of_mem_of_subset_zeroSectionCompl hL0 hzL)
    (fun z hz hpos hper hzL ↦ by
      simp only [map_zero, add_zero] at hper hzL ⊢
      exact of_not_not fun h ↦ hz.2 (hSV (hdeg z.2 z.1 ⟨hpos, hz.1.1.2⟩ hper hzL h)))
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
  have hZ : ⇑(Y + Wsec w) = fun y ↦ Y y + W y w := rfl
  refine ⟨Y + Wsec w, hw𝒰, hZ ▸ hY.add_section (hW w), fun x t ht hper hxL ↦ ?_⟩
  rw [hZ] at hper hxL ⊢
  by_cases htx : (t, x) ∈ interior V
  · -- Near the degenerate orbits of `Y`, the parameter `w` is generic.
    obtain ⟨g, hg, hgv⟩ := exists_contMDiffAt_mvfderiv_ne_zero (I := I)
      (ne_zero_of_mem_of_subset_zeroSectionCompl hL0 hxL) 1
    exact ⟨g, hg, hgv, hwD t x (hBV ⟨hwB, interior_subset htx⟩)
      ((hc w).mem_flowDomain t x) hper g hg hgv⟩
  · exact hwQ (t, x) ⟨⟨⟨ht.1.le, ht.2⟩, mem_univ x⟩, htx⟩ ht.1 hper hxL

/-- If a nearby field agrees with `X` on all short closed orbits with velocity in `L`, then
its own short closed orbits with velocity in `L` lie on these trajectories. -/
private theorem eventually_exists_flowOf_eq_of_eqOn_orbit (hk : 1 ≤ k)
    (hL : IsClosed L) (hL0 : L ⊆ zeroSectionCompl E (TangentSpace (M := M) I)) {T : ℝ}
    {X : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯}
    (hXT : ∀ x, ∀ t ∈ Ioc 0 T, flowOf X t x = x → (⟨x, X x⟩ : TangentBundle I M) ∈ L →
      IsNondegenerateReturn X t x) :
    letI := finiteAtlasNormedAddCommGroup (𝕜 := ℝ) k e U hU hK
    ∀ᶠ Z : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯ in 𝓝 X,
      ∀ z, ∀ s ∈ Ioc 0 T, flowOf Z s z = z → (⟨z, Z z⟩ : TangentBundle I M) ∈ L →
      (∀ x, (⟨x, X x⟩ : TangentBundle I M) ∈ L → ∀ t ∈ Ioc 0 T, flowOf X t x = x →
        ∀ r, Z (flowOf X r x) = X (flowOf X r x)) →
      ∃ x, (⟨x, X x⟩ : TangentBundle I M) ∈ L ∧ ∃ t ∈ Ioc 0 T, flowOf X t x = x ∧
        ∃ r, flowOf Z r x = z := by
  let := finiteAtlasNormedAddCommGroup (𝕜 := ℝ) k e U hU hK
  let := finiteAtlasNormedSpace (𝕜 := ℝ) k e U hU hK
  have := completeSpace_finiteAtlas (𝕜 := ℝ) k e U hU hK
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have h1 := contMDiff_one_of_one_le (I := I) (M := M) hk
  have hev := contMDiff_totalSpace_eval_one (e := e) (hU := hU) hK hk
  let Q (Z : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯) (y : ℝ × M) :=
    (∀ x, (⟨x, X x⟩ : TangentBundle I M) ∈ L → ∀ t ∈ Ioc 0 T, flowOf X t x = x →
      ∀ r, Z (flowOf X r x) = X (flowOf X r x)) →
    ∃ x, (⟨x, X x⟩ : TangentBundle I M) ∈ L ∧ ∃ t ∈ Ioc 0 T, flowOf X t x = x ∧
      ∃ r, flowOf Z r x = y.2
  refine (eventually_forall_mapsTo_velocity_mem_imp (Q := Q) (A := T) (a₀ := X)
    (v := fun (Z : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯) x ↦ Z x) hev isCompact_univ hL
    (fun _ _ ↦ ne_zero_of_mem_of_subset_zeroSectionCompl hL0) ?_).mono fun Z hZ z s hs hp ↦
      hZ z s hs hp (mapsTo_univ _ _)
  intro x t ht hD hper _ hxL
  obtain ⟨g, -, hgv, hnd⟩ := hXT x t ht hper hxL
  filter_upwards [eventually_fst_eq_and_exists_flowOf_eq_snd_param hev
    (v := fun (Z : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯) x ↦ Z x) (a₀ := X)
    hD hper (fun h ↦ hgv (by rw [h, map_zero])) hnd] with ⟨Z, s, z⟩ hZ hret hagree
  have hperZ : flowOf Z t x = x :=
    ((flowOf_eq_of_forall_mem_Icc_eq (h1 X) (h1 Z) ht.1 hD hper
      (fun r _ ↦ hagree x hxL t ht hper r) t).2).trans hper
  obtain ⟨-, r, -, hr⟩ := hZ hperZ hret
  exact ⟨x, hxL, t, ht, hper, r, hr⟩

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
  let := finiteAtlasNormedAddCommGroup (𝕜 := ℝ) k e U hU hK
  let := finiteAtlasNormedSpace (𝕜 := ℝ) k e U hU hK
  have := completeSpace_finiteAtlas (𝕜 := ℝ) k e U hU hK
  intro 𝒰 h𝒰
  have h1 := contMDiff_one_of_one_le (I := I) (M := M) hk
  have hc := isCompleteVectorField_of_one_le (I := I) (M := M) hk
  set KL : Set M := {x | (⟨x, X x⟩ : TangentBundle I M) ∈ L}
  have hKL : IsCompact KL := (hL.preimage (h1 X).continuous).isCompact
  obtain ⟨W, hW, -, hWorb, C, hC, hgood⟩ :=
    exists_contMDiff_eventually_not_hasEigenvalue_returnDerivative_add_smul_of_isCompact
      (A := T) (N := univ) hX hKL (fun _ _ _ _ ↦ (hc X).mem_flowDomain _ _)
      (fun x hx t ht hp ↦ hXT x t ht hp hx) (fun _ _ _ _ _ ↦ univ_mem)
  let Wsec : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯ := ⟨W, hW.of_le (by simp)⟩
  -- Choose a small dilation in the neighbourhood given by uniform isolation.
  have hiso := eventually_exists_flowOf_eq_of_eqOn_orbit (e := e) (hU := hU) hK hk hL hL0 hXT
  obtain ⟨V, hV, hVo, hXV⟩ := mem_nhds_iff.1 (inter_mem h𝒰 hiso)
  have hA : IsOpen {a : ℝ | X + a • Wsec ∈ V} :=
    hVo.preimage (continuous_const.add (continuous_id.smul continuous_const))
  obtain ⟨a, haV, haC⟩ := (hC.dense_compl ℝ).inter_open_nonempty _ hA ⟨0, by simpa using hXV⟩
  obtain ⟨ha𝒰, ha⟩ := hV haV
  set Y := X + a • Wsec
  have hY : ⇑Y = ⇑X + a • W := by ext x; simp [Y, Wsec]
  refine ⟨Y, ha𝒰, hY.symm ▸ hX.add_section hW.const_smul_section,
    fun z s hs hpers hzL t ht hper ↦ ?_⟩
  obtain ⟨x, hxL, τ, hτ, hτper, r, hr⟩ := ha z s hs hpers hzL fun x hx t ht hp r ↦ by
    rw [hY, Pi.add_apply, Pi.smul_apply, hWorb x hx t ht hp r, smul_zero, add_zero]
  have hyper : flowOf Y t x = x := by
    rwa [← hr, flowOf_flowOf_eq_flowOf_iff (h1 Y) (hc Y)] at hper
  have hvx : Y x ≠ 0 := by
    have h0 := hWorb x hxL τ hτ hτper 0
    rw [flowOf_zero] at h0
    rw [hY, Pi.add_apply, Pi.smul_apply, h0, smul_zero, add_zero]
    exact ne_zero_of_mem_of_subset_zeroSectionCompl hL0 hxL
  obtain ⟨g, hg, hgv⟩ := exists_contMDiffAt_mvfderiv_ne_zero (I := I) hvx 1
  have hnd := (hgood a haC (2 * T) x hxL τ hτ hτper).self_of_nhds t ht
  rw [← hY] at hnd
  rw [← hr]
  exact exists_not_hasEigenvalue_returnDerivative_flowOf (h1 Y) ((hc Y).mem_flowDomain _ _) hyper
    ((hc Y).mem_flowDomain _ _) ⟨g, hg, hgv, hnd hyper g hg hgv⟩

/-- **Doubling the period bound.** A smooth vector field whose closed orbits of return time at most
`T` through points with velocity in `L` are nondegenerate is a limit of smooth vector fields whose
closed orbits of return time at most `2 T` through points with velocity in `L` are
nondegenerate. -/
private theorem mem_closure_setOf_forall_isNondegenerateReturn_two_mul (hk : 1 ≤ k)
    (hL : IsClosed L) (hL0 : L ⊆ zeroSectionCompl E (TangentSpace (M := M) I)) {T : ℝ}
    {X : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯}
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
  obtain ⟨Z, hZ𝒰, hZ, hZT⟩ := exists_smooth_forall_isNondegenerateReturn_two_mul hK hL hL0 hY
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
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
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
        hL hL0 hZs hZw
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
