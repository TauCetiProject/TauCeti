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

The proof also uses the existence of least periods
(`TauCeti.exists_mem_Ioc_flowOf_eq_and_forall_mem_Ioo_flowOf_ne`) and the independence of
nondegeneracy from the point of the orbit
(`TauCeti.exists_not_hasEigenvalue_returnDerivative_flowOf`).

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

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [CompactSpace M]

/-- The closed orbit of `X` through `x` is nondegenerate at return time `t` for some transverse
section `{g = g x}`. -/
private abbrev IsNondegenerateReturn (X : (x : M) → TangentSpace I x) (t : ℝ) (x : M) : Prop :=
  ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x ∧ mvfderiv I g x (X x) ≠ 0 ∧
    ¬(returnDerivative X g t x).HasEigenvalue 1

omit [T2Space M] [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [CompactSpace M] in
/-- A vector in a set `L` of nonzero tangent vectors is nonzero. -/
private theorem ne_zero_of_mem_of_subset_zeroSectionCompl {L : Set (TangentBundle I M)}
    (hL0 : L ⊆ zeroSectionCompl E (TangentSpace (M := M) I)) {x : M} {w : TangentSpace I x}
    (h : (⟨x, w⟩ : TangentBundle I M) ∈ L) : w ≠ 0 :=
  (mem_zeroSectionCompl (F := E) (E := TangentSpace (M := M) I)).1 (hL0 h)

omit [T2Space M] [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- A single `C¹` field, read as a constant family indexed by `ℝ`. -/
private theorem contMDiff_totalSpace_comp_snd {X : (x : M) → TangentSpace I x}
    (hX : CMDiff 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1 (fun z : ℝ × M ↦ (⟨z.2, X z.2⟩ : TangentBundle I M)) :=
  hX.comp contMDiff_snd

/-- The degenerate closed orbits of a `C¹` field with velocity in a closed set form a closed set
of pairs `(t, x)`. -/
private theorem isClosed_setOf_not_isNondegenerateReturn {X : (x : M) → TangentSpace I x}
    (hX : CMDiff 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) {L : Set (TangentBundle I M)}
    (hL : IsClosed L) :
    IsClosed {y : ℝ × M | flowOf X y.1 y.2 = y.2 ∧ (⟨y.2, X y.2⟩ : TangentBundle I M) ∈ L ∧
      ¬IsNondegenerateReturn X y.1 y.2} := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have hc := isCompleteVectorField_of_compactSpace hX
  have hsec : Continuous fun y : ℝ × M ↦ (⟨y.2, X y.2⟩ : TangentBundle I M) :=
    hX.continuous.comp continuous_snd
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun y hy ↦ ?_)
  simp only [mem_compl_iff, mem_ofPred_eq, not_and, not_not] at hy
  by_cases hyL : (⟨y.2, X y.2⟩ : TangentBundle I M) ∈ L
  · -- Either `y` is not a closed orbit or it is nondegenerate, and this persists nearby.
    have h := eventually_mem_flowDomain_and_not_hasEigenvalue_returnDerivative (J := 𝓘(ℝ, ℝ))
      (v := fun _ ↦ X) (contMDiff_totalSpace_comp_snd hX) (a₀ := 0) (hc.mem_flowDomain y.1 y.2)
      fun hper ↦ hy hper hyL
    have hslice : Tendsto (fun z : ℝ × M ↦ ((0 : ℝ), z)) (𝓝 y) (𝓝 (0, y)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [hslice.eventually h] with z hz
    exact fun ⟨hzper, _, hzn⟩ ↦ hzn (hz.2 hzper)
  · filter_upwards [hsec.continuousAt.eventually (hL.isOpen_compl.mem_nhds hyL)] with z hz
    exact fun ⟨_, hzL, _⟩ ↦ hz hzL

/-- **No short closed orbits with velocity in `L`.** A `C¹` vector field has no closed orbit of
small positive return time through a point with velocity in a closed set `L` of nonzero vectors,
so all such closed orbits are vacuously nondegenerate. -/
private theorem exists_pos_forall_isNondegenerateReturn {X : (x : M) → TangentSpace I x}
    (hX : CMDiff 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) {L : Set (TangentBundle I M)}
    (hL : IsClosed L) (hL0 : L ⊆ zeroSectionCompl E (TangentSpace (M := M) I)) :
    ∃ ε > 0, ∀ x, ∀ t ∈ Ioc 0 ε, flowOf X t x = x → (⟨x, X x⟩ : TangentBundle I M) ∈ L →
      IsNondegenerateReturn X t x := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  obtain ⟨ε, hε, hεev⟩ := exists_pos_eventually_period_le_of_isCompact_param (J := 𝓘(ℝ, ℝ))
    (v := fun _ ↦ X) (contMDiff_totalSpace_comp_snd hX) (a₀ := 0)
    (K := {x | (⟨x, X x⟩ : TangentBundle I M) ∈ L})
    (hL.preimage hX.continuous).isCompact
    fun _ hx ↦ ne_zero_of_mem_of_subset_zeroSectionCompl hL0 hx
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
      have hts : flowOf Y (t - s) x = x :=
        ((periodic_flowOf_of_flowOf_eq hY1 (hYc.mem_flowDomain s x) hs').sub_eq t).trans hper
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
    hL (fun z _ _ hzL ↦ by
      simp only [map_zero, add_zero] at hzL ⊢
      exact ne_zero_of_mem_of_subset_zeroSectionCompl hL0 hzL)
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
    obtain ⟨g, hg, hgv⟩ := exists_contMDiffAt_mvfderiv_ne_zero (I := I)
      (ne_zero_of_mem_of_subset_zeroSectionCompl hL0 hxL) 1
    exact ⟨g, hg, hgv, hwD t x (hBV ⟨hwB, interior_subset htx⟩)
      ((isCompleteVectorField_of_compactSpace
        (hfam.apply_param (v := fun (w : Fin n → E) y ↦ Y y + W y w) w)).mem_flowDomain t x) hper g
      hg hgv⟩
  · exact hwQ (t, x) ⟨⟨⟨ht.1.le, ht.2⟩, mem_univ x⟩, htx⟩ ht.1 hper hxL

/-- **Isolation of a closed orbit among fields agreeing along it.** Let `y` return to itself at
time `τ > 0` under a `C^k` field `X`, `k ≥ 1`, and let the point `x` of its trajectory lie on a
closed orbit, nondegenerate at return time `t`. For every field `Z` near `X` agreeing with `X` along
the trajectory of `y`, and every `(t', x')` near `(t, x)` such that `x'` returns to itself at time
`t'` under `Z`, the point `x'` lies on the trajectory of `y` under `Z`. -/
private theorem eventually_exists_flowOf_eq_of_eqOn_orbit (hk : 1 ≤ k)
    {X : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯} {t τ r : ℝ} {x y : M} (hτ : 0 < τ)
    (hyτ : flowOf X τ y = y) (hr : flowOf X r y = x) (hper : flowOf X t x = x)
    (hnd : IsNondegenerateReturn X t x) :
    letI := finiteAtlasNormedAddCommGroup (𝕜 := ℝ) k e U hU hK
    ∀ᶠ w : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯ × (ℝ × M) in 𝓝 (X, t, x),
      (∀ s ∈ Icc 0 τ, w.1 (flowOf X s y) = X (flowOf X s y)) →
        flowOf w.1 w.2.1 w.2.2 = w.2.2 → ∃ r', flowOf w.1 r' y = w.2.2 := by
  let := finiteAtlasNormedAddCommGroup (𝕜 := ℝ) k e U hU hK
  let := finiteAtlasNormedSpace (𝕜 := ℝ) k e U hU hK
  have := completeSpace_finiteAtlas (𝕜 := ℝ) k e U hU hK
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have h1 := contMDiff_one_of_one_le (I := I) (M := M) hk
  have hc := isCompleteVectorField_of_one_le (I := I) (M := M) hk
  obtain ⟨g, hg, hgv, hnd⟩ := hnd
  have hy : flowOf X t y = y := by
    rw [← flowOf_flowOf_eq_flowOf_iff (h1 X) (hc X) r, hr, hper]
  filter_upwards [eventually_fst_eq_and_exists_flowOf_eq_snd_param
    (contMDiff_totalSpace_eval_one (e := e) (hU := hU) hK hk)
    (v := fun (Z : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯) x ↦ Z x) (a₀ := X)
    ((hc X).mem_flowDomain _ _) hper hg hgv hnd] with ⟨Z, t', x'⟩ hZ hagree hper'
  dsimp only at hZ hper' ⊢
  -- The trajectory of `y` under `Z` is that under `X`, so `x` returns at time `t` under `Z`.
  have hZr (s : ℝ) : flowOf Z s y = flowOf X s y :=
    (flowOf_eq_of_forall_mem_Icc_eq (h1 X) (h1 Z) hτ ((hc X).mem_flowDomain _ _) hyτ hagree s).2
  have hxZ : flowOf Z r y = x := (hZr r).trans hr
  have hperZ : flowOf Z t x = x := by
    rw [← hxZ, flowOf_flowOf_eq_flowOf_iff (h1 Z) (hc Z), hZr, hy]
  obtain ⟨-, s, -, hs⟩ := hZ hperZ ((hc Z).mem_flowDomain _ _) hper'
  refine ⟨r + s, ?_⟩
  rw [← (flowOf_add (h1 Z) ((hc Z).mem_flowDomain _ _) ((hc Z).mem_flowDomain _ _)).2, hxZ, hs]

/-- **A dilation along one trajectory.** Let `X` be a `C¹` field and `F` a finite set of pairs
whose points `y.2` have least period `τ y > 0` under `X`, and let the smooth field `Y` agree with
`X` along the trajectories of these points. For `i ∈ F`, every neighbourhood of `Y` contains a
smooth field that still agrees with `X` along these trajectories and whose returns of `i.2` at
times in `[τ i, B]` are nondegenerate: a generic flow-box dilation along the trajectory of `i.2`,
vanishing along all the trajectories. -/
private theorem exists_smooth_eqOn_orbit_and_isNondegenerateReturn
    {X Y : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯}
    (hX : CMDiff 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)))
    (hY : ContMDiff I I.tangent ∞ fun x ↦ (⟨x, Y x⟩ : TangentBundle I M))
    {F : Finset (ℝ × M)} {τ : ℝ × M → ℝ} (hτ : ∀ y ∈ F, 0 < τ y)
    (hτper : ∀ y ∈ F, flowOf X (τ y) y.2 = y.2)
    (hτmin : ∀ y ∈ F, ∀ s ∈ Ioo 0 (τ y), flowOf X s y.2 ≠ y.2)
    (hYa : ∀ y ∈ F, ∀ s ∈ Icc 0 (τ y), Y (flowOf X s y.2) = X (flowOf X s y.2))
    {i : ℝ × M} (hi : i ∈ F) (B : ℝ) :
    letI := finiteAtlasNormedAddCommGroup (𝕜 := ℝ) k e U hU hK
    ∀ 𝒲 ∈ 𝓝 Y, ∃ Y' ∈ 𝒲, (ContMDiff I I.tangent ∞ fun x ↦ (⟨x, Y' x⟩ : TangentBundle I M)) ∧
      (∀ y ∈ F, ∀ s ∈ Icc 0 (τ y), Y' (flowOf X s y.2) = X (flowOf X s y.2)) ∧
      ∀ t ∈ Icc (τ i) B, flowOf Y' t i.2 = i.2 → IsNondegenerateReturn Y' t i.2 := by
  let := finiteAtlasNormedAddCommGroup (𝕜 := ℝ) k e U hU hK
  let := finiteAtlasNormedSpace (𝕜 := ℝ) k e U hU hK
  intro 𝒲 h𝒲
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have hXc := isCompleteVectorField_of_compactSpace hX
  have hY1 : CMDiff 1 (fun x ↦ (⟨x, Y x⟩ : TangentBundle I M)) := hY.of_le (by simp)
  -- The point `i.2` has the same trajectory under `Y`, so it has least period `τ i`.
  have hYi (r : ℝ) : flowOf Y r i.2 = flowOf X r i.2 :=
    (flowOf_eq_of_forall_mem_Icc_eq hX hY1 (hτ i hi) (hXc.mem_flowDomain _ _) (hτper i hi)
      (hYa i hi) r).2
  have hYper : flowOf Y (τ i) i.2 = i.2 := (hYi _).trans (hτper i hi)
  have hYmin : ∀ s ∈ Ioo 0 (τ i), flowOf Y s i.2 ≠ i.2 := fun s hs ↦
    (hYi s).symm ▸ hτmin i hi s hs
  -- Perturb away from the trajectories not through `i.2`.
  set γ : ℝ × M → Set M := fun y ↦ (fun s ↦ flowOf X s y.2) '' Icc 0 (τ y)
  set N : Set M := {q | ∀ y ∈ F, i.2 ∉ γ y → q ∉ γ y}
  have hN : N ∈ 𝓝 i.2 := by
    refine (Filter.eventually_all_finset F).2 fun y _ ↦ ?_
    by_cases hiy : i.2 ∈ γ y
    · exact Filter.Eventually.of_forall fun _ h ↦ absurd hiy h
    · have hγ : IsClosed (γ y) := (isCompact_Icc.image ((continuous_flowOf_comp hXc hX
        continuous_id).comp (continuous_id.prodMk continuous_const))).isClosed
      filter_upwards [hγ.isOpen_compl.mem_nhds hiy] with q hq _ using hq
  obtain ⟨W, hW, ⟨KW, hKWN, -, hWK⟩, hWorb, C, hC, hgood⟩ :=
    exists_contMDiff_eventually_not_hasEigenvalue_returnDerivative_add_smul hY (hτ i hi)
      ((isCompleteVectorField_of_compactSpace hY1).mem_flowDomain _ _) hYper hYmin hN
  let Wsec : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯ := ⟨W, hW.of_le (by simp)⟩
  -- A generic small multiple keeps the field in `𝒲`.
  have hA : IsOpen {a : ℝ | Y + a • Wsec ∈ interior 𝒲} :=
    isOpen_interior.preimage (continuous_const.add (continuous_id.smul continuous_const))
  obtain ⟨a, haA, haC⟩ := (hC.dense_compl ℝ).inter_open_nonempty _ hA
    ⟨0, by simpa using mem_interior_iff_mem_nhds.2 h𝒲⟩
  have hYa' : ⇑(Y + a • Wsec) = ⇑Y + a • W := by
    ext x
    simp [Wsec]
  have hZ : ContMDiff I I.tangent ∞ fun x ↦ (⟨x, (⇑Y + a • W) x⟩ : TangentBundle I M) :=
    hY.add_section hW.const_smul_section
  -- The perturbation vanishes along all the trajectories.
  have hW0 : ∀ y ∈ F, ∀ s ∈ Icc 0 (τ y), W (flowOf X s y.2) = 0 := by
    intro y hy s hs
    by_cases hiy : i.2 ∈ γ y
    · -- The trajectory through `i.2`, along which `W` vanishes.
      obtain ⟨r₀, -, hr₀⟩ := hiy
      obtain ⟨r, hr, hrs⟩ := (periodic_flowOf_of_flowOf_eq hX (hXc.mem_flowDomain _ _)
        (hτper i hi)).exists_mem_Ico₀ (hτ i hi) (s - r₀)
      have hs' : flowOf X (s - r₀) i.2 = flowOf X s y.2 := by
        rw [← hr₀, (flowOf_add hX (hXc.mem_flowDomain _ _) (hXc.mem_flowDomain _ _)).2,
          add_sub_cancel]
      rw [← hs', hrs, ← hYi r]
      exact hWorb r (Ico_subset_Icc_self hr)
    · exact hWK _ fun hK ↦ hKWN hK y hy hiy ⟨s, hs, rfl⟩
  refine ⟨Y + a • Wsec, interior_subset haA, hYa' ▸ hZ, fun y hy s hs ↦ ?_, ?_⟩
  · rw [hYa', Pi.add_apply, Pi.smul_apply, hW0 y hy s hs, smul_zero, add_zero, hYa y hy s hs]
  -- The returns of `i.2`, by the choice of a generic dilation along its trajectory.
  rintro t ⟨hτt, htB⟩ hper
  rw [hYa'] at hper ⊢
  have hvx : (⇑Y + a • W) i.2 ≠ 0 := by
    have h0 := hW0 i hi 0 ⟨le_rfl, (hτ i hi).le⟩
    have hY0 := hYa i hi 0 ⟨le_rfl, (hτ i hi).le⟩
    -- `rw` rather than `simp`: the point also occurs in the type `TangentSpace I _` of the values.
    rw [flowOf_zero] at h0 hY0
    simpa [h0, hY0] using apply_ne_zero_of_forall_flowOf_ne hX (hτ i hi) (hτmin i hi)
  obtain ⟨g, hg, hgv⟩ := exists_contMDiffAt_mvfderiv_ne_zero (I := I) hvx 1
  exact ⟨g, hg, hgv, (hgood a haC B).self_of_nhds t ⟨(hτ i hi).trans_le hτt, htB⟩
    ((isCompleteVectorField_of_compactSpace (hZ.of_le (by simp))).mem_flowDomain _ _) hper g hg
    hgv⟩

/-- **Dilations along finitely many trajectories.** Let `X` be a smooth field and `F` a finite set
of pairs whose points `y.2` have least period `τ y > 0` under `X`. Every neighbourhood of `X`
contains a smooth field `Y` agreeing with `X` along the trajectories of these points, for which
every return of a point `y.2` at a time in `[τ y, B]` is nondegenerate. -/
private theorem exists_smooth_eqOn_orbit_and_forall_isNondegenerateReturn (hk : 1 ≤ k)
    {X : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯}
    (hX : ContMDiff I I.tangent ∞ fun x ↦ (⟨x, X x⟩ : TangentBundle I M))
    {F : Finset (ℝ × M)} {τ : ℝ × M → ℝ} (hτ : ∀ y ∈ F, 0 < τ y)
    (hτper : ∀ y ∈ F, flowOf X (τ y) y.2 = y.2)
    (hτmin : ∀ y ∈ F, ∀ s ∈ Ioo 0 (τ y), flowOf X s y.2 ≠ y.2) (B : ℝ) :
    letI := finiteAtlasNormedAddCommGroup (𝕜 := ℝ) k e U hU hK
    ∀ 𝒱 ∈ 𝓝 X, ∃ Y ∈ 𝒱, (ContMDiff I I.tangent ∞ fun x ↦ (⟨x, Y x⟩ : TangentBundle I M)) ∧
      (∀ y ∈ F, ∀ s ∈ Icc 0 (τ y), Y (flowOf X s y.2) = X (flowOf X s y.2)) ∧
      ∀ y ∈ F, ∀ t ∈ Icc (τ y) B, flowOf Y t y.2 = y.2 → IsNondegenerateReturn Y t y.2 := by
  classical
  let := finiteAtlasNormedAddCommGroup (𝕜 := ℝ) k e U hU hK
  let := finiteAtlasNormedSpace (𝕜 := ℝ) k e U hU hK
  have := completeSpace_finiteAtlas (𝕜 := ℝ) k e U hU hK
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  -- The fields whose returns of `y.2` at times in `[τ y, B]` are nondegenerate form an open set.
  set Win : ℝ × M → Set Cₛ^k⟮I; E, TangentSpace (M := M) I⟯ := fun y ↦
    {Z | Icc (τ y) B ×ˢ {y.2} ⊆ flowDomain Z ∧ ∀ z ∈ Icc (τ y) B ×ˢ {y.2},
      flowOf Z z.1 z.2 = z.2 → IsNondegenerateReturn Z z.1 z.2}
  have hWin (y : ℝ × M) : IsOpen (Win y) :=
    isOpen_setOf_subset_flowDomain_and_forall_not_hasEigenvalue_returnDerivative
      (contMDiff_totalSpace_eval_one (e := e) (hU := hU) hK hk)
      (v := fun (Z : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯) x ↦ Z x)
      (isCompact_Icc.prod isCompact_singleton)
  suffices h : ∀ F' : Finset (ℝ × M), F' ⊆ F → ∀ 𝒱 ∈ 𝓝 X,
      ∃ Y ∈ 𝒱, (ContMDiff I I.tangent ∞ fun x ↦ (⟨x, Y x⟩ : TangentBundle I M)) ∧
        (∀ y ∈ F, ∀ s ∈ Icc 0 (τ y), Y (flowOf X s y.2) = X (flowOf X s y.2)) ∧
        ∀ y ∈ F', Y ∈ Win y by
    intro 𝒱 h𝒱
    obtain ⟨Y, hY𝒱, hY, hYa, hYw⟩ := h F subset_rfl 𝒱 h𝒱
    exact ⟨Y, hY𝒱, hY, hYa, fun y hy t ht hper ↦ (hYw y hy).2 (t, y.2) ⟨ht, rfl⟩ hper⟩
  -- One trajectory at a time, keeping the windows already obtained.
  intro F'
  induction F' using Finset.induction_on with
  | empty => exact fun _ 𝒱 h𝒱 ↦ ⟨X, mem_of_mem_nhds h𝒱, hX, fun _ _ _ _ ↦ rfl, by simp⟩
  | insert i F' hi ih =>
    intro hsub 𝒱 h𝒱
    obtain ⟨Y, hY𝒱, hY, hYa, hYw⟩ :=
      ih ((Finset.subset_insert _ _).trans hsub) (interior 𝒱) (interior_mem_nhds.2 h𝒱)
    obtain ⟨Y', ⟨hY'𝒱, hY'w⟩, hY', hY'a, hY'i⟩ := exists_smooth_eqOn_orbit_and_isNondegenerateReturn
      hK (hX.of_le (by simp)) hY hτ hτper hτmin hYa (hsub (Finset.mem_insert_self i F')) B
      (interior 𝒱 ∩ ⋂ y ∈ F', Win y)
      ((isOpen_interior.inter (isOpen_biInter_finset fun y _ ↦ hWin y)).mem_nhds
        ⟨hY𝒱, mem_iInter₂.2 hYw⟩)
    refine ⟨Y', interior_subset hY'𝒱, hY', hY'a, fun y hy ↦ ?_⟩
    rcases Finset.mem_insert.1 hy with rfl | hy
    · refine ⟨fun z _ ↦ (isCompleteVectorField_of_compactSpace
        (hY'.of_le (by simp))).mem_flowDomain z.1 z.2, ?_⟩
      rintro ⟨t, x⟩ ⟨ht, rfl⟩ hper
      exact hY'i t ht hper
    · exact mem_iInter₂.1 hY'w y hy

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
  have hev := contMDiff_totalSpace_eval_one (e := e) (hU := hU) hK hk
  -- The points with velocity in `L` form a compact set on which `X` does not vanish, so the
  -- return times of `X` through them are bounded below by some `ε > 0`.
  set KL : Set M := {x | (⟨x, X x⟩ : TangentBundle I M) ∈ L}
  have hKL : IsCompact KL := (hL.preimage (h1 X).continuous).isCompact
  obtain ⟨ε, hε, hεev⟩ := exists_pos_eventually_period_le_of_isCompact_param
    (v := fun (Z : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯) x ↦ Z x) hev hKL (a₀ := X)
    fun _ hx ↦ ne_zero_of_mem_of_subset_zeroSectionCompl hL0 hx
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
      (ne_zero_of_mem_of_subset_zeroSectionCompl hL0 (hFS y hy).1.2)
  choose! τ hτ hτper hτmin using hτex
  -- **Isolation.** For every field `Z` near `X` agreeing with `X` along these trajectories,
  -- the closed orbits of `Z` near those of `X` lie on these trajectories.
  set CX : Set (ℝ × M) := {y ∈ Csh | flowOf X y.1 y.2 = y.2}
  have hCX : IsCompact CX := hCsh.inter_right
    (isClosed_eq (continuous_flowOf_comp (hc X) (h1 X) continuous_id) continuous_snd)
  have hiso : ∀ᶠ w : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯ × (ℝ × M) in
      𝓝ˢ (({X} : Set Cₛ^k⟮I; E, TangentSpace (M := M) I⟯) ×ˢ CX),
      (∀ y ∈ F, ∀ s ∈ Icc 0 (τ y), w.1 (flowOf X s y.2) = X (flowOf X s y.2)) →
      flowOf w.1 w.2.1 w.2.2 = w.2.2 → ∃ y ∈ F, ∃ r, flowOf w.1 r y.2 = w.2.2 := by
    refine eventually_nhdsSet_iff_forall.2 ?_
    rintro ⟨Z₀, t, x⟩ ⟨hZ₀, ⟨⟨htε, htT⟩, hxL⟩, hper⟩
    simp only [Set.mem_singleton_iff] at hZ₀
    rw [hZ₀]
    obtain ⟨y, hyF, rfl, r, -, hr⟩ := hF (t, x) ⟨⟨htε, htT⟩, hxL⟩ hper
    dsimp only at hr
    filter_upwards [eventually_exists_flowOf_eq_of_eqOn_orbit hK hk (hτ y hyF).1 (hτper y hyF) hr
      hper (hXT x y.1 ⟨hε.trans_le htε, htT⟩ hper hxL)] with w hw hagree hper'
    exact ⟨y, hyF, hw (hagree y hyF) hper'⟩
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
    (fun z _ ↦ (hc X).mem_flowDomain z.1 z.2) hL
    (fun _ _ _ hzL ↦ ne_zero_of_mem_of_subset_zeroSectionCompl hL0 hzL)
    fun z hz hpos hper hzL ↦ hz.2 (hCXV ⟨⟨⟨hεX z.2 hzL z.1 hpos hper, hz.1.1.2⟩, hzL⟩, hper⟩)
  -- **The perturbation**, a dilation along each of these trajectories.
  obtain ⟨Y, ⟨⟨hY𝒰, hYpa⟩, hYusc⟩, hY, hYa, hYw⟩ :=
    exists_smooth_eqOn_orbit_and_forall_isNondegenerateReturn hK hk hX
      (fun y hy ↦ (hτ y hy).1) hτper hτmin (2 * T) _ (inter_mem (inter_mem h𝒰 hpa) husc)
  -- **Conclusion.** The returns up to `2 T` of the short closed orbits of the perturbed field are
  -- returns of the points `y.2`, where the dilations apply.
  refine ⟨Y, hY𝒰, hY, fun x s hs hpers hxL t ht hper ↦ ?_⟩
  have hsV : (s, x) ∈ V := by
    by_contra hsV
    exact hYusc (s, x) ⟨⟨⟨hs.1.le, hs.2⟩, mem_univ x⟩, hsV⟩ hs.1 hpers hxL
  obtain ⟨y, hyF, r, hr⟩ := hpab hYpa (interior_subset hsV) hYa hpers
  dsimp only at hr
  have hyper : flowOf Y t y.2 = y.2 := by
    rwa [← hr, flowOf_flowOf_eq_flowOf_iff (h1 Y) (hc Y)] at hper
  have hτt : τ y ≤ t := by
    by_contra hlt
    refine hτmin y hyF t ⟨ht.1, not_le.1 hlt⟩ ((flowOf_eq_of_forall_mem_Icc_eq (h1 X) (h1 Y)
      (hτ y hyF).1 ((hc X).mem_flowDomain _ _) (hτper y hyF) (hYa y hyF) t).2.symm.trans hyper)
  rw [← hr]
  exact exists_not_hasEigenvalue_returnDerivative_flowOf (h1 Y) ((hc Y).mem_flowDomain _ _) hyper
    ((hc Y).mem_flowDomain _ _) (hYw y hyF t ⟨hτt, ht.2⟩ hyper)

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
