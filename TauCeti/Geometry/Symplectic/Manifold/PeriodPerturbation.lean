/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.MFDeriv.FixedPoint.Persistence
public import TauCeti.Geometry.Symplectic.Manifold.TranslationPerturbation
import Mathlib.Dynamics.FixedPoints.Topology
import TauCeti.Geometry.Symplectic.Manifold.Darboux
import TauCeti.Geometry.Symplectic.Manifold.FixedPoint
import TauCeti.Geometry.Symplectic.Manifold.HamiltonianTwist
import TauCeti.Dynamics.PeriodicPts.LocalPerturbation

/-!
# Making the periodic points of a map of a symplectic manifold nondegenerate, period by period

Let `(M, σ)` be a boundaryless Hausdorff symplectic manifold modelled on a finite-dimensional
space, `φ` a `C¹` self-map of `M`, `K ⊆ M` compact, `U` an open neighbourhood of `K` and `k > 0`
a period. Suppose that every point of `K` of period `k` whose least period is smaller than `k` is
already a nondegenerate fixed point of `φ^[k]`. This file shows that some element `Φ` of the
compactly supported Hamiltonian group `Ham_c(M, σ)` (`TauCeti.SmoothForm.compactHamiltonianGroup`),
the identity outside a compact subset of `U`, makes every point `x ∈ K` with
`(φ ∘ Φ)^[k] x = x` a nondegenerate fixed point of `(φ ∘ Φ)^[k]`
(`TauCeti.SmoothTwoForm.IsSymplectic.exists_forall_isNondegenerateFixedPt_iterate_comp`).
Moreover `Φ` keeps any property `P` of `φ` that is stable under small perturbations in charts
(`TauCeti.IsStableUnderChartPerturbation`), for instance the nondegeneracy of the periodic points
of other periods reached before. This is the step for one period of Robinson's genericity argument
for nondegenerate periodic points, on a manifold; on a symplectic vector space, with global `C¹`
estimates in place of `P`, it is
`TauCeti.SymplecticForm.exists_forall_isNondegenerateFixedPt_iterate_comp`.

**The proof.** The points of `K` fixed by `φ^[k]` form a compact set, covered by finitely many
compact neighbourhoods `K'` of two kinds.

* Around a point of smaller least period, nondegenerate by hypothesis and hence isolated among
  the fixed points of `φ^[k]` (`TauCeti.IsNondegenerateFixedPt.eventually_not_isFixedPt`), `K'`
  contains no other fixed point of `φ^[k]`, so all the points of `K'` of period `k` are already
  nondegenerate.
* Around a point `x` of least period exactly `k`, take a Darboux chart `κ` at `x`
  (`TauCeti.SmoothTwoForm.IsSymplectic.exists_darbouxChart_of_isInteriorPoint`) and a compact
  neighbourhood `C ⊆ U` of `x` in its source with `φ^[k] '' C` in the source of `κ` and
  `φ^[j] '' C` disjoint from `C` for `0 < j < k`, with `K'` inside the interior of `C`. For every
  map `g` with these two properties a compactly supported Hamiltonian perturbation in `κ`,
  supported in `C` and as small as we like, makes the points of `K'` of period `k` nondegenerate
  (`exists_mem_compactHamiltonianGroup_isNondegenerateFixedPt_iterate_comp` in the namespace
  `TauCeti.SmoothTwoForm.IsSymplectic`).

The perturbations are made one neighbourhood at a time. Each is chosen so small that it keeps `P`,
the nondegeneracy reached on the earlier neighbourhoods, the two properties of `C` for the later
neighbourhoods, and the absence of points of period `k` in the part of `K` outside the
neighbourhoods; all of these are stable under perturbations in charts
(`TauCeti.isStableUnderChartPerturbation_forall_isNondegenerateFixedPt`,
`TauCeti.isStableUnderChartPerturbation_mapsTo_iterate`,
`TauCeti.isStableUnderChartPerturbation_forall_not_isFixedPt`). The product of the perturbations
is the required element of `Ham_c(M, σ)`.

**All periods up to a cutoff.** On a symplectic surface the induction over the periods
`1, …, N` is carried out
(`TauCeti.SmoothTwoForm.IsSymplectic.exists_forall_mem_Icc_isNondegenerateFixedPt_iterate_comp`):
for a smooth map `φ` preserving `σ`, a compact set `K`, an open neighbourhood `U` of `K` and a
cutoff `N`, some element `Φ` of `Ham_c(M, σ)`, the identity outside a compact subset of `U` and
keeping any property stable under perturbations in charts, makes all points of `K` of period
`1 ≤ k ≤ N` nondegenerate for `φ ∘ Φ`. The invariant after the stage `n` is that every point of
`K` of period at most `n` is a nondegenerate fixed point of every iterate `(φ ∘ Φ)^[k]`,
`1 ≤ k ≤ N`, fixing it, so that the orbits of period at most `n` are nondegenerate in all their
covers up to period `N`. It is stable under perturbations in charts
(`isStableUnderChartPerturbation_forall_isNondegenerateFixedPt_iterate_of_exists_isFixedPt`, in
the namespace `TauCeti`). The stage `n + 1` has two parts.

* The one-period step makes the points of period `n + 1` in `K` nondegenerate, keeping the
  invariant at `n`.
* At each point of `K` of least period `n + 1`, one at a time, a Hamiltonian twist in a chart
  (`IsSymplectic.exists_partialDiffeomorph_forall_exists_mem_compactHamiltonianGroup` in the
  namespace `TauCeti.SmoothTwoForm`) makes its orbit nondegenerate in all its covers. The twist is
  the identity near the other points of the orbits of period `n + 1`, so these orbits are not
  moved, and it is small enough to keep what was reached before and to create no new point of
  period `n + 1` in `K` (`IsCompact.eventually_forall_fixedPoints_iterate_comp_inter_eq`). The
  twists need the return maps to have determinant one, which holds because `φ ∘ Φ` preserves `σ`
  (`TauCeti.SmoothTwoForm.det_fixedPointDerivative_iterate_eq_one`).

On the plane this induction is `TauCeti.exists_forall_mem_Icc_isNondegenerateFixedPt_iterate_comp`.

## Main results

* `TauCeti.SmoothTwoForm.IsSymplectic.exists_forall_isNondegenerateFixedPt_iterate_comp`: given
  nondegeneracy at the points of smaller least period, some element of `Ham_c(M, σ)` supported in
  `U` and keeping a property stable under perturbations in charts makes the points of period `k`
  in a compact set nondegenerate.
* `TauCeti.SmoothTwoForm.IsSymplectic.exists_forall_mem_Icc_isNondegenerateFixedPt_iterate_comp`:
  on a symplectic surface, some element of `Ham_c(M, σ)` supported in `U` and keeping a property
  stable under perturbations in charts makes all points of period at most `N` in a compact set
  nondegenerate, for a smooth map preserving `σ`.

## References

* R. C. Robinson, *Generic properties of conservative systems*, Amer. J. Math. 92 (1970),
  562–603, for the genericity of nondegenerate periodic points of conservative maps by local
  perturbations, one period at a time.
* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*,
  J. Differential Geom. 44 (1996), 818–893, for the role of nondegenerate periodic orbits.
-/

public section

noncomputable section

open Filter Function Set Topology
open scoped Manifold ContDiff

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] {σ : SmoothTwoForm I M}

/-- The property `R` can be reached from `Q` inside `U` while keeping any property stable under
perturbations in charts: for every `C¹` map `g` with `Q g` and every such property `P` of `g`,
some element `Φ` of `Ham_c(M, σ)`, the identity outside a compact subset of `U`, gives `P (g ∘ Φ)`
and `R (g ∘ Φ)`. -/
private def Reaches (σ : SmoothTwoForm I M) (U : Set M) (Q R : (M → M) → Prop) : Prop :=
  ∀ g : M → M, ContMDiff I I 1 g → Q g → ∀ P : (M → M) → Prop,
    IsStableUnderChartPerturbation I E P → P g →
    ∃ Φ ∈ SmoothForm.compactHamiltonianGroup σ, (∃ L, IsCompact L ∧ L ⊆ U ∧ ∀ x ∉ L, Φ x = x) ∧
      P (g ∘ Φ) ∧ R (g ∘ Φ)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- Finitely many properties `R i`, each reachable from `Q i` and stable under perturbations in
charts, are reachable together from the conjunction of stable properties `Q i`: the reaching
perturbations are composed one after the other. -/
private theorem reaches_forall_mem_finset {ι : Type*} {U : Set M}
    {Q R : ι → (M → M) → Prop} (s : Finset ι)
    (hQ : ∀ i ∈ s, IsStableUnderChartPerturbation I E (Q i))
    (hR : ∀ i ∈ s, IsStableUnderChartPerturbation I E (R i))
    (h : ∀ i ∈ s, Reaches σ U (Q i) (R i)) :
    Reaches σ U (fun g ↦ ∀ i ∈ s, Q i g) (fun g ↦ ∀ i ∈ s, R i g) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro g _ _ P _ hPg
    exact ⟨1, one_mem _, ⟨∅, isCompact_empty, empty_subset _, fun _ _ ↦ rfl⟩, hPg, by simp⟩
  | insert a s _ ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at hQ hR h
    intro g hg hQg P hP hPg
    simp only [Finset.mem_insert, forall_eq_or_imp] at hQg ⊢
    -- First reach `R a`, keeping `P` and the `Q i`, `i ∈ s`.
    obtain ⟨Φ₁, hΦ₁, ⟨L₁, hL₁, hL₁U, hΦ₁L⟩, ⟨hP₁, hQ₁⟩, hR₁⟩ := h.1 g hg hQg.1 _
      (hP.and (isStableUnderChartPerturbation_forall_mem_finset hQ.2)) ⟨hPg, hQg.2⟩
    -- Then the `R i`, `i ∈ s`, keeping `P` and `R a`.
    obtain ⟨Φ₂, hΦ₂, ⟨L₂, hL₂, hL₂U, hΦ₂L⟩, ⟨hP₂, hR₂a⟩, hR₂⟩ :=
      ih hQ.2 hR.2 h.2 (g ∘ Φ₁) (hg.comp (Φ₁.contMDiff.of_le (by simp))) hQ₁ _ (hP.and hR.1)
        ⟨hP₁, hR₁⟩
    have hcomp : g ∘ ⇑(Φ₁ * Φ₂) = (g ∘ Φ₁) ∘ Φ₂ := by rw [Diffeomorph.coe_mul, comp_assoc]
    refine ⟨Φ₁ * Φ₂, mul_mem hΦ₁ hΦ₂, ⟨L₁ ∪ L₂, hL₁.union hL₂, union_subset hL₁U hL₂U,
      fun x hx ↦ ?_⟩, hcomp ▸ hP₂, hcomp ▸ ⟨hR₂a, hR₂⟩⟩
    rw [mem_union, not_or] at hx
    rw [Diffeomorph.mul_apply, hΦ₂L x hx.2, hΦ₁L x hx.1]

/-- **Near a point of least period `k`.** Let `C` be a compact subset of `U` inside the source of
a Darboux chart `κ`, and `K'` a compact subset of the interior of `C`. For maps `g` with
`g^[k] '' C` in the source of `κ` and `g^[j] '' C` disjoint from `C` for `0 < j < k`, the
nondegeneracy of the points of `K'` of period `k` is reachable inside `U`, by a perturbation in
`κ` supported in `C`. -/
private theorem reaches_of_darbouxChart (hσ : σ.IsSymplectic)
    {κ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞} {ω₀ : SymplecticForm E}
    (hκσ : ∀ y ∈ κ.source, ∀ v w : TangentSpace I y,
      σ.eval₂ y v w = ω₀ (mvfderiv I κ y v) (mvfderiv I κ y w))
    {k : ℕ} (hk : 0 < k) {U C K' : Set M} (hC : IsCompact C) (hCU : C ⊆ U) (hCκ : C ⊆ κ.source)
    (hK' : IsCompact K') (hK'C : K' ⊆ interior C) :
    Reaches σ U (fun g ↦ MapsTo g^[k] C κ.source ∧ ∀ j ∈ Finset.Ioo 0 k, MapsTo g^[j] C Cᶜ)
      (fun g ↦ ∀ y ∈ K', IsFixedPt g^[k] y → IsNondegenerateFixedPt I g^[k] y) := by
  intro g hg ⟨hgκ, hgC⟩ P hP hPg
  -- Perturbations in `κ`, small enough and the identity outside `C`, keep `P`.
  obtain ⟨ε, hεP, hε⟩ := ((hP.eventually hg hPg κ hC.isClosed hCκ).and self_mem_nhdsWithin).exists
  obtain ⟨Φ, hΦ, ψ, ⟨L, hL, hLC, hΦL⟩, hΦκ, hψ₀, hψ₁, hnd⟩ :=
    hσ.exists_mem_compactHamiltonianGroup_isNondegenerateFixedPt_iterate_comp hκσ hk hK'
      isOpen_interior hK'C (interior_subset.trans hCκ)
      (fun y _ ↦ ((hg.iterate k).mdifferentiable one_ne_zero) y)
      (fun y hy ↦ hgκ (interior_subset hy))
      (fun y hy j hj hjk hjy ↦ hgC j (Finset.mem_Ioo.2 ⟨hj, hjk⟩) (interior_subset hy)
        (interior_subset hjy)) hε
  exact ⟨Φ, hΦ, ⟨L, hL, hLC.trans (interior_subset.trans hCU), hΦL⟩,
    hεP Φ ψ Φ.continuous (fun x hx ↦ hΦL x fun h ↦ hx (interior_subset (hLC h))) hΦκ hψ₀ hψ₁,
    hnd⟩

/-- **A neighbourhood of a point of period `k`.** Let `x ∈ U` be a fixed point of `φ^[k]` which,
if its least period is smaller than `k`, is a nondegenerate fixed point of `φ^[k]`. Then `x` has
a compact neighbourhood `K'` and a property `Q` of `φ`, stable under perturbations in charts,
from which the nondegeneracy of the points of `K'` of period `k` is reachable inside `U`. -/
private theorem exists_mem_nhds_reaches (hσ : σ.IsSymplectic) {φ : M → M}
    (hφ : ContMDiff I I 1 φ) {k : ℕ} (hk : 0 < k) {U : Set M} (hU : IsOpen U) {x : M}
    (hxU : x ∈ U) (hx : IsFixedPt φ^[k] x)
    (hnd : (∃ j, 0 < j ∧ j < k ∧ IsFixedPt φ^[j] x) → IsNondegenerateFixedPt I φ^[k] x) :
    ∃ K' ∈ 𝓝 x, IsCompact K' ∧ ∃ Q : (M → M) → Prop, IsStableUnderChartPerturbation I E Q ∧
      Q φ ∧ Reaches σ U Q fun g ↦
        ∀ y ∈ K', IsFixedPt g^[k] y → IsNondegenerateFixedPt I g^[k] y := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  by_cases hlow : ∃ j, 0 < j ∧ j < k ∧ IsFixedPt φ^[j] x
  · -- `x` is isolated among the fixed points of `φ^[k]`; nothing needs to be perturbed.
    have hxnd := hnd hlow
    obtain ⟨K', hK'n, hK'iso, hK'⟩ := local_compact_nhds
      (eventually_nhdsWithin_iff.1 hxnd.eventually_not_isFixedPt)
    have hQ := isStableUnderChartPerturbation_forall_isNondegenerateFixedPt (I := I) (V := E) hK' k
    refine ⟨K', hK'n, hK', _, hQ, fun y hy hyfix ↦ ?_, fun g _ hQg P _ hPg ↦
      ⟨1, one_mem _, ⟨∅, isCompact_empty, empty_subset _, fun _ _ ↦ rfl⟩, hPg, hQg⟩⟩
    obtain rfl : y = x := not_not.1 fun hne ↦ hK'iso hy hne hyfix
    exact hxnd
  · -- `x` has least period `k`: work in a Darboux chart at `x`.
    push Not at hlow
    have hxI : I.IsInteriorPoint x := BoundarylessManifold.isInteriorPoint
    obtain ⟨κ, ω₀, hxκ, -, hκσ⟩ := hσ.exists_darbouxChart_of_isInteriorPoint hxI
    have hc (j : ℕ) : Continuous φ^[j] := hφ.continuous.iterate j
    -- A neighbourhood `N j` of `x` mapped by `φ^[j]`, `0 < j < k`, off itself.
    have hsep (j : ℕ) (hj : j ∈ Finset.Ioo 0 k) :
        ∃ N ∈ 𝓝 x, MapsTo φ^[j] N Nᶜ := by
      obtain ⟨A, B, hA, hB, hxA, hxB, hAB⟩ := t2_separation fun h ↦
        hlow j (Finset.mem_Ioo.1 hj).1 (Finset.mem_Ioo.1 hj).2 h.symm
      refine ⟨A ∩ φ^[j] ⁻¹' B, inter_mem (hA.mem_nhds hxA) ((hc j).continuousAt.preimage_mem_nhds
        (hB.mem_nhds hxB)), fun y hy hy' ↦ ?_⟩
      exact Set.disjoint_left.1 hAB hy'.1 hy.2
    choose! N hNx hNmaps using hsep
    set N₀ := U ∩ κ.source ∩ φ^[k] ⁻¹' κ.source ∩ ⋂ j ∈ Finset.Ioo 0 k, N j
    have hN₀ : N₀ ∈ 𝓝 x := inter_mem (inter_mem (inter_mem (hU.mem_nhds hxU)
      (κ.open_source.mem_nhds hxκ)) ((hc k).continuousAt.preimage_mem_nhds
        (κ.open_source.mem_nhds (by rwa [hx])))) ((Finset.Ioo 0 k).iInter_mem_sets.2 hNx)
    obtain ⟨C, hCn, hCN₀, hC⟩ := local_compact_nhds hN₀
    obtain ⟨K', hK'n, hK'C, hK'⟩ := local_compact_nhds (interior_mem_nhds.2 hCn)
    have hCsub (j : ℕ) (hj : j ∈ Finset.Ioo 0 k) : C ⊆ N j := fun y hy ↦
      mem_iInter₂.1 (hCN₀ hy).2 j hj
    refine ⟨K', hK'n, hK', _,
      (isStableUnderChartPerturbation_mapsTo_iterate hC κ.open_source k).and
        (isStableUnderChartPerturbation_forall_mem_finset fun j _ ↦
          isStableUnderChartPerturbation_mapsTo_iterate hC hC.isClosed.isOpen_compl j),
      ⟨fun y hy ↦ (hCN₀ hy).1.2, fun j hj y hy hjy ↦
        hNmaps j hj (hCsub j hj hy) (hCsub j hj hjy)⟩,
      reaches_of_darbouxChart hσ hκσ hk hC (fun y hy ↦ (hCN₀ hy).1.1.1)
        (fun y hy ↦ (hCN₀ hy).1.1.2) hK' hK'C⟩

/-- **Making the periodic points of one period nondegenerate.** Let `(M, σ)` be a boundaryless
Hausdorff symplectic manifold modelled on a finite-dimensional space, `φ` a `C¹` self-map of `M`,
`k > 0`, `K` a compact set and `U` an open neighbourhood of `K`. Suppose that every point `x ∈ K`
with `φ^[k] x = x` whose least period is smaller than `k`, that is `φ^[j] x = x` for some
`0 < j < k`, is a nondegenerate fixed point of `φ^[k]`. Let `P` be a property of `φ` stable under
perturbations in charts. Then some element `Φ` of the compactly supported Hamiltonian group
`Ham_c(M, σ)`, the identity outside a compact subset of `U`, keeps `P` for `φ ∘ Φ` and makes every
point `x ∈ K` with `(φ ∘ Φ)^[k] x = x` a nondegenerate fixed point of `(φ ∘ Φ)^[k]`. -/
theorem IsSymplectic.exists_forall_isNondegenerateFixedPt_iterate_comp (hσ : σ.IsSymplectic)
    {φ : M → M} (hφ : ContMDiff I I 1 φ) {k : ℕ} (hk : 0 < k) {K U : Set M} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U)
    (hlow : ∀ x ∈ K, IsFixedPt φ^[k] x → (∃ j, 0 < j ∧ j < k ∧ IsFixedPt φ^[j] x) →
      IsNondegenerateFixedPt I φ^[k] x)
    {P : (M → M) → Prop} (hP : IsStableUnderChartPerturbation I E P) (hPφ : P φ) :
    ∃ Φ ∈ SmoothForm.compactHamiltonianGroup σ, (∃ L, IsCompact L ∧ L ⊆ U ∧ ∀ x ∉ L, Φ x = x) ∧
      P (φ ∘ Φ) ∧ ∀ x ∈ K, IsFixedPt (φ ∘ Φ)^[k] x → IsNondegenerateFixedPt I (φ ∘ Φ)^[k] x := by
  classical
  -- The points `A` of `K` of period `k`, and a reachable neighbourhood `K' x` of each.
  set A := K ∩ fixedPoints φ^[k]
  have hA : IsCompact A := hK.inter_right (isClosed_fixedPoints (hφ.continuous.iterate k))
  have hloc (x : M) (hx : x ∈ A) := exists_mem_nhds_reaches hσ hφ hk hU (hKU hx.1) hx.2
    (hlow x hx.1 hx.2)
  choose! K' hK'n hK' Q hQ hQφ hreach using hloc
  obtain ⟨t, htA, hAt⟩ := hA.elim_nhds_subcover (fun x ↦ interior (K' x))
    fun x hx ↦ interior_mem_nhds.2 (hK'n x hx)
  -- Outside the interiors of the `K' x`, `x ∈ t`, the set `K` has no point of period `k`.
  set D := K \ ⋃ x ∈ t, interior (K' x)
  have hD : IsCompact D := hK.diff (isOpen_biUnion fun _ _ ↦ isOpen_interior)
  have hDφ : ∀ y ∈ D, ¬IsFixedPt φ^[k] y := fun y hy hyfix ↦ hy.2 (hAt ⟨hy.1, hyfix⟩)
  obtain ⟨Φ, hΦ, hΦL, ⟨hPΦ, hDΦ⟩, hRΦ⟩ := reaches_forall_mem_finset t
    (fun x hx ↦ hQ x (htA x hx))
    (fun x hx ↦ isStableUnderChartPerturbation_forall_isNondegenerateFixedPt (V := E)
      (hK' x (htA x hx)) k)
    (fun x hx ↦ hreach x (htA x hx)) φ hφ (fun x hx ↦ hQφ x (htA x hx)) _
    (hP.and (isStableUnderChartPerturbation_forall_not_isFixedPt hD k)) ⟨hPφ, hDφ⟩
  refine ⟨Φ, hΦ, hΦL, hPΦ, fun y hyK hyfix ↦ ?_⟩
  by_cases hy : y ∈ ⋃ x ∈ t, interior (K' x)
  · obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 hy
    exact hRΦ x hx y (interior_subset hyx) hyfix
  · exact absurd hyfix (hDΦ y ⟨hyK, hy⟩)

/-! ### All periods up to a cutoff on a symplectic surface -/

variable (I) in
/-- The invariant of the induction over the periods: every point of `K` of period at most `n` is
a nondegenerate fixed point of every iterate `g^[k]`, `1 ≤ k ≤ N`, that fixes it, so that the
periodic orbits of period at most `n` through `K` are nondegenerate in all their covers of period
at most `N`. -/
private def NondegenerateUpTo (g : M → M) (K : Set M) (N n : ℕ) : Prop :=
  ∀ k ∈ Finset.Icc 1 N, ∀ x ∈ K, IsFixedPt g^[k] x → (∃ j ∈ Finset.Icc 1 n, IsFixedPt g^[j] x) →
    IsNondegenerateFixedPt I g^[k] x

private theorem isStableUnderChartPerturbation_nondegenerateUpTo {K : Set M} (hK : IsCompact K)
    (N n : ℕ) : IsStableUnderChartPerturbation I E (NondegenerateUpTo I · K N n) :=
  isStableUnderChartPerturbation_forall_isNondegenerateFixedPt_iterate_of_exists_isFixedPt hK N n

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- A map preserving `σ`, composed with an element of `Ham_c(M, σ)`, preserves `σ`. -/
private theorem mpullback_comp_eq_self {g : M → M} (hg : ContMDiff I I ∞ g)
    (hgσ : SmoothForm.mpullback g hg σ = σ) {Φ : M ≃ₘ⟮I, I⟯ M}
    (hΦ : Φ ∈ SmoothForm.compactHamiltonianGroup σ) :
    SmoothForm.mpullback (g ∘ Φ) (hg.comp Φ.contMDiff) σ = σ := by
  have hΦσ : SmoothForm.mpullback Φ Φ.contMDiff σ = σ :=
    SmoothForm.mem_diffeomorphStabilizer.1 <| SmoothForm.isotopyStabilizer_le_diffeomorphStabilizer
      (SmoothForm.compactIsotopyStabilizer_le_isotopyStabilizer
        (SmoothForm.compactHamiltonianGroup_le_compactIsotopyStabilizer hΦ))
  rw [SmoothForm.mpullback_comp Φ g Φ.contMDiff hg, LinearMap.comp_apply, hgσ, hΦσ]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- The return map of a periodic point of a smooth map preserving the symplectic form `σ` has
determinant one. -/
private theorem exists_hasMFDerivAt_iterate_det_eq_one (hσ : σ.IsSymplectic) {g : M → M}
    (hg : ContMDiff I I ∞ g) (hgσ : SmoothForm.mpullback g hg σ = σ) {k : ℕ} {x : M}
    (hx : IsFixedPt g^[k] x) : ∃ A : TangentSpace I x →L[ℝ] TangentSpace I x,
      HasMFDerivAt I I g^[k] x A ∧
        LinearMap.det (A : TangentSpace I x →ₗ[ℝ] TangentSpace I x) = 1 := by
  refine ⟨mfderiv I I g^[k] x, ((hg.iterate k).mdifferentiableAt (by simp)).hasMFDerivAt, ?_⟩
  have h := det_fixedPointDerivative_iterate_eq_one hσ.isNondegenerate hg hgσ
    (show IsPeriodicPt g k x from hx)
  convert h using 2
  -- Both sides apply `d(g^[k])_x`; the tangent spaces at `x` and at `g^[k] x` are both the model
  -- space `E`, so the remaining coercion of `A` to a linear map closes by `rfl`.
  exact LinearMap.ext fun v ↦ by rw [fixedPointDerivative_apply]; rfl

/-- A twist at one point `a` of least period `n + 1` of a map `g` preserving `σ`, with all points of
`K` of period `n + 1` nondegenerate. It fixes every point of a finite set `O` containing the orbits
of these points, keeps a property `R` stable under perturbations in charts, makes the orbit of `a`
nondegenerate in all its covers up to period `N`, and adds no point of period `n + 1` to `K`. -/
private theorem exists_twist_at (hσ : σ.IsSymplectic) (hE : Module.finrank ℝ E = 2) {g : M → M}
    (hg : ContMDiff I I ∞ g) (hgσ : SmoothForm.mpullback g hg σ = σ) {K U O : Set M}
    (hK : IsCompact K) (hU : IsOpen U) (hO : O.Finite) {a : M} (haU : a ∈ U) {N n : ℕ}
    (hfix : IsFixedPt g^[n + 1] a) (hlow : ∀ j, 0 < j → j < n + 1 → ¬IsFixedPt g^[j] a)
    (haO : ∀ j, g^[j] a ∈ O) (hFO : ∀ y ∈ fixedPoints g^[n + 1] ∩ K, ∀ j, g^[j] y ∈ O)
    (hQ : ∀ x ∈ K, IsFixedPt g^[n + 1] x → IsNondegenerateFixedPt I g^[n + 1] x)
    {R : (M → M) → Prop} (hRs : IsStableUnderChartPerturbation I E R) (hRg : R g) :
    ∃ Φ ∈ SmoothForm.compactHamiltonianGroup σ, (∃ L, IsCompact L ∧ L ⊆ U ∧ ∀ x ∉ L, Φ x = x) ∧
      (∀ y ∈ O, Φ y = y) ∧ R (g ∘ Φ) ∧ NondegenerateUpTo I (g ∘ Φ) {a} N (n + 1) ∧
      fixedPoints (g ∘ Φ)^[n + 1] ∩ K = fixedPoints g^[n + 1] ∩ K := by
  -- The twist at `a`, supported away from the other points of `O`.
  set Ua := U ∩ (O \ {a})ᶜ
  have hUa : IsOpen Ua := hU.inter ((hO.subset sdiff_subset).isClosed.isOpen_compl)
  obtain ⟨A, hA, hdet⟩ := exists_hasMFDerivAt_iterate_det_eq_one hσ hg hgσ hfix
  obtain ⟨κ, L, hLc, hLUa, hLκ, htw⟩ :=
    hσ.exists_partialDiffeomorph_forall_exists_mem_compactHamiltonianGroup hE n.succ_pos hfix hA
      hdet (fun j _ ↦ hg.continuous.continuousAt) hUa ⟨haU, fun h ↦ h.2 rfl⟩
      fun j hj hjn h ↦ h.2 ⟨haO j, hlow j hj hjn⟩
  -- Small enough twists keep `R` and add no point of period `n + 1` to `K`.
  obtain ⟨ε, ⟨hεR, hεF⟩, hε⟩ := (((hRs.eventually (hg.of_le (by simp)) hRg κ hLc.isClosed
    hLκ).and (hK.eventually_forall_fixedPoints_iterate_comp_inter_eq (hg.of_le (by simp)) hQ
      (by simp) κ hLc.isClosed hLκ)).and self_mem_nhdsWithin).exists
  obtain ⟨Φ, hΦ, ψ, hΦL, hΦκ, h₀, h₁, hΦa, hnd⟩ := htw ε hε
  have hΦO (y : M) (hy : y ∈ O) : Φ y = y := by
    by_cases hya : y = a
    · rw [hya, hΦa]
    · exact hΦL y fun h ↦ (hLUa h).2 ⟨hy, hya⟩
  have hga (j : ℕ) : (g ∘ Φ)^[j] a = g^[j] a :=
    iterate_comp_apply_eq_of_forall_apply_iterate_eq fun i _ ↦ hΦO _ (haO i)
  refine ⟨Φ, hΦ, ⟨L, hLc, hLUa.trans inter_subset_left, hΦL⟩, hΦO,
    hεR Φ ψ Φ.continuous hΦL hΦκ h₀ h₁, ?_, hεF Φ ψ Φ.continuous hΦL hΦκ h₀ h₁ fun y hy ↦
      (iterate_comp_apply_eq_of_forall_apply_iterate_eq fun i _ ↦ hΦO _ (hFO y hy i)).trans hy.1⟩
  -- The twist has made the orbit of `a` nondegenerate in all its covers: `a` has least period
  -- `n + 1` for `g ∘ Φ`, which therefore divides every period `k` of `a`.
  rintro k hk y rfl hfixk -
  have hfix' : IsPeriodicPt (g ∘ Φ) (n + 1) y := (hga _).trans hfix
  have hmp : minimalPeriod (g ∘ Φ) y = n + 1 := by
    have hpos := hfix'.minimalPeriod_pos n.succ_pos
    have hle := Nat.le_of_dvd n.succ_pos hfix'.minimalPeriod_dvd
    by_contra hne
    exact hlow _ hpos (by omega) ((hga _).symm.trans (isPeriodicPt_minimalPeriod (g ∘ Φ) y))
  obtain ⟨m, rfl⟩ := hmp ▸ IsPeriodicPt.minimalPeriod_dvd (show IsPeriodicPt _ k y from hfixk)
  exact hnd m (Nat.pos_of_ne_zero fun h ↦ by simp [h] at hk)

/-- Twists at the points of a finite set `T` of points of `K` of least period `n + 1`, one at a
time, by `exists_twist_at`. They fix every point of a finite set `O` containing the orbits of the
points of `K` of period `n + 1`, keep a property `R` stable under perturbations in charts that
includes the nondegeneracy of these points, make the orbits of the points of `T` nondegenerate in
all their covers up to period `N`, and add no point of period `n + 1` to `K`. -/
private theorem exists_twist_finset (hσ : σ.IsSymplectic) (hE : Module.finrank ℝ E = 2)
    {g : M → M} (hg : ContMDiff I I ∞ g) (hgσ : SmoothForm.mpullback g hg σ = σ) {K U O : Set M}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hO : O.Finite) {N n : ℕ}
    (hFO : ∀ y ∈ fixedPoints g^[n + 1] ∩ K, ∀ j, g^[j] y ∈ O) {R : (M → M) → Prop}
    (hRs : IsStableUnderChartPerturbation I E R)
    (hRQ : ∀ g', R g' → ∀ x ∈ K, IsFixedPt g'^[n + 1] x → IsNondegenerateFixedPt I g'^[n + 1] x)
    (hRg : R g) (T : Finset M)
    (hT : ∀ x ∈ T, x ∈ fixedPoints g^[n + 1] ∩ K ∧ ∀ j, 0 < j → j < n + 1 → ¬IsFixedPt g^[j] x) :
    ∃ Φ ∈ SmoothForm.compactHamiltonianGroup σ, (∃ L, IsCompact L ∧ L ⊆ U ∧ ∀ x ∉ L, Φ x = x) ∧
      (∀ y ∈ O, Φ y = y) ∧ R (g ∘ Φ) ∧ (∀ x ∈ T, NondegenerateUpTo I (g ∘ Φ) {x} N (n + 1)) ∧
      fixedPoints (g ∘ Φ)^[n + 1] ∩ K = fixedPoints g^[n + 1] ∩ K := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨1, one_mem _, ⟨∅, isCompact_empty, empty_subset _, fun _ _ ↦ rfl⟩,
      fun _ _ ↦ rfl, hRg, by simp, rfl⟩
  | insert a T haT ih =>
    obtain ⟨haF, halow⟩ := hT a (Finset.mem_insert_self a T)
    obtain ⟨Ψ, hΨ, ⟨L₁, hL₁, hL₁U, hΨL⟩, hΨO, hRΨ, hVΨ, hFΨ⟩ :=
      ih fun x hx ↦ hT x (Finset.mem_insert_of_mem hx)
    -- `Ψ` fixes `O`, so it does not move the orbits of the points of period `n + 1` in `K`.
    have hg₁F {y : M} (hy : y ∈ fixedPoints g^[n + 1] ∩ K) (j : ℕ) : (g ∘ Ψ)^[j] y = g^[j] y :=
      iterate_comp_apply_eq_of_forall_apply_iterate_eq fun i _ ↦ hΨO _ (hFO y hy i)
    obtain ⟨Φ, hΦ, ⟨L, hL, hLU, hΦL⟩, hΦO, ⟨hRΦ, hVΦ⟩, haΦ, hFΦ⟩ := exists_twist_at hσ hE
      (hg.comp Ψ.contMDiff) (mpullback_comp_eq_self hg hgσ hΨ) hK hU hO (hKU haF.2)
      ((hg₁F haF _).trans haF.1) (fun j hj hjn h ↦ halow j hj hjn ((hg₁F haF j).symm.trans h))
      (fun j ↦ (hg₁F haF j).symm ▸ hFO a haF j)
      (fun y hy j ↦ (hg₁F (hFΨ ▸ hy) j).symm ▸ hFO y (hFΨ ▸ hy) j) (hRQ _ hRΨ)
      (hRs.and (isStableUnderChartPerturbation_forall_mem_finset fun x _ ↦
        isStableUnderChartPerturbation_nondegenerateUpTo isCompact_singleton N (n + 1)))
      ⟨hRΨ, hVΨ⟩
    have hcomp : g ∘ ⇑(Ψ * Φ) = (g ∘ Ψ) ∘ Φ := by rw [Diffeomorph.coe_mul, comp_assoc]
    refine ⟨Ψ * Φ, mul_mem hΨ hΦ, ⟨L₁ ∪ L, hL₁.union hL, union_subset hL₁U hLU, fun x hx ↦ ?_⟩,
      fun y hy ↦ by rw [Diffeomorph.mul_apply, hΦO y hy, hΨO y hy], hcomp ▸ hRΦ,
      fun x hx ↦ ?_, by rw [hcomp, hFΦ, hFΨ]⟩
    · rw [mem_union, not_or] at hx
      rw [Diffeomorph.mul_apply, hΦL x hx.2, hΨL x hx.1]
    · rcases Finset.mem_insert.1 hx with rfl | hxT
      · exact hcomp ▸ haΦ
      · exact hcomp ▸ hVΦ x hxT

/-- The twisting step on a symplectic surface. Let `g` preserve `σ`, with the points of `K` of
period at most `n` nondegenerate in all covers up to period `N`, and all points of `K` of period
`n + 1` nondegenerate. Hamiltonian twists at the points of `K` of least period `n + 1` make their
orbits nondegenerate in all covers too, keeping any property stable under perturbations in
charts. -/
private theorem exists_twist (hσ : σ.IsSymplectic) (hE : Module.finrank ℝ E = 2) {g : M → M}
    (hg : ContMDiff I I ∞ g) (hgσ : SmoothForm.mpullback g hg σ = σ) {K U : Set M}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) {N n : ℕ}
    (hP : NondegenerateUpTo I g K N n)
    (hQ : ∀ x ∈ K, IsFixedPt g^[n + 1] x → IsNondegenerateFixedPt I g^[n + 1] x)
    {P : (M → M) → Prop} (hPs : IsStableUnderChartPerturbation I E P) (hPg : P g) :
    ∃ Φ ∈ SmoothForm.compactHamiltonianGroup σ, (∃ L, IsCompact L ∧ L ⊆ U ∧ ∀ x ∉ L, Φ x = x) ∧
      P (g ∘ Φ) ∧ NondegenerateUpTo I (g ∘ Φ) K N (n + 1) := by
  -- The points `F` of period `n + 1` in `K`, the points `O` of their orbits, and the points `S` of
  -- `F` of least period `n + 1`.
  set F := fixedPoints g^[n + 1] ∩ K
  have hFfin : F.Finite := (hK.inter_left (isClosed_fixedPoints (hg.continuous.iterate _)))
    |>.finite_of_isNondegenerateFixedPt fun x hx ↦ hQ x hx.2 hx.1
  set O := ⋃ x ∈ F, (fun j ↦ g^[j] x) '' Iio (n + 1)
  have hmemO {x : M} (hx : x ∈ F) (j : ℕ) : g^[j] x ∈ O := by
    rw [← IsPeriodicPt.iterate_mod_apply (n := n + 1) hx.1]
    exact mem_iUnion₂.2 ⟨x, hx, j % (n + 1), Nat.mod_lt _ n.succ_pos, rfl⟩
  set S := {x ∈ F | ∀ j, 0 < j → j < n + 1 → ¬IsFixedPt g^[j] x}
  have hSfin : S.Finite := hFfin.subset (sep_subset _ _)
  -- Twist at all the points of `S`, keeping `P`, the invariant at `n`, and the nondegeneracy of
  -- the points of `K` of period `n + 1`.
  obtain ⟨Φ, hΦ, hΦL, hΦO, ⟨hPΦ, hnΦ, -⟩, hVΦ, hFΦ⟩ := exists_twist_finset hσ hE hg hgσ hK hU hKU
    (hFfin.biUnion fun x _ ↦ (finite_Iio _).image _) (fun y hy ↦ hmemO hy)
    (hPs.and ((isStableUnderChartPerturbation_nondegenerateUpTo hK N n).and
      (isStableUnderChartPerturbation_forall_isNondegenerateFixedPt hK (n + 1))))
    (fun _ h ↦ h.2.2) ⟨hPg, hP, hQ⟩ hSfin.toFinset fun x hx ↦ hSfin.mem_toFinset.1 hx
  refine ⟨Φ, hΦ, hΦL, hPΦ, fun k hk x hxK hfix ⟨j, hj, hjx⟩ ↦ ?_⟩
  by_cases hsmall : ∃ j ∈ Finset.Icc 1 n, IsFixedPt (g ∘ Φ)^[j] x
  · exact hnΦ k hk x hxK hfix hsmall
  push Not at hsmall
  -- Otherwise `x` has least period `n + 1`, so it is one of the twisted points.
  obtain rfl : j = n + 1 := by
    rw [Finset.mem_Icc] at hj
    by_contra hne
    exact hsmall j (Finset.mem_Icc.2 ⟨hj.1, by omega⟩) hjx
  have hxF : x ∈ fixedPoints g^[n + 1] ∩ K := hFΦ ▸ ⟨hjx, hxK⟩
  have hxS : x ∈ S := ⟨hxF, fun i hi hin hix ↦ hsmall i (Finset.mem_Icc.2 ⟨hi, by omega⟩)
    ((iterate_comp_apply_eq_of_forall_apply_iterate_eq fun l _ ↦ hΦO _ (hmemO hxF l)).trans hix)⟩
  exact hVΦ x (hSfin.mem_toFinset.2 hxS) k hk x rfl hfix ⟨n + 1, by simp, hjx⟩

/-- One step of the induction over the periods on a symplectic surface: from nondegeneracy of the
periods at most `n` in all covers up to period `N`, reach it for the periods at most `n + 1`,
keeping any property stable under perturbations in charts. First the points of period `n + 1` are
made nondegenerate, then the orbits of least period `n + 1` are twisted to make their covers
nondegenerate. -/
private theorem exists_step (hσ : σ.IsSymplectic) (hE : Module.finrank ℝ E = 2) {g : M → M}
    (hg : ContMDiff I I ∞ g) (hgσ : SmoothForm.mpullback g hg σ = σ) {K U : Set M}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) {N n : ℕ} (hnN : n + 1 ≤ N)
    (hP : NondegenerateUpTo I g K N n) {P : (M → M) → Prop}
    (hPs : IsStableUnderChartPerturbation I E P) (hPg : P g) :
    ∃ Φ ∈ SmoothForm.compactHamiltonianGroup σ, (∃ L, IsCompact L ∧ L ⊆ U ∧ ∀ x ∉ L, Φ x = x) ∧
      P (g ∘ Φ) ∧ NondegenerateUpTo I (g ∘ Φ) K N (n + 1) := by
  obtain ⟨Φ₁, hΦ₁, ⟨L₁, hL₁, hL₁U, hΦ₁L⟩, ⟨hP₁, hn₁⟩, hQ₁⟩ :=
    hσ.exists_forall_isNondegenerateFixedPt_iterate_comp (hg.of_le (by simp)) n.succ_pos hK hU
      hKU (fun x hxK hfix ⟨j, hj, hjk, hjx⟩ ↦ hP (n + 1) (Finset.mem_Icc.2 ⟨by omega, hnN⟩) x
        hxK hfix ⟨j, Finset.mem_Icc.2 ⟨hj, by omega⟩, hjx⟩)
      (hPs.and (isStableUnderChartPerturbation_nondegenerateUpTo hK N n)) ⟨hPg, hP⟩
  obtain ⟨Φ₂, hΦ₂, ⟨L₂, hL₂, hL₂U, hΦ₂L⟩, hP₂, hn₂⟩ :=
    exists_twist hσ hE (hg.comp Φ₁.contMDiff) (mpullback_comp_eq_self hg hgσ hΦ₁) hK hU hKU hn₁
      hQ₁ hPs hP₁
  have hcomp : g ∘ ⇑(Φ₁ * Φ₂) = (g ∘ Φ₁) ∘ Φ₂ := by rw [Diffeomorph.coe_mul, comp_assoc]
  refine ⟨Φ₁ * Φ₂, mul_mem hΦ₁ hΦ₂, ⟨L₁ ∪ L₂, hL₁.union hL₂, union_subset hL₁U hL₂U,
    fun x hx ↦ ?_⟩, hcomp ▸ hP₂, hcomp ▸ hn₂⟩
  rw [mem_union, not_or] at hx
  rw [Diffeomorph.mul_apply, hΦ₂L x hx.2, hΦ₁L x hx.1]

/-- **Making all periodic points up to a period cutoff nondegenerate on a symplectic surface.**
Let `(M, σ)` be a boundaryless Hausdorff symplectic surface, `φ : M → M` a smooth map preserving
`σ`, `K ⊆ M` compact, `U` an open neighbourhood of `K` and `N` a period cutoff, and let `P` be a
property of `φ` stable under perturbations in charts. Then some element `Φ` of the compactly
supported Hamiltonian group `Ham_c(M, σ)`, the identity outside a compact subset of `U`, keeps `P`
for `φ ∘ Φ` and makes, for every `1 ≤ k ≤ N`, every point `x ∈ K` with `(φ ∘ Φ)^[k] x = x` a
nondegenerate fixed point of `(φ ∘ Φ)^[k]`.

This is Robinson's induction over the periods `1, …, N`. At the stage `n + 1`, the points of `K`
of period `n + 1` are made nondegenerate
(`TauCeti.SmoothTwoForm.IsSymplectic.exists_forall_isNondegenerateFixedPt_iterate_comp`), and then
a Hamiltonian twist at each point of least period `n + 1`
(`IsSymplectic.exists_partialDiffeomorph_forall_exists_mem_compactHamiltonianGroup`) makes its
orbit nondegenerate in all its covers, so that the later stages find the points of smaller least
period already nondegenerate. Each twist is small enough to keep what was reached before, which
is stable under perturbations in charts
(`isStableUnderChartPerturbation_forall_isNondegenerateFixedPt_iterate_of_exists_isFixedPt`), and
to create no new point of period `n + 1` in `K`
(`IsCompact.eventually_forall_fixedPoints_iterate_comp_inter_eq`). The return maps have
determinant one because `φ ∘ Φ` preserves `σ`. -/
theorem IsSymplectic.exists_forall_mem_Icc_isNondegenerateFixedPt_iterate_comp
    (hσ : σ.IsSymplectic) (hE : Module.finrank ℝ E = 2) {φ : M → M} (hφ : ContMDiff I I ∞ φ)
    (hφσ : SmoothForm.mpullback φ hφ σ = σ) {K U : Set M} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) (N : ℕ) {P : (M → M) → Prop} (hP : IsStableUnderChartPerturbation I E P)
    (hPφ : P φ) :
    ∃ Φ ∈ SmoothForm.compactHamiltonianGroup σ, (∃ L, IsCompact L ∧ L ⊆ U ∧ ∀ x ∉ L, Φ x = x) ∧
      P (φ ∘ Φ) ∧ ∀ k ∈ Finset.Icc 1 N, ∀ x ∈ K, IsFixedPt (φ ∘ Φ)^[k] x →
        IsNondegenerateFixedPt I (φ ∘ Φ)^[k] x := by
  -- The induction over the periods `n ≤ N`.
  have hind (n : ℕ) (hn : n ≤ N) : ∃ Φ ∈ SmoothForm.compactHamiltonianGroup σ,
      (∃ L, IsCompact L ∧ L ⊆ U ∧ ∀ x ∉ L, Φ x = x) ∧ P (φ ∘ Φ) ∧
        NondegenerateUpTo I (φ ∘ Φ) K N n := by
    induction n with
    | zero =>
      refine ⟨1, one_mem _, ⟨∅, isCompact_empty, empty_subset _, fun _ _ ↦ rfl⟩, hPφ, ?_⟩
      rintro k - x - - ⟨j, hj, -⟩
      simp at hj
    | succ n ih =>
      obtain ⟨Φ₀, hΦ₀, ⟨L₀, hL₀, hL₀U, hΦ₀L⟩, hP₀, hn₀⟩ := ih (by omega)
      obtain ⟨Φ, hΦ, ⟨L, hL, hLU, hΦL⟩, hP₁, hn₁⟩ := exists_step hσ hE (hφ.comp Φ₀.contMDiff)
        (mpullback_comp_eq_self hφ hφσ hΦ₀) hK hU hKU hn hn₀ hP hP₀
      have hcomp : φ ∘ ⇑(Φ₀ * Φ) = (φ ∘ Φ₀) ∘ Φ := by rw [Diffeomorph.coe_mul, comp_assoc]
      refine ⟨Φ₀ * Φ, mul_mem hΦ₀ hΦ, ⟨L₀ ∪ L, hL₀.union hL, union_subset hL₀U hLU,
        fun x hx ↦ ?_⟩, hcomp ▸ hP₁, hcomp ▸ hn₁⟩
      rw [mem_union, not_or] at hx
      rw [Diffeomorph.mul_apply, hΦL x hx.2, hΦ₀L x hx.1]
  obtain ⟨Φ, hΦ, hΦL, hPΦ, hnd⟩ := hind N le_rfl
  exact ⟨Φ, hΦ, hΦL, hPΦ, fun k hk x hxK hfix ↦ hnd k hk x hxK hfix ⟨k, hk, hfix⟩⟩

end TauCeti.SmoothTwoForm
