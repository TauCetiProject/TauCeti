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

/-!
# Making the periodic points of one period of a map of a symplectic manifold nondegenerate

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

## Main results

* `TauCeti.SmoothTwoForm.IsSymplectic.exists_forall_isNondegenerateFixedPt_iterate_comp`: given
  nondegeneracy at the points of smaller least period, some element of `Ham_c(M, σ)` supported in
  `U` and keeping a property stable under perturbations in charts makes the points of period `k`
  in a compact set nondegenerate.

## References

* R. C. Robinson, *Generic properties of conservative systems*, Amer. J. Math. 92 (1970),
  562–603, for the genericity of nondegenerate periodic points of conservative maps by local
  perturbations, one period at a time.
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

end TauCeti.SmoothTwoForm
