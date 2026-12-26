/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Global
public import TauCeti.Geometry.Manifold.Corners.CornerBall
public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Manifold
import TauCeti.Geometry.Manifold.Boundary.Collar.Brown
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Manifold.Corners.FiberProduct
import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Face
import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Breaks
import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Corner

/-!
# The continuation spaces are manifolds with corners

Let `f₀` and `f₁` be Morse functions on compact boundaryless manifolds `M` and `M'`, with
Morse–Smale pseudo-gradients `X₀` and `X₁`, let `φ : M → M'` be a `C¹` Morse–Smale map for them
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap`), and let `N(x, r)` be the continuation space
along `φ` from a critical point `x` of `f₀` to a critical point `r` of `f₁`
(`TauCeti.IsAdaptedPseudoGradient.morseContinuationSpace`). The identity of `M`, for a Morse–Smale
pair of pseudo-gradients on `M`, is the case of continuation maps
(`TauCeti.IsAdaptedPseudoGradient.isMorseSmaleMap_id_iff`); a general `φ` gives the direct maps
of DG Morse homology along `φ`.

This file charts `N(x, r)` near every configuration, in every index difference. If `w` breaks at
exactly `k` critical points, counted at the source and at the target, an open neighbourhood of `w`
is homeomorphic to the corner ball `[0, δ)^k × B(0, δ)` in `ℝ^k × ℝ^m` with
`m = ind x - ind r - k`, where the coordinates in `[0, δ)` belong to the breaks of `w`, and a
configuration near `w` breaks at one of them exactly when its coordinate there vanishes
(`IsMorseSmaleMap.exists_homeomorph_cornerBall_morseContinuationSpace`). So `N(x, r)` is a
topological manifold with corners of dimension `ind x - ind r`, whose strata are given by the
breaks. Consequently:

* its boundary `∂N(x, r)`, the broken configurations, is locally collared, and by M. Brown's
  theorem it is collared (`IsMorseSmaleMap.isCollared_morseContinuationSpaceBoundary`);
* `∂N(x, r)` is a topological manifold of dimension `ind x - ind r - 1`, corners included
  (`IsMorseSmaleMap.nonempty_chartedSpace_morseContinuationSpaceBoundary`).

These are the hypotheses on the boundary in the existence theorem for representing continuation
chain systems of fundamental classes
(`TauCeti.ContinuationChainSystem.exists_isRepresenting_of_subsingleton_units`). For the trajectory
spaces the charts are in `TauCeti.Geometry.Manifold.Morse.Stable.Broken.Corner.Chart`.

## Proof

By definition `N(x, r)` is the fibre product over `M'` of the Latour cell of `x` for `X₀`, mapped by
`φ` applied to the end, and the Latour cell of `r` for `-X₁`, mapped by the end. In the corner
charts of the Latour cells these maps extend to `C¹` maps defined for all small gluing parameters,
whose derivatives along the strata reach the tangent spaces of the unstable manifolds `W^u_{X₀}(q₀)`
and `W^u_{-X₁}(q₁) = W^s_{X₁}(q₁)` containing the ends
(`IsMorseSmale.exists_isCornerChartAt_morseLatourCell`). The Morse–Smale condition for `φ` at these
points is transversality along the strata, so the fibre product is a corner ball
(`TauCeti.IsCornerChartAt.exists_homeomorph_cornerBall_fiberProduct`).

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap`:

* `exists_homeomorph_cornerBall_morseContinuationSpace`: near a configuration broken at `k`
  critical points, the continuation space is a corner ball of codimension `k`.
* `isLocallyCollared_morseContinuationSpaceBoundary`, `isCollared_morseContinuationSpaceBoundary`:
  the boundary of a continuation space is locally collared, and collared.
* `nonempty_chartedSpace_morseContinuationSpaceBoundary`: the boundary of a continuation space is a
  manifold of dimension `ind x - ind r - 1`.

## References

* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. (2) 166 (2007), 657–722, Appendix A.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 6 (the spaces of
  continuation trajectories, their boundaries and their fundamental chains).
* M. Brown, *Locally flat imbeddings of topological manifolds*, Ann. of Math. (2) **75** (1962),
  331–341 (the collaring theorem).
-/

public section

open Function Set Topology Module
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M'] {ι : Type*}

/-- Two linear maps whose ranges span the target bound its dimension. -/
private theorem finrank_le_of_range_sup_range_eq_top {V₀ V₁ W : Type*} [AddCommGroup V₀]
    [Module ℝ V₀] [FiniteDimensional ℝ V₀] [AddCommGroup V₁] [Module ℝ V₁] [FiniteDimensional ℝ V₁]
    [AddCommGroup W] [Module ℝ W] {A₀ : V₀ →ₗ[ℝ] W} {A₁ : V₁ →ₗ[ℝ] W}
    (hA : LinearMap.range A₀ ⊔ LinearMap.range A₁ = ⊤) :
    finrank ℝ W ≤ finrank ℝ V₀ + finrank ℝ V₁ := by
  have := (A₀.coprod A₁).finrank_range_le
  rwa [LinearMap.range_coprod, hA, finrank_top, finrank_prod] at this

namespace IsAdaptedPseudoGradient

variable {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x}
  {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hf₁ : IsMorse 𝓘(ℝ, E') f₁} {φ : C(M, M')} {c₀ c₁ : ι → ℝ}

namespace IsMorseSmaleMap

variable (h : IsMorseSmaleMap hX₀ hX₁ φ) (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)
  (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 1 φ)
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
  {x : criticalPoints 𝓘(ℝ, E) f₀} {r : criticalPoints 𝓘(ℝ, E') f₁}
  (hdense₀ : ∀ y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ r) (f₁ y) ⊆ closure (range c₁))

include h h₀ h₁ hf₀ hφ hc₀ hc₁ hdense₀ hdense₁

omit hc₁ in
/-- The chart of `exists_homeomorph_cornerBall_morseContinuationSpace`, with the depth coordinates
indexed by the breaks of the two half-trajectories. -/
private theorem exists_homeomorph_cornerBall_breaks [Countable ι]
    (hc₁' : ∀ i (z : criticalPoints 𝓘(ℝ, E') (-f₁)), (-c₁) i ≠ (-f₁) z)
    {r' : criticalPoints 𝓘(ℝ, E') (-f₁)} (hr : r'.val = r)
    (w : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x r') :
    ∃ (m : ℕ) (O : Set (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x r')) (δ : ℝ)
      (χ : O ≃ₜ cornerBall ({z : criticalPoints 𝓘(ℝ, E) f₀ //
          w.val.1 ∈ range (hX₀.morseLatourCellComp hc₀ x z)} ⊕
        {z : criticalPoints 𝓘(ℝ, E') (-f₁) //
          w.val.2 ∈ range ((hX₁.neg hf₁).morseLatourCellComp hc₁' r' z)})
        (EuclideanSpace ℝ (Fin m)) δ),
      m + Nat.card ({z : criticalPoints 𝓘(ℝ, E) f₀ //
          w.val.1 ∈ range (hX₀.morseLatourCellComp hc₀ x z)} ⊕
        {z : criticalPoints 𝓘(ℝ, E') (-f₁) //
          w.val.2 ∈ range ((hX₁.neg hf₁).morseLatourCellComp hc₁' r' z)}) +
        manifoldMorseIndex 𝓘(ℝ, E') f₁ r = manifoldMorseIndex 𝓘(ℝ, E) f₀ x ∧
      IsOpen O ∧ w ∈ O ∧ 0 < δ ∧ ∀ w' : O,
        ((∀ z, w'.val.val.1 ∈ range (hX₀.morseLatourCellComp hc₀ x z) →
          w.val.1 ∈ range (hX₀.morseLatourCellComp hc₀ x z)) ∧
        ∀ z, w'.val.val.2 ∈ range ((hX₁.neg hf₁).morseLatourCellComp hc₁' r' z) →
          w.val.2 ∈ range ((hX₁.neg hf₁).morseLatourCellComp hc₁' r' z)) ∧
        (∀ z, w'.val.val.1 ∈ range (hX₀.morseLatourCellComp hc₀ x z.val) ↔
          (χ w').val.1 (.inl z) = 0) ∧
        ∀ z, w'.val.val.2 ∈ range ((hX₁.neg hf₁).morseLatourCellComp hc₁' r' z.val) ↔
          (χ w').val.1 (.inr z) = 0 := by
  have := hf₀.finite_criticalPoints.to_subtype
  have := hf₁.neg.finite_criticalPoints.to_subtype
  cases nonempty_fintype {z : criticalPoints 𝓘(ℝ, E) f₀ //
    w.val.1 ∈ range (hX₀.morseLatourCellComp hc₀ x z)}
  cases nonempty_fintype {z : criticalPoints 𝓘(ℝ, E') (-f₁) //
    w.val.2 ∈ range ((hX₁.neg hf₁).morseLatourCellComp hc₁' r' z)}
  -- Corner charts of the two Latour cells, in which the ends are `C¹`.
  obtain ⟨m₀, O₀, δ₀, χ₀, G₀, hm₀, hχ₀, hsub₀, hz₀, ht₀⟩ :=
    h₀.exists_isCornerChartAt_morseLatourCell hf₀ hc₀ hdense₀ w.val.1
  obtain ⟨m₁, O₁, δ₁, χ₁, G₁, hm₁, hχ₁, hsub₁, hz₁, ht₁⟩ :=
    (h₁.neg hf₁).exists_isCornerChartAt_morseLatourCell hf₁.neg hc₁' (fun y ↦ by
      rw [hr]
      exact Ioo_neg_neg_subset_closure_range_neg
        (hdense₁ (Set.equivOfEq criticalPoints_neg y))) w.val.2
  have hw : φ w.val.1.val.1 = w.val.2.val.1 := mem_morseContinuationSpace.1 w.property
  have hφ' := hφ.contMDiffAt (x := w.val.1.val.1)
  -- The Morse–Smale condition is transversality along the strata.
  obtain ⟨q₀, -, hq₀⟩ := exists_fst_morseLatourCell_mem_unstableSet hc₀ w.val.1
  obtain ⟨q₁, -, hq₁⟩ := exists_fst_morseLatourCell_mem_unstableSet hc₁' w.val.2
  have hMS := isMorseSmaleMap_iff.1 h
  have htrans := @hMS q₀ q₁ _ ⟨hq₀, by
    rw [mem_preimage, hw, hX₁.stableSet_eq_unstableSet_neg hf₁]
    exact hq₁⟩
  rw [hw, hX₁.stableSet_eq_unstableSet_neg hf₁] at htrans
  replace htrans := top_le_iff.1 (htrans.ge.trans (sup_le_sup
    ((Submodule.map_mono (ht₀ q₀ hq₀)).trans_eq
      (hχ₀.range_mfderiv_comp_comp_inr (hφ'.mdifferentiableAt one_ne_zero)).symm) (ht₁ q₁ hq₁)))
  have hind := (hf₁.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
    r.property).manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank
  rw [← hr, ← hm₁] at hind
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (finrank_le_of_range_sup_range_eq_top htrans)
  replace hm : m₀ + m₁ = m + finrank ℝ E' := by
    rwa [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at hm
  obtain ⟨O, δ, χ, hO, hwO, hδ, hχ⟩ := (hχ₀.comp hφ').exists_homeomorph_cornerBall_fiberProduct
    (fun _ ↦ mem_morseContinuationSpace) hχ₁
    (φ.continuous.comp (continuous_fst.comp continuous_subtypeVal))
    (continuous_fst.comp continuous_subtypeVal) htrans (F := EuclideanSpace ℝ (Fin m))
    (by rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
      hm])
  refine ⟨m, O, δ, χ, ?_, hO, hwO, hδ, fun w' ↦ ?_⟩
  · rw [Nat.card_eq_fintype_card, Fintype.card_sum, ← hr]
    omega
  · obtain ⟨hw₀, hw₁, hl, hr⟩ := hχ w'
    exact ⟨⟨hsub₀ _ hw₀, hsub₁ _ hw₁⟩, fun z ↦ hl z ▸ hz₀ ⟨_, hw₀⟩ z,
      fun z ↦ hr z ▸ hz₁ ⟨_, hw₁⟩ z⟩

/-- **The continuation spaces are manifolds with corners.** Let `X₀` and `X₁` be Morse–Smale
pseudo-gradients of Morse functions `f₀` on `M` and `f₁` on `M'`, let `φ : M → M'` be a Morse–Smale
map of class `C¹` for them, and record configurations on countably many levels that avoid the
critical values, dense between `f₀ x` and the critical values of `f₀` below it and between `f₁ r`
and those of `f₁` above it. Near every configuration `w` from `x` to `r`, the continuation space
`N(x, r)` along `φ` is homeomorphic to a corner ball `[0, δ)^k × B(0, δ)` in `ℝ^k × ℝ^m`, where `k`
is the number of breaks of `w`, at the source and at the target, and `m + k + ind r = ind x`. A
configuration near `w` breaks only at breaks of `w`, and it breaks at one of them exactly when its
coordinate there vanishes. -/
theorem exists_homeomorph_cornerBall_morseContinuationSpace [Countable ι]
    (w : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x r) :
    ∃ (m : ℕ) (O : Set (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x r)) (δ : ℝ)
      (χ : O ≃ₜ cornerBall ({z : criticalPoints 𝓘(ℝ, E) f₀ //
          w ∈ range (hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x z r)} ⊕
        {z : criticalPoints 𝓘(ℝ, E') f₁ //
          w ∈ range (hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x z r)})
        (EuclideanSpace ℝ (Fin m)) δ),
      m + Nat.card ({z : criticalPoints 𝓘(ℝ, E) f₀ //
          w ∈ range (hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x z r)} ⊕
        {z : criticalPoints 𝓘(ℝ, E') f₁ //
          w ∈ range (hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x z r)}) +
        manifoldMorseIndex 𝓘(ℝ, E') f₁ r = manifoldMorseIndex 𝓘(ℝ, E) f₀ x ∧
      IsOpen O ∧ w ∈ O ∧ 0 < δ ∧
      (∀ w' ∈ O,
        (∀ z, w' ∈ range (hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x z r) →
          w ∈ range (hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x z r)) ∧
        ∀ z, w' ∈ range (hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x z r) →
          w ∈ range (hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x z r)) ∧
      ∀ w' : O,
        (∀ z, w'.val ∈ range (hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x z.val r) ↔
          (χ w').val.1 (.inl z) = 0) ∧
        ∀ z, w'.val ∈ range (hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x z.val r) ↔
          (χ w').val.1 (.inr z) = 0 := by
  let r' : criticalPoints 𝓘(ℝ, E') (-f₁) := Set.equivOfEq criticalPoints_neg.symm r
  have hc₁' := neg_apply_ne_of_forall_criticalPoints_ne hc₁
  -- The breaks at the source and at the target are those of the two half-trajectories.
  let e₀ : {z : criticalPoints 𝓘(ℝ, E) f₀ //
      w.val.1 ∈ range (hX₀.morseLatourCellComp hc₀ x z)} ≃ {z : criticalPoints 𝓘(ℝ, E) f₀ //
        w ∈ range (hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x z r)} :=
    Equiv.subtypeEquivRight fun z ↦ (mem_range_morseContinuationSpaceSourceComp_iff hc₀).symm
  let e₁ : {z : criticalPoints 𝓘(ℝ, E') f₁ //
      w ∈ range (hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x z r)} ≃
        {z : criticalPoints 𝓘(ℝ, E') (-f₁) //
          w.val.2 ∈ range ((hX₁.neg hf₁).morseLatourCellComp hc₁' r' z)} :=
    (Set.equivOfEq criticalPoints_neg.symm).subtypeEquiv fun z ↦
      mem_range_morseContinuationSpaceTargetComp_iff hc₁
  obtain ⟨m, O, δ, χ, hm, hO, hwO, hδ, hχ⟩ := exists_homeomorph_cornerBall_breaks h h₀ h₁ hf₀ hφ hc₀
    hdense₀ hdense₁ hc₁' (r' := r') rfl w
  let e := e₀.sumCongr e₁.symm
  have hχe (w') := congrArg Prod.fst (coe_cornerBallCongr_apply e δ (χ w')).symm
  refine ⟨m, O, δ, χ.trans (cornerBallCongr e δ), (Nat.card_congr e) ▸ hm, hO, hwO, hδ,
    fun w' hw' ↦ ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩, fun w' ↦ ⟨fun z ↦ ?_, fun z ↦ ?_⟩⟩
  · exact (mem_range_morseContinuationSpaceSourceComp_iff hc₀).2 ((hχ ⟨w', hw'⟩).1.1 z
      ((mem_range_morseContinuationSpaceSourceComp_iff hc₀).1 hz))
  · exact (mem_range_morseContinuationSpaceTargetComp_iff hc₁).2 ((hχ ⟨w', hw'⟩).1.2 _
      ((mem_range_morseContinuationSpaceTargetComp_iff hc₁).1 hz))
  · exact ((mem_range_morseContinuationSpaceSourceComp_iff hc₀).trans
      ((hχ w').2.1 (e₀.symm z))).trans (Eq.congr (congrFun (hχe w') (.inl z)) rfl)
  · exact ((mem_range_morseContinuationSpaceTargetComp_iff hc₁).trans
      ((hχ w').2.2 (e₁ z))).trans (Eq.congr (congrFun (hχe w') (.inr z)) rfl)

omit h h₀ h₁ hf₀ hφ in
/-- In the chart of `exists_homeomorph_cornerBall_morseContinuationSpace` at `w`, the broken
configurations are the faces of the corner ball. -/
private theorem mem_boundary_iff_exists_eq_zero
    {w : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x r}
    {O : Set (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x r)} {F : Type*} {g : O →
      ({z : criticalPoints 𝓘(ℝ, E) f₀ //
          w ∈ range (hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x z r)} ⊕
        {z : criticalPoints 𝓘(ℝ, E') f₁ //
          w ∈ range (hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x z r)} → ℝ) × F}
    (hsub : ∀ w' ∈ O,
      (∀ z, w' ∈ range (hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x z r) →
        w ∈ range (hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x z r)) ∧
      ∀ z, w' ∈ range (hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x z r) →
        w ∈ range (hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x z r))
    (hg : ∀ w' : O,
      (∀ z, w'.val ∈ range (hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x z.val r) ↔
        (g w').1 (.inl z) = 0) ∧
      ∀ z, w'.val ∈ range (hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x z.val r) ↔
        (g w').1 (.inr z) = 0) (w' : O) :
    w'.val ∈ hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x r ↔ ∃ i, (g w').1 i = 0 := by
  rw [morseContinuationSpaceBoundary_eq_iUnion_range hc₀ hc₁ x r hdense₀ hdense₁, mem_union,
    mem_iUnion, mem_iUnion, Sum.exists]
  exact or_congr
    ⟨fun ⟨z, hz⟩ ↦ ⟨⟨z, (hsub w' w'.property).1 z hz⟩, ((hg w').1 _).1 hz⟩,
      fun ⟨z, hz⟩ ↦ ⟨z, ((hg w').1 z).2 hz⟩⟩
    ⟨fun ⟨z, hz⟩ ↦ ⟨⟨z, (hsub w' w'.property).2 z hz⟩, ((hg w').2 _).1 hz⟩,
      fun ⟨z, hz⟩ ↦ ⟨z, ((hg w').2 z).2 hz⟩⟩

/-- **The boundary of a continuation space is locally collared**, in every index difference: each
broken configuration has an open neighbourhood `U` in `∂N(x, r)` with a collar, an open embedding
`U × [0, 1) → N(x, r)` which is the inclusion at depth `0`, whose points of positive depth are
unbroken. In a corner chart, `∂N(x, r)` consists of the faces of the corner ball. -/
theorem isLocallyCollared_morseContinuationSpaceBoundary [Countable ι] :
    IsLocallyCollared (Subtype.val : hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x r →
      hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x r) := by
  refine isLocallyCollared_iff.2 fun w ↦ ?_
  have := hf₀.finite_criticalPoints.to_subtype
  have := hf₁.finite_criticalPoints.to_subtype
  obtain ⟨m, O, δ, χ, -, hO, hwO, -, hsub, hχ⟩ :=
    h.exists_homeomorph_cornerBall_morseContinuationSpace h₀ h₁ hf₀ hφ hc₀ hc₁ hdense₀ hdense₁ w.val
  exact ⟨_, hO.preimage continuous_subtypeVal, hwO,
    hO.exists_isCollar_of_homeomorph_cornerBall χ
      (mem_boundary_iff_exists_eq_zero hc₀ hc₁ hdense₀ hdense₁ hsub hχ)⟩

/-- **The boundary of a continuation space along a Morse–Smale map is collared**, in every index
difference: there is an open embedding `∂N(x, r) × [0, 1) → N(x, r)` which is the inclusion at depth
`0`. Here `φ` is a Morse–Smale map of class `C¹` for Morse–Smale pseudo-gradients of Morse functions
`f₀` and `f₁`, and configurations are recorded on countably many levels that avoid the critical
values, dense between `f₀ x` and the critical values of `f₀` below it and between `f₁ r` and those
of `f₁` above it. This is the collar hypothesis of
`TauCeti.ContinuationChainSystem.exists_isRepresenting_of_subsingleton_units`. -/
theorem isCollared_morseContinuationSpaceBoundary [Countable ι] :
    IsCollared (Subtype.val : hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x r →
      hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x r) := by
  have := h₀.compactSpace_morseContinuationSpace φ h₁ hf₀ hf₁ (mfderiv_ne_zero_of_apply_eq hc₀)
    (mfderiv_ne_zero_of_apply_eq hc₁) x r
  have : CompactSpace (hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x r) :=
    isCompact_iff_compactSpace.1 (IsMorseSmale.isClosed_morseContinuationSpaceBoundary hc₀ hc₁ h₀ h₁
      hf₀ x r hdense₀ hdense₁).isCompact
  exact (h.isLocallyCollared_morseContinuationSpaceBoundary h₀ h₁ hf₀ hφ hc₀ hc₁ hdense₀
    hdense₁).isCollared Subtype.val_injective

/-- **The boundary of a continuation space is a manifold of dimension `ind x - ind r - 1`**, in
every index difference, also at the configurations broken more than once: in a corner chart,
`∂N(x, r)` consists of the faces of the corner ball, and projecting the corner along its diagonal
straightens them. When `ind x ≤ ind r` the boundary is empty, and every `d` serves. -/
theorem nonempty_chartedSpace_morseContinuationSpaceBoundary [Countable ι] {d : ℕ}
    (hd : manifoldMorseIndex 𝓘(ℝ, E') f₁ r < manifoldMorseIndex 𝓘(ℝ, E) f₀ x →
      d + manifoldMorseIndex 𝓘(ℝ, E') f₁ r + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₀ x) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin d))
      (hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x r)) := by
  have := hf₀.finite_criticalPoints.to_subtype
  have := hf₁.finite_criticalPoints.to_subtype
  refine nonempty_chartedSpace_of_forall_exists_mem_source fun w ↦ ?_
  obtain ⟨m, O, δ, χ, hm, hO, hwO, -, hsub, hχ⟩ :=
    h.exists_homeomorph_cornerBall_morseContinuationSpace h₀ h₁ hf₀ hφ hc₀ hc₁ hdense₀ hdense₁ w.val
  have hB := mem_boundary_iff_exists_eq_zero hc₀ hc₁ hdense₀ hdense₁ hsub hχ
  -- `w` breaks somewhere, so the corner has positive codimension.
  obtain ⟨i, -⟩ := (hB ⟨w, hwO⟩).1 w.property
  have := Nonempty.intro i
  have hk := Nat.card_pos (α := {z : criticalPoints 𝓘(ℝ, E) f₀ //
      w.val ∈ range (hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x z r)} ⊕
    {z : criticalPoints 𝓘(ℝ, E') f₁ //
      w.val ∈ range (hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x z r)})
  exact hO.exists_openPartialHomeomorph_of_homeomorph_cornerBall χ hB
    (by rw [finrank_euclideanSpace_fin]; omega) hwO

end IsMorseSmaleMap

end IsAdaptedPseudoGradient

end TauCeti
