/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.LocalCoefficient.Contractible
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Compact
public import TauCeti.AlgebraicTopology.Singular.Twisted.LocalHomology.MayerVietoris
public import TauCeti.AlgebraicTopology.Singular.Twisted.Coefficients
public import TauCeti.AlgebraicTopology.Singular.Twisted.Triple
public import TauCeti.AlgebraicTopology.Singular.Twisted.CompactSupport.Basic
public import TauCeti.Topology.OpenPartialHomeomorph.Ball
import TauCeti.AlgebraicTopology.Singular.Twisted.LocalHomology.Restriction
import TauCeti.Geometry.Manifold.ModelTransport.Finrank

/-!
# Local homology of a compact subset of a manifold with local coefficients

Let `M` be a Hausdorff space modelled on a real normed space `E` of finite dimension `n`, that is,
a topological `n`-manifold without boundary, and let `L` be a local coefficient system of modules
on `M`, which need not be constant. This file proves:

* for a compact set `A ⊆ M`, the local homology `Hₖ(M, M ∖ A; L)` with coefficients in `L`
  vanishes for `k > n`
  (`TauCeti.LocalCoefficientSystem.isZero_twistedHomology_ofSubset_compl_of_isCompact`), the
  vanishing half of Hatcher's Lemma 3.27 with twisted coefficients;
* the homology `Hₖ(M; L)` vanishes for `k > n`, with no compactness assumption on `M`
  (`TauCeti.LocalCoefficientSystem.isZero_twistedHomology_of_lt`), Hatcher's Proposition 3.29
  above the dimension with twisted coefficients.

For constant module coefficients these are `TauCeti.isZero_localHomology_of_isCompact` and
`TauCeti.isZero_singularHomology_of_lt`. The twisted forms are needed for the orientation local
system of a manifold that need not be orientable: the induction along the relative
Mayer–Vietoris sequence that constructs and characterizes classes in `Hₙ(M, M ∖ A; L)` uses the
vanishing of `Hₙ₊₁` along compact sets. As for constant coefficients, the coefficient modules lie
in the universe of `M`.

## The proofs

Vanishing above a degree along compact sets is a local property
(`LocalCoefficientSystem.isZero_twistedHomology_ofSubset_compl_of_isCompact_of_forall_mem_nhds`),
so it suffices to treat compact sets `B` inside a chart ball `U` about a point `x`, a ball in the
chart at `x` contained in the target of the chart. Straight lines to the centre contract every map
into `U`, so the restriction of `L` to `U` is the constant system with fibre `L_x`
(`TauCeti.LocalCoefficientSystem.pullbackIsoConstantOfHomotopy`,
`OpenPartialHomeomorph.chartBallHomotopy`). Relative homology modulo the complement of `B` only sees
the coefficients near `B` (`TopPair.twistedHomologyComplIsoOfRestrictIso`), so
`Hₖ(M, M ∖ B; L) ≅ Hₖ(M, M ∖ B; L_x)`, which is local homology with constant coefficients and
vanishes above the dimension. The constant-coefficient lemma asks for a model space in the
universe of `M`, so the charts are first transported to `ULift (Fin n) → ℝ`
(`ChartedSpace.ofFinrankEq`); the model space `E` itself may lie in any universe.

Every class of `Hₖ(M; L)` comes from an open set `V` with compact closure, by compactness of the
supports of singular chains
(`TauCeti.LocalCoefficientSystem.exists_twistedHomologyMap_subtypeVal_eq`).
With `W = M ∖ closure V`, the long exact sequence of the triple `(M, V ∪ W, W)` and the vanishing
along the compact sets `M ∖ (V ∪ W)` and `M ∖ W = closure V` give `Hₖ(V ∪ W, W; L) = 0` for
`k > n`. As `V` and `W` are disjoint and open, the Mayer–Vietoris sequence of the pairs `(V, ∅)`
and `(W, W)` embeds `Hₖ(V; L)` into this group, so it vanishes as well.

## References

* A. Hatcher, *Algebraic Topology*, Section 3.3, Lemma 3.27 and Proposition 3.29 with their
  proofs, and Section 3.H (local coefficients, where these are extended to twisted coefficients).
-/

public section

noncomputable section

open CategoryTheory Limits Metric Module Set Topology

universe u

namespace TauCeti.LocalCoefficientSystem

variable {M : Type u} [TopologicalSpace M] [T2Space M] {R : Type u} [Ring R]
  (L : LocalCoefficientSystem.{u, u, u} R (TopCat.of M)) {n : ℕ}

omit [T2Space M] in
/-- **Local homology with local coefficients along a subset of a chart ball.** Let
`U = chartBall φ x ε` be a chart ball about `x`, for an open partial homeomorphism `φ` of `M` into
`E` whose source contains `x` and whose target contains the ball of radius `ε` about `φ x`. For
`B ⊆ M` with closure in `U`, `Hₖ(M, M ∖ B; L)` is local homology with constant coefficients in the
fibre `L_x` of `L` over `x`: straight lines to the centre identify `L` on `U` with the constant
system at `L_x`, and relative homology modulo the complement of `B` only sees the coefficients
near `B`. -/
def twistedLocalHomologyIsoOfSubsetChartBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (φ : OpenPartialHomeomorph M E) {x : M} (hx : x ∈ φ.source) {ε : ℝ}
    (hε : ball (φ x) ε ⊆ φ.target) {B : Set M} (hBc : closure B ⊆ φ.chartBall x ε) (k : ℕ) :
    (TopPair.ofSubset (Bᶜ : Set (TopCat.of M))).twistedHomology L k ≅
      localHomology (L.obj (FundamentalGroupoid.mk (X := TopCat.of M) x)) B k :=
  TopPair.twistedHomologyComplIsoOfRestrictIso (φ.isOpen_chartBall x ε) hBc
    (pullbackIsoConstantOfHomotopy (φ.chartBallHomotopy hx hε (g := ⟨Subtype.val,
      continuous_subtypeVal⟩) fun z ↦ z.property) L ≪≫ (pullbackConstantIso _ _).symm) k ≪≫
    (TopPair.ofSubset (Bᶜ : Set (TopCat.of M))).twistedHomologyConstantIso _ k

omit [T2Space M] in
/-- **The chart-ball identification commutes with restriction.** For `S ⊆ T` with the closure of
`T` in the chart ball `chartBall φ x ε`, the identifications of `Hₖ(M, M ∖ T; L)` and
`Hₖ(M, M ∖ S; L)` with local homology with coefficients in the fibre `L_x`
(`TauCeti.LocalCoefficientSystem.twistedLocalHomologyIsoOfSubsetChartBall`) carry the restriction
from `T` to `S` with coefficients in `L` to the restriction with constant coefficients
(`TauCeti.localHomologyRestriction`). -/
@[reassoc]
lemma twistedHomologyComplRestriction_comp_twistedLocalHomologyIsoOfSubsetChartBall_hom
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : OpenPartialHomeomorph M E) {x : M}
    (hx : x ∈ φ.source) {ε : ℝ} (hε : ball (φ x) ε ⊆ φ.target) {S T : Set M}
    (hT : closure T ⊆ φ.chartBall x ε) (h : S ⊆ T) (k : ℕ) :
    L.twistedHomologyComplRestriction h k ≫
        (L.twistedLocalHomologyIsoOfSubsetChartBall φ hx hε ((closure_mono h).trans hT) k).hom =
      (L.twistedLocalHomologyIsoOfSubsetChartBall φ hx hε hT k).hom ≫
        localHomologyRestriction (L.obj (FundamentalGroupoid.mk (X := TopCat.of M) x)) h k := by
  rw [localHomologyRestriction_def]
  -- Both isomorphisms change the coefficients near the sets and then pass to singular homology;
  -- each step commutes with restriction.
  exact (((Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·)
    (twistedHomologyComplRestriction_comp_twistedHomologyConstantIso_hom (X := TopCat.of M)
      _ h k)).symm.trans
    ((reassoc_of% twistedHomologyComplRestriction_comp_twistedHomologyComplIsoOfRestrictIso_hom
      (φ.isOpen_chartBall x ε) hT h _ k) _).symm)).symm

section SameUniverse

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E M]

/-- **Local homology with local coefficients along a compact subset of a chart ball.** Let
`U = chartBall φ x ε` be a chart ball about `x`, for an open partial homeomorphism `φ` of `M` into
`E` whose source contains `x` and whose target contains the ball of radius `ε` about `φ x`. Then
for every compact `B ⊆ U`, `Hₖ(M, M ∖ B; L)` is local homology with constant coefficients in the
fibre `L_x` of `L` over `x`, hence vanishes for `k > n`. -/
private lemma isZero_twistedHomology_ofSubset_compl_of_subset_chartBall
    (hn : finrank ℝ E = n) (φ : OpenPartialHomeomorph M E) {x : M} (hx : x ∈ φ.source) {ε : ℝ}
    (hε : ball (φ x) ε ⊆ φ.target) {B : Set M} (hB : IsCompact B) (hBU : B ⊆ φ.chartBall x ε)
    {k : ℕ} (hk : n < k) :
    IsZero ((TopPair.ofSubset (Bᶜ : Set (TopCat.of M))).twistedHomology L k) :=
  (isZero_localHomology_of_isCompact (L.obj (FundamentalGroupoid.mk (X := TopCat.of M) x)) hn hB
    hk).of_iso (L.twistedLocalHomologyIsoOfSubsetChartBall φ hx hε
      (hB.isClosed.closure_eq.symm ▸ hBU) k)

end SameUniverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E M]

/-- **Local homology with local coefficients of a compact set vanishes above the dimension.** Let
`M` be a Hausdorff space modelled on a real normed space of finite dimension `n`, and `L` a local
coefficient system of modules on `M`. For every compact `A ⊆ M`, `Hₖ(M, M ∖ A; L) = 0` for
`k > n`. This is the vanishing half of Hatcher's Lemma 3.27 with twisted coefficients. -/
theorem isZero_twistedHomology_ofSubset_compl_of_isCompact (hn : finrank ℝ E = n) {A : Set M}
    (hA : IsCompact A) {k : ℕ} (hk : n < k) :
    IsZero ((TopPair.ofSubset (Aᶜ : Set (TopCat.of M))).twistedHomology L k) := by
  -- Replace the model space by one of the same dimension in the universe of `M`.
  let F := ULift.{u} (Fin n) → ℝ
  let _ : ChartedSpace F M := ChartedSpace.ofFinrankEq (𝕜 := ℝ) (E := E) M (by simp [F, hn])
  refine isZero_twistedHomology_ofSubset_compl_of_isCompact_of_forall_mem_nhds L
    (X := TopCat.of M) (fun x ↦ ?_) hA hk
  obtain ⟨ε, hε₀, hε⟩ := isOpen_iff.1 (chartAt F x).open_target _ (mem_chart_target F x)
  exact ⟨_, ((chartAt F x).isOpen_chartBall x ε).mem_nhds
    ((chartAt F x).mem_chartBall_self (mem_chart_source F x) hε₀),
    fun B hBU hB k hk ↦ isZero_twistedHomology_ofSubset_compl_of_subset_chartBall L
      (E := F) (by simp [F]) _ (mem_chart_source F x) hε hB hBU hk⟩

/-- **Homology with local coefficients of an open set with compact closure vanishes above the
dimension.** For `V ⊆ M` open with compact closure, `Hₖ(V; L) = 0` for `k > n`. -/
private lemma isZero_twistedHomology_of_isOpen_of_isCompact_closure (hn : finrank ℝ E = n)
    {V : Set (TopCat.of M)} (hV : IsOpen V) (hVc : IsCompact (closure V)) {k : ℕ}
    (hk : n < k) :
    IsZero (((pullback (X := TopCat.of ↥V) (ContinuousMap.subtypeVal V)).obj L).twistedHomology
      k) := by
  let W : Set (TopCat.of M) := (closure V)ᶜ
  have hW : IsOpen W := isClosed_closure.isOpen_compl
  have hVW : Disjoint V W := disjoint_compl_right.mono_left subset_closure
  have hWU : W ⊆ V ∪ W := subset_union_right
  -- The triple `(M, V ∪ W, W)` is formed from subsets of `Set.univ`, so its outer and inner pairs
  -- are by `rfl` the subset pairs `(univ, V ∪ W)` and `(V ∪ W, W)`
  -- (`TopTriple.outerPair_obj_ofInclusions`, `TopTriple.innerPair_obj_ofInclusions`).
  let T := TopTriple.ofInclusions hWU (subset_univ (V ∪ W))
  let LT := (pullback (X := TopCat.of ↥(univ : Set (TopCat.of M)))
    (ContinuousMap.subtypeVal univ)).obj L
  -- With `W = M ∖ closure V`, local homology of `M` along the compact sets `M ∖ (V ∪ W)` and
  -- `M ∖ W = closure V` vanishes above the dimension.
  have hout (j : ℕ) (hj : n < j) : IsZero ((TopTriple.outerPair.obj T).twistedHomology LT j) :=
    (isZero_twistedHomology_ofInclusion_iff_of_eq_univ L (subset_univ (V ∪ W)) rfl
      (compl_compl (V ∪ W)).symm j).2 (isZero_twistedHomology_ofSubset_compl_of_isCompact L hn
        (hVc.of_isClosed_subset (hV.union hW).isClosed_compl fun x hx ↦
          of_not_not fun h ↦ hx (Or.inr h)) hj)
  have htot := (isZero_twistedHomology_ofInclusion_iff_of_eq_univ L
    (hWU.trans (subset_univ (V ∪ W))) rfl rfl k).2
      (isZero_twistedHomology_ofSubset_compl_of_isCompact L hn hVc hk)
  -- The triple gives `Hₖ(V ∪ W, W; L) = 0`. Instance search does not match `htot` with this
  -- `IsIso` statement, which agree only after unfolding `T`, so the instance is passed explicitly.
  have hinner : IsZero ((TopPair.ofInclusion hWU).twistedHomology
      ((TopTriple.outerPair.obj T).subspaceSystem LT) k) :=
    htot.of_iso (@asIso _ _ _ _ _
      (TopTriple.isIso_twistedHomologyMap_innerToTotal_of_isZero.{u, u, u} T LT k (hout k hk)
        (hout (k + 1) (by lia))))
  have hVW' : IsZero ((TopPair.ofInclusion (union_subset_union (empty_subset V)
      (subset_refl W))).twistedHomology
        ((pullback (X := TopCat.of ↥(V ∪ W)) (ContinuousMap.subtypeVal (V ∪ W))).obj L) k) :=
    (hinner.of_iso (TopPair.twistedHomologyCoefficientIso (P := TopPair.ofInclusion hWU)
      ((pullbackCompIso _ _).app L) k)).of_iso
      (subsetPairTwistedHomologyIsoOfEq L _ hWU rfl (empty_union W) k)
  -- `V` and `W` are disjoint and open, so the Mayer–Vietoris sequence of the pairs `(V, ∅)` and
  -- `(W, W)` embeds `Hₖ(V, ∅; L)` into `Hₖ(V ∪ W, W; L)`.
  have : IsEmpty ↥(V ∩ W) := ⟨fun x ↦ Set.disjoint_iff.1 hVW x.property⟩
  have hex := pairTwistedMayerVietoris_exact₂ L (empty_subset V) (subset_refl W)
    (continuous_subtypeVal.isOpen_preimage _ hV) (continuous_subtypeVal.isOpen_preimage _ hW)
    (continuous_subtypeVal.isOpen_preimage _ isOpen_empty)
    (continuous_subtypeVal.isOpen_preimage _ hW) k
  have hmono : Mono (pairTwistedMayerVietorisFromBiprod L (empty_subset V) (subset_refl W) k) :=
    hex.mono_g ((isZero_twistedHomology_ofInclusion_of_isEmpty L _ k).eq_of_src _ _)
  have hV' := ((biprod_isZero_iff _ _).1 (IsZero.of_mono
    (pairTwistedMayerVietorisFromBiprod L (empty_subset V) (subset_refl W) k) hVW')).1
  -- With nothing removed, relative homology of `(V, ∅)` is the homology of `V`.
  have : IsEmpty (TopPair.ofInclusion (empty_subset V)).snd :=
    ⟨fun x ↦ (x : ↥(∅ : Set (TopCat.of M))).property⟩
  let LV := (pullback (X := TopCat.of ↥V) (ContinuousMap.subtypeVal V)).obj L
  -- Instance search does not see `LV` as a system on the pair, so the instance is explicit.
  exact hV'.of_iso (@asIso _ _ _ _ _ (TopPair.isIso_twistedHomologyπ_of_isEmpty.{u, u, u}
    (TopPair.ofInclusion (empty_subset V)) LV k))

/-- **Homology with local coefficients of a manifold vanishes above the dimension.** For a
Hausdorff space `M` modelled on a real normed space of finite dimension `n` and a local
coefficient system `L` of modules on `M`, `Hₖ(M; L) = 0` for `k > n`, without any compactness
assumption. This is the twisted form of Hatcher's Proposition 3.29 above the dimension. -/
theorem isZero_twistedHomology_of_lt (hn : finrank ℝ E = n) {k : ℕ} (hk : n < k) :
    IsZero (L.twistedHomology k) := by
  have := ChartedSpace.locallyCompactSpace E M
  -- Every class comes from an open set with compact closure, whose homology vanishes.
  have h (α : L.twistedHomology k) : α = 0 := by
    obtain ⟨V, y, rfl⟩ := exists_twistedHomologyMap_subtypeVal_eq L
      (U := fun V : {V : Set (TopCat.of M) // IsOpen V ∧ IsCompact (closure V)} ↦ V.val)
      (fun K hK ↦ by
        obtain ⟨V, hV, hKV, hVc⟩ := exists_isOpen_superset_and_isCompact_closure hK
        exact ⟨⟨V, hV, hVc⟩, hKV⟩) α
    have hV := isZero_twistedHomology_of_isOpen_of_isCompact_closure L hn V.property.1
      V.property.2 hk
    rw [(ModuleCat.subsingleton_of_isZero hV).elim y 0, map_zero]
  exact @ModuleCat.isZero_of_subsingleton _ _ _ ⟨fun α β ↦ (h α).trans (h β).symm⟩

end TauCeti.LocalCoefficientSystem
