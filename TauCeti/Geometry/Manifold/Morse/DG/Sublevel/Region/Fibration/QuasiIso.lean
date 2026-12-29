/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Fibration
public import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Representing
import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Relative.Additivity
import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Relative.FiberHomotopy.MoorePath
import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Relative.Kunneth
import TauCeti.Algebra.Homology.DG.Module.Filtration
import TauCeti.AlgebraicTopology.Singular.Fibration.Cubical.Deformation
import TauCeti.Geometry.Manifold.Morse.CriticalPoints.Band
import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.LowerPair
import TauCeti.LinearAlgebra.Finsupp.Supported

/-!
# The fibration theorem for the DG Morse complex of a region

Let `f` be a Morse function on a compact boundaryless manifold `M` with a Morse–Smale adapted
pseudo-gradient, `W` a union of path components of a strict sublevel `{f < b}`, and `θ : W → Y` a
map sending the critical points in `W` to one point `y₀`. For a map `p : Z → Y` with Moore-path
replacement `Z' → Y`, whose fibre over `y₀` is `F'`, the fibration comparison

`C_*(F') ⊗ ⟨Crit f ∩ W⟩ ⟶ C_*(W ×_Y Z')`

(`TauCeti.IsAdaptedPseudoGradient.regionFibrationComparison`) pairs chains with the Latour cells of
the critical points, evaluated in `Y`. This file proves that it is a quasi-isomorphism when the
chains on the Latour cells represent their fundamental classes. So the DG Morse homology of `W` with
coefficients in the DG local system of `p` is the homology of the homotopy pullback `W ×_Y Z'`.

Nothing more is asked of `θ`, and nothing of `p`: the statement is about the homotopy pullback over
`W`, not about `Z`. Over a closed manifold and for a weak homotopy equivalence `θ`, this homotopy
pullback is `Z` up to weak equivalence, which gives the fibration theorem of Barraud, Damian,
Humilière and Oancea
(`TauCeti.Geometry.Manifold.Morse.DG.Fibration.Homology`). In the DG Morse homology of a free loop
space, `W` is a finite-dimensional approximation and `θ` is far from an equivalence.

## The proof

Both sides are filtered by the sublevels of `f`, and the comparison preserves the filtrations. Write
`P = W ×_Y Z'`, with its projection to `M`.

* The projection `P → M` is a fibration over `{f ≤ s}` for `s < b`, although not over `M`: a path in
  `{f ≤ s}` starting in `W` does not leave `W`.
* Across an interval of regular values the sublevels of `W` deform onto each other, and the
  deformation lifts to `P`. Neither side changes.
* Across a critical value `c₀ < b`, the pullbacks of `P` to the Latour cells exhibit the relative
  homology of `P` as a coproduct
  (`exists_nonempty_isColimit_cofan_singularHomologyMap_morseLatourCellPullbackPairMap` in
  `TauCeti.IsAdaptedPseudoGradient`). The pullbacks to the cells of the critical points outside `W`
  are empty. Appending the evaluated half-trajectories identifies the pullback to the cell `Ū(x)` of
  a critical point `x` in `W` with `F' × Ū(x)`, up to fibre homotopy
  (`TauCeti.MooreReplacementPullback.isIso_homologyMap_cubicalChainComplexMap_appendPairMap`). By
  the relative Künneth theorem, the comparison is a quasi-isomorphism on the quotients of the
  filtrations.
* These steps compose. A chain of `P` has compact support, so it lies over some `{f ≤ s}` with
  `s < b`, and finitely many steps reach it.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `exists_coefficientDifferential_eq_and_regionFibrationComparison_add_eq_of_isRepresenting`: the
  mapping cone of the comparison is exact, stated on elements.
* `quasiIso_dgMorseRegionFibrationHom_of_isRepresenting`: the comparison is a quasi-isomorphism of
  cochain complexes.
* `isIso_dgMorseRegionFibrationHomologyMap_of_isRepresenting`: it is an isomorphism on homology.
* `IsMorseSmale.exists_cellChainSystem_forall_quasiIso_dgMorseRegionFibrationHom`: over a ring whose
  only unit is `1`, there is a cell chain system for which it is a quasi-isomorphism, for all
  regions, all `θ` and all `p` at once.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 7 (Theorem 7.2.1).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953.
-/

public section

noncomputable section

open CategoryTheory Filter Limits Set Topology
open scoped ContDiff Manifold

universe u

namespace TauCeti

namespace IsAdaptedPseudoGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type u} [Countable ι]
  (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ} (hf : IsMorse 𝓘(ℝ, E) f)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  {W : Set M} (hW : IsSublevelSaturated f W)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x) (h : hX.IsMorseSmale)
  {Y : Type u} [TopologicalSpace Y] {θ : C(W, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPointsIn 𝓘(ℝ, E) f W, θ ⟨x, x.property⟩ = y₀)
  {Z : Type u} [TopologicalSpace Z] (p : C(Z, Y))

/-! ### The homotopy pullback over the sublevels -/

omit [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A path in `{f ≤ s}` starting in a union `W` of path components of `{f < b}`, for `s < b`, stays
in `W`. -/
private theorem mem_of_joined [TopologicalSpace M] {b s : ℝ} (hs : s < b)
    (hWp : ∀ x ∈ W, pathComponentIn {m | f m < b} x ⊆ W) ⦃y z : {m | f m ≤ s}⦄
    (hy : (y : M) ∈ W) (hyz : Joined y z) : (z : M) ∈ W :=
  hWp y hy ⟨hyz.somePath.map continuous_subtypeVal, fun t ↦
    (show f _ ≤ s from (hyz.somePath t).property).trans_lt hs⟩

variable (f θ) in
/-- The projection of the homotopy pullback `W ×_Y Z'` to the manifold. -/
private abbrev regionProj : TopCat.of (MooreReplacementPullback p θ) ⟶ TopCat.of M :=
  TopCat.ofHom (MooreReplacementPullback.baseProj p θ (.subtypeVal W))

omit [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- **The homotopy pullback is a fibration over the sublevels below `b`**, when `W` is a union of
path components of `{f < b}`. -/
private theorem mem_serreFibrations_restrictPreimage_regionProj {b s : ℝ} (hs : s < b)
    (hWp : ∀ x ∈ W, pathComponentIn {m | f m < b} x ⊆ W) :
    TopCat.serreFibrations
      (TopCat.ofHom ((regionProj θ p).hom.restrictPreimage {m | f m ≤ s})) := by
  have hp : IsHurewiczFibration.{0} fun y : MooreReplacementPullback p θ ↦ y.fst :=
    (MooreReplacement.isHurewiczFibration_endpoint.{0} p).pullback θ
  have hpS := hp.restrictPreimage_subtypeVal_comp (mem_of_joined hs hWp)
  have hcoe : Subtype.val ∘ (fun y : MooreReplacementPullback p θ ↦ y.fst) = regionProj θ p :=
    funext fun y ↦ (MooreReplacementPullback.baseProj_apply (j := .subtypeVal W) p y).symm
  rw [hcoe] at hpS
  exact IsHurewiczFibration.mem_serreFibrations hpS

include hf hW in
/-- **A saturated region deforms along with the sublevels across a band without critical points.**
-/
private theorem exists_regionDeformation {a s : ℝ}
    (hcrit : ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ∉ Icc a s) :
    ∃ Φ : C(unitInterval × W, W), (∀ w, Φ (0, w) = w) ∧ (∀ t w, f (Φ (t, w)) ≤ f w) ∧
      ∀ w : W, f w ≤ s → f (Φ (1, w)) ≤ a := by
  obtain ⟨Φ, hΦ₀, hΦ, hΦ₁⟩ := exists_ambientSublevelDeformation hf.contMDiff
    (isClosed_Icc.preimage hf.contMDiff.continuous).isCompact fun y hay hyb hy ↦
      hcrit y (mem_criticalPoints_iff_mfderiv_eq_zero.2 hy) ⟨hay, hyb⟩
  -- The deformation does not raise `f`, so it does not leave the saturated set `W`.
  have hmem (z : unitInterval × W) : Φ (z.1, z.2) ∈ W := by
    let γ := (PathConnectedSpace.somePath (0 : unitInterval) z.1).map
      (f := fun t ↦ Φ (t, z.2)) (by fun_prop)
    exact isSublevelSaturated_iff.1 hW z.2 z.2.property _
      ⟨γ.cast (hΦ₀ _).symm rfl, fun t ↦ hΦ _ _⟩
  exact ⟨⟨fun z ↦ ⟨Φ (z.1, z.2), hmem z⟩, by fun_prop⟩, fun w ↦ Subtype.ext (hΦ₀ w),
    fun t w ↦ hΦ t w, fun w hw ↦ (hΦ₁ w hw).le⟩

omit [FiniteDimensional ℝ E] [T2Space M] in
include hf in
/-- **A chain and a coefficient vector of the region lie over a regular sublevel below `b`.** -/
private theorem exists_lt_and_mem_supported {R : Type u} [CommRing R]
    (K : Type*) {b : ℝ} (hWb : W ⊆ {m | f m < b})
    (u : criticalPointsIn 𝓘(ℝ, E) f W →₀
      cubicalChainModule (MooreReplacement.Fiber p y₀) (MooreLoopSpace Y y₀) R)
    (w : cubicalChainModule (MooreReplacementPullback p θ) K R) :
    ∃ s < b, (∀ x ∈ criticalPoints 𝓘(ℝ, E) f, f x ≠ s) ∧
      u ∈ Finsupp.supported _ R {x : criticalPointsIn 𝓘(ℝ, E) f W | f x ≤ s} ∧
      w ∈ cubicalChainModuleSupportedIn K R {y : MooreReplacementPullback p θ | f y.fst ≤ s} := by
  have hcont := hf.contMDiff.continuous
  let T (s : Iio b) := {y : MooreReplacementPullback p θ | f y.fst ≤ s}
  have : Nonempty (Iio b) := ⟨⟨b - 1, sub_one_lt b⟩⟩
  -- The values of `f` on a compact subset of the homotopy pullback are bounded away from `b`.
  have hT (C : Set (MooreReplacementPullback p θ)) (hC : IsCompact C) : ∃ s, C ⊆ T s := by
    rcases C.eq_empty_or_nonempty with rfl | hne
    · exact ⟨Classical.arbitrary _, empty_subset _⟩
    · obtain ⟨y, -, hy⟩ := hC.exists_isMaxOn hne
        (f := fun y : MooreReplacementPullback p θ ↦ f y.fst) (by fun_prop)
      exact ⟨⟨f y.fst, hWb y.fst.property⟩, fun z hz ↦ hy hz⟩
  have hw : w ∈ ⨆ s, cubicalChainModuleSupportedIn K R (T s) := by
    rw [iSup_cubicalChainModuleSupportedIn_eq_top hT]
    exact Submodule.mem_top
  have hmono : Monotone fun s ↦ cubicalChainModuleSupportedIn K R (T s) := fun s t hst ↦
    cubicalChainModuleSupportedIn_mono fun y (hy : f y.fst ≤ s) ↦ hy.trans hst
  obtain ⟨⟨s₀, hs₀⟩, hw⟩ := (Submodule.mem_iSup_of_directed _ hmono.directed_le).1 hw
  -- Raise the level past the critical values below `b`.
  have hev : ∀ᶠ s in 𝓝[<] b, s < b ∧ s₀ < s ∧ (∀ x ∈ criticalPoints 𝓘(ℝ, E) f, f x < b → f x < s) :=
    (eventually_mem_nhdsWithin.and ((eventually_nhdsWithin_of_eventually_nhds
      (eventually_gt_nhds hs₀)).and ((eventually_all_finite hf.finite_criticalPoints).2 fun x _ ↦
        eventually_imp_distrib_left.2 fun hx ↦
          eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds hx))))
  obtain ⟨s, hsb, hs, hcrit⟩ := hev.exists
  refine ⟨s, hsb, fun x hx hxs ↦ (hcrit x hx (hxs.trans_lt hsb)).ne hxs, fun x _ ↦
    (hcrit x x.val.property (hWb x.property)).le,
    cubicalChainModuleSupportedIn_mono (fun _ hy ↦ le_trans hy hs.le) hw⟩

omit [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The part of the homotopy pullback over `{f ≤ s}`. -/
private theorem setOf_comp_regionProj_le (s : ℝ) :
    {z | (f ∘ regionProj θ p) z ≤ s} =
      {y : MooreReplacementPullback p θ | f y.fst ≤ s} := Set.ext fun y ↦ by
  rw [mem_ofPred_eq, mem_ofPred_eq, Function.comp_apply]
  exact iff_of_eq (congrArg (f · ≤ s)
    (MooreReplacementPullback.baseProj_apply (j := .subtypeVal W) p y))

/-! ### The appending maps of the Latour cells of a critical level -/

/-- The evaluation of the Latour cell of `x` lies over the end point map. -/
private theorem subtypeVal_point_regionCellEvaluation (x : criticalPointsIn 𝓘(ℝ, E) f W)
    (w : hX.morseLatourCell c x) :
    ContinuousMap.subtypeVal W (hX.regionCellEvaluation hf hdense hW hc h hθ x w).point =
      hX.morseLatourCellEndpoint c x w :=
  (hX.coe_point_regionCellEvaluation hf hdense hW hc h hθ x w).trans
    (hX.morseLatourCellEndpoint_apply c x w).symm

/-- The appending map `(σ, w) ↦ append (σ, ev w)` of the Latour cell of `x`, relative to its part
ending in `{f ≤ a}`, into the homotopy pullback over `({f ≤ b}, {f ≤ a})`. -/
private def regionAppendPairMap (x : criticalPointsIn 𝓘(ℝ, E) f W) {a b : ℝ} (hab : a ≤ b)
    (hxb : f x ≤ b) :
    (hX.morseLatourCellLowerPair c x a).prodLeft (TopCat.of (MooreReplacement.Fiber p y₀)) ⟶
      sublevelPair (f ∘ regionProj θ p) hab :=
  MooreReplacementPullback.appendPairMap p (e := hX.morseLatourCellEndpoint c x)
      (hX.regionCellEvaluation hf hdense hW hc h hθ x)
      (hX.subtypeVal_point_regionCellEvaluation hf hdense hW hc h hθ x) _ ≫
    hX.morseLatourCellPullbackPairMap c (regionProj θ p) hab hxb

/-- The appending map sends `(σ, w)` to `append (σ, ev w)`. -/
private theorem coe_regionAppendPairMap_fst_apply (x : criticalPointsIn 𝓘(ℝ, E) f W) {a b : ℝ}
    (hab : a ≤ b) (hxb : f x ≤ b) (z : MooreReplacement.Fiber p y₀ × hX.morseLatourCell c x) :
    (TopPair.Hom.fst (hX.regionAppendPairMap hf hdense hW hc h hθ p x hab hxb) z :
      {z | (f ∘ regionProj θ p) z ≤ b}).val =
        MooreReplacementPullback.appendFromMap p θ y₀
          (z.1, hX.regionCellEvaluation hf hdense hW hc h hθ x z.2) := by
  rw [regionAppendPairMap, TopPair.Hom.fst_comp]
  refine (hX.coe_morseLatourCellPullbackPairMap_fst_apply c _ hab hxb _).trans ?_
  exact congrArg Prod.snd (MooreReplacementPullback.coe_appendPairMap_fst_apply _ _ _ _ z)

include h hf hc hdense in
/-- The Latour cell of a critical point outside `W` in `{f < b}` ends outside `W`, when `W` is a
union of path components of `{f < b}`. -/
private theorem isEmpty_pullback_regionProj {b : ℝ}
    (hWp : ∀ x ∈ W, pathComponentIn {m | f m < b} x ⊆ W) (x : criticalPoints 𝓘(ℝ, E) f)
    (hxb : f x < b) (hx : (x : M) ∉ W) :
    IsEmpty {q : hX.morseLatourCell c x × MooreReplacementPullback p θ //
      hX.morseLatourCellEndpoint c x q.1 = regionProj θ p q.2} := by
  -- The complement of `W` in `{f < b}` is a union of path components as well.
  have hsat : IsSublevelSaturated f ({m | f m < b} \ W) :=
    (isSublevelSaturated_setOf_lt b).of_forall_pathComponentIn_subset sdiff_subset fun y hy z hz ↦
      ⟨pathComponentIn_subset hz, fun hzW ↦ hy.2 (hWp z hzW (JoinedIn.symm hz))⟩
  refine ⟨fun ⟨⟨w, y⟩, hwy⟩ ↦ (?_ : w.val.1 ∉ W) ?_⟩
  · have := hX.morseLatourPath_apply_mem hf hsat hc h (hdense x) ⟨hxb, hx⟩ w
      (hX.morseLatourPath h hf hc (hdense x) w).length
    rw [← MoorePath.target_def, target_morseLatourPath] at this
    exact this.2
  · rw [← hX.morseLatourCellEndpoint_apply c x w, hwy,
      show regionProj θ p y = y.fst from
        MooreReplacementPullback.baseProj_apply (j := .subtypeVal W) p y]
    exact y.fst.property

variable (E f W) in
/-- The critical points in `W` on the level `c₀`. -/
private abbrev LevelPoint (c₀ : ℝ) : Type u :=
  ↥{x : ↥(criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {c₀}) | (x : M) ∈ W}

/-- The critical points in `W` on the level `c₀`, among the critical points in `W`. -/
private abbrev levelIncl {c₀ : ℝ} (x : LevelPoint E f W c₀) : criticalPointsIn 𝓘(ℝ, E) f W :=
  ⟨inclusion inter_subset_left x.val, x.property⟩

/-- **The appending maps of the Latour cells of a level exhibit the homology of the homotopy
pullback across it as a coproduct.** -/
private theorem eventually_nonempty_isColimit_cofan_homologyMap_regionAppendPairMap {b : ℝ}
    (hWp : ∀ x ∈ W, pathComponentIn {m | f m < b} x ⊆ W) (c₀ : ℝ) (R : Type u) [CommRing R] :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), c₀ + ε < b → ∀ (hab : c₀ - ε ≤ c₀ + ε)
      (hb : ∀ x : LevelPoint E f W c₀, f (levelIncl x) ≤ c₀ + ε) (n : ℕ),
      Nonempty (IsColimit (Cofan.mk
        (((sublevelPair (f ∘ regionProj θ p) hab).cubicalChainComplex R).homology n)
        fun x : LevelPoint E f W c₀ ↦ HomologicalComplex.homologyMap
          (TopPair.cubicalChainComplexMap R (hX.regionAppendPairMap hf hdense hW hc h hθ p
            (levelIncl x) hab (hb x))) n)) := by
  obtain ⟨ε₀, hε₀, H⟩ :=
    hX.exists_nonempty_isColimit_cofan_singularHomologyMap_morseLatourCellPullbackPairMap c hf hc c₀
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (eventually_le_nhds hε₀)] with ε hε hεε₀ hεb hab hb n
  obtain ⟨hcol⟩ := H ε hε hεε₀ (regionProj θ p)
    (mem_serreFibrations_restrictPreimage_regionProj p hεb hWp) R n
  -- The pullbacks to the Latour cells of the critical points outside `W` are empty.
  have hempty (x : ↥(criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {c₀})) (hx : (x : M) ∉ W) :=
    hX.isEmpty_pullback_regionProj (θ := θ) hf hdense hc h p hWp ⟨x, x.property.1⟩
      ((show f x = c₀ from x.property.2).trans_lt ((lt_add_of_pos_right c₀ hε).trans hεb)) hx
  have hcol' := Cofan.isColimitRestrictOfIsInitial _ hcol {x | (x : M) ∈ W} fun x hx ↦
    (TopPair.isZero_singularHomology_of_surjective_map _ _ (fun y ↦ ((hempty x hx).false y).elim)
      _).isInitial
  exact ⟨TopPair.isColimitCofanCubicalHomologyCompOfSingularHomology R (fun x ↦
    MooreReplacementPullback.isIso_homologyMap_cubicalChainComplexMap_appendPairMap p
      (hX.regionCellEvaluation hf hdense hW hc h hθ (levelIncl x))
      (hX.subtypeVal_point_regionCellEvaluation hf hdense hW hc h hθ _) _
      Subtype.val_injective R n) hcol'⟩

/-! ### The comparison modulo the lower levels -/

variable {R : Type u} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f)] [DecidablePred (· ∈ W)]
  {ind : criticalPoints 𝓘(ℝ, E) f → ℤ}
  {S : TwistingChainSystem ind (hX.morseBrokenTrajectorySpaceComp hc) R}

omit [Countable ι] in
/-- **Across one critical level the differential of the DG Morse complex is the differential of the
coefficients**: the Barraud–Cornea cocycle lowers the value of `f`, so its entries out of the
critical points in `{f ≤ b}` end in `{f ≤ a}`. -/
private theorem coefficientDifferential_sub_mapRange_mem_supported {a b c₀ : ℝ}
    (hcrit : ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ∈ Icc a b → f y = c₀)
    {u : criticalPointsIn 𝓘(ℝ, E) f W →₀
      cubicalChainModule (MooreReplacement.Fiber p y₀) (MooreLoopSpace Y y₀) R}
    (hu : u ∈ Finsupp.supported _ R {x : criticalPointsIn 𝓘(ℝ, E) f W | f x ≤ b}) :
    (hX.regionBarraudCorneaCocycle hf hdense hW hc hθ S).toRowFinite.coefficientDifferential
          (cubicalChainModule_isDGRightModule (MooreReplacement.Fiber p y₀)
            (MooreLoopSpace Y y₀) R) u -
        Finsupp.mapRange.linearMap (cubicalChainModuleDifferential (MooreReplacement.Fiber p y₀)
          (MooreLoopSpace Y y₀) R) u ∈
      Finsupp.supported _ R {x : criticalPointsIn 𝓘(ℝ, E) f W | f x ≤ a} := by
  refine (Finsupp.mem_supported' R _).2 fun y hy ↦ ?_
  have hay : a < f y := not_le.1 hy
  rw [sub_apply, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply, sub_eq_zero]
  refine RowFiniteTwistingCocycle.coefficientDifferential_apply_of_forall_m_eq_zero _ _
    fun x hx ↦ ?_
  have hxb : f x ≤ b := not_lt.1 fun hbx ↦
    hx ((Finsupp.mem_supported' R u).1 hu x (not_le.2 hbx))
  rw [TwistingCocycle.toRowFinite_m,
    hX.regionBarraudCorneaCocycle_m_eq_zero_of_le hf hdense hW hc hθ]
  by_contra! hyx
  exact hyx.ne ((hcrit y y.val.property ⟨hay.le, hyx.le.trans hxb⟩).trans
    (hcrit x x.val.property ⟨(hay.trans hyx).le, hxb⟩).symm)

variable (K : Type*) (Γ : CellChainSystem (hX.morseLatourCellComp hc) S)

/-- **The comparison appends the chains of the Latour cells**: on the critical points of a level it
pairs a coefficient with the chain of the Latour cell along `(σ, w) ↦ append (σ, ev w)`. -/
private theorem regionFibrationComparison_mapDomain {κ : Type*}
    (j : κ → criticalPointsIn 𝓘(ℝ, E) f W) {m : κ → ℕ}
    {e : ∀ i, NormalizedCubicalChain (hX.morseLatourCell c (j i)) R (m i)}
    (he : ∀ i, cubicalChainLof _ R (m i) (e i) = Γ.chain (j i))
    (v : κ →₀ cubicalChainModule (MooreReplacement.Fiber p y₀) (MooreLoopSpace Y y₀) R) :
    hX.regionFibrationComparison hf hdense hW hc h hθ K Γ p (Finsupp.mapDomain j v) =
      v.sum fun i a ↦ cubicalChainPairing (MooreLoopSpace Y y₀) K R
        ((MooreReplacementPullback.appendFromMap p θ y₀).comp
          ((ContinuousMap.id _).prodMap (hX.regionCellEvaluation hf hdense hW hc h hθ (j i))))
        a (cubicalChainModuleLof _ K R (m i) (e i)) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw =>
    rw [Finsupp.mapDomain_add, map_add, hv, hw, Finsupp.sum_add_index'] <;> simp
  | single i a =>
    rw [Finsupp.mapDomain_single, regionFibrationComparison_single,
      Finsupp.sum_single_index (by simp),
      ← cubicalChainPairing_cubicalChainModuleLinearMap_right (K := K)]
    refine congrArg _ ((cubicalChainModuleEquiv _ K R).injective ?_)
    rw [CellChainSystem.cubicalChainModuleEquiv_evaluatedChain, cubicalChainModuleEquiv_linearMap,
      cubicalChainModuleEquiv_lof, regionCellChainSystem_chain]
    exact congrArg _ (he i).symm

/-- **The comparison is a quasi-isomorphism between the levels `a` and `b`**: every relative cycle
between the parts over `{f ≤ b}`, modulo those over `{f ≤ a}`, is a relative boundary. -/
private def IsRegionSublevelQuasiIso (a b : ℝ) : Prop :=
  ∀ u ∈ Finsupp.supported
      (cubicalChainModule (MooreReplacement.Fiber p y₀) (MooreLoopSpace Y y₀) R) R
      {x : criticalPointsIn 𝓘(ℝ, E) f W | f x ≤ b},
    ∀ w ∈ cubicalChainModuleSupportedIn K R {y : MooreReplacementPullback p θ | f y.fst ≤ b},
      (hX.regionBarraudCorneaCocycle hf hdense hW hc hθ S).toRowFinite.coefficientDifferential
          (cubicalChainModule_isDGRightModule (MooreReplacement.Fiber p y₀)
            (MooreLoopSpace Y y₀) R) u ∈
        Finsupp.supported _ R {x : criticalPointsIn 𝓘(ℝ, E) f W | f x ≤ a} →
      hX.regionFibrationComparison hf hdense hW hc h hθ K Γ p u -
          cubicalChainModuleDifferential (MooreReplacementPullback p θ) K R w ∈
        cubicalChainModuleSupportedIn K R {y : MooreReplacementPullback p θ | f y.fst ≤ a} →
      ∃ u' ∈ Finsupp.supported
          (cubicalChainModule (MooreReplacement.Fiber p y₀) (MooreLoopSpace Y y₀) R) R
          {x : criticalPointsIn 𝓘(ℝ, E) f W | f x ≤ b},
        ∃ w' ∈ cubicalChainModuleSupportedIn K R
            {y : MooreReplacementPullback p θ | f y.fst ≤ b},
          (hX.regionBarraudCorneaCocycle hf hdense hW hc hθ S).toRowFinite.coefficientDifferential
              (cubicalChainModule_isDGRightModule (MooreReplacement.Fiber p y₀)
                (MooreLoopSpace Y y₀) R) u' - u ∈
            Finsupp.supported _ R {x : criticalPointsIn 𝓘(ℝ, E) f W | f x ≤ a} ∧
          hX.regionFibrationComparison hf hdense hW hc h hθ K Γ p u' +
              cubicalChainModuleDifferential (MooreReplacementPullback p θ) K R w' - w ∈
            cubicalChainModuleSupportedIn K R {y : MooreReplacementPullback p θ | f y.fst ≤ a}

/-- **The comparison is a quasi-isomorphism across a critical level** as soon as the appending maps
of its Latour cells exhibit the homology of the homotopy pullback across it as a coproduct, and the
chains of these cells represent generators of their homology relative to the part ending in
`{f ≤ a}`. -/
private theorem isRegionSublevelQuasiIso_of_isColimit {a b c₀ : ℝ} (hab : a ≤ b) (hac : a < c₀)
    (hcrit : ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ∈ Icc a b → f y = c₀)
    (hb : ∀ x : LevelPoint E f W c₀, f (levelIncl x) ≤ b) {m : LevelPoint E f W c₀ → ℕ}
    (hP : ∀ x : LevelPoint E f W c₀, ∀ q ≠ m x,
      IsZero (((hX.morseLatourCellLowerPair c (levelIncl x) a).cubicalChainComplex R).homology q))
    {ν : ∀ x : LevelPoint E f W c₀,
      ((hX.morseLatourCellLowerPair c (levelIncl x) a).cubicalChainComplex R).homology (m x)}
    (hν : ∀ x, Function.Bijective (LinearMap.toSpanSingleton R _ (ν x)))
    {e : ∀ x : LevelPoint E f W c₀,
      NormalizedCubicalChain (hX.morseLatourCell c (levelIncl x)) R (m x)}
    (he : ∀ x, cubicalChainLof _ R (m x) (e x) = Γ.chain (levelIncl x))
    (heν : ∀ x : LevelPoint E f W c₀,
      (hX.morseLatourCellLowerPair c (levelIncl x) a).IsCubicalRepresentative R (e x) (ν x))
    (hcol : ∀ n, Nonempty (IsColimit (Cofan.mk
      (((sublevelPair (f ∘ regionProj θ p) hab).cubicalChainComplex R).homology n)
      fun x : LevelPoint E f W c₀ ↦ HomologicalComplex.homologyMap
        (TopPair.cubicalChainComplexMap R (hX.regionAppendPairMap hf hdense hW hc h hθ p
          (levelIncl x) hab (hb x))) n))) :
    hX.IsRegionSublevelQuasiIso hf hdense hW hc h hθ p K Γ a b := by
  intro u hu w hw hdu huw
  let j : LevelPoint E f W c₀ → criticalPointsIn 𝓘(ℝ, E) f W := levelIncl
  have hj : Function.Injective j := fun x y hxy ↦
    Subtype.ext (Subtype.ext (congrArg (fun z ↦ (z.val : M)) hxy))
  -- Modulo the lower critical points, `u` is a combination `y` of those on the level.
  let y := u.comapDomain j hj.injOn
  have hy₀ : Finsupp.mapDomain j y - u ∈ Finsupp.supported _ R
      {x : criticalPointsIn 𝓘(ℝ, E) f W | f x ≤ a} :=
    Finsupp.mapDomain_comapDomain_sub_mem_supported R hj (fun x hx ↦ or_iff_not_imp_right.2
      fun hxa ↦ ⟨⟨⟨x, x.val.property, hcrit x x.val.property ⟨(not_le.1 hxa).le, hx⟩⟩,
        x.property⟩, rfl⟩) hu
  -- The coefficients of `y` are cycles, since `D u` vanishes at the critical points of the level.
  have hdy : Finsupp.mapRange.linearMap
      (cubicalChainModuleDifferential (MooreReplacement.Fiber p y₀) (MooreLoopSpace Y y₀) R) y =
        0 := by
    refine Finsupp.ext fun x ↦ ?_
    have hd := sub_mem hdu
      (hX.coefficientDifferential_sub_mapRange_mem_supported hf hdense hW hc hθ p hcrit (S := S) hu)
    rw [sub_sub_cancel] at hd
    exact (Finsupp.mem_supported' R _).1 hd (j x)
      (hac.trans_eq (show f x = c₀ from x.val.property.2).symm).not_ge
  have hyw := add_mem (hX.regionFibrationComparison_mem_cubicalChainModuleSupportedIn hf hdense hW
    hc h hθ K Γ p fun x hx ↦ (Finsupp.mem_supported R _).1 hy₀ hx) huw
  rw [map_sub, sub_add_sub_cancel,
    hX.regionFibrationComparison_mapDomain hf hdense hW hc h hθ p K Γ _ he y] at hyw
  -- The part of the homotopy pullback over `{f ≤ b}`, relative to the part over `{f ≤ a}`.
  let ι' : C((sublevelPair (f ∘ regionProj θ p) hab).fst, MooreReplacementPullback p θ) :=
    ContinuousMap.subtypeVal {z | (f ∘ regionProj θ p) z ≤ b}
  have hι' : range ι' = {y | f y.fst ≤ b} :=
    Subtype.range_coe.trans (setOf_comp_regionProj_le p b)
  have hιa : ι' '' range (sublevelPair (f ∘ regionProj θ p) hab).map = {y | f y.fst ≤ a} :=
    (image_val_range_sublevelPair_map _ hab).trans (setOf_comp_regionProj_le p a)
  obtain ⟨y', w', hw', hy', hyw'⟩ :=
    exists_differential_eq_and_sum_cubicalChainPairing_add_sub_mem (MooreLoopSpace Y y₀) K
      hP hν heν hcol (ι := ι') IsEmbedding.subtypeVal
      (φ := fun x ↦ (MooreReplacementPullback.appendFromMap p θ y₀).comp
        ((ContinuousMap.id _).prodMap (hX.regionCellEvaluation hf hdense hW hc h hθ (j x))))
      (fun x z ↦ (hX.coe_regionAppendPairMap_fst_apply hf hdense hW hc h hθ p (j x) hab (hb x)
        z).symm) (y := y) (w := w) hdy (hι' ▸ hw) (hιa ▸ hyw)
  have hu' : Finsupp.mapDomain j y' ∈ Finsupp.supported _ R
      {x : criticalPointsIn 𝓘(ℝ, E) f W | f x ≤ b} :=
    Finsupp.mapDomain_mem_supported R (s := univ) (subset_univ _) fun z _ ↦ hb z
  refine ⟨Finsupp.mapDomain j y', hu', w', hι' ▸ hw', ?_, ?_⟩
  · have := add_mem (hX.coefficientDifferential_sub_mapRange_mem_supported hf hdense hW hc hθ p
      hcrit (S := S) hu') hy₀
    rwa [Finsupp.mapRange.linearMap_apply, ← Finsupp.mapDomain_mapRange _ _ _ _ (map_add _),
      ← Finsupp.mapRange.linearMap_apply, hy', sub_add_sub_cancel] at this
  · rw [hX.regionFibrationComparison_mapDomain hf hdense hW hc h hθ p K Γ j he y', ← hιa]
    exact hyw'

/-- **Fundamental chains of the Latour cells give a quasi-isomorphism at every critical level below
`b`**, for a union `W` of path components of `{f < b}`. -/
private theorem eventually_isRegionSublevelQuasiIso {b : ℝ}
    (hWp : ∀ x ∈ W, pathComponentIn {m | f m < b} x ⊆ W)
    (hind : ∀ x : criticalPoints 𝓘(ℝ, E) f, ind x = manifoldMorseIndex 𝓘(ℝ, E) f x)
    {ν : ∀ x : criticalPoints 𝓘(ℝ, E) f, ((TopPair.ofSubset
      (X := TopCat.of (hX.morseLatourCell c x))
        (hX.morseLatourCellBoundary c x)).cubicalChainComplex R).homology (ind x).toNat}
    (hν : ∀ x, IsFundamentalClassRel (ν x))
    (hΓ : CellChainSystem.IsRepresenting
      (U := fun x : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseLatourCell c x))
      (fun x : criticalPoints 𝓘(ℝ, E) f ↦ hX.morseLatourCellBoundary c x) Γ ν) (c₀ : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), c₀ + ε < b →
      hX.IsRegionSublevelQuasiIso hf hdense hW hc h hθ p K Γ (c₀ - ε) (c₀ + ε) := by
  have hfin := hf.finite_criticalPoints
  have : Finite ↥(criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {c₀}) := (hfin.inter_of_left _).to_subtype
  have hcont := hf.contMDiff.continuous
  have hcell := eventually_all.2 fun x : LevelPoint E f W c₀ ↦
    eventually_isZero_homology_and_exists_isCubicalRepresentative_morseLatourCellLowerPair
      (hX := hX) hf hc x.val (m := (ind (levelIncl x)).toNat) (by simp [hind])
  -- The chains of the Latour cells of the level represent fundamental classes.
  choose e he heν using fun x : LevelPoint E f W c₀ ↦ (isRepresentingChain_iff _ _).1
    ((CellChainSystem.isRepresenting_iff _ _).1 hΓ (levelIncl x) (by simp [hind]))
  filter_upwards [hcont.continuousOn.eventually_criticalPoints_inter_preimage_Icc_subset (c := c₀)
    one_pos (isClosed_Icc.preimage hcont).isCompact ((hfin.inter_of_left _).image f), hcell,
    hX.eventually_nonempty_isColimit_cofan_homologyMap_regionAppendPairMap hf hdense hW hc h hθ p
      hWp c₀ R] with ε ⟨hε, _, _, hcrit⟩ hcell hcol hεb
  have hb (x : LevelPoint E f W c₀) : f (levelIncl x) ≤ c₀ + ε :=
    (show f x = c₀ from x.val.property.2).trans_le (by linarith)
  choose μ hbij heμ using fun x ↦ (hcell x R).2 (hν (levelIncl x)) (heν x)
  exact hX.isRegionSublevelQuasiIso_of_isColimit hf hdense hW hc h hθ p K Γ (by linarith)
    (by linarith) (fun y hy hyε ↦ hcrit ⟨hy, hyε⟩) hb (fun x ↦ (hcell x R).1) hbij he heμ
    (hcol hεb (by linarith) hb)

/-! ### From the critical levels to the region -/

/-- Quasi-isomorphisms between successive levels compose. -/
private theorem IsRegionSublevelQuasiIso.trans {a s t : ℝ} (has : a ≤ s) (hst : s ≤ t)
    (h₁ : hX.IsRegionSublevelQuasiIso hf hdense hW hc h hθ p K Γ a s)
    (h₂ : hX.IsRegionSublevelQuasiIso hf hdense hW hc h hθ p K Γ s t) :
    hX.IsRegionSublevelQuasiIso hf hdense hW hc h hθ p K Γ a t :=
  fun _ hu _ hw hdu huw ↦ exists_differential_sub_mem_and_add_sub_mem_of_le
    (hX.regionFibrationComparison_coefficientDifferential hf hdense hW hc h hθ K Γ p)
    (RowFiniteTwistingCocycle.coefficientDifferential_sq_zero _ _)
    cubicalChainModuleDifferential_cubicalChainModuleDifferential
    (Finsupp.supported_mono fun _ hx ↦ le_trans hx has)
    (cubicalChainModuleSupportedIn_mono fun _ hy ↦ le_trans hy has)
    (Finsupp.supported_mono fun _ hx ↦ le_trans hx hst)
    (cubicalChainModuleSupportedIn_mono fun _ hy ↦ le_trans hy hst) h₁ h₂ hu hw hdu huw

/-- If `f⁻¹[a, s]` contains no critical point, the comparison is a quasi-isomorphism between the
levels `a` and `s`. -/
private theorem isRegionSublevelQuasiIso_of_forall_notMem {a s : ℝ}
    (hcrit : ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ∉ Icc a s) :
    hX.IsRegionSublevelQuasiIso hf hdense hW hc h hθ p K Γ a s := by
  intro u hu w hw _ huw
  have hua : u ∈ Finsupp.supported _ R {x : criticalPointsIn 𝓘(ℝ, E) f W | f x ≤ a} :=
    fun x hx ↦ not_lt.1 fun hax ↦ hcrit x x.val.property ⟨hax.le, hu hx⟩
  -- The boundary of `w` lies over `{f ≤ a}`, so `w` is a boundary up to a chain over `{f ≤ a}`.
  have hdw := sub_mem (hX.regionFibrationComparison_mem_cubicalChainModuleSupportedIn hf hdense hW
    hc h hθ K Γ p fun x hx ↦ hua hx) huw
  rw [sub_sub_cancel] at hdw
  obtain ⟨Φ, hΦ₀, hΦ, hΦ₁⟩ := exists_regionDeformation hf hW hcrit
  obtain ⟨y, hy, hwy⟩ := ((MooreReplacement.isHurewiczFibration_endpoint p).pullback
    θ).exists_sub_differential_mem_cubicalChainModuleSupportedIn (S := {m : W | f m ≤ s})
      (A := {m : W | f m ≤ a}) Φ hΦ₀ (fun t m hm ↦ (hΦ t m).trans hm)
      (fun t m hm ↦ (hΦ t m).trans hm) hΦ₁ hw hdw
  refine ⟨0, zero_mem _, y, hy, by simpa using hua, ?_⟩
  rw [map_zero, zero_add, ← neg_sub]
  exact neg_mem hwy

/-- **The fibration theorem for a region, on elements.** Let `W` be a union of path components of a
strict sublevel `{f < b}`, and let the chains of the cell chain system `Γ` represent fundamental
classes of the Latour cells relative to their boundaries. If `u` is a cycle of the DG Morse complex
of `W`, with coefficients in the chains on the fibre of the Moore-path replacement of `p`, and the
fibration comparison sends `u` to the boundary of `w`, then `u` is the boundary of some `u'` whose
image differs from `w` by a boundary. So the mapping cone of the comparison is exact. -/
theorem exists_coefficientDifferential_eq_and_regionFibrationComparison_add_eq_of_isRepresenting
    {b : ℝ} (hWb : W ⊆ {m | f m < b}) (hWp : ∀ x ∈ W, pathComponentIn {m | f m < b} x ⊆ W)
    (hind : ∀ x : criticalPoints 𝓘(ℝ, E) f, ind x = manifoldMorseIndex 𝓘(ℝ, E) f x)
    {ν : ∀ x : criticalPoints 𝓘(ℝ, E) f, ((TopPair.ofSubset
      (X := TopCat.of (hX.morseLatourCell c x))
        (hX.morseLatourCellBoundary c x)).cubicalChainComplex R).homology (ind x).toNat}
    (hν : ∀ x, IsFundamentalClassRel (ν x))
    (hΓ : CellChainSystem.IsRepresenting
      (U := fun x : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseLatourCell c x))
      (fun x : criticalPoints 𝓘(ℝ, E) f ↦ hX.morseLatourCellBoundary c x) Γ ν)
    (u : criticalPointsIn 𝓘(ℝ, E) f W →₀
      cubicalChainModule (MooreReplacement.Fiber p y₀) (MooreLoopSpace Y y₀) R)
    (w : cubicalChainModule (MooreReplacementPullback p θ) K R)
    (hu : (hX.regionBarraudCorneaCocycle hf hdense hW hc hθ S).toRowFinite.coefficientDifferential
      (cubicalChainModule_isDGRightModule (MooreReplacement.Fiber p y₀)
        (MooreLoopSpace Y y₀) R) u = 0)
    (hw : hX.regionFibrationComparison hf hdense hW hc h hθ K Γ p u =
      cubicalChainModuleDifferential (MooreReplacementPullback p θ) K R w) :
    ∃ u' w', (hX.regionBarraudCorneaCocycle hf hdense hW hc hθ S
        ).toRowFinite.coefficientDifferential
          (cubicalChainModule_isDGRightModule (MooreReplacement.Fiber p y₀)
            (MooreLoopSpace Y y₀) R) u' = u ∧
      hX.regionFibrationComparison hf hdense hW hc h hθ K Γ p u' +
        cubicalChainModuleDifferential (MooreReplacementPullback p θ) K R w' = w := by
  have : IsManifold 𝓘(ℝ, E) 1 M := .of_le (n := ∞) (by simp)
  have hcont := hf.contMDiff.continuous
  obtain ⟨s, hsb, hs, hus, hws⟩ := exists_lt_and_mem_supported hf p K hWb u w
  -- Below the level `a` there is nothing.
  obtain ⟨C, hC⟩ := (isCompact_range hcont).bddBelow
  let a := min C s - 1
  have ha (m : M) : a < f m :=
    (sub_one_lt _).trans_le ((min_le_left _ _).trans (hC (mem_range_self m)))
  have has : a ≤ s := (sub_one_lt _).le.trans (min_le_right _ _)
  have hQ : s < b → hX.IsRegionSublevelQuasiIso hf hdense hW hc h hθ p K Γ a s := by
    refine hf.band_induction
      (P := fun a s _ ↦ s < b → hX.IsRegionSublevelQuasiIso hf hdense hW hc h hθ p K Γ a s)
      has (isClosed_Icc.preimage hcont).isCompact
      (isRegularValue_iff_notMem_image_criticalPoints.2 fun ⟨x, _, hx⟩ ↦ (ha x).ne' hx)
      (isRegularValue_iff_notMem_image_criticalPoints.2 fun ⟨x, hx, hxs⟩ ↦ hs x hx hxs)
      (fun a s _ _ hcrit _ ↦
        hX.isRegionSublevelQuasiIso_of_forall_notMem hf hdense hW hc h hθ p K Γ hcrit)
      (fun q _ _ _ δ hδ _ ↦ ?_) fun a s t has hst _ h₁ h₂ ht ↦
        IsRegionSublevelQuasiIso.trans hX hf hdense hW hc h hθ p K Γ has hst
          (h₁ (hst.trans_lt ht)) (h₂ ht)
    obtain ⟨ε, hε, hεδ, hε₀⟩ := ((hX.eventually_isRegionSublevelQuasiIso hf hdense hW hc h hθ p K Γ
      hWp hind hν hΓ (f q)).and ((eventually_nhdsWithin_of_eventually_nhds
        (eventually_le_nhds hδ)).and self_mem_nhdsWithin)).exists
    exact ⟨ε, hε₀, hεδ, hε⟩
  have hbot : {y : MooreReplacementPullback p θ | f y.fst ≤ a} = ∅ :=
    eq_empty_of_forall_notMem fun y hy ↦ (ha _).not_ge hy
  have hbot' : {x : criticalPointsIn 𝓘(ℝ, E) f W | f x ≤ a} = ∅ :=
    eq_empty_of_forall_notMem fun x hx ↦ (ha _).not_ge hx
  specialize hQ hsb u hus w hws
  simp only [hbot, hbot', cubicalChainModuleSupportedIn_empty, Finsupp.supported_empty,
    Submodule.mem_bot, sub_eq_zero] at hQ
  obtain ⟨u', -, w', -, hu', hw'⟩ := hQ hu hw
  exact ⟨u', w', hu', hw'⟩

/-! ### The fibration theorem for a region -/

section QuasiIso

variable {S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R}
  (Γ : CellChainSystem (hX.morseLatourCellComp hc) S) {b : ℝ} (hWb : W ⊆ {m | f m < b})
  (hWp : ∀ x ∈ W, pathComponentIn {m | f m < b} x ⊆ W)
  {ν : ∀ x : criticalPoints 𝓘(ℝ, E) f, ((TopPair.ofSubset
    (X := TopCat.of (hX.morseLatourCell c x))
      (hX.morseLatourCellBoundary c x)).cubicalChainComplex R).homology
        (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ).toNat}
  (hν : ∀ x, IsFundamentalClassRel (ν x))
  (hΓ : CellChainSystem.IsRepresenting
    (U := fun x : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseLatourCell c x))
    (fun x : criticalPoints 𝓘(ℝ, E) f ↦ hX.morseLatourCellBoundary c x) Γ ν)

include hWb hWp hν hΓ

/-- **The fibration theorem for a region.** Let `W` be a union of path components of a strict
sublevel `{f < b}` of a Morse function on a closed manifold, and `θ : W → Y` a map sending the
critical points in `W` to `y₀`. If the chains of the cell chain system `Γ` represent fundamental
classes of the Latour cells relative to their boundaries, then for every map `p : Z → Y` the
fibration comparison is a quasi-isomorphism from the DG Morse complex of `W`, with coefficients in
the DG local system of `p`, to the chains on the homotopy pullback of `θ` and `p`. -/
theorem quasiIso_dgMorseRegionFibrationHom_of_isRepresenting :
    QuasiIso (hX.dgMorseRegionFibrationHom hf hdense hW hc h hθ Γ p) := by
  have hq := (quasiIso_coefficientPairingCochainMap_iff (K := Unit) _
    ((hX.regionCellChainSystem hf hdense hW hc Γ).evaluatedChain_mem)
    (hX.linearCombination_evaluatedChain_regionCellEvaluation hf hdense hW hc h hθ Unit Γ)
    (MooreReplacementPullback.appendFromMap_op_smul (p := p))).2 fun u w hu hw ↦ by
    rw [← regionFibrationComparison_def] at hw ⊢
    exact
      hX.exists_coefficientDifferential_eq_and_regionFibrationComparison_add_eq_of_isRepresenting
        hf hdense hW hc h hθ p Unit Γ hWb hWp (fun _ ↦ rfl) hν hΓ u w hu hw
  have he : QuasiIso ((hX.regionBarraudCorneaCocycle hf hdense hW hc hθ
      S).twistedCochainComplexIsoToRowFinite (fibrationLocalSystem R p y₀).isDGRightModule).hom :=
    inferInstance
  rw [dgMorseRegionFibrationHom_def]
  exact quasiIso_comp (hφ := he) (hφ' := hq)

/-- **The fibration theorem for a region, on homology**: the fibration comparison identifies the DG
Morse homology of `W` in degree `-n`, with coefficients in the DG local system of `p`, with the
homology `H_n(W ×_Y Z')` of the homotopy pullback. -/
theorem isIso_dgMorseRegionFibrationHomologyMap_of_isRepresenting (n : ℕ) :
    IsIso (hX.dgMorseRegionFibrationHomologyMap hf hdense hW hc h hθ Γ p n) :=
  hX.isIso_dgMorseRegionFibrationHomologyMap hf hdense hW hc h hθ Γ
    (hX.quasiIso_dgMorseRegionFibrationHom_of_isRepresenting hf hdense hW hc h hθ p Γ hWb hWp hν hΓ)
      n

end QuasiIso

end IsAdaptedPseudoGradient

namespace IsAdaptedPseudoGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type} [Countable ι]
  (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ} (hf : IsMorse 𝓘(ℝ, E) f)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x) (h : hX.IsMorseSmale)
  [Fintype (criticalPoints 𝓘(ℝ, E) f)]

/-- **The fibration theorem for a region, with no hypothesis on cell chains**, over a commutative
ring `k` whose only unit is `1`, such as `ZMod 2`. Let `S` be a twisting chain system representing
the fundamental classes of the trajectory spaces. Some cell chain system `Γ` over `S` on the Latour
cells makes the fibration comparison a quasi-isomorphism for every union `W` of path components of a
strict sublevel `{f < b}`, every map `θ : W → Y` sending the critical points in `W` to one point,
and every map `p : Z → Y`. -/
theorem IsMorseSmale.exists_cellChainSystem_forall_quasiIso_dgMorseRegionFibrationHom
    {k : Type} [CommRing k] [Subsingleton kˣ]
    {S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
      (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) k}
    (hS : hX.RepresentsFundamentalClasses hc S) :
    ∃ Γ : CellChainSystem (hX.morseLatourCellComp hc) S,
      ∀ {W : Set M} [DecidablePred (· ∈ W)] {b : ℝ} (_ : W ⊆ {m | f m < b})
        (_ : ∀ x ∈ W, pathComponentIn {m | f m < b} x ⊆ W) (hW : IsSublevelSaturated f W)
        {Y : Type} [TopologicalSpace Y] {θ : C(W, Y)} {y₀ : Y}
        (hθ : ∀ x : criticalPointsIn 𝓘(ℝ, E) f W, θ ⟨x, x.property⟩ = y₀)
        {Z : Type} [TopologicalSpace Z] (p : C(Z, Y)),
        QuasiIso (hX.dgMorseRegionFibrationHom hf hdense hW hc h hθ Γ p) := by
  obtain ⟨μ, hμ, hSμ⟩ := (hX.representsFundamentalClasses_iff hc).1 hS
  obtain ⟨ν, hν, Γ, hΓ⟩ :=
    h.exists_cellChainSystem_isRepresenting_of_subsingleton_units hf hc hdense k hμ hSμ
  exact ⟨Γ, fun hWb hWp hW _ _ _ _ hθ _ _ p ↦
    hX.quasiIso_dgMorseRegionFibrationHom_of_isRepresenting hf hdense hW hc h hθ p Γ hWb hWp hν hΓ⟩

end IsAdaptedPseudoGradient

end TauCeti
