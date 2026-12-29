/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.CriticalLevel.Basic
public import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.FundamentalClasses
import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Relative.FiberHomotopy.MoorePath
import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Relative.Kunneth
import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.CriticalLevel
import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Homology

/-!
# The fibration theorem for the DG Morse complex

Let `f` be a Morse function on a compact boundaryless manifold `M` with a Morse–Smale adapted
pseudo-gradient, and `θ : M → Y` a map sending every critical point to one point `y₀`. The DG Morse
complex with coefficients in the loop chains, `K_m = ⟨Crit f⟩ ⊗ C_*(Ω_{y₀} Y)`, maps to the chains
of the pulled-back path fibration `θ^*P_{y₀} Y` by the evaluated chains of the Latour cells `Ū(x)`
(`TauCeti.IsAdaptedPseudoGradient.morsePathPullbackComparison`).
`TauCeti.Geometry.Manifold.Morse.DG.CriticalLevel.Basic` deduces the fibration theorem of Barraud,
Damian, Humilière and Oancea from the condition that this comparison is a quasi-isomorphism at every
critical level of `f` (`TauCeti.IsAdaptedPseudoGradient.IsMorseCriticalLevelQuasiIso`).

This file proves the condition when the chains of the Latour cells represent fundamental classes of
the cells relative to their boundaries
(`TauCeti.IsAdaptedPseudoGradient.isMorseCriticalLevelQuasiIso_of_isRepresenting`), as the
representing chain systems of the theory do. So the fibration theorem holds for them, with no
condition left on the critical levels
(`exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq_of_isRepresenting` in
`TauCeti.IsAdaptedPseudoGradient`). By definition such chains exist over every twisting chain system
`S` representing cell-oriented fundamental classes of the trajectory spaces
(`TauCeti.IsAdaptedPseudoGradient.RepresentsCellOrientedFundamentalClasses`), so the theorem holds
for every such `S`, over every commutative ring
(`IsMorseSmale.exists_cellChainSystem_forall_exists_coefficientDifferential_eq` in the same
namespace), and `TauCeti.Geometry.Manifold.Morse.DG.Fibration.Homology` states it in homology over a
path-connected base. Some condition on the chains is needed: for chains which are all zero the
comparison is zero.

## Outline of the proof

Let `c₀` be a critical value, `ε > 0` small, and `A(x) ⊆ Ū(x)` the half-trajectories ending in
`{f ≤ c₀ - ε}`, for a critical point `x` on the level `c₀`.

* The twisted differential, on the critical points in `{f ≤ c₀ + ε}` modulo those in
  `{f ≤ c₀ - ε}`, is the differential of the coefficients, since the Barraud–Cornea cocycle lowers
  the value of `f`.
* The relative homology of `(Ū(x), A(x))` is free of rank one, in the degree of the index of `x`, on
  the image of a fundamental class
  (`eventually_isZero_homology_and_bijective_toSpanSingleton_morseLatourCell` in
  `TauCeti.IsAdaptedPseudoGradient`).
* The projections from the pullbacks of `θ^*P_{y₀} Y` to the Latour cells exhibit its homology
  across the level as a coproduct
  (`exists_nonempty_isColimit_cofan_singularHomologyMap_morseLatourCellPullbackPairMap` in
  `TauCeti.IsAdaptedPseudoGradient`). The evaluation is a section of the pullback to `Ū(x)`, so the
  action of the loops on it gives isomorphisms from the homology of `Ω_{y₀} Y × (Ū(x), A(x))`
  (`TauCeti.MoorePathPullback.isIso_homologyMap_cubicalChainComplexMap_actionPairMap`).
* By the Künneth theorem the chains `a ↦ a × Γ(x)` are then a free model of the relative chains
  across the level (`TauCeti.exists_differential_eq_and_sum_cubicalChainPairing_add_sub_mem`), and
  the comparison is the image of this model under the action.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `isMorseCriticalLevelQuasiIso_of_isRepresenting`: for chains representing fundamental classes of
  the Latour cells, the comparison is a quasi-isomorphism at every critical level.
* `exists_rowFiniteTwistedDifferential_eq_and_linearCombination_add_eq_of_isRepresenting`: then, for
  a weak homotopy equivalence `θ`, the path-loop fibration has the homology of a point.
* `exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq_of_isRepresenting`: then
  the DG Morse complex with coefficients in the DG local system of a map `p` over `Y` computes the
  homology of the total space.
* `IsMorseSmale.exists_cellChainSystem_forall_exists_coefficientDifferential_eq`: every twisting
  chain system representing cell-oriented fundamental classes of the trajectory spaces has a cell
  chain system over it for which this holds.

## References

* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. (2) 166 (2007), 657–722.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 7 (Theorem 7.2.1).
-/

public section

noncomputable section

open CategoryTheory Filter Limits Set Topology
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type u} [Countable ι]
  (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  {Y : Type u} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)

/-! ### The action maps of the Latour cells of a critical level -/

/-- The evaluation of the Latour cell of `x` lies over the end point map. -/
private theorem point_evaluation (x : criticalPoints 𝓘(ℝ, E) f) (w : hX.morseLatourCell c x) :
    (hX.morsePathPullbackEvaluation h hf hc hdense hθ x w).point =
      hX.morseLatourCellEndpoint c x w :=
  (hX.point_morsePathPullbackEvaluation h hf hc hdense hθ x w).trans
    (hX.morseLatourCellEndpoint_apply c x w).symm

variable (c) in
/-- The Latour cell of `x`, relative to its part ending in `{f ≤ a}`. -/
private abbrev lowerPair (x : M) (a : ℝ) : TopPair.{u} :=
  TopPair.ofSubset (X := TopCat.of (hX.morseLatourCell c x))
    {w | f (hX.morseLatourCellEndpoint c x w) ≤ a}

/-- The action map `(ω, w) ↦ ω • ev(w)` of the Latour cell of `x`, relative to its part ending in
`{f ≤ a}`, into the pulled-back path fibration over `({f ≤ b}, {f ≤ a})`. -/
private def morseActionPairMap (x : criticalPoints 𝓘(ℝ, E) f) {a b : ℝ} (hab : a ≤ b)
    (hxb : f x ≤ b) :
    (hX.lowerPair c x a).prodLeft (TopCat.of (MooreLoopSpace Y y₀)) ⟶
      sublevelPair (f ∘ MoorePathPullback.proj θ y₀) hab :=
  MoorePathPullback.actionPairMap (e := hX.morseLatourCellEndpoint c x)
      (hX.morsePathPullbackEvaluation h hf hc hdense hθ x)
      (hX.point_evaluation h hf hc hdense hθ x) _ ≫
    hX.morseLatourCellPullbackPairMap c (TopCat.ofHom (MoorePathPullback.proj θ y₀)) hab hxb

/-- The action map sends `(ω, w)` to `ω • ev(w)`. -/
private theorem coe_morseActionPairMap_fst_apply (x : criticalPoints 𝓘(ℝ, E) f) {a b : ℝ}
    (hab : a ≤ b) (hxb : f x ≤ b) (z : MooreLoopSpace Y y₀ × hX.morseLatourCell c x) :
    (TopPair.Hom.fst (hX.morseActionPairMap h hf hc hdense hθ x hab hxb) z :
      {z | (f ∘ MoorePathPullback.proj θ y₀) z ≤ b}).val =
        z.1 • hX.morsePathPullbackEvaluation h hf hc hdense hθ x z.2 := by
  rw [morseActionPairMap, TopPair.Hom.fst_comp]
  refine (hX.coe_morseLatourCellPullbackPairMap_fst_apply c _ hab hxb _).trans ?_
  exact congrArg Prod.snd (MoorePathPullback.coe_actionPairMap_fst_apply _ _ _ z)

/-- **The action maps of the Latour cells of a level exhibit the homology of the path fibration
across it as a coproduct.** -/
private theorem eventually_nonempty_isColimit_cofan_homologyMap_morseActionPairMap (c₀ : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (hab : c₀ - ε ≤ c₀ + ε)
      (hb : ∀ x : ↥(criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {c₀}), f x ≤ c₀ + ε)
      (k : Type u) [CommRing k] (n : ℕ),
      Nonempty (IsColimit (Cofan.mk
        (((sublevelPair (f ∘ MoorePathPullback.proj θ y₀) hab).cubicalChainComplex k).homology n)
        fun x : ↥(criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {c₀}) ↦ HomologicalComplex.homologyMap
          (TopPair.cubicalChainComplexMap k (hX.morseActionPairMap h hf hc hdense hθ
            (inclusion inter_subset_left x) hab (hb x))) n)) := by
  obtain ⟨ε₀, hε₀, H⟩ :=
    hX.exists_nonempty_isColimit_cofan_singularHomologyMap_morseLatourCellPullbackPairMap c hf hc c₀
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (eventually_le_nhds hε₀)] with ε hε hεε₀ hab hb k _ n
  let g (x : ↥(criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {c₀})) :=
    hX.morseLatourCellPullbackPairMap c (TopCat.ofHom (MoorePathPullback.proj θ y₀)) hab (hb x)
  have hsing : IsIso (Sigma.desc fun x ↦
      TopPair.singularHomologyMap (g x) (ModuleCat.of k k) n) :=
    (Cofan.nonempty_isColimit_iff_isIso_sigmaDesc _).1 <|
      H ε hε hεε₀ (TopCat.ofHom (MoorePathPullback.proj θ y₀))
        (IsHurewiczFibration.mem_serreFibrations
          (MoorePathPullback.isHurewiczFibration_proj.{0} θ y₀)) k n
  let s (x : ↥(criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {c₀})) := MoorePathPullback.actionPairMap
    (hX.morsePathPullbackEvaluation h hf hc hdense hθ (inclusion inter_subset_left x))
    (hX.point_evaluation h hf hc hdense hθ _)
    {w | f (hX.morseLatourCellEndpoint c x w) ≤ c₀ - ε}
  have hs (x) : IsIso (HomologicalComplex.homologyMap (TopPair.cubicalChainComplexMap k (s x)) n) :=
    MoorePathPullback.isIso_homologyMap_cubicalChainComplexMap_actionPairMap _ _ _ k n
  suffices hiso : IsIso (Sigma.desc fun x ↦ HomologicalComplex.homologyMap
      (TopPair.cubicalChainComplexMap k (hX.morseActionPairMap h hf hc hdense hθ
        (inclusion inter_subset_left x) hab (hb x))) n) from
    ⟨Cofan.isColimitOfIsIsoSigmaDesc (hc := hiso) _⟩
  -- Each leg is the leg of the Latour cell, conjugated by isomorphisms.
  rw [show (Sigma.desc fun x ↦ HomologicalComplex.homologyMap (TopPair.cubicalChainComplexMap k
        (hX.morseActionPairMap h hf hc hdense hθ (inclusion inter_subset_left x) hab (hb x))) n) =
      (Sigma.mapIso fun x ↦ @asIso _ _ _ _ _ (hs x) ≪≫
        (TopPair.singularCubicalHomologyIso k _ n).symm).hom ≫
          (Sigma.desc fun x ↦ TopPair.singularHomologyMap (g x) (ModuleCat.of k k) n) ≫
            (TopPair.singularCubicalHomologyIso k _ n).hom by
    refine Sigma.hom_ext _ _ fun x ↦ ?_
    rw [Sigma.ι_comp_desc, morseActionPairMap, TopPair.cubicalChainComplexMap_comp,
      HomologicalComplex.homologyMap_comp, TopPair.homologyMap_cubicalChainComplexMap_eq k (g x)]
    simp [s]]
  infer_instance

/-! ### The comparison modulo the lower levels -/

variable {R : Type u} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  {ind : criticalPoints 𝓘(ℝ, E) f → ℤ}
  {S : TwistingChainSystem ind (hX.morseBrokenTrajectorySpaceComp hc) R}

omit [CompactSpace M] [T2Space M] [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ E]
  [Fintype (criticalPoints 𝓘(ℝ, E) f)] in
/-- A combination of critical points in `{f ≤ b}` is, modulo the critical points in `{f ≤ a}`, a
combination of the critical points on the only critical level between `a` and `b`. -/
private theorem sub_mapDomain_comapDomain_mem_supported {a b c₀ : ℝ} (hb : c₀ ≤ b)
    (hcrit : ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ∈ Icc a b → f y = c₀)
    {A : Type*} [AddCommGroup A] [Module R A] {u : criticalPoints 𝓘(ℝ, E) f →₀ A}
    (hu : u ∈ Finsupp.supported A R {x : criticalPoints 𝓘(ℝ, E) f | f x ≤ b}) :
    Finsupp.mapDomain (inclusion (inter_subset_left (t := f ⁻¹' {c₀})))
        (u.comapDomain _ (inclusion_injective inter_subset_left).injOn) - u ∈
      Finsupp.supported A R {x : criticalPoints 𝓘(ℝ, E) f | f x ≤ a} := by
  refine (Finsupp.mem_supported' R _).2 fun y hy ↦ ?_
  rw [sub_apply, sub_eq_zero]
  by_cases hyb : f y ≤ b
  · have hyc : f y = c₀ := hcrit y y.property ⟨(not_le.1 hy).le, hyb⟩
    obtain ⟨z, rfl⟩ : ∃ z : ↥(criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {c₀}),
        inclusion inter_subset_left z = y := ⟨⟨y, y.property, hyc⟩, rfl⟩
    rw [Finsupp.mapDomain_apply_of_injective (inclusion_injective inter_subset_left),
      Finsupp.comapDomain_apply]
  · rw [(Finsupp.mem_supported' R u).1 hu y hyb]
    refine Finsupp.mapDomain_of_notMem_range _ _ ?_
    rintro ⟨z, rfl⟩
    exact hyb ((show f z = c₀ from z.property.2).trans_le hb)

omit [Countable ι] in
/-- **Across one critical level the twisted differential is the differential of the coefficients**:
the Barraud–Cornea cocycle lowers the value of `f`, so its entries out of the critical points in
`{f ≤ b}` end in `{f ≤ a}`. -/
private theorem rowFiniteTwistedDifferential_sub_mapRange_mem_supported {a b c₀ : ℝ}
    (hcrit : ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ∈ Icc a b → f y = c₀)
    {u : criticalPoints 𝓘(ℝ, E) f →₀ loopChainAlgebra Y y₀ R}
    (hu : u ∈ Finsupp.supported (loopChainAlgebra Y y₀ R) R
      {x : criticalPoints 𝓘(ℝ, E) f | f x ≤ b}) :
    rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y y₀ R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) R)
          (d := cubicalChainDifferential (MooreLoopSpace Y y₀) R)
          (hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite.m u -
        Finsupp.mapRange.linearMap (cubicalChainDifferential (MooreLoopSpace Y y₀) R) u ∈
      Finsupp.supported (loopChainAlgebra Y y₀ R) R
        {x : criticalPoints 𝓘(ℝ, E) f | f x ≤ a} := by
  rw [rowFiniteTwistedDifferential_apply, add_sub_cancel_left]
  refine (Finsupp.mem_supported' R _).2 fun y hy ↦ ?_
  rw [Finsupp.sum_apply]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have hxb : f x ≤ b := hu hx
  have hay : a < f y := not_le.1 hy
  have hxy : f x ≤ f y := by
    by_contra! hyx
    have hy₀ := hcrit y y.property ⟨hay.le, hyx.le.trans hxb⟩
    have hx₀ := hcrit x x.property ⟨(hay.trans hyx).le, hxb⟩
    exact hyx.ne (hy₀.trans hx₀.symm)
  dsimp only
  rw [smul_apply, TwistingCocycle.toRowFinite_m,
    hX.barraudCorneaCocycle_m_eq_zero_of_le hf hdense hθ hc S hxy, smul_zero]

omit [Countable ι] in
/-- If `D u` lies in the lower critical points, the coefficients of `u` on the level are cycles. -/
private theorem differential_apply_eq_zero {a b c₀ : ℝ} (hac : a < c₀)
    (hcrit : ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ∈ Icc a b → f y = c₀)
    {u : criticalPoints 𝓘(ℝ, E) f →₀ loopChainAlgebra Y y₀ R}
    (hu : u ∈ Finsupp.supported (loopChainAlgebra Y y₀ R) R
      {x : criticalPoints 𝓘(ℝ, E) f | f x ≤ b})
    (hdu : rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y y₀ R)
        (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) R)
        (d := cubicalChainDifferential (MooreLoopSpace Y y₀) R)
        (hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite.m u ∈
      Finsupp.supported (loopChainAlgebra Y y₀ R) R {x : criticalPoints 𝓘(ℝ, E) f | f x ≤ a})
    {x : criticalPoints 𝓘(ℝ, E) f} (hx : f x = c₀) :
    cubicalChainDifferential (MooreLoopSpace Y y₀) R (u x) = 0 := by
  have hd := sub_mem hdu
    (hX.rowFiniteTwistedDifferential_sub_mapRange_mem_supported hf hc hdense hθ hcrit (S := S) hu)
  rw [sub_sub_cancel] at hd
  exact (Finsupp.mapRange_apply (hf := map_zero _)).symm.trans
    ((Finsupp.mem_supported' R _).1 hd x (hac.trans_eq hx.symm).not_ge)

variable (K : Type*) (Γ : CellChainSystem (hX.morseLatourCellComp hc) S)

/-- **The comparison is the action on the chains of the Latour cells**: on the critical points of a
level, read in the chains of the loop space, it pairs a coefficient with the chain of the Latour
cell along `(ω, w) ↦ ω • ev(w)`. -/
private theorem morsePathPullbackComparison_mapDomain {κ : Type*}
    (j : κ → criticalPoints 𝓘(ℝ, E) f) {m : κ → ℕ}
    {e : ∀ i, NormalizedCubicalChain (hX.morseLatourCell c (j i)) R (m i)}
    (he : ∀ i, cubicalChainLof _ R (m i) (e i) = Γ.chain (j i))
    (v : κ →₀ cubicalChainModule (MooreLoopSpace Y y₀) K R) :
    hX.morsePathPullbackComparison h hf hc hdense hθ K Γ (Finsupp.mapDomain j
        (Finsupp.mapRange.linearMap (cubicalChainModuleEquiv _ K R).toLinearMap v)) =
      v.sum fun i a ↦ cubicalChainPairing K K R
        ((leftActMap (MooreLoopSpace Y y₀) (MoorePathPullback θ y₀)).comp
          ((ContinuousMap.id _).prodMap (hX.morsePathPullbackEvaluation h hf hc hdense hθ (j i))))
        a (cubicalChainModuleLof _ K R (m i) (e i)) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw =>
    rw [map_add, Finsupp.mapDomain_add, map_add, hv, hw, Finsupp.sum_add_index'] <;> simp
  | single i a =>
    rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, Finsupp.mapDomain_single,
      morsePathPullbackComparison_single, Finsupp.sum_single_index (by simp)]
    refine (cubicalChainModuleEquiv_smul_eq_cubicalChainPairing _ _).trans ?_
    rw [← cubicalChainPairing_cubicalChainModuleLinearMap_right (K := K)]
    refine congrArg _ ((cubicalChainModuleEquiv _ K R).injective ?_)
    rw [CellChainSystem.cubicalChainModuleEquiv_evaluatedChain, cubicalChainModuleEquiv_linearMap,
      cubicalChainModuleEquiv_lof]
    exact congrArg _ (he i).symm

omit [CompactSpace M] [T2Space M] in
/-- The part over `{f ≤ a}` of the pulled-back path fibration over `{f ≤ b}`. -/
private theorem image_range_sublevelPair_map {a b : ℝ} (hab : a ≤ b) :
    Subtype.val '' range (sublevelPair (f ∘ MoorePathPullback.proj θ y₀) hab).map =
      MoorePathPullback.proj θ y₀ ⁻¹' {y | f y ≤ a} := by
  rw [TopPair.range_ofInclusion_map]
  exact (Subtype.image_preimage_coe _ _).trans
    (inter_eq_right.2 fun z (hz : f _ ≤ a) ↦ hz.trans hab)

/-- **The comparison is a quasi-isomorphism across a critical level** as soon as the action maps of
its Latour cells exhibit the homology of the path fibration across it as a coproduct, and the chains
of these cells represent generators of their homology relative to the part ending in `{f ≤ a}`. -/
private theorem isMorseSublevelQuasiIso_of_isColimit {a b c₀ : ℝ} (hab : a ≤ b) (hac : a < c₀)
    (hcb : c₀ ≤ b) (hcrit : ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ∈ Icc a b → f y = c₀)
    (hb : ∀ x : ↥(criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {c₀}), f x ≤ b)
    {m : ↥(criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {c₀}) → ℕ}
    (hP : ∀ x : ↥(criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {c₀}), ∀ q ≠ m x,
      IsZero (((hX.lowerPair c x a).cubicalChainComplex R).homology q))
    {ν : ∀ x : ↥(criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {c₀}),
      ((hX.lowerPair c x a).cubicalChainComplex R).homology (m x)}
    (hν : ∀ x, Function.Bijective (LinearMap.toSpanSingleton R _ (ν x)))
    {e : ∀ x : ↥(criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {c₀}),
      NormalizedCubicalChain (hX.morseLatourCell c x) R (m x)}
    (he : ∀ x, cubicalChainLof _ R (m x) (e x) = Γ.chain (inclusion inter_subset_left x))
    (heν : ∀ x : ↥(criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {c₀}),
      (hX.lowerPair c x a).IsCubicalRepresentative R (e x) (ν x))
    (hcol : ∀ n, Nonempty (IsColimit (Cofan.mk
      (((sublevelPair (f ∘ MoorePathPullback.proj θ y₀) hab).cubicalChainComplex R).homology n)
      fun x : ↥(criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {c₀}) ↦ HomologicalComplex.homologyMap
        (TopPair.cubicalChainComplexMap R (hX.morseActionPairMap h hf hc hdense hθ
          (inclusion inter_subset_left x) hab (hb x))) n))) :
    hX.IsMorseSublevelQuasiIso h hf hc hdense hθ K Γ a b := by
  refine (hX.isMorseSublevelQuasiIso_iff h hf hc hdense hθ K Γ).2 fun u hu w hw hdu huw ↦ ?_
  let j := inclusion (inter_subset_left (s := criticalPoints 𝓘(ℝ, E) f) (t := f ⁻¹' {c₀}))
  have hj : Function.Injective j := inclusion_injective inter_subset_left
  let A := cubicalChainModuleEquiv (MooreLoopSpace Y y₀) K R
  -- Modulo the lower critical points, `u` is a combination `u₀` of those on the level.
  let u₀ := u.comapDomain j hj.injOn
  have hu₀ : Finsupp.mapDomain j u₀ - u ∈ Finsupp.supported (loopChainAlgebra Y y₀ R) R
      {x : criticalPoints 𝓘(ℝ, E) f | f x ≤ a} :=
    sub_mapDomain_comapDomain_mem_supported (R := R) hcb hcrit hu
  -- The coefficients of `u₀` are cycles, since `D u` vanishes at the critical points of the level.
  have hdu₀ (x) : cubicalChainDifferential (MooreLoopSpace Y y₀) R (u₀ x) = 0 :=
    hX.differential_apply_eq_zero hf hc hdense hθ hac hcrit hu hdu (x := j x) x.property.2
  let y := Finsupp.mapRange.linearMap A.symm.toLinearMap u₀
  have hAy : Finsupp.mapRange.linearMap A.toLinearMap y = u₀ := Finsupp.ext fun x ↦ by simp [y]
  have hdy : Finsupp.mapRange.linearMap (cubicalChainModuleDifferential _ K R) y = 0 :=
    Finsupp.ext fun x ↦ by simp [y, A, ← cubicalChainModuleEquiv_symm_differential, hdu₀]
  have hyw := add_mem (hX.morsePathPullbackComparison_mem_cubicalChainModuleSupportedIn h hf hc
    hdense hθ K Γ hu₀) huw
  rw [map_sub, sub_add_sub_cancel, ← hAy,
    hX.morsePathPullbackComparison_mapDomain h hf hc hdense hθ K Γ _ he y] at hyw
  -- The part of the path fibration over `{f ≤ b}`, relative to the part over `{f ≤ a}`.
  let ι' : C((sublevelPair (f ∘ MoorePathPullback.proj θ y₀) hab).fst, MoorePathPullback θ y₀) :=
    ContinuousMap.subtypeVal {z | (f ∘ MoorePathPullback.proj θ y₀) z ≤ b}
  have hι' : range ι' = MoorePathPullback.proj θ y₀ ⁻¹' {y | f y ≤ b} := Subtype.range_coe
  have hιa := image_range_sublevelPair_map (f := f) (θ := θ) (y₀ := y₀) hab
  obtain ⟨y', w', hw', hy', hyw'⟩ :=
    exists_differential_eq_and_sum_cubicalChainPairing_add_sub_mem K K hP hν heν hcol
      (ι := ι') IsEmbedding.subtypeVal
      (φ := fun x ↦ (leftActMap (MooreLoopSpace Y y₀) (MoorePathPullback θ y₀)).comp
        ((ContinuousMap.id _).prodMap (hX.morsePathPullbackEvaluation h hf hc hdense hθ (j x))))
      (fun x z ↦ (leftActMap_apply _ _ _).trans
        (hX.coe_morseActionPairMap_fst_apply h hf hc hdense hθ (j x) hab (hb x) z).symm)
      (y := y) (w := w) hdy (hι' ▸ hw) (hιa ▸ hyw)
  let u' := Finsupp.mapDomain j (Finsupp.mapRange.linearMap A.toLinearMap y')
  have hu' : u' ∈ Finsupp.supported (loopChainAlgebra Y y₀ R) R
      {x : criticalPoints 𝓘(ℝ, E) f | f x ≤ b} := (Finsupp.mem_supported' R _).2 fun x hx ↦
    Finsupp.mapDomain_of_notMem_range _ _ fun ⟨z, hz⟩ ↦ hx (hz ▸ hb z)
  have hdu' : Finsupp.mapRange.linearMap (cubicalChainDifferential (MooreLoopSpace Y y₀) R) u' =
      Finsupp.mapDomain j u₀ := by
    rw [← hAy, ← hy', Finsupp.mapRange.linearMap_apply, ← Finsupp.mapDomain_mapRange _ _ _ _
      (map_add _)]
    exact congrArg _ (Finsupp.ext fun x ↦ by simp [A, cubicalChainModuleEquiv_differential])
  refine ⟨u', hu', w', hι' ▸ hw', ?_, ?_⟩
  · have := add_mem
      (hX.rowFiniteTwistedDifferential_sub_mapRange_mem_supported hf hc hdense hθ hcrit
        (S := S) hu') hu₀
    rwa [hdu', sub_add_sub_cancel] at this
  · rw [hX.morsePathPullbackComparison_mapDomain h hf hc hdense hθ K Γ j he y', ← hιa]
    exact hyw'

omit [Countable ι] [Fintype (criticalPoints 𝓘(ℝ, E) f)] in
/-- A chain representing a class of the Latour cell relative to its boundary represents the image of
the class relative to the part ending in `{f ≤ a}`. Vanishing and freeness of the homology are
stated for this part read in `M`, and transferred to the end point map. -/
private theorem exists_isCubicalRepresentative_lowerPair {x : M} {a : ℝ} {m : ℕ}
    (hB : MapsTo (𝟙 (TopCat.of (hX.morseLatourCell c x))) (hX.morseLatourCellBoundary c x)
      {w | f w.val.1 ≤ a})
    (hz : ∀ q ≠ m, IsZero (((TopPair.ofSubset (X := TopCat.of (hX.morseLatourCell c x))
      {w | f w.val.1 ≤ a}).cubicalChainComplex R).homology q))
    {ν : ((TopPair.ofSubset (X := TopCat.of (hX.morseLatourCell c x))
      (hX.morseLatourCellBoundary c x)).cubicalChainComplex R).homology m}
    (hν : Function.Bijective (LinearMap.toSpanSingleton R _ ((HomologicalComplex.homologyMap
      (TopPair.cubicalChainComplexMap R (TopPair.ofSubsetMap (𝟙 _) hB)) m).hom ν)))
    {e : NormalizedCubicalChain (hX.morseLatourCell c x) R m}
    (he : (TopPair.ofSubset (X := TopCat.of (hX.morseLatourCell c x))
      (hX.morseLatourCellBoundary c x)).IsCubicalRepresentative R e ν) :
    ∃ μ : ((hX.lowerPair c x a).cubicalChainComplex R).homology m,
      (∀ q ≠ m, IsZero (((hX.lowerPair c x a).cubicalChainComplex R).homology q)) ∧
        Function.Bijective (LinearMap.toSpanSingleton R _ μ) ∧
          (hX.lowerPair c x a).IsCubicalRepresentative R e μ := by
  have hS : {w | f (hX.morseLatourCellEndpoint c x w) ≤ a} =
      {w : hX.morseLatourCell c x | f w.val.1 ≤ a} :=
    Set.ext fun w ↦ by rw [mem_ofPred_eq, morseLatourCellEndpoint_apply, mem_ofPred_eq]
  have hid : (TopPair.Hom.fst (TopPair.ofSubsetMap (𝟙 _) hB)).hom = .id _ :=
    congrArg TopCat.Hom.hom (TopPair.ofSubsetMap_fst _ hB)
  have heν := Eq.subst (motive := fun z ↦ TopPair.IsCubicalRepresentative R _ z _)
    ((congrArg (NormalizedCubicalChain.map R · _ e) hid).trans
      (LinearMap.congr_fun (NormalizedCubicalChain.map_id _ _) e))
    (he.map (TopPair.ofSubsetMap (𝟙 _) hB))
  unfold lowerPair
  rw [hS]
  exact ⟨_, hz, hν, heν⟩

/-- **Fundamental chains of the Latour cells give a quasi-isomorphism at every critical level.** Let
the chains of the cell chain system `Γ` on the Latour cells represent fundamental classes of the
cells relative to their boundaries. Then for every critical point `x` the comparison
`K_m → C_*(θ^*P_{y₀} Y)` is a quasi-isomorphism at the critical level of `x`: the free module over
the loop chains on the critical points of the level maps quasi-isomorphically, by their evaluated
Latour cells, to the relative chains of the pulled-back path fibration across the level. -/
theorem isMorseCriticalLevelQuasiIso_of_isRepresenting
    (hind : ∀ x : criticalPoints 𝓘(ℝ, E) f, ind x = manifoldMorseIndex 𝓘(ℝ, E) f x)
    {ν : ∀ x : criticalPoints 𝓘(ℝ, E) f, ((TopPair.ofSubset
      (X := TopCat.of (hX.morseLatourCell c x))
        (hX.morseLatourCellBoundary c x)).cubicalChainComplex R).homology (ind x).toNat}
    (hν : ∀ x, IsFundamentalClassRel (ν x))
    (hΓ : CellChainSystem.IsRepresenting
      (U := fun x : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseLatourCell c x))
      (fun x : criticalPoints 𝓘(ℝ, E) f ↦ hX.morseLatourCellBoundary c x) Γ ν)
    (x : criticalPoints 𝓘(ℝ, E) f) :
    hX.IsMorseCriticalLevelQuasiIso h hf hc hdense hθ K Γ x := by
  let j := inclusion (inter_subset_left (s := criticalPoints 𝓘(ℝ, E) f) (t := f ⁻¹' {f x}))
  have hfin := hf.finite_criticalPoints
  have : Finite ↥(criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {f x}) := (hfin.inter_of_left _).to_subtype
  -- For small `ε`, the level of `x` is the only critical one in `[f x - ε, f x + ε]`.
  have hgap : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ f x →
      ε < |f y - f x| :=
    (eventually_all_finite hfin).2 fun y _ ↦ eventually_imp_distrib_left.2 fun hy ↦
      nhdsWithin_le_nhds (Iio_mem_nhds (abs_pos.2 (sub_ne_zero.2 hy)))
  have hcell := eventually_all.2 fun y : ↥(criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {f x}) ↦
    eventually_isZero_homology_and_bijective_toSpanSingleton_morseLatourCell (hX := hX) (c := c)
      hf y.property.1 (c₀ := f x) y.property.2 (m := (ind (j y)).toNat) (by simp [hind, j])
  obtain ⟨ε, hgap, hcell, hcol, hε⟩ := (hgap.and (hcell.and
    ((hX.eventually_nonempty_isColimit_cofan_homologyMap_morseActionPairMap h hf hc hdense hθ
      (f x)).and self_mem_nhdsWithin))).exists
  have hε : 0 < ε := hε
  have hcrit : ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ∈ Icc (f x - ε) (f x + ε) → f y = f x :=
    fun y hy hyε ↦ by
      by_contra hne
      exact (hgap y hy hne).not_ge (abs_le.2 ⟨by linarith [hyε.1], by linarith [hyε.2]⟩)
  have hb (y : ↥(criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {f x})) : f y ≤ f x + ε :=
    (show f y = f x from y.property.2).trans_le (by linarith)
  refine (hX.isMorseCriticalLevelQuasiIso_iff h hf hc hdense hθ K Γ).2
    ⟨f x - ε, f x + ε, sub_lt_self _ hε, lt_add_of_pos_right _ hε, hcrit, ?_⟩
  -- The chains of the Latour cells of the level represent generators relative to the lower level.
  choose e he heν using fun y ↦ (isRepresentingChain_iff _ _).1
    ((CellChainSystem.isRepresenting_iff _ _).1 hΓ (j y) (by simp [hind]))
  have hB (y : ↥(criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {f x})) :
      MapsTo (𝟙 (TopCat.of (hX.morseLatourCell c y))) (hX.morseLatourCellBoundary c y)
        {w | f w.val.1 ≤ f x - ε} :=
    forall_mem_morseLatourCellBoundary_apply_fst_le hc (by linarith) hcrit y
  choose μ hz hbij heμ using fun y ↦ hX.exists_isCubicalRepresentative_lowerPair (hB y)
    (hcell y (hB y) R).1 ((hcell y (hB y) R).2 _ (hν (j y))) (heν y)
  exact hX.isMorseSublevelQuasiIso_of_isColimit h hf hc hdense hθ K Γ (by linarith) (by linarith)
    (by linarith) hcrit hb hz hbij he heμ (hcol (by linarith) hb R)

/-- **The path-loop fibration has the homology of a point, on representing chain systems.** Let
`θ : M → Y` be a weak homotopy equivalence, and let the chains of the cell chain system `Γ`
represent fundamental classes of the Latour cells relative to their boundaries. Then the
augmentation `u ↦ ε(g(u))` of the evaluated Latour cells is a quasi-isomorphism from the DG Morse
complex with coefficients in the loop chains onto the ground ring: the hypothesis of
`TauCeti.IsAdaptedPseudoGradient.morseBrownModel`. -/
theorem exists_rowFiniteTwistedDifferential_eq_and_linearCombination_add_eq_of_isRepresenting
    (hind : ∀ x : criticalPoints 𝓘(ℝ, E) f, ind x = manifoldMorseIndex 𝓘(ℝ, E) f x)
    {ν : ∀ x : criticalPoints 𝓘(ℝ, E) f, ((TopPair.ofSubset
      (X := TopCat.of (hX.morseLatourCell c x))
        (hX.morseLatourCellBoundary c x)).cubicalChainComplex R).homology (ind x).toNat}
    (hν : ∀ x, IsFundamentalClassRel (ν x))
    (hΓ : CellChainSystem.IsRepresenting
      (U := fun x : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseLatourCell c x))
      (fun x : criticalPoints 𝓘(ℝ, E) f ↦ hX.morseLatourCellBoundary c x) Γ ν)
    (hθw : θ.IsWeakHomotopyEquivalence)
    (u : criticalPoints 𝓘(ℝ, E) f →₀ loopChainAlgebra Y y₀ R)
    (w : Bimodule (loopChainAugmentation Y y₀ R).toGradedAlgHom.toAlgHom)
    (hu : rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y y₀ R)
      (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) R)
      (d := cubicalChainDifferential (MooreLoopSpace Y y₀) R)
      (hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite.m u = 0)
    (hw : Finsupp.linearCombination (loopChainAlgebra Y y₀ R)
        (pathFromChainAugmentationHom Y y₀ K R ∘
          Γ.evaluatedChain (hX.morseCellEvaluation h hf hc hdense hθ) K) u =
      (loopChainAugmentation Y y₀ R).bimoduleDifferential w) :
    ∃ u' w', rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y y₀ R)
        (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) R)
        (d := cubicalChainDifferential (MooreLoopSpace Y y₀) R)
        (hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite.m u' = u ∧
      Finsupp.linearCombination (loopChainAlgebra Y y₀ R) (pathFromChainAugmentationHom Y y₀ K R ∘
          Γ.evaluatedChain (hX.morseCellEvaluation h hf hc hdense hθ) K) u' +
        (loopChainAugmentation Y y₀ R).bimoduleDifferential w' = w :=
  hX.exists_rowFiniteTwistedDifferential_eq_and_linearCombination_add_eq_of_criticalLevels
    h hf hc hdense hθ K Γ hθw
    (hX.isMorseCriticalLevelQuasiIso_of_isRepresenting h hf hc hdense hθ K Γ hind hν hΓ)
    u w hu hw

end IsAdaptedPseudoGradient

/-! ### The fibration theorem -/

namespace IsAdaptedPseudoGradient

open Topology.RelCWComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type} [Countable ι]
  (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  {Y : Type} [TopologicalSpace Y] [T2Space Y] {θ : C(M, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  {R : Type} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  {ind : criticalPoints 𝓘(ℝ, E) f → ℤ}
  {S : TwistingChainSystem ind (hX.morseBrokenTrajectorySpaceComp hc) R}
  (K : Type*) (Γ : CellChainSystem (hX.morseLatourCellComp hc) S) {W : Set Y} [CWComplex W]

/-- **The fibration theorem for the DG Morse complex** (Barraud–Damian–Humilière–Oancea, Theorem
7.2.1). Let `θ : M → Y` be a weak homotopy equivalence sending the critical points to `y₀`, and let
the chains of the cell chain system `Γ` represent fundamental classes of the Latour cells relative
to their boundaries. Let `W ⊆ Y` be a CW complex containing the path component of `y₀`, with Moore
paths `τ` from `y₀` to the centres of its cells, and `p : Z → Y` a map whose Moore-path replacement
has its end points in `W`. Then the Morse fibration comparison of `p` is a quasi-isomorphism: every
relative cycle `(u, w)`, with `D u = 0` and `Ψ u = ∂ w`, is a relative boundary
`(D u', Ψ u' + ∂ w')`. So the DG Morse complex with coefficients in the DG local system of `p`
computes the homology of the total space. -/
theorem exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq_of_isRepresenting
    (hind : ∀ x : criticalPoints 𝓘(ℝ, E) f, ind x = manifoldMorseIndex 𝓘(ℝ, E) f x)
    {ν : ∀ x : criticalPoints 𝓘(ℝ, E) f, ((TopPair.ofSubset
      (X := TopCat.of (hX.morseLatourCell c x))
        (hX.morseLatourCellBoundary c x)).cubicalChainComplex R).homology (ind x).toNat}
    (hν : ∀ x, IsFundamentalClassRel (ν x))
    (hΓ : CellChainSystem.IsRepresenting
      (U := fun x : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseLatourCell c x))
      (fun x : criticalPoints 𝓘(ℝ, E) f ↦ hX.morseLatourCellBoundary c x) Γ ν)
    (hθw : θ.IsWeakHomotopyEquivalence)
    (τ : ∀ (n : ℕ) (j : cell W n), MoorePathBetween Y y₀ (map n j 0)) (hW : pathComponent y₀ ⊆ W)
    {Z : Type} [TopologicalSpace Z] {p : C(Z, Y)}
    (hpW : range (MooreReplacement.endpoint p) ⊆ W)
    (u : criticalPoints 𝓘(ℝ, E) f →₀
      cubicalChainModule (MooreReplacement.Fiber p y₀) (MooreLoopSpace Y y₀) R)
    (w : cubicalChainModule (MooreReplacement p) K R)
    (hu : (hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite.coefficientDifferential
      (cubicalChainModule_isDGRightModule (MooreReplacement.Fiber p y₀)
        (MooreLoopSpace Y y₀) R) u = 0)
    (hw : hX.morseFibrationComparison h hf hc hdense hθ K Γ p u =
      cubicalChainModuleDifferential (MooreReplacement p) K R w) :
    ∃ u' w', (hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite.coefficientDifferential
        (cubicalChainModule_isDGRightModule (MooreReplacement.Fiber p y₀)
          (MooreLoopSpace Y y₀) R) u' = u ∧
      hX.morseFibrationComparison h hf hc hdense hθ K Γ p u' +
        cubicalChainModuleDifferential (MooreReplacement p) K R w' = w :=
  hX.exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq_of_criticalLevels
    h hf hc hdense hθ K Γ hθw
    (hX.isMorseCriticalLevelQuasiIso_of_isRepresenting h hf hc hdense hθ K Γ hind hν hΓ)
    τ hW hpW u w hu hw

include h in
/-- **The fibration theorem for the DG Morse complex, for a twisting chain system representing
cell-oriented fundamental classes** (Barraud–Damian–Humilière–Oancea, Theorem 7.2.1). Let
`θ : M → Y` be a weak homotopy equivalence sending the critical points to `y₀`, and `S` a twisting
chain system representing cell-oriented fundamental classes of the trajectory spaces: it represents
fundamental classes of them, and some cell chain system over `S` represents fundamental classes of
the Latour cells. Such an `S` exists over every commutative ring by
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_representsCellOrientedFundamentalClasses`. Then
some cell chain system `Γ` over `S` on the Latour cells makes the Morse fibration comparison a
quasi-isomorphism for every map `p : Z → Y` whose Moore-path replacement has its end points in a CW
complex `W ⊆ Y` containing the path component of `y₀`: every relative cycle `(u, w)`, with `D u = 0`
and `Ψ u = ∂ w`, is a relative boundary `(D u', Ψ u' + ∂ w')`. -/
theorem IsMorseSmale.exists_cellChainSystem_forall_exists_coefficientDifferential_eq
    {k : Type} [CommRing k]
    {S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
      (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) k}
    (hS : hX.RepresentsCellOrientedFundamentalClasses hc S)
    (hθw : θ.IsWeakHomotopyEquivalence) :
    ∃ Γ : CellChainSystem (hX.morseLatourCellComp hc) S,
      ∀ (K : Type*) {W : Set Y} [CWComplex W]
        (_ : ∀ (n : ℕ) (j : cell W n), MoorePathBetween Y y₀ (map n j 0)),
        pathComponent y₀ ⊆ W → ∀ {Z : Type} [TopologicalSpace Z] {p : C(Z, Y)},
        range (MooreReplacement.endpoint p) ⊆ W →
        ∀ (u : criticalPoints 𝓘(ℝ, E) f →₀
            cubicalChainModule (MooreReplacement.Fiber p y₀) (MooreLoopSpace Y y₀) k)
          (w : cubicalChainModule (MooreReplacement p) K k),
        (hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite.coefficientDifferential
          (cubicalChainModule_isDGRightModule (MooreReplacement.Fiber p y₀)
            (MooreLoopSpace Y y₀) k) u = 0 →
        hX.morseFibrationComparison h hf hc hdense hθ K Γ p u =
          cubicalChainModuleDifferential (MooreReplacement p) K k w →
        ∃ u' w', (hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite.coefficientDifferential
            (cubicalChainModule_isDGRightModule (MooreReplacement.Fiber p y₀)
              (MooreLoopSpace Y y₀) k) u' = u ∧
          hX.morseFibrationComparison h hf hc hdense hθ K Γ p u' +
            cubicalChainModuleDifferential (MooreReplacement p) K k w' = w := by
  obtain ⟨-, ν, hν, Γ, hΓ⟩ := (hX.representsCellOrientedFundamentalClasses_iff hc).1 hS
  exact ⟨Γ, fun K _ _ τ hW _ _ _ hpW u w hu hw ↦
    hX.exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq_of_isRepresenting h hf
      hc hdense hθ K Γ (fun _ ↦ rfl) hν hΓ hθw τ hW hpW u w hu hw⟩

end IsAdaptedPseudoGradient

end TauCeti
