/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.RepresentingChainSystem
public import TauCeti.Geometry.Manifold.Morse.DG.CriticalLevel.Basic
public import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Homology
public import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Representing
import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Relative.RankOne
import TauCeti.Geometry.Manifold.Morse.CriticalPoints.Band
import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.CriticalLevel

/-!
# The fibration theorem for the DG Morse complex

Let `f` be a Morse function on a compact boundaryless manifold `M` with a Morse–Smale adapted
pseudo-gradient, and `θ : M → Y` a map sending every critical point of `f` to one point `y₀`. Let
`Γ` be a cell chain system on the Latour cells `Ū(x)`, the compactified unstable manifolds, whose
chains represent the fundamental classes of the pairs `(Ū(x), ∂Ū(x))`. This file proves the
**fibration theorem** of Barraud, Damian, Humilière and Oancea (their Theorem 7.2.1): when `θ` is a
weak homotopy equivalence, the DG Morse complex with coefficients in the DG local system of a map
`p : Z → Y` computes the homology of the total space `Z`. It is stated for the Moore-path
replacement of `p`, whose end points have to lie in a CW complex containing the path component of
`y₀`.

`TauCeti.Geometry.Manifold.Morse.DG.CriticalLevel.Basic` reduces the theorem to a condition at each
critical level of `f` (`TauCeti.IsAdaptedPseudoGradient.IsMorseCriticalLevelQuasiIso`): the free
module over the loop chains `C_*(Ω_{y₀} Y)` on the critical points of the level should map
quasi-isomorphically, by the evaluated chains of their Latour cells, to the chains of the
pulled-back path fibration `θ^*P_{y₀} Y` across the level. This file proves that condition.

## Outline of the proof

Let `a` be a critical value, `ε > 0` small, and `x` a critical point of index `m` on the level `a`.

* **The homology splits over the Latour cells.** The homology of `θ^*P_{y₀} Y` over
  `({f ≤ a + ε}, {f ≤ a - ε})` is the coproduct of that of its pullbacks to the Latour cells of the
  level, relative to their parts ending in `{f ≤ a - ε}`
  (`exists_nonempty_isColimit_cofan_singularHomologyMap_morseLatourCellPullbackPairMap`, in the
  namespace `TauCeti.IsAdaptedPseudoGradient`).
* **Each cell has rank one.** Relative to its part ending in `{f ≤ a - ε}`, the Latour cell of `x`
  has homology only in degree `m`, where it is free on the image of the fundamental class
  (`TauCeti.IsAdaptedPseudoGradient.eventually_isZero_and_bijective_homologyMap`).
* **Each pullback is trivial.** The evaluation of the cell in `θ^*P_{y₀} Y` is a lift of its end
  point map, so translating it by loops trivializes the pullback up to fibre homotopy
  (`TauCeti.MoorePathPullback.liftFiberHomotopyEquiv`).

So the relative chains across the level are freely generated over the loop chains by the evaluated
chains of the cells
(`TauCeti.exists_mapRange_eq_and_linearCombination_add_differential_sub_mem_of_isColimit`). The
twisted differential of the DG Morse complex has no entry between critical points of one level, so
across the level it is the differential of the coefficients.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`, for a cell chain system representing the
fundamental classes of the Latour cells:

* `isMorseCriticalLevelQuasiIso_of_isRepresenting`: the comparison with the pulled-back path
  fibration is a quasi-isomorphism at every critical level. Here `θ` need not be a weak homotopy
  equivalence.
* `exists_rowFiniteTwistedDifferential_eq_and_linearCombination_add_eq_of_isRepresenting`: for a
  weak homotopy equivalence `θ`, the path-loop fibration has the homology of a point.
* `exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq_of_isRepresenting`: the
  fibration theorem.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Theorem 7.2.1.
* F. Latour, *Existence de 1-formes fermées non singulières dans une classe de cohomologie de de
  Rham*, Publ. Math. IHÉS **80** (1994), §2 (compactified unstable manifolds).
* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
-/

public section

noncomputable section

open CategoryTheory Limits Set Topology
open scoped ContDiff Manifold

universe u

namespace TauCeti

namespace IsAdaptedPseudoGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type u} [Countable ι]
  (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  {Y : Type u} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  {R : Type u} [CommRing R]

/-! ### One level -/

/-- The pulled-back path fibration, as a morphism of topological spaces. -/
private abbrev pathProj (θ : C(M, Y)) (y₀ : Y) :
    TopCat.of (MoorePathPullback θ y₀) ⟶ TopCat.of M :=
  TopCat.ofHom (MoorePathPullback.proj θ y₀)

/-- A critical point on the level `a`, as a critical point. -/
private abbrev ofLevel {a : ℝ} (x : ↥(criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {a})) :
    criticalPoints 𝓘(ℝ, E) f := ⟨x, x.property.1⟩

variable [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  {S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R}
  (K : Type*) (Γ : CellChainSystem (U := fun x : criticalPoints 𝓘(ℝ, E) f ↦
    TopCat.of (hX.morseLatourCell c x)) (hX.morseLatourCellComp hc) S)
  {ν : ∀ x : criticalPoints 𝓘(ℝ, E) f,
    ((TopPair.ofSubset (X := TopCat.of (hX.morseLatourCell c x))
      (hX.morseLatourCellBoundary c x)).cubicalChainComplex R).homology
        (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ).toNat}

omit [Fintype (criticalPoints 𝓘(ℝ, E) f)] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M] [ChartedSpace E M] [NormedSpace ℝ E] [NormedAddCommGroup E] in
/-- In `θ^*P_{y₀} Y`, the subspace of a pair of sublevels of `f ∘ proj` is the part over the lower
sublevel of `f`. -/
private theorem image_range_sublevelPair_map {a b : ℝ} (hab : a ≤ b) :
    ContinuousMap.subtypeVal {z | (f ∘ pathProj θ y₀) z ≤ b} ''
        range (sublevelPair (f ∘ pathProj θ y₀) hab).map =
      MoorePathPullback.proj θ y₀ ⁻¹' {z | f z ≤ a} := by
  rw [TopPair.range_ofInclusion_map]
  exact Subtype.image_preimage_coe _ _ |>.trans
    (inter_eq_right.2 fun z (hz : f _ ≤ a) ↦ hz.trans hab)

/-- **The evaluated chain of a Latour cell, modulo a larger subspace.** If `Γ` represents the
classes `ν`, and the boundary of the Latour cell of `x` lies in `L`, then the evaluated chain of the
cell in `θ^*P_{y₀} Y` is the push-forward of a chain representing the image of `ν x` modulo `L`. -/
private theorem exists_isCubicalRepresentative_and_evaluatedChain_eq
    (hΓ : CellChainSystem.IsRepresenting
      (U := fun x : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseLatourCell c x))
      (fun x ↦ hX.morseLatourCellBoundary c x) Γ ν) (x : criticalPoints 𝓘(ℝ, E) f)
    {L : Set (hX.morseLatourCell c x)}
    (hL : MapsTo (𝟙 (TopCat.of (hX.morseLatourCell c x))) (hX.morseLatourCellBoundary c x) L) :
    ∃ w, (TopPair.ofSubset (X := TopCat.of (hX.morseLatourCell c x)) L).IsCubicalRepresentative R w
        ((HomologicalComplex.homologyMap (TopPair.cubicalChainComplexMap R
          (TopPair.ofSubsetMap (𝟙 (TopCat.of (hX.morseLatourCell c x))) hL)) _).hom (ν x)) ∧
      Γ.evaluatedChain (hX.morsePathPullbackEvaluation h hf hc hdense hθ) K x =
        cubicalChainModuleLof (MoorePathPullback θ y₀) K R _
          (NormalizedCubicalChain.map R (hX.morsePathPullbackEvaluation h hf hc hdense hθ x) _
            w) := by
  have hrep := ((Γ.isRepresenting_iff ν).1 hΓ x (Int.natCast_nonneg _)).map (𝟙 _) hL
  simp only [TopCat.hom_id, cubicalChainSumMap_id, LinearMap.id_apply] at hrep
  obtain ⟨w, hwΓ, hw⟩ := (isRepresentingChain_iff _ _).1 hrep
  refine ⟨w, hw, (cubicalChainModuleEquiv _ K R).injective ?_⟩
  rw [CellChainSystem.cubicalChainModuleEquiv_evaluatedChain, ← hwΓ, cubicalChainSumMap_lof,
    cubicalChainModuleEquiv_lof]

/-- **The comparison across one level.** Suppose that, modulo the part ending in `{f ≤ a - ε}`, the
homology of the Latour cell of each critical point on the level `a` is free of rank one on the image
of `ν`, and that the homology of `θ^*P_{y₀} Y` across the level is the coproduct of that of its
pullbacks to these cells. Then the free module over the loop chains on the critical points of the
level maps quasi-isomorphically to the relative chains: a relative cycle `(x, y)` is a relative
boundary. -/
private theorem exists_of_level {a ε : ℝ} (hε : 0 < ε)
    (hcolim : ∀ n, Nonempty (IsColimit (Cofan.mk
      ((sublevelPair (f ∘ pathProj θ y₀) (a := a - ε) (b := a + ε) (by linarith)).singularHomology
        (ModuleCat.of R R) n)
      fun x : ↥(criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {a}) ↦
        TopPair.singularHomologyMap (hX.morseLatourCellPullbackPairMap c (pathProj θ y₀) (x := x)
          (a := a - ε) (b := a + ε) (by linarith) (by rw [x.property.2]; linarith))
          (ModuleCat.of R R) n)))
    (hcell : ∀ x : ↥(criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {a}),
      ∃ hB : MapsTo (𝟙 (TopCat.of (hX.morseLatourCell c x))) (hX.morseLatourCellBoundary c x)
          {w | f (hX.morseLatourCellEndpoint c x w) ≤ a - ε},
        (∀ i ≠ (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ).toNat, IsZero
          (((TopPair.ofSubset (X := TopCat.of (hX.morseLatourCell c x)) {w |
            f (hX.morseLatourCellEndpoint c x w) ≤ a - ε}).cubicalChainComplex R).homology i)) ∧
        Function.Bijective (LinearMap.toSpanSingleton R _
          ((HomologicalComplex.homologyMap (TopPair.cubicalChainComplexMap R
            (TopPair.ofSubsetMap (𝟙 (TopCat.of (hX.morseLatourCell c x))) hB)) _).hom
              (ν (ofLevel x)))))
    (hΓ : CellChainSystem.IsRepresenting
      (U := fun x : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseLatourCell c x))
      (fun x ↦ hX.morseLatourCellBoundary c x) Γ ν)
    {x : ↥(criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {a}) →₀ loopChainAlgebra Y y₀ R}
    {y : cubicalChainModule (MoorePathPullback θ y₀) K R}
    (hx : Finsupp.mapRange.linearMap (cubicalChainDifferential (MooreLoopSpace Y y₀) R) x = 0)
    (hy : y ∈ cubicalChainModuleSupportedIn K R (MoorePathPullback.proj θ y₀ ⁻¹' {z | f z ≤ a + ε}))
    (hxy : Finsupp.linearCombination (loopChainAlgebra Y y₀ R)
        (Γ.evaluatedChain (hX.morsePathPullbackEvaluation h hf hc hdense hθ) K ∘ ofLevel) x -
          cubicalChainModuleDifferential (MoorePathPullback θ y₀) K R y ∈
      cubicalChainModuleSupportedIn K R (MoorePathPullback.proj θ y₀ ⁻¹' {z | f z ≤ a - ε})) :
    ∃ x' : ↥(criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {a}) →₀ loopChainAlgebra Y y₀ R,
      ∃ y' ∈ cubicalChainModuleSupportedIn K R
          (MoorePathPullback.proj θ y₀ ⁻¹' {z | f z ≤ a + ε}),
        Finsupp.mapRange.linearMap (cubicalChainDifferential (MooreLoopSpace Y y₀) R) x' = x ∧
        Finsupp.linearCombination (loopChainAlgebra Y y₀ R)
            (Γ.evaluatedChain (hX.morsePathPullbackEvaluation h hf hc hdense hθ) K ∘ ofLevel) x' +
          cubicalChainModuleDifferential (MoorePathPullback θ y₀) K R y' - y ∈
            cubicalChainModuleSupportedIn K R
              (MoorePathPullback.proj θ y₀ ⁻¹' {z | f z ≤ a - ε}) := by
  have hab : a - ε ≤ a + ε := by linarith
  have hlt (x : ↥(criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {a})) : f x ≤ a + ε := by
    rw [x.property.2]; linarith
  choose hB hS hμ using hcell
  choose w hw hwΓ using fun x : ↥(criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {a}) ↦
    hX.exists_isCubicalRepresentative_and_evaluatedChain_eq h hf hc hdense hθ K Γ hΓ (ofLevel x)
      (hB x)
  have hZ : range (ContinuousMap.subtypeVal {z | (f ∘ pathProj θ y₀) z ≤ a + ε}) =
      MoorePathPullback.proj θ y₀ ⁻¹' {z | f z ≤ a + ε} := Subtype.range_coe
  have hA := image_range_sublevelPair_map (f := f) (θ := θ) (y₀ := y₀) hab
  have hsmul (b : ℝ) (g : MooreLoopSpace Y y₀) (z : MoorePathPullback θ y₀)
      (hz : z ∈ MoorePathPullback.proj θ y₀ ⁻¹' {z | f z ≤ b}) :
      g • z ∈ MoorePathPullback.proj θ y₀ ⁻¹' {z | f z ≤ b} := by
    simpa [MoorePathPullback.proj_apply, MoorePathPullback.smul_eq_leftAct] using hz
  replace hwΓ := funext hwΓ
  rw [← Function.comp_def] at hwΓ
  rw [hwΓ] at hxy ⊢
  rw [← hZ] at hy ⊢
  rw [← hA] at hxy ⊢
  -- The pullback to the Latour cell of `x` is trivialized by the paths along which it is evaluated.
  exact exists_mapRange_eq_and_linearCombination_add_differential_sub_mem_of_isColimit
    (fun x : ↥(criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {a}) ↦
      MoorePathPullback.liftFiberHomotopyEquiv (hX.morseLatourCellEndpoint c x).hom
      (hX.morsePathPullbackEvaluation h hf hc hdense hθ (ofLevel x)) fun v ↦ by
        rw [point_morsePathPullbackEvaluation]
        exact (hX.morseLatourCellEndpoint_apply c x v).symm) hS hμ hw
    (Z := sublevelPair (f ∘ pathProj θ y₀) hab)
    (F := fun x : ↥(criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {a}) ↦
      hX.morseLatourCellPullbackPairMap c (pathProj θ y₀) (x := x) hab (hlt x))
    (fun n ↦ ⟨TopPair.isColimitCofanCubicalHomologyOfSingularHomology R (hcolim n).some⟩)
    (ι := ContinuousMap.subtypeVal {z | (f ∘ pathProj θ y₀) z ≤ a + ε}) IsEmbedding.subtypeVal
    (fun x v g ↦
      (hX.coe_morseLatourCellPullbackPairMap_fst_apply c (pathProj θ y₀) hab (hlt x) _).trans
        (congrArg Prod.snd (MoorePathPullback.coe_liftFiberHomotopyEquiv_toFun_apply _ _ _ (v, g))))
    (hZ ▸ hsmul _) (hA ▸ hsmul _) hx hy hxy

omit [Countable ι] in
/-- **The twisted differential on the top level.** On a combination `u` of critical points with
values at most `f p`, the coefficient of the twisted differential at `p` is the differential of the
coefficient of `u`: the cocycle has no entry between two critical points unless the value of `f`
strictly drops. -/
private theorem rowFiniteTwistedDifferential_apply_of_forall_le
    (u : criticalPoints 𝓘(ℝ, E) f →₀ loopChainAlgebra Y y₀ R) (p : criticalPoints 𝓘(ℝ, E) f)
    (hu : ∀ q ∈ u.support, f q ≤ f p) :
    rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y y₀ R)
        (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) R)
        (d := cubicalChainDifferential (MooreLoopSpace Y y₀) R)
        (hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite.m u p =
      cubicalChainDifferential (MooreLoopSpace Y y₀) R (u p) := by
  rw [rowFiniteTwistedDifferential_apply, add_apply, Finsupp.mapRange.linearMap_apply,
    Finsupp.mapRange_apply, add_eq_left, Finsupp.sum_apply]
  refine Finset.sum_eq_zero fun q hq ↦ ?_
  dsimp only
  rw [smul_apply, TwistingCocycle.toRowFinite_m,
    hX.barraudCorneaCocycle_m_eq_zero_of_le hf hdense hθ hc S (hu q hq), smul_zero]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  [Fintype (criticalPoints 𝓘(ℝ, E) f)] in
/-- Critical points on one level are distinct as critical points. -/
private theorem ofLevel_injective {a : ℝ} :
    Function.Injective (ofLevel (E := E) (f := f) (a := a)) := fun _ _ hpq ↦
  Subtype.ext (congrArg (fun z : criticalPoints 𝓘(ℝ, E) f ↦ (z : M)) hpq)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  [Fintype (criticalPoints 𝓘(ℝ, E) f)] in
/-- A combination of critical points on the level `a` has no coefficient off this level. -/
private theorem mapDomain_ofLevel_apply_of_ne {a : ℝ}
    (z : ↥(criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {a}) →₀ loopChainAlgebra Y y₀ R)
    {q : criticalPoints 𝓘(ℝ, E) f} (hq : f q ≠ a) : z.mapDomain ofLevel q = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ fun ⟨p, hp⟩ ↦ hq (hp ▸ p.property.2)

omit [Countable ι] in
/-- On combinations `z` of critical points on the level `a`, the twisted differential is the
differential of the coefficients, at the critical points on or above this level. -/
private theorem rowFiniteTwistedDifferential_mapDomain_ofLevel_apply {a : ℝ}
    (z : ↥(criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {a}) →₀ loopChainAlgebra Y y₀ R)
    {q : criticalPoints 𝓘(ℝ, E) f} (hq : a ≤ f q) :
    rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y y₀ R)
        (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) R)
        (d := cubicalChainDifferential (MooreLoopSpace Y y₀) R)
        (hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite.m (z.mapDomain ofLevel) q =
      (Finsupp.mapRange.linearMap (cubicalChainDifferential (MooreLoopSpace Y y₀) R) z).mapDomain
        ofLevel q := by
  rw [hX.rowFiniteTwistedDifferential_apply_of_forall_le hf hc hdense hθ _ q fun p hp ↦ ?_]
  · by_cases hqa : f q = a
    · obtain ⟨p, rfl⟩ : ∃ p, ofLevel (a := a) p = q := ⟨⟨q, q.property, hqa⟩, rfl⟩
      rw [Finsupp.mapDomain_apply_of_injective ofLevel_injective,
        Finsupp.mapDomain_apply_of_injective ofLevel_injective, Finsupp.mapRange.linearMap_apply,
        Finsupp.mapRange_apply]
    · rw [mapDomain_ofLevel_apply_of_ne _ hqa, mapDomain_ofLevel_apply_of_ne _ hqa, map_zero]
  · by_contra hpq
    exact Finsupp.mem_support_iff.1 hp
      (mapDomain_ofLevel_apply_of_ne z fun hpa ↦ hpq (hpa.trans_le hq))

/-- **From one level to a band.** If the only critical value between `a - ε` and `a + ε` is `a`, the
comparison is a quasi-isomorphism between these levels as soon as the relative cycles whose first
component lives on the level `a` are relative boundaries: across the band the twisted differential
is the differential of the coefficients. -/
private theorem isMorseSublevelQuasiIso_of_level {a ε : ℝ} (hε : 0 < ε)
    (hband : ∀ p : criticalPoints 𝓘(ℝ, E) f, ¬ f p ≤ a - ε → f p ≤ a + ε → f p = a)
    (H : ∀ (x : ↥(criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {a}) →₀ loopChainAlgebra Y y₀ R),
      ∀ y ∈ cubicalChainModuleSupportedIn K R
        (MoorePathPullback.proj θ y₀ ⁻¹' {z | f z ≤ a + ε}),
      Finsupp.mapRange.linearMap (cubicalChainDifferential (MooreLoopSpace Y y₀) R) x = 0 →
      hX.morsePathPullbackComparison h hf hc hdense hθ K Γ (x.mapDomain ofLevel) -
          cubicalChainModuleDifferential (MoorePathPullback θ y₀) K R y ∈
        cubicalChainModuleSupportedIn K R (MoorePathPullback.proj θ y₀ ⁻¹' {z | f z ≤ a - ε}) →
      ∃ x' : ↥(criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {a}) →₀ loopChainAlgebra Y y₀ R,
        ∃ y' ∈ cubicalChainModuleSupportedIn K R
            (MoorePathPullback.proj θ y₀ ⁻¹' {z | f z ≤ a + ε}),
          Finsupp.mapRange.linearMap (cubicalChainDifferential (MooreLoopSpace Y y₀) R) x' = x ∧
          hX.morsePathPullbackComparison h hf hc hdense hθ K Γ (x'.mapDomain ofLevel) +
            cubicalChainModuleDifferential (MoorePathPullback θ y₀) K R y' - y ∈
              cubicalChainModuleSupportedIn K R
                (MoorePathPullback.proj θ y₀ ⁻¹' {z | f z ≤ a - ε})) :
    hX.IsMorseSublevelQuasiIso h hf hc hdense hθ K Γ (a - ε) (a + ε) := by
  refine (hX.isMorseSublevelQuasiIso_iff h hf hc hdense hθ K Γ).2 fun u hu w hw hdu huw ↦ ?_
  -- The part `v` of `u` on the level agrees with `u` off the lower sublevel.
  let v := u.comapDomain ofLevel (ofLevel_injective (a := a)).injOn
  have hvu (q : criticalPoints 𝓘(ℝ, E) f) (hq : ¬ f q ≤ a - ε) : v.mapDomain ofLevel q = u q := by
    by_cases hqa : f q = a
    · obtain ⟨p, rfl⟩ : ∃ p, ofLevel (a := a) p = q := ⟨⟨q, q.property, hqa⟩, rfl⟩
      rw [Finsupp.mapDomain_apply_of_injective ofLevel_injective, Finsupp.comapDomain_apply]
    · rw [mapDomain_ofLevel_apply_of_ne _ hqa]
      exact (Finsupp.notMem_support_iff.1 fun hqu ↦ hqa (hband q hq (hu hqu))).symm
  -- It is a cycle for the untwisted differential.
  have hdv :
      Finsupp.mapRange.linearMap (cubicalChainDifferential (MooreLoopSpace Y y₀) R) v = 0 := by
    ext1 p
    have hp : f (ofLevel p) = a := p.property.2
    rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply, Finsupp.comapDomain_apply,
      ← hX.rowFiniteTwistedDifferential_apply_of_forall_le hf hc hdense hθ (S := S) u (ofLevel p)
        fun q hq ↦ ?_]
    · refine Finsupp.notMem_support_iff.1 fun hpu ↦ ?_
      have : f (ofLevel p) ≤ a - ε := hdu hpu
      linarith
    · by_cases hq' : f q ≤ a - ε
      · linarith
      · exact ((hband q hq' (hu hq)).trans hp.symm).le
  have hvw := sub_mem huw
    (hX.morsePathPullbackComparison_mem_cubicalChainModuleSupportedIn h hf hc hdense hθ K Γ
      (b := a - ε) (u := u - v.mapDomain ofLevel) fun q hq ↦ by
        by_contra hq'
        exact Finsupp.mem_support_iff.1 hq (by rw [sub_apply, hvu q hq', sub_self]))
  rw [map_sub, sub_sub, add_comm, ← sub_sub, sub_sub_cancel] at hvw
  -- So `(v, w)` is a relative cycle across the level, and hence a relative boundary.
  obtain ⟨v', w', hw', hv', hvw'⟩ := H v w hw hdv hvw
  refine ⟨v'.mapDomain ofLevel, fun q hq ↦ ?_, w', hw', fun q hq ↦ ?_, hvw'⟩
  · by_contra hq'
    exact Finsupp.mem_support_iff.1 hq
      (mapDomain_ofLevel_apply_of_ne v' fun hqa ↦ hq' (by rw [mem_ofPred_eq, hqa]; linarith))
  · by_contra hq'
    refine Finsupp.mem_support_iff.1 hq ?_
    by_cases hqa : a ≤ f q
    · rw [sub_apply, hX.rowFiniteTwistedDifferential_mapDomain_ofLevel_apply hf hc hdense hθ v' hqa,
        hv', hvu q hq', sub_self]
    · exact absurd (hband q hq' (by linarith)).ge hqa

/-- **The comparison of the Latour cells is a quasi-isomorphism at every critical level.** Let the
cell chain system `Γ` represent the fundamental classes of the Latour cells `Ū(x)` relative to their
boundaries. Then, at the critical level of every critical point, the free module over the loop
chains on the critical points of the level maps quasi-isomorphically, by the evaluated chains of
their Latour cells, to the relative chains of the pulled-back path fibration `θ^*P_{y₀} Y` across
the level. The map `θ` is only required to send the critical points to `y₀`. -/
theorem isMorseCriticalLevelQuasiIso_of_isRepresenting (hν : ∀ x, IsFundamentalClassRel (ν x))
    (hΓ : CellChainSystem.IsRepresenting
      (U := fun x : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseLatourCell c x))
      (fun x ↦ hX.morseLatourCellBoundary c x) Γ ν) (x : criticalPoints 𝓘(ℝ, E) f) :
    hX.IsMorseCriticalLevelQuasiIso h hf hc hdense hθ K Γ x := by
  obtain ⟨ε₀, hε₀, hcolim⟩ :=
    hX.exists_nonempty_isColimit_cofan_singularHomologyMap_morseLatourCellPullbackPairMap c hf hc
      (f x)
  -- Choose `ε` small for every Latour cell, for the coproduct decomposition, and isolating `f x`.
  have hcell := Filter.eventually_all.2 fun p : criticalPoints 𝓘(ℝ, E) f ↦
    hX.eventually_isZero_and_bijective_homologyMap hf hc p (Int.toNat_natCast _).symm
  have hcont := hf.contMDiff.continuous
  have hgap := hcont.continuousOn.eventually_criticalPoints_inter_preimage_Icc_subset
    (c := f x) one_pos (isClosed_Icc.preimage hcont).isCompact
    ((hf.finite_criticalPoints.inter_of_left _).image f)
  obtain ⟨ε, hcell, ⟨hε, -, -, hgap⟩, hεε₀⟩ :=
    (hcell.and (hgap.and (nhdsWithin_le_nhds (Iic_mem_nhds hε₀)))).exists
  refine (hX.isMorseCriticalLevelQuasiIso_iff h hf hc hdense hθ K Γ).2 ⟨f x - ε, f x + ε,
    by linarith, by linarith, fun y hy hyI ↦ hgap ⟨hy, hyI⟩, ?_⟩
  refine hX.isMorseSublevelQuasiIso_of_level h hf hc hdense hθ K Γ hε
    (fun p h₁ h₂ ↦ hgap ⟨p.property, (not_le.1 h₁).le, h₂⟩) fun x' y hy hx' hxy ↦ ?_
  simp only [morsePathPullbackComparison_eq_linearCombination,
    Finsupp.linearCombination_mapDomain] at hxy ⊢
  refine hX.exists_of_level h hf hc hdense hθ K Γ hε
    (hcolim ε hε hεε₀ _ (MoorePathPullback.isHurewiczFibration_proj.{0} θ y₀).mem_serreFibrations R)
    (fun p ↦ ?_) hΓ hx' hy hxy
  obtain ⟨hB, hk⟩ := hcell (ofLevel p)
  have hp : f p = f x := p.property.2
  rw [show {w | f (hX.morseLatourCellEndpoint c p w) ≤ f x - ε} = {w | f w.val.1 ≤ f p - ε} by
    ext w
    rw [mem_ofPred_eq, mem_ofPred_eq, morseLatourCellEndpoint_apply]
    exact iff_of_eq (congrArg (f w.val.1 ≤ · - ε) hp.symm)]
  exact ⟨hB, (hk R).1, (hk R).2 _ (hν _)⟩

/-! ### The fibration theorem -/

/-- **The path-loop fibration has the homology of a point.** Let `θ : M → Y` be a weak homotopy
equivalence sending the critical points to `y₀`, for instance the quotient of `M` by a contractible
subcomplex containing them, and let the cell chain system `Γ` represent the fundamental classes of
the Latour cells relative to their boundaries. Then the augmentation `u ↦ ε(g(u))` of the evaluated
Latour cells is a quasi-isomorphism from the DG Morse complex with coefficients in the loop chains
onto the ground ring: the hypothesis of `TauCeti.IsAdaptedPseudoGradient.morseBrownModel`. -/
theorem exists_rowFiniteTwistedDifferential_eq_and_linearCombination_add_eq_of_isRepresenting
    (hθw : θ.IsWeakHomotopyEquivalence) (hν : ∀ x, IsFundamentalClassRel (ν x))
    (hΓ : CellChainSystem.IsRepresenting
      (U := fun x : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseLatourCell c x))
      (fun x ↦ hX.morseLatourCellBoundary c x) Γ ν)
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
    (hX.isMorseCriticalLevelQuasiIso_of_isRepresenting h hf hc hdense hθ K Γ hν hΓ) u w hu hw

end IsAdaptedPseudoGradient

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
  {S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R}
  (K : Type*) (Γ : CellChainSystem (U := fun x : criticalPoints 𝓘(ℝ, E) f ↦
    TopCat.of (hX.morseLatourCell c x)) (hX.morseLatourCellComp hc) S)
  {ν : ∀ x : criticalPoints 𝓘(ℝ, E) f,
    ((TopPair.ofSubset (X := TopCat.of (hX.morseLatourCell c x))
      (hX.morseLatourCellBoundary c x)).cubicalChainComplex R).homology
        (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ).toNat}
  {W : Set Y} [CWComplex W]

/-- **The fibration theorem for the DG Morse complex** (Barraud, Damian, Humilière and Oancea,
Theorem 7.2.1). Let `θ : M → Y` be a weak homotopy equivalence sending the critical points of `f` to
`y₀`, and let the cell chain system `Γ` represent the fundamental classes of the Latour cells
relative to their boundaries. Let `W ⊆ Y` be a CW complex containing the path component of `y₀`,
with Moore paths `τ` from `y₀` to the centres of its cells, and `p : Z → Y` a map whose Moore-path
replacement has its end points in `W`. Then the Morse fibration comparison of `p` is a
quasi-isomorphism: every relative cycle `(u, w)`, with `D u = 0` and `Ψ u = ∂ w`, is a relative
boundary `(D u', Ψ u' + ∂ w')`. So the DG Morse complex with coefficients in the DG local system of
`p` computes the homology of the total space. -/
theorem exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq_of_isRepresenting
    (hθw : θ.IsWeakHomotopyEquivalence) (hν : ∀ x, IsFundamentalClassRel (ν x))
    (hΓ : CellChainSystem.IsRepresenting
      (U := fun x : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseLatourCell c x))
      (fun x ↦ hX.morseLatourCellBoundary c x) Γ ν)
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
    (hX.isMorseCriticalLevelQuasiIso_of_isRepresenting h hf hc hdense hθ K Γ hν hΓ)
    τ hW hpW u w hu hw

end IsAdaptedPseudoGradient

end TauCeti
