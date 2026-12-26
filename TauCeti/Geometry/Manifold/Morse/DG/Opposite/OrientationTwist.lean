/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Orientation.Basic
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.ChainSystem.Gauge
public import TauCeti.Geometry.Manifold.Morse.Boundary.OrientationSystem
public import TauCeti.Geometry.Manifold.Morse.DG.Classical
public import TauCeti.Geometry.Manifold.Morse.DG.Opposite
public import TauCeti.Geometry.Manifold.Morse.DG.RankOneTwist
import TauCeti.Geometry.Manifold.Orientation.Cover.Character

/-!
# The chain system of the opposite function twisted by the orientation local system

Let `f` be a Morse function on a compact boundaryless manifold `M`, not assumed orientable, with a
Morse–Smale adapted pseudo-gradient `X`, and `S` a twisting chain system on its spaces of broken
trajectories. Read backwards, `S` is a twisting chain system for `-f` and `-X`
(`TauCeti.IsAdaptedPseudoGradient.negMorseTwistingChainSystem`). If the `0`-chains of `S` count the
trajectories of `X` with their signs for orientations `𝔬` of the unstable manifolds, those of the
backward system count the trajectories of `-X` with the same signs up to a constant, whereas the
sign of a trajectory of `-X` for orientations `o'` of its own unstable manifolds also records
whether transport along the trajectory preserves the orientation of `M`
(`TauCeti.IsAdaptedPseudoGradient.neg_trajectorySign_eq_ite_orientationTransport`).

This file shows that twisting the backward system by the orientation local system `o_M`
(`TauCeti.IsAdaptedPseudoGradient.negMorseRankOneTwist` for
`TauCeti.RankOneLocalSystem.orientation`) corrects this. Let `θ : M → M` be homotopic to the
identity and send every critical point to `x₀`. The orientations `o'` are chosen so that the
orientation of `T_p M` given by `𝔬` and `o'` (`TauCeti.IsAdaptedPseudoGradient.criticalOrientation`)
is carried to one orientation of `T_{x₀} M`, the same for all critical points `p`, along the trace
of `p` under the homotopy. Such `o'` exist
(`exists_forall_orientationTransport_criticalOrientation_eq`). Then the twisted backward system
gives a trajectory of `-X` ending at `p` its sign for `o'` times `(-1) ^ (ind_f p + 1)`
(`zeroEquiv_negMorseRankOneTwist_orientation_chain`), and a gauge transformation by signs which
depend only on the index removes this last factor
(`zeroEquiv_gauge_negMorseRankOneTwist_orientation_chain`).

## Main definitions

* `TauCeti.IsAdaptedPseudoGradient.negMorseRankOneTwist`: the backward chain system twisted by a
  rank-one local system.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `barraudCorneaCocycle_negMorseRankOneTwist`: the Barraud–Cornea cocycle of the twisted backward
  chain system.
* `barraudCorneaCocycle_comp_negMorseRankOneTwist`: the same for a twist by a pulled-back local
  system, read through `g ∘ θ`.
* `zeroEquiv_negMorseRankOneTwist_chain`: the `0`-chains of the twisted backward chain system.
* `exists_forall_orientationTransport_criticalOrientation_eq`: the existence of compatible
  orientations of the unstable manifolds of `-X`.
* `zeroEquiv_negMorseRankOneTwist_orientation_chain`,
  `zeroEquiv_gauge_negMorseRankOneTwist_orientation_chain`: the backward chain system twisted by the
  orientation local system counts the trajectories of `-X` with their signs.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §5.2 and Chapter 9.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, §3.H (Poincaré duality with
  coefficients in the orientation system).
-/

public section

open CategoryTheory Set
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

/-! ### The backward chain system twisted by a rank-one local system -/

section NegTwist

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}
  (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ} (hf : IsMorse 𝓘(ℝ, E) f)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  {Y : Type*} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  {R : Type*} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  [Fintype (criticalPoints 𝓘(ℝ, E) (-f))]
  (L : RankOneLocalSystem Y y₀ R)
  (S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R)

/-- **The backward chain system twisted by a rank-one local system**: the twist by `L`
(`TauCeti.IsAdaptedPseudoGradient.rankOneTwist`) of the chain system
`TauCeti.IsAdaptedPseudoGradient.negMorseTwistingChainSystem` of `-X`, which reads the chains of `S`
backwards. -/
noncomputable abbrev negMorseRankOneTwist :
    TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) (-f) ↦
        (manifoldMorseIndex 𝓘(ℝ, E) (-f) x : ℤ))
      ((hX.neg hf).morseBrokenTrajectorySpaceComp (neg_apply_ne_of_forall_criticalPoints_ne hc))
      R :=
  (hX.neg hf).rankOneTwist hf.neg
    (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense
      (Set.equivOfEq criticalPoints_neg x) y :
      Ioo ((-f) y) ((-f) x) ⊆ closure (range (-c))))
    (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
    (neg_apply_ne_of_forall_criticalPoints_ne hc) L (hX.negMorseTwistingChainSystem hf hc S)

/-- **The Barraud–Cornea cocycle of the twisted backward chain system** is the twist by `L` of the
Barraud–Cornea cocycle of the backward chain system. -/
theorem barraudCorneaCocycle_negMorseRankOneTwist :
    (hX.neg hf).barraudCorneaCocycle hf.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f) y) ((-f) x) ⊆ closure (range (-c))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc)
        (hX.negMorseRankOneTwist hf hdense hθ hc L S) =
      L.twistCocycle ((hX.neg hf).barraudCorneaCocycle hf.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f) y) ((-f) x) ⊆ closure (range (-c))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc) (hX.negMorseTwistingChainSystem hf hc S)) :=
  (hX.neg hf).barraudCorneaCocycle_rankOneTwist hf.neg _ _ _ L _

/-- **The Barraud–Cornea cocycle of the backward chain system twisted by a pullback** `L = g^* L'`,
for `g ∘ θ`, is the twist by `L'` of the Barraud–Cornea cocycle of the backward chain system. -/
theorem barraudCorneaCocycle_comp_negMorseRankOneTwist {Y' : Type*} [TopologicalSpace Y']
    {y₁ : Y'} (g : C(Y, Y')) (hg : g y₀ = y₁) {L' : RankOneLocalSystem Y' y₁ R}
    (hL : L = RankOneLocalSystem.pullback g hg L') :
    (hX.neg hf).barraudCorneaCocycle hf.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f) y) ((-f) x) ⊆ closure (range (-c))))
        (θ := g.comp θ) (fun x ↦ comp_apply_criticalPoints_eq hθ g hg
          (Set.equivOfEq criticalPoints_neg x))
        (neg_apply_ne_of_forall_criticalPoints_ne hc)
        (hX.negMorseRankOneTwist hf hdense hθ hc L S) =
      L'.twistCocycle ((hX.neg hf).barraudCorneaCocycle hf.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f) y) ((-f) x) ⊆ closure (range (-c))))
        (θ := g.comp θ) (fun x ↦ comp_apply_criticalPoints_eq hθ g hg
          (Set.equivOfEq criticalPoints_neg x))
        (neg_apply_ne_of_forall_criticalPoints_ne hc)
        (hX.negMorseTwistingChainSystem hf hc S)) := by
  subst hL
  exact (hX.neg hf).barraudCorneaCocycle_comp_rankOneTwist_pullback hf.neg _ _ _
    (hX.negMorseTwistingChainSystem hf hc S) g hg L'

variable {q p : criticalPoints 𝓘(ℝ, E) (-f)}
  (hpq : manifoldMorseIndex 𝓘(ℝ, E) f (Set.equivOfEq criticalPoints_neg p) =
    manifoldMorseIndex 𝓘(ℝ, E) f (Set.equivOfEq criticalPoints_neg q) + 1)

include hpq in
/-- **The `0`-chains of the twisted backward chain system**: in index difference one, the
coefficient of a trajectory of `X`, run backwards, is minus its coefficient in `S` divided by the
holonomy of `L` along the trajectory. -/
theorem zeroEquiv_negMorseRankOneTwist_chain
    (w : hX.morseBrokenTrajectorySpace c (Set.equivOfEq criticalPoints_neg p)
      (Set.equivOfEq criticalPoints_neg q)) :
    NormalizedCubicalChain.zeroEquiv _ R
        ((hX.negMorseRankOneTwist hf hdense hθ hc L S).chain q p 0)
        (hX.morseBrokenTrajectorySpaceNegHomeomorph hf c (Set.equivOfEq criticalPoints_neg p)
          (Set.equivOfEq criticalPoints_neg q) w) =
      -(((L.ρ (hX.morseLoopEvaluation hf hdense hθ (Set.equivOfEq criticalPoints_neg p)
          (Set.equivOfEq criticalPoints_neg q)
          (ContinuousMap.inclusion (morseBrokenTrajectorySpace_subset _ _) w)))⁻¹ : Rˣ) *
        NormalizedCubicalChain.zeroEquiv _ R (S.chain (Set.equivOfEq criticalPoints_neg p)
          (Set.equivOfEq criticalPoints_neg q) 0) w) := by
  have hloop := DFunLike.congr_fun
    (hX.morseLoopEvaluation_neg_comp_morseBrokenTrajectorySpaceNegHomeomorph hf hdense hθ q p) w
  -- The trajectory `w` runs between the images of `p` and `q` under
  -- `Set.equivOfEq criticalPoints_neg`, while the chain of `-X` is indexed by `q` and `p`. The
  -- trajectory spaces agree only after unfolding `Set.equivOfEq`, so `rw` matches neither
  -- `zeroEquiv_rankOneTwist_chain` nor `hloop`, and both are applied as terms.
  refine ((hX.neg hf).zeroEquiv_rankOneTwist_chain hf.neg _ _ _ L _ q p _).trans ?_
  rw [hX.zeroEquiv_negMorseTwistingChainSystem_chain hf hc S hpq w, mul_neg]
  refine congrArg (fun u : Rˣ ↦ -((u : R) * _)) ((congrArg L.ρ hloop).trans ?_)
  rw [ContinuousMap.comp_apply, ContinuousMonoidHom.unopContinuousMap_apply,
    MooreLoopSpace.symmHom_apply, MulOpposite.unop_op, L.ρ_symm, ContinuousMap.comp_apply]

end NegTwist

/-! ### Compatible orientations of the unstable manifolds of `-X` -/

section OrientationExists

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {hX : IsAdaptedPseudoGradient f X} (hf : IsMorse 𝓘(ℝ, E) f)
  {θ : C(M, M)} (K : (ContinuousMap.id M).Homotopy θ) {x₀ : M}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = x₀)
  (𝔬 : MorseOrientation f X)

/-- **Compatible orientations of the unstable manifolds of `-X` exist.** For any orientation `o` of
`T_{x₀} M`, the unstable manifolds of `-X` can be oriented so that at every critical point `p` the
orientation of `T_p M` given by the unstable manifolds of `X` and `-X` is transported to `o` along
the trace of `p` under the homotopy `K` from the identity to `θ`. -/
theorem exists_forall_orientationTransport_criticalOrientation_eq
    (o : Orientation ℝ (TangentSpace 𝓘(ℝ, E) x₀) (Fin (Module.finrank ℝ E))) :
    ∃ o' : ∀ p : criticalPoints 𝓘(ℝ, E) (-f),
      Orientation ℝ ({i // ((𝔬.chart (Set.equivOfEq criticalPoints_neg p)).neg
        (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
          (Set.equivOfEq criticalPoints_neg p).property)).weight i < 0} → ℝ)
        (Fin (manifoldMorseIndex 𝓘(ℝ, E) (-f) p)),
      ∀ p : criticalPoints 𝓘(ℝ, E) (-f),
        VectorBundleOrientationCover.orientationTransport (TangentSpace 𝓘(ℝ, E) : M → Type _)
          (Fintype.card_fin _) ((K.evalAt (p : M)).cast (ContinuousMap.id_apply (p : M)).symm
            (hθ (Set.equivOfEq criticalPoints_neg p)).symm)
          (hX.criticalOrientation (𝔬.coord_mfderiv_chart (Set.equivOfEq criticalPoints_neg p)) hf
            (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
              (Set.equivOfEq criticalPoints_neg p).property)
            (𝔬.orientation (Set.equivOfEq criticalPoints_neg p)) (o' p)) = o := by
  suffices key : ∀ p : criticalPoints 𝓘(ℝ, E) (-f), ∃ op',
      VectorBundleOrientationCover.orientationTransport (TangentSpace 𝓘(ℝ, E) : M → Type _)
        (Fintype.card_fin _) ((K.evalAt (p : M)).cast (ContinuousMap.id_apply (p : M)).symm
          (hθ (Set.equivOfEq criticalPoints_neg p)).symm)
        (hX.criticalOrientation (𝔬.coord_mfderiv_chart (Set.equivOfEq criticalPoints_neg p)) hf
          (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
            (Set.equivOfEq criticalPoints_neg p).property)
          (𝔬.orientation (Set.equivOfEq criticalPoints_neg p)) op') = o from
    Classical.skolem.mp key
  intro p
  have hp := hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
    (Set.equivOfEq criticalPoints_neg p).property
  -- Any orientation, or its opposite, will do, since transport commutes with reversal.
  let e := (Module.finBasisOfFinrankEq ℝ _
    ((𝔬.chart (Set.equivOfEq criticalPoints_neg p)).neg hp).finrank_negativeWeight_fun).orientation
  refine (Orientation.eq_or_eq_neg _ o ?_).elim (fun he ↦ ⟨e, he⟩) fun he ↦
    ⟨-e, (congrArg _ (hX.criticalOrientation_neg_right _ hf hp _ e)).trans
      ((VectorBundleOrientationCover.orientationTransport_neg _ _ _).trans
        ((congrArg _ he).trans (neg_neg o)))⟩
  simp

end OrientationExists

/-! ### The signs of the trajectories of `-X` -/

section Orientation

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}
  {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) {c : ι → ℝ} (hf : IsMorse 𝓘(ℝ, E) f)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  {θ : C(M, M)} (K : (ContinuousMap.id M).Homotopy θ) {x₀ : M}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = x₀)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  (𝔬 : MorseOrientation f X)
  (o' : ∀ p : criticalPoints 𝓘(ℝ, E) (-f),
    Orientation ℝ ({i // ((𝔬.chart (Set.equivOfEq criticalPoints_neg p)).neg
      (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
        (Set.equivOfEq criticalPoints_neg p).property)).weight i < 0} → ℝ)
      (Fin (manifoldMorseIndex 𝓘(ℝ, E) (-f) p)))
  {o : Orientation ℝ (TangentSpace 𝓘(ℝ, E) x₀) (Fin (Module.finrank ℝ E))}
  (ho : ∀ p : criticalPoints 𝓘(ℝ, E) (-f),
    VectorBundleOrientationCover.orientationTransport (TangentSpace 𝓘(ℝ, E) : M → Type _)
      (Fintype.card_fin _) ((K.evalAt (p : M)).cast (ContinuousMap.id_apply (p : M)).symm
        (hθ (Set.equivOfEq criticalPoints_neg p)).symm)
      (hX.criticalOrientation (𝔬.coord_mfderiv_chart (Set.equivOfEq criticalPoints_neg p)) hf
        (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
          (Set.equivOfEq criticalPoints_neg p).property)
        (𝔬.orientation (Set.equivOfEq criticalPoints_neg p)) (o' p)) = o)

/-- The arithmetic of the signs in `zeroEquiv_negMorseRankOneTwist_orientation_chain`: a sign is
its own inverse, and `(-1) ^ (k + 1) * (-1) ^ k = -1`. -/
private theorem neg_inv_ite_mul_intCast {R : Type*} [CommRing R] (P : Prop) [Decidable P] (k : ℕ)
    (s : ℤ) :
    -(((Units.map (Int.castRingHom R).toMonoidHom (if P then 1 else -1))⁻¹ : Rˣ) * (s : R)) =
      (((-1) ^ (k + 1) * ((-1) ^ k * (if P then 1 else -1) * s) : ℤ) : R) := by
  have hk : (-1 : R) ^ (k + 1) * (-1) ^ k = -1 := by
    rw [← pow_add]
    exact Odd.neg_one_pow ⟨k, by ring⟩
  push_cast
  rw [← mul_assoc, ← mul_assoc, hk]
  split_ifs <;> simp

include ho in
open scoped Classical in
/-- The holonomy of the orientation local system along a trajectory of index difference one is `1`
or `-1` according to whether transport along it carries the orientation of `T_p M` to that of
`T_q M`. -/
private theorem orientation_ρ_morseLoopEvaluation {R : Type*} [CommRing R] {d : ℕ}
    (hd : Module.finrank ℝ E = d) {q p : criticalPoints 𝓘(ℝ, E) (-f)}
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f (Set.equivOfEq criticalPoints_neg p) =
      manifoldMorseIndex 𝓘(ℝ, E) f (Set.equivOfEq criticalPoints_neg q) + 1)
    (w : hX.morseBrokenTrajectorySpace c (Set.equivOfEq criticalPoints_neg p)
      (Set.equivOfEq criticalPoints_neg q)) {y : M}
    (hy : y ∈ hX.flow.unstableSet (Set.equivOfEq criticalPoints_neg p : M) ∩
      hX.flow.stableSet (Set.equivOfEq criticalPoints_neg q : M))
    (hw : ∀ i, ∃ t, hX.flow t y = w.val i) :
    (RankOneLocalSystem.orientation R hd x₀).ρ
        (hX.morseLoopEvaluation hf hdense hθ (Set.equivOfEq criticalPoints_neg p)
          (Set.equivOfEq criticalPoints_neg q)
          (ContinuousMap.inclusion (morseBrokenTrajectorySpace_subset _ _) w)) =
      Units.map (Int.castRingHom R).toMonoidHom
        (if VectorBundleOrientationCover.orientationTransport
            (TangentSpace 𝓘(ℝ, E) : M → Type _) (Fintype.card_fin _)
            (Flow.connectingPath hy.1 hy.2)
            (hX.criticalOrientation (𝔬.coord_mfderiv_chart (Set.equivOfEq criticalPoints_neg p))
              hf (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
                (Set.equivOfEq criticalPoints_neg p).property)
              (𝔬.orientation (Set.equivOfEq criticalPoints_neg p)) (o' p)) =
            hX.criticalOrientation (𝔬.coord_mfderiv_chart (Set.equivOfEq criticalPoints_neg q))
              hf (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
                (Set.equivOfEq criticalPoints_neg q).property)
              (𝔬.orientation (Set.equivOfEq criticalPoints_neg q)) (o' q) then 1 else -1) := by
  rw [RankOneLocalSystem.orientation_ρ_apply, MooreLoopSpace.fundamentalGroupHom_apply, map_inv,
    Int.units_inv_eq_self, hX.mk_toPath_morseLoopEvaluation hf hdense hθ
      (ne_of_manifoldMorseIndex_eq_add_one hpq) _ hy hw,
    Manifold.OrientationCover.orientationCharacter_eq_orientationCharacter_tangentSpace hd x₀]
  exact congrArg _ (VectorBundleOrientationCover.orientationCharacter_fromPath_map_eq_ite
    (Fintype.card_fin _) K (hθ _) (hθ _) (Flow.connectingPath hy.1 hy.2) (ho p) (ho q))

variable [Fintype (criticalPoints 𝓘(ℝ, E) f)] [Fintype (criticalPoints 𝓘(ℝ, E) (-f))]
  {R : Type*} [CommRing R] {d : ℕ} (hd : Module.finrank ℝ E = d)
  {S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R}
  {q p : criticalPoints 𝓘(ℝ, E) (-f)}
  (hpq : manifoldMorseIndex 𝓘(ℝ, E) f (Set.equivOfEq criticalPoints_neg p) =
    manifoldMorseIndex 𝓘(ℝ, E) f (Set.equivOfEq criticalPoints_neg q) + 1)
  {w : hX.morseBrokenTrajectorySpace c (Set.equivOfEq criticalPoints_neg p)
    (Set.equivOfEq criticalPoints_neg q)}
  (hS : NormalizedCubicalChain.zeroEquiv _ R (S.chain (Set.equivOfEq criticalPoints_neg p)
      (Set.equivOfEq criticalPoints_neg q) 0) w =
    (hX.trajectorySign (𝔬.chart (Set.equivOfEq criticalPoints_neg p))
      (𝔬.chart (Set.equivOfEq criticalPoints_neg q))
      (𝔬.orientation (Set.equivOfEq criticalPoints_neg p))
      (𝔬.orientation (Set.equivOfEq criticalPoints_neg q)) hpq
      (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense _ _) hpq w) : R))

include ho hS in
/-- **The backward chain system twisted by the orientation local system has the signs of `-X`.** Let
`S` give the trajectory `w` from `p` to `q`, with `ind_f p = ind_f q + 1`, its sign for `𝔬` in its
`0`-chain, and let the orientations `o'` of the unstable manifolds of `-X` be compatible with `𝔬`
along the homotopy `K` (`ho`). Then the backward chain system twisted by the orientation local
system of `M` gives `w`, run backwards, its sign for `𝔬.neg hf o'` times `(-1) ^ (ind_f p + 1)`. -/
theorem zeroEquiv_negMorseRankOneTwist_orientation_chain :
    NormalizedCubicalChain.zeroEquiv _ R
        ((hX.negMorseRankOneTwist hf hdense hθ hc (RankOneLocalSystem.orientation R hd x₀)
          S).chain q p 0)
        (hX.morseBrokenTrajectorySpaceNegHomeomorph hf c (Set.equivOfEq criticalPoints_neg p)
          (Set.equivOfEq criticalPoints_neg q) w) =
      (((-1) ^ (manifoldMorseIndex 𝓘(ℝ, E) f p + 1) *
        (hX.neg hf).trajectorySign ((𝔬.neg hf o').chart q) ((𝔬.neg hf o').chart p)
          ((𝔬.neg hf o').orientation q) ((𝔬.neg hf o').orientation p)
          (IsManifoldNondegenerateCriticalPoint.manifoldMorseIndex_neg_eq_add_one_of_eq_add_one
            (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
              (Set.equivOfEq criticalPoints_neg p).property)
            (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
              (Set.equivOfEq criticalPoints_neg q).property) hpq)
          (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense _ _) hpq w) : ℤ) : R) := by
  classical
  have hy := hX.morseTrajectorySlice_subset _ _
    (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense _ _) hpq w).property
  -- The sign rule at the charts and orientations of `𝔬.neg hf o'`, which unfold to the negated
  -- charts of `𝔬` and to `o'`.
  have hsign := neg_trajectorySign_eq_ite_orientationTransport
    (𝔬.coord_mfderiv_chart (Set.equivOfEq criticalPoints_neg p))
    (𝔬.coord_mfderiv_chart (Set.equivOfEq criticalPoints_neg q)) hf
    (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
      (Set.equivOfEq criticalPoints_neg p).property)
    (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
      (Set.equivOfEq criticalPoints_neg q).property)
    (𝔬.orientation (Set.equivOfEq criticalPoints_neg p)) (o' p)
    (𝔬.orientation (Set.equivOfEq criticalPoints_neg q)) (o' q) h hpq hy
  rw [hX.zeroEquiv_negMorseRankOneTwist_chain hf hdense hθ hc _ S hpq w, hS,
    orientation_ρ_morseLoopEvaluation hf hdense K hθ 𝔬 o' ho hd hpq w hy
      (h.exists_flow_morseBrokenTrajectorySpaceEquivSlice hf (hdense _ _) hpq w)]
  exact (neg_inv_ite_mul_intCast _ _ _).trans (congrArg (fun s : ℤ ↦
    (((-1) ^ (manifoldMorseIndex 𝓘(ℝ, E) f p + 1) * s : ℤ) : R)) hsign).symm

include ho hS in
/-- **Up to a gauge transformation, the backward chain system twisted by the orientation local
system counts the trajectories of `-X` with their signs.** The signs `(-1) ^ (ind_f p + 1)` of
`zeroEquiv_negMorseRankOneTwist_orientation_chain` are removed by the gauge transformation by the
signs `(-1) ^ ((k + 1) choose 2 + k)` at the critical points with `ind_f = k`. In particular the DG
Morse complex of the twisted system is isomorphic to that of a system with the signs of `-X`
(`dgMorseComplexIsoOfGauge`). -/
theorem zeroEquiv_gauge_negMorseRankOneTwist_orientation_chain :
    NormalizedCubicalChain.zeroEquiv _ R
        (((hX.negMorseRankOneTwist hf hdense hθ hc (RankOneLocalSystem.orientation R hd x₀)
          S).gauge fun x ↦ (-1) ^ ((manifoldMorseIndex 𝓘(ℝ, E) f x + 1).choose 2 +
            manifoldMorseIndex 𝓘(ℝ, E) f x)).chain q p 0)
        (hX.morseBrokenTrajectorySpaceNegHomeomorph hf c (Set.equivOfEq criticalPoints_neg p)
          (Set.equivOfEq criticalPoints_neg q) w) =
      ((hX.neg hf).trajectorySign ((𝔬.neg hf o').chart q) ((𝔬.neg hf o').chart p)
        ((𝔬.neg hf o').orientation q) ((𝔬.neg hf o').orientation p)
          (IsManifoldNondegenerateCriticalPoint.manifoldMorseIndex_neg_eq_add_one_of_eq_add_one
            (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
              (Set.equivOfEq criticalPoints_neg p).property)
            (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
              (Set.equivOfEq criticalPoints_neg q).property) hpq)
        (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense _ _) hpq w) : R) := by
  -- The units of the gauge at `q` and `p` multiply to `(-1) ^ (ind_f p + 1)`.
  have hu : ((((-1 : Rˣ) ^ ((manifoldMorseIndex 𝓘(ℝ, E) f q + 1).choose 2 +
      manifoldMorseIndex 𝓘(ℝ, E) f q))⁻¹ : Rˣ) : R) *
        ((-1 : Rˣ) ^ ((manifoldMorseIndex 𝓘(ℝ, E) f p + 1).choose 2 +
          manifoldMorseIndex 𝓘(ℝ, E) f p) : Rˣ) * (-1) ^ (manifoldMorseIndex 𝓘(ℝ, E) f p + 1) =
      1 := by
    have hpq' : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1 := by
      simpa only [Set.equivOfEq_apply] using hpq
    rw [hpq', Nat.choose_succ_succ' (manifoldMorseIndex 𝓘(ℝ, E) f q + 1) 1, Nat.choose_one_right]
    simp only [← inv_pow, inv_neg_one, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
    rw [← pow_add, ← pow_add]
    exact Even.neg_one_pow ⟨(manifoldMorseIndex 𝓘(ℝ, E) f q + 1).choose 2 +
      2 * manifoldMorseIndex 𝓘(ℝ, E) f q + 2, by ring⟩
  rw [TwistingChainSystem.gauge_chain]
  -- The chain lives on the trajectories of `-X` from `q` to `p`, while the reversed trajectory runs
  -- between their images under `Set.equivOfEq criticalPoints_neg`. The two trajectory spaces agree
  -- only after unfolding `Set.equivOfEq`, so `rw` does not match and the steps are terms.
  refine (zeroEquiv_smul_apply_zero _ _ _).trans ?_
  refine (congrArg (_ * ·) (zeroEquiv_negMorseRankOneTwist_orientation_chain h hf hdense K hθ hc 𝔬
    o' ho hd hpq hS)).trans ?_
  rw [Int.cast_mul, ← mul_assoc]
  refine (congrArg (· * _) ?_).trans (one_mul _)
  exact_mod_cast hu

end Orientation

end IsAdaptedPseudoGradient

end TauCeti
