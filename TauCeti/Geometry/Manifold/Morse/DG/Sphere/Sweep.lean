/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.Sphere.Suspension
public import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.Sweep
public import TauCeti.Geometry.Manifold.Morse.DG.Sphere.PathLoop
import TauCeti.Algebra.Module.Equiv.SpanSingleton

/-!
# The coefficient of the Barraud–Cornea cocycle of the sphere is read off the swept trajectories

Let `X` be a pseudo-gradient adapted to the height function on the unit sphere `Sⁿ`, `n = m + 2`,
whose critical points are the north pole `p` and the south pole `q`, let `S` be a twisting chain
system on its trajectory spaces, and evaluate the trajectories into the Moore loops of `Sⁿ` at the
pole `b` of its CW structure through a map `θ` sending both critical points to `b`. The
Barraud–Cornea cocycle has a single entry, the push-forward of the chain `s` of `S` on the
trajectory space `L(p, q)`, and this entry is `a x + d y` for a scalar `a` and the attaching cycle
`x` of the top cell
(`TauCeti.IsAdaptedPseudoGradient.exists_smul_sphereAttachingChain_add_eq_barraudCorneaCocycle_m`).
When `a` is a unit, the DG Morse homology of `Sⁿ` with coefficients in the chains on its Moore
loops is the homology of a point
(`TauCeti.IsAdaptedPseudoGradient.isZero_dgMorseComplex_loopChain_homology_sphereHeight`). This file
reads `a` off a chain of the sphere itself.

Each trajectory `w`, evaluated by `θ`, is a Moore loop at `b`. Its **sweep**
(`TauCeti.MoorePathFrom.sweep`) runs along it: the sweep of the evaluation is the map
`I × L(p, q) → Sⁿ`, `(t, w) ↦ θ (w (t · length w))`, which sends the ends of the interval to `b`
(`TauCeti.IsAdaptedPseudoGradient.sweep_toMoorePathFrom_comp_morseLoopEvaluation_apply`, read with
the Moore path of a trajectory parametrized by the height). The homology suspension of the based
path fibration computes the coefficient on the attaching cycle as minus the coordinate of the sweep
(`TauCeti.homologyπ_eq_smul_homologyπ_sphereAttachingCycle_iff_isCubicalRepresentative`), and the
sweep of the entry is the push-forward along this map of the cross product `[I] × s` of the
identity cube of the interval with `s`
(`TauCeti.MoorePathFrom.map_endpoint_cone_map_eq_sweepChain`). So:

* the swept cross product `θ_*(sweep)_*([I] × s)` is a relative cycle of `(Sⁿ, {b})`
  representing `-a [χ]`, where `[χ]` is the class of the characteristic cube of the top cell
  (`TauCeti.IsAdaptedPseudoGradient.isCubicalRepresentative_sweepChain_sphereHeight`);
* hence `a` is a unit exactly when the class of the swept cross product generates
  `Hₙ(Sⁿ, {b}; k)`, which is free of rank one
  (`TauCeti.IsAdaptedPseudoGradient.isUnit_iff_span_eq_top_of_isCubicalRepresentative_sweepChain`).

The hypothesis `IsUnit a` of the computation of the DG Morse homology is thereby a statement about
the class in `Hₙ(Sⁿ, {b})` of the trajectories swept out from the north to the south pole, with no
loops left in it. When `θ` is homotopic to the identity and `s` represents a fundamental class of
`L(p, q) ≅ Sⁿ⁻¹`, that class is the image of the fundamental class of `Sⁿ`, since the sweep is an
open embedding of `(0, 1) × L(p, q)` onto the complement of the poles whose local degree is a unit
(`TauCeti.IsAdaptedPseudoGradient.span_homologyMap_sphereHeightCubeSweep_eq_top`); that comparison
of the swept class with local homology is not made here.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `sweep_toMoorePathFrom_comp_morseLoopEvaluation_apply`: the sweep of the evaluated trajectories,
  on any manifold.
* `isCubicalRepresentative_sweepChain_sphereHeight`: the swept cross product of the chain of the
  trajectory space represents minus the coefficient times the class of the characteristic cube.
* `isUnit_iff_span_eq_top_of_isCubicalRepresentative_sweepChain`: the coefficient is a unit
  exactly when the swept class generates `Hₙ(Sⁿ, {b}; k)`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4 (the path-loop fibration of the
  sphere).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 5 and 7.
* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  Chapter IV.
-/

public section

noncomputable section

open CategoryTheory HomologicalComplex Metric Module Set
open scoped ContDiff Manifold Topology unitInterval

universe u

namespace TauCeti

namespace IsAdaptedPseudoGradient

/-! ### The sweep of the evaluated trajectories -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M] {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  (hX : IsAdaptedPseudoGradient f X)
  (hf : IsMorse 𝓘(ℝ, E) f) {κ : Type u} {c : κ → ℝ}
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  {Y : Type u} [TopologicalSpace Y] {y₀ : Y} {θ : C(M, Y)}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)

/-- **The sweep of the evaluated trajectories.** At `(t, w)`, the sweep of the Moore loops of the
trajectories from `x` to `y` is `θ` of the point of the Moore path of `w`, parametrized by the
values of `f`, at the fraction `t` of its duration. -/
theorem sweep_toMoorePathFrom_comp_morseLoopEvaluation_apply (x y : criticalPoints 𝓘(ℝ, E) f)
    (t : ULift.{u} (I^(Fin 1)))
    (w : hX.morseBrokenTrajectorySpace c x y) :
    MoorePathFrom.sweep (MooreLoopSpace.toMoorePathFrom.comp
        ((hX.morseLoopEvaluation hf hdense hθ x y).comp
          (ContinuousMap.inclusion (morseBrokenTrajectorySpace_subset _ _)))) (t, w) =
      θ (hX.morseLevelPath hf (subset_closure_range_domRestrict_preimage isOpen_Ioo (hdense x y))
        ⟨w, morseBrokenTrajectorySpace_subset _ _ w.property⟩
        (unitInterval.toNNReal (t.down 0) * (hX.morseLevelPath hf
          (subset_closure_range_domRestrict_preimage isOpen_Ioo (hdense x y))
          ⟨w, morseBrokenTrajectorySpace_subset _ _ w.property⟩).length)) := by
  simp [MoorePathFrom.sweep_apply, MooreLoopSpace.toMoorePath_toMoorePathFrom]

end General

/-! ### The coefficient on the attaching cycle -/

section Sphere

variable {ι : Type} [Fintype ι] {m : ℕ} [Fact (finrank ℝ (EuclideanSpace ℝ ι) = m + 2 + 1)]
  {v : sphere (0 : EuclideanSpace ℝ ι) 1}
  {p q : criticalPoints (𝓡 (m + 2)) (sphereHeight v)} (h : Fintype.card ι = m + 3)
  {X : (x : sphere (0 : EuclideanSpace ℝ ι) 1) → TangentSpace (𝓡 (m + 2)) x}
  (hX : IsAdaptedPseudoGradient (sphereHeight v) X) {κ : Type} {c : κ → ℝ}
  (hc : ∀ i (x : criticalPoints (𝓡 (m + 2)) (sphereHeight v)), c i ≠ sphereHeight v x)
  (hdense : ∀ x y : criticalPoints (𝓡 (m + 2)) (sphereHeight v),
    Ioo (sphereHeight v y) (sphereHeight v x) ⊆ closure (range c))
  [Fintype (criticalPoints (𝓡 (m + 2)) (sphereHeight v))] {k : Type} [CommRing k]
  {θ : C(sphere (0 : EuclideanSpace ℝ ι) 1, sphere (0 : EuclideanSpace ℝ ι) 1)}
  (hθ : ∀ x : criticalPoints (𝓡 (m + 2)) (sphereHeight v), θ x = spherePolePoint h)
  (S : TwistingChainSystem
    (M := fun x y : criticalPoints (𝓡 (m + 2)) (sphereHeight v) ↦
      TopCat.of (hX.morseBrokenTrajectorySpace c x y))
    (fun x : criticalPoints (𝓡 (m + 2)) (sphereHeight v) ↦
      (manifoldMorseIndex (𝓡 (m + 2)) (sphereHeight v) x : ℤ))
    (hX.morseBrokenTrajectorySpaceComp hc) k)

local notation "Sph" => sphere (0 : EuclideanSpace ℝ ι) 1

/-- The normalized cubical chain complex of the Moore loops of `Sⁿ` at the pole. -/
local notation "Kₛ" =>
  Functor.obj (normalizedCubicalChainComplex k)
    (TopPair.snd (X := MoorePathFrom.loopPair Sph (spherePolePoint h)))

/-- **The swept trajectories represent minus the coefficient on the attaching cycle.** For the
height function on `Sⁿ`, `n = m + 2`, and critical points `p` and `q` (the north and the south pole
in the case of interest), suppose that the entry of the Barraud–Cornea cocycle of `S` at `(p, q)`
is `a x + d y`, where `x` is the attaching cycle of the top cell (`TauCeti.sphereAttachingChain`);
for the poles some scalar `a` always works
(`TauCeti.IsAdaptedPseudoGradient.exists_smul_sphereAttachingChain_add_eq_barraudCorneaCocycle_m`).
Then the push-forward along the sweep `I × L(p, q) → Sⁿ`, `(t, w) ↦ θ (w (t · length w))`, of the
cross product `[I] × s` of the identity cube of the interval with the component `s` of dimension
`n - 1` of the chain of `S` on `L(p, q)` is a relative cycle of `(Sⁿ, {b})` representing `-a [χ]`,
where `[χ]` is the class of the characteristic cube of the top cell (`TauCeti.sphereCubeCycle`). -/
theorem isCubicalRepresentative_sweepChain_sphereHeight {a : k}
    {y : loopChainAlgebra Sph (spherePolePoint h) k}
    (hS : (hX.barraudCorneaCocycle (isMorse_sphereHeight v) hdense hθ hc S).m p q =
      a • sphereAttachingChain h k +
        cubicalChainDifferential (MooreLoopSpace _ (spherePolePoint h)) k y) :
    (TopPair.ofSubset ({spherePolePoint h} : Set (TopCat.of Sph))).IsCubicalRepresentative k
      (MoorePathFrom.sweepChain k (MooreLoopSpace.toMoorePathFrom.comp
        ((hX.morseLoopEvaluation (isMorse_sphereHeight v) hdense hθ p q).comp
          (ContinuousMap.inclusion (morseBrokenTrajectorySpace_subset _ _)))) (m + 1)
        (S.chain p q (m + 1)))
      (-(a • (((TopPair.ofSubset ({spherePolePoint h} : Set (TopCat.of Sph))).cubicalChainComplex
        k).homologyπ (m + 2)).hom (sphereCubeCycle h k))) := by
  set g := (hX.morseLoopEvaluation (isMorse_sphereHeight v) hdense hθ p q).comp
    (ContinuousMap.inclusion (morseBrokenTrajectorySpace_subset _ _))
  set x : NormalizedCubicalChain (MooreLoopSpace Sph (spherePolePoint h)) k (m + 1) :=
    (iCycles Kₛ (m + 1)).hom (sphereAttachingCycle h k)
  -- The component of dimension `m + 1` of the entry is the push-forward of the chain of `S`, and it
  -- is `a x` plus a boundary.
  have hz : NormalizedCubicalChain.map k g (m + 1) (S.chain p q (m + 1)) =
      a • x + NormalizedCubicalChain.boundary _ k (m + 1) (y (m + 1 + 1)) := by
    have := congrArg (fun z : loopChainAlgebra Sph (spherePolePoint h) k ↦ z (m + 1)) hS
    simp only [barraudCorneaCocycle_m, cubicalChainSumMap_apply, DirectSum.add_apply,
      DirectSum.smul_apply, cubicalChainDifferential_apply, sphereAttachingChain_def] at this
    exact this.trans (congrArg (fun t ↦ a • t + _) (DirectSum.lof_apply k (m + 1) _))
  -- So it is the cycle `a x + d y` of the loops, whose class is `a [x]`.
  set y' : (Kₛ).X (m + 1 + 1) := y (m + 1 + 1)
  set w := a • sphereAttachingCycle h k + (toCycles Kₛ (m + 1 + 1) (m + 1)).hom y'
  have hiw : (iCycles Kₛ (m + 1)).hom w =
      NormalizedCubicalChain.map k g (m + 1) (S.chain p q (m + 1)) := by
    rw [map_add, map_smul, moduleCat_iCycles_toCycles_apply]
    exact (congrArg (a • x + ·) (normalizedCubicalChainComplex_obj_d_apply _ (m + 1) _)).trans
      hz.symm
  have h0 : (homologyπ Kₛ (m + 1)).hom ((toCycles Kₛ (m + 1 + 1) (m + 1)).hom y') = 0 := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, toCycles_comp_homologyπ, ModuleCat.hom_zero,
      LinearMap.zero_apply]
  have hw : (homologyπ Kₛ (m + 1)).hom w =
      a • (homologyπ Kₛ (m + 1)).hom (sphereAttachingCycle h k) := by
    rw [map_add, map_smul, h0, add_zero]
  have hrep := MoorePathFrom.isCubicalRepresentative_sweepChain_neg_cubicalHomologySuspension k g
    (S.chain p q (m + 1)) w hiw
  rwa [(homologyπ_eq_smul_homologyπ_sphereAttachingCycle_iff h k w a).1 hw] at hrep

/-- **The coefficient on the attaching cycle is a unit exactly when the swept trajectories
generate.** For the height function on `Sⁿ`, `n = m + 2`, suppose that the entry of the
Barraud–Cornea cocycle of `S` from the north to the south pole is `a x + d y`, where `x` is the
attaching cycle of the top cell. Then `a` is a unit of `k` exactly when the class in
`Hₙ(Sⁿ, {b}; k)` of the swept cross product `θ_*(sweep)_*([I] × s)` of the chain `s` of `S` on the
trajectory space generates it. This is the hypothesis of the computation of the DG Morse homology
of the sphere with coefficients in the chains on its Moore loops
(`TauCeti.IsAdaptedPseudoGradient.isZero_dgMorseComplex_loopChain_homology_sphereHeight`). -/
theorem isUnit_iff_span_eq_top_of_isCubicalRepresentative_sweepChain {a : k}
    {y : loopChainAlgebra Sph (spherePolePoint h) k}
    (hS : (hX.barraudCorneaCocycle (isMorse_sphereHeight v) hdense hθ hc S).m p q =
      a • sphereAttachingChain h k +
        cubicalChainDifferential (MooreLoopSpace _ (spherePolePoint h)) k y)
    {μ : ((TopPair.ofSubset ({spherePolePoint h} : Set (TopCat.of Sph))).cubicalChainComplex
      k).homology (m + 2)}
    (hμ : (TopPair.ofSubset ({spherePolePoint h} : Set (TopCat.of Sph))).IsCubicalRepresentative k
      (MoorePathFrom.sweepChain k (MooreLoopSpace.toMoorePathFrom.comp
        ((hX.morseLoopEvaluation (isMorse_sphereHeight v) hdense hθ p q).comp
          (ContinuousMap.inclusion (morseBrokenTrajectorySpace_subset _ _)))) (m + 1)
        (S.chain p q (m + 1))) μ) :
    IsUnit a ↔ (k ∙ μ) = ⊤ := by
  set χ := (((TopPair.ofSubset ({spherePolePoint h} : Set (TopCat.of Sph))).cubicalChainComplex
    k).homologyπ (m + 2)).hom (sphereCubeCycle h k)
  have hμa : μ = -(a • χ) :=
    hμ.unique (isCubicalRepresentative_sweepChain_sphereHeight h hX hc hdense hθ S hS)
  -- Coordinates on the rank-one module `Hₙ(Sⁿ, {b}; k)` with basis `[χ]`.
  have he : (LinearEquiv.ofBijective (LinearMap.toSpanSingleton k _ χ)
      (bijective_smul_homologyπ_sphereCubeCycle h k)).symm (-(a • χ)) = -a := by
    rw [LinearEquiv.symm_apply_eq, map_neg]
    exact congrArg Neg.neg ((LinearEquiv.ofBijective_apply (LinearMap.toSpanSingleton k _ χ)
      (x := a)).trans (LinearMap.toSpanSingleton_apply k _ χ a)).symm
  rw [hμa, LinearEquiv.span_singleton_eq_top_iff_isUnit _, he, IsUnit.neg_iff]

end Sphere

end IsAdaptedPseudoGradient

end TauCeti
