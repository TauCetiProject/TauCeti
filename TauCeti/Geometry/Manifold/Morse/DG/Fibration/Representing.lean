/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Fibration
public import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Representing
import TauCeti.Algebra.Homology.DG.Module.Augmentation
import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.WeakHomotopyEquivalence
import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Fibration.QuasiIso
import TauCeti.Topology.Homotopy.SerreFibration.MooreReplacement
import TauCeti.Topology.Homotopy.SerreFibration.WeakHomotopyEquivalence

/-!
# The fibration theorem for the DG Morse complex

Let `f` be a Morse function on a compact boundaryless manifold `M` with a Morse–Smale adapted
pseudo-gradient, `θ : M → Y` a map sending every critical point to one point `y₀`, and `p : Z → Y`
any map, with Moore-path replacement `Z' → Y`. The fibration comparison
(`TauCeti.IsAdaptedPseudoGradient.morseFibrationComparison`) maps the DG Morse complex with
coefficients in the DG local system of `p` to the chains of `Z'`. This file proves the fibration
theorem of Barraud, Damian, Humilière and Oancea: when `θ` is a weak homotopy equivalence and the
chains of the Latour cells represent fundamental classes of the cells relative to their boundaries,
the comparison is a quasi-isomorphism. Nothing is asked of the space `Y`, and `p` need not be a
fibration.

Over a ring whose only unit is `1` such chains exist over every twisting chain system `S`
representing the fundamental classes of the trajectory spaces, so for every such `S` the theorem
holds with no hypothesis on cell chains. `TauCeti.Geometry.Manifold.Morse.DG.Fibration.Homology`
states it in homology over a path-connected base. Some condition on the chains is needed: for chains
which are all zero the comparison is zero.

## Outline of the proof

The theorem is that of a region
(`exists_coefficientDifferential_eq_and_regionFibrationComparison_add_eq_of_isRepresenting` in
`TauCeti.IsAdaptedPseudoGradient`) for the region `M`, which is the whole of a strict sublevel of
`f` since `M` is compact. It compares the DG Morse complex with the homotopy pullback `M ×_Y Z'`
without any condition on `θ`. The projection `M ×_Y Z' → Z'` is the base change of `θ` along the
Serre fibration `Z' → Y`, so it is a weak homotopy equivalence when `θ` is one
(`TauCeti.TopCat.isWeakHomotopyEquivalence_pullbackSnd`), and it carries the comparison of the
region to that of the manifold.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq_of_isRepresenting`: for a
  weak homotopy equivalence `θ` and chains representing fundamental classes of the Latour cells, the
  DG Morse complex with coefficients in the DG local system of a map `p` over `Y` computes the
  homology of the total space.
* `IsMorseSmale.exists_cellChainSystem_forall_exists_coefficientDifferential_eq`: over a commutative
  ring whose only unit is `1`, every twisting chain system representing the fundamental classes of
  the trajectory spaces has a cell chain system over it for which this holds.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 7 (Theorem 7.2.1).
-/

public section

noncomputable section

open CategoryTheory Set
open scoped ContDiff Manifold

universe u

namespace TauCeti

namespace IsAdaptedPseudoGradient

section Representing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type u} [Countable ι]
  (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  {Y : Type u} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  {R : Type u} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  {ind : criticalPoints 𝓘(ℝ, E) f → ℤ}
  {S : TwistingChainSystem ind (hX.morseBrokenTrajectorySpaceComp hc) R}
  (K : Type*) (Γ : CellChainSystem (hX.morseLatourCellComp hc) S)

/-- **The fibration theorem for the DG Morse complex** (Barraud–Damian–Humilière–Oancea, Theorem
7.2.1). Let `θ : M → Y` be a weak homotopy equivalence sending the critical points to `y₀`, and let
the chains of the cell chain system `Γ` represent fundamental classes of the Latour cells relative
to their boundaries. Then for every map `p : Z → Y` the Morse fibration comparison is a
quasi-isomorphism: every relative cycle `(u, w)`, with `D u = 0` and `Ψ u = ∂ w`, is a relative
boundary `(D u', Ψ u' + ∂ w')`. So the DG Morse complex with coefficients in the DG local system of
`p` computes the homology of the total space. -/
theorem exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq_of_isRepresenting
    (hind : ∀ x : criticalPoints 𝓘(ℝ, E) f, ind x = manifoldMorseIndex 𝓘(ℝ, E) f x)
    {ν : ∀ x : criticalPoints 𝓘(ℝ, E) f, ((TopPair.ofSubset
      (X := TopCat.of (hX.morseLatourCell c x))
        (hX.morseLatourCellBoundary c x)).cubicalChainComplex R).homology (ind x).toNat}
    (hν : ∀ x, IsFundamentalClassRel (ν x))
    (hΓ : CellChainSystem.IsRepresenting
      (U := fun x : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseLatourCell c x))
      (fun x : criticalPoints 𝓘(ℝ, E) f ↦ hX.morseLatourCellBoundary c x) Γ ν)
    (hθw : θ.IsWeakHomotopyEquivalence) {Z : Type u} [TopologicalSpace Z] {p : C(Z, Y)}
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
        cubicalChainModuleDifferential (MooreReplacement p) K R w' = w := by
  classical
  -- The manifold is a region of itself, contained in a strict sublevel.
  obtain ⟨b, hb⟩ := (isCompact_range hf.contMDiff.continuous).bddAbove
  have hW : IsSublevelSaturated f (univ : Set M) := isSublevelSaturated_univ
  let θW : C((univ : Set M), Y) := θ.comp (.subtypeVal univ)
  have hθW (x : criticalPointsIn 𝓘(ℝ, E) f univ) : θW ⟨x, x.property⟩ = y₀ := hθ x
  -- Its vectors, cocycle and comparison are those of the manifold.
  have hinj : Function.Injective
      (Subtype.val : criticalPointsIn 𝓘(ℝ, E) f univ → criticalPoints 𝓘(ℝ, E) f) :=
    Subtype.val_injective
  have hD := RowFiniteTwistingCocycle.coefficientDifferential_mapDomain
    (hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite
    (cubicalChainModule_isDGRightModule (MooreReplacement.Fiber p y₀) (MooreLoopSpace Y y₀) R)
    (hX.regionBarraudCorneaCocycle hf hdense hW hc hθW S).toRowFinite (j := Subtype.val)
    fun x ↦ Finsupp.ext fun y ↦ by
      lift y to criticalPointsIn 𝓘(ℝ, E) f univ using mem_univ _
      refine (Finsupp.mapDomain_apply_of_injective hinj _ y).trans ?_
      rw [TwistingCocycle.toRowFinite_m, TwistingCocycle.toRowFinite_m,
        hX.regionBarraudCorneaCocycle_eq_restrict hf hdense hW hc hθW S hθ (fun _ ↦ rfl),
        TwistingCocycle.restrict_m]
  have hΨ := hX.cubicalChainModuleLinearMap_pullbackSnd_regionFibrationComparison hf hdense hW hc h
    hθW K Γ hθ (fun _ ↦ rfl) p
  obtain ⟨v, rfl⟩ : ∃ v : criticalPointsIn 𝓘(ℝ, E) f univ →₀ _, v.mapDomain Subtype.val = u :=
    Finsupp.mapDomain_surjective (fun x ↦ ⟨⟨x, mem_univ _⟩, rfl⟩) u
  -- The projection of the homotopy pullback to the total space is a weak homotopy equivalence.
  have hsnd : (ContinuousMap.pullbackSnd θW
      (MooreReplacement.endpoint p)).IsWeakHomotopyEquivalence := by
    have hq := TopCat.isWeakHomotopyEquivalence_pullbackSnd
      (MooreReplacement.mem_serreFibrations_endpoint p) (g := _root_.TopCat.ofHom θW)
      (hθw.comp (Homeomorph.Set.univ M).isWeakHomotopyEquivalence)
    -- both projections send a point to its second coordinate
    convert hq using 1
    exact ContinuousMap.ext fun x ↦ congrFun (ContinuousMap.coe_pullbackSnd _ _) x
  obtain ⟨v', w', hv', hw'⟩ := exists_differential_eq_and_comp_add_eq
    (hX.regionFibrationComparison_coefficientDifferential hf hdense hW hc h hθW K Γ p)
    (fun x ↦ (cubicalChainModuleDifferential_linearMap _ x).symm)
    (hX.exists_coefficientDifferential_eq_and_regionFibrationComparison_add_eq_of_isRepresenting
      hf hdense hW hc h hθW p K Γ (b := b + 1)
      (fun m _ ↦ (hb (mem_range_self m)).trans_lt (lt_add_one b)) (fun _ _ ↦ subset_univ _)
      hind hν hΓ)
    (fun _ _ hx hy ↦ hsnd.exists_cubicalChainModuleDifferential_eq_and_linearMap_add_eq hx hy)
    v w (Finsupp.mapDomain_injective hinj (by rw [← hD, hu, Finsupp.mapDomain_zero]))
    ((hΨ v).trans hw)
  exact ⟨v'.mapDomain Subtype.val, w', by rw [hD, hv'], by rw [← hΨ, hw']⟩

end Representing

section SubsingletonUnits

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type} [Countable ι]
  (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  {Y : Type} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀) [Fintype (criticalPoints 𝓘(ℝ, E) f)]

include h in
/-- **The fibration theorem for the DG Morse complex, with no hypothesis on cell chains**
(Barraud–Damian–Humilière–Oancea, Theorem 7.2.1, over a commutative ring `k` whose only unit is `1`,
such as `ZMod 2`). Let `θ : M → Y` be a weak homotopy equivalence sending the critical points to
`y₀`, and `S` a twisting chain system representing the fundamental classes of the trajectory spaces,
which exists by `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_representsFundamentalClasses`.
Then some cell chain system `Γ` over `S` on the Latour cells makes the Morse fibration comparison a
quasi-isomorphism for every map `p : Z → Y`: every relative cycle `(u, w)`, with `D u = 0` and
`Ψ u = ∂ w`, is a relative boundary `(D u', Ψ u' + ∂ w')`. -/
theorem IsMorseSmale.exists_cellChainSystem_forall_exists_coefficientDifferential_eq
    {k : Type} [CommRing k] [Subsingleton kˣ]
    {S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
      (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) k}
    (hS : hX.RepresentsFundamentalClasses hc S) (hθw : θ.IsWeakHomotopyEquivalence) :
    ∃ Γ : CellChainSystem (hX.morseLatourCellComp hc) S,
      ∀ (K : Type*) {Z : Type} [TopologicalSpace Z] {p : C(Z, Y)}
        (u : criticalPoints 𝓘(ℝ, E) f →₀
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
  obtain ⟨μ, hμ, hSμ⟩ := (hX.representsFundamentalClasses_iff hc).1 hS
  obtain ⟨ν, hν, Γ, hΓ⟩ :=
    h.exists_cellChainSystem_isRepresenting_of_subsingleton_units hf hc hdense k hμ hSμ
  exact ⟨Γ, fun K _ _ _ ↦
    hX.exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq_of_isRepresenting h hf
      hc hdense hθ K Γ (fun _ ↦ rfl) hν hΓ hθw⟩

end SubsingletonUnits

end IsAdaptedPseudoGradient

end TauCeti
