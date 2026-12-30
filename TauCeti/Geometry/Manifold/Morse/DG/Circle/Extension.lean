/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.Basic
public import TauCeti.Geometry.Manifold.Morse.DG.Circle.Basic
public import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Representing
import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.Augmentation
import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Relative.TotallyDisconnected
import TauCeti.Geometry.Manifold.Morse.Boundary.OneDimensional
import TauCeti.Geometry.Manifold.Morse.DG.Circle.PathLoop
import TauCeti.Geometry.Manifold.Morse.DG.Fibration.Homology
import TauCeti.Geometry.Manifold.Morse.DG.Unbroken

/-!
# A chain system of fundamental classes on the circle that does not extend to the Latour cells

The fibration theorem for DG Morse homology
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_dgMorseFibrationHomologyIso_naturality`) asks
that the twisting chain system `S` on the trajectory spaces extend to the Latour cells
(`TauCeti.IsAdaptedPseudoGradient.ExtendsToLatourCells`). Over a ring whose only unit is `1` every
chain system representing fundamental classes of the trajectory spaces does
(`TauCeti.IsAdaptedPseudoGradient.RepresentsFundamentalClasses.extendsToLatourCells`). This file
shows that over rings with `2 ≠ 0`, such as `ℤ`, it need not.

The example is the height function `circleCos` of the circle `S¹ = ℝ ⧸ 2πℤ`, with one maximum, of
index `1`, and one minimum, of index `0`. Its trajectory space from the maximum to the minimum has
two points. A fundamental class of it gives each of them a unit as coefficient, and the two units
can be chosen independently. But the two ends of the Latour cell of the maximum, an interval, have
opposite signs, so in a chain system extending to the Latour cells the two coefficients add up to
zero. With both coefficients equal to `1` they add up to `2`. The twisted differential is then
`1 + t` in place of `1 - t`, with `t` the class of the loop once around the circle.

The obstruction is found on the Barraud–Cornea cocycle: for a cocycle of a Brown model the
augmentation of the entry from the maximum to the minimum vanishes
(`TauCeti.BrownModel.loopChainAugmentation_cocycle_m_eq_zero_of_unique_index_zero`), and this
augmentation is the sum of the two coefficients. So, when `2 ≠ 0`, the Barraud–Cornea cocycle of a
chain system with both coefficients `1` is not the cocycle of a Brown model, and the proof of the
fibration theorem does not apply to it.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `augment_chain_circleCos_eq_zero_of_brownModel_cocycle_eq`: if the Barraud–Cornea cocycle of a
  chain system is the cocycle of a Brown model, its `0`-chain from the maximum to the minimum has
  augmentation zero.
* `augment_chain_circleCos_eq_zero_of_extendsToLatourCells`: the same for a chain system extending
  to the Latour cells.
* `augment_chain_circleCos_eq_two_of_forall_zeroEquiv_eq_one`: with coefficient `1` on both
  trajectories from the maximum to the minimum, this augmentation is `2`.
* `exists_representsFundamentalClasses_and_not_extendsToLatourCells_circleCos`: over every
  commutative ring with `2 ≠ 0`, some chain system with coefficient `1` on both trajectories
  represents fundamental classes of the trajectory spaces of the cosine and does not extend to the
  Latour cells.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §5.2 (orientations of the
  trajectory spaces) and Theorem 7.2.1 (the fibration theorem).
-/

public section

open Set
open scoped Manifold Real

namespace TauCeti

namespace IsAdaptedPseudoGradient

universe u

local instance morseDGCircleExtensionTwoPiPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

variable {X : (x : AddCircle (2 * π)) → TangentSpace 𝓘(ℝ) x}
  (hX : IsAdaptedPseudoGradient circleCos X)

section BrownModel

variable {ι : Type*} {c : ι → ℝ} {R : Type u} [CommRing R]
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ) circleCos,
    Ioo (circleCos y) (circleCos x) ⊆ closure (range c))
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ) circleCos), c i ≠ circleCos x)
  (S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ) circleCos ↦
    (manifoldMorseIndex 𝓘(ℝ) circleCos x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R)

/-- **The two coefficients add up to zero when the cocycle is that of a Brown model.** If the
Barraud–Cornea cocycle of the twisting chain system `S` of the cosine, for some evaluation map
`θ : S¹ → Y` sending both critical points to `y₀`, is the cocycle of a Brown model of `Y` at `y₀`,
then the `0`-chain of `S` on the two-point trajectory space from the maximum to the minimum has
augmentation zero. -/
theorem augment_chain_circleCos_eq_zero_of_brownModel_cocycle_eq {Y : Type u} [TopologicalSpace Y]
    {θ : C(AddCircle (2 * π), Y)} {y₀ : Y} (hθ : ∀ x : criticalPoints 𝓘(ℝ) circleCos, θ x = y₀)
    {K : Type*} (N : BrownModel Y y₀ K R (criticalPoints 𝓘(ℝ) circleCos)
      fun x ↦ (manifoldMorseIndex 𝓘(ℝ) circleCos x : ℤ))
    (hN : N.cocycle = (hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).toRowFinite) :
    NormalizedCubicalChain.augment _ R (S.chain circleCosMaxCrit circleCosMinCrit 0) = 0 := by
  have h := N.loopChainAugmentation_cocycle_m_eq_zero_of_unique_index_zero (q := circleCosMinCrit)
    (fun x hx ↦ (eq_circleCosMaxCrit_or_eq_circleCosMinCrit x).resolve_left fun hmax ↦ by
      have := manifoldMorseIndex_circleCosMaxCrit_eq_add_one
      rw [hmax] at hx
      omega) circleCosMaxCrit
  rw [hN, TwistingCocycle.toRowFinite_m, barraudCorneaCocycle_m, loopChainAugmentation_def,
    cubicalChainAugmentation_eq_augment, cubicalChainSumMap_apply] at h
  exact (LinearMap.congr_fun (NormalizedCubicalChain.augment_map _ _) _).symm.trans h

end BrownModel

variable {ι : Type} {c : ι → ℝ} {R : Type} [CommRing R]
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ) circleCos,
    Ioo (circleCos y) (circleCos x) ⊆ closure (range c))
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ) circleCos), c i ≠ circleCos x)

include hdense in
/-- **The two coefficients add up to zero when the chain system extends to the Latour cells.** If a
twisting chain system `S` of the cosine extends to the Latour cells, its `0`-chain on the two-point
trajectory space from the maximum to the minimum has augmentation zero. -/
theorem augment_chain_circleCos_eq_zero_of_extendsToLatourCells [Countable ι]
    (S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ) circleCos ↦
      (manifoldMorseIndex 𝓘(ℝ) circleCos x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R)
    (hS : hX.ExtendsToLatourCells hc S) :
    NormalizedCubicalChain.augment _ R (S.chain circleCosMaxCrit circleCosMinCrit 0) = 0 := by
  -- The collapse of a half-circle is a homotopy equivalence sending both critical points to `0`.
  obtain ⟨N, hN⟩ := (hX.isMorseSmale_of_finrank_eq_one isMorse_circleCos
    (Module.finrank_self ℝ)).exists_brownModel_cocycle_eq isMorse_circleCos hdense
      circleCosArcCollapse_apply_criticalPoints hc hS
      (.of_homotopic .id homotopicRel_circleCosArcCollapse.homotopic.symm) Unit
  exact hX.augment_chain_circleCos_eq_zero_of_brownModel_cocycle_eq hdense hc S _ N hN

/-- The classes with coefficient `1` at every trajectory: between critical points of decreasing
index, which are the maximum and the minimum, they are fundamental classes of the finite discrete
trajectory space. -/
private theorem exists_isFundamentalClassRel_zeroEquiv_eq_one_circleCos
    (x y : criticalPoints 𝓘(ℝ) circleCos) :
    ∃ μ : ((TopPair.ofSubset (X := TopCat.of (hX.morseBrokenTrajectorySpace c x y))
        (hX.morseBrokenTrajectorySpaceBoundary c x y)).cubicalChainComplex R).homology
        ((manifoldMorseIndex 𝓘(ℝ) circleCos x : ℤ) -
          manifoldMorseIndex 𝓘(ℝ) circleCos y - 1).toNat,
      manifoldMorseIndex 𝓘(ℝ) circleCos y < manifoldMorseIndex 𝓘(ℝ) circleCos x →
        IsFundamentalClassRel μ ∧ ∀ a, IsRepresentingChain a μ →
          ∀ w, NormalizedCubicalChain.zeroEquiv _ R (a 0) w = 1 := by
  by_cases hxy : manifoldMorseIndex 𝓘(ℝ) circleCos y < manifoldMorseIndex 𝓘(ℝ) circleCos x
  · have hidx : manifoldMorseIndex 𝓘(ℝ) circleCos x = manifoldMorseIndex 𝓘(ℝ) circleCos y + 1 := by
      have := manifoldMorseIndex_circleCosMaxCrit_eq_add_one
      rcases eq_circleCosMaxCrit_or_eq_circleCosMinCrit x with rfl | rfl <;>
        rcases eq_circleCosMaxCrit_or_eq_circleCosMinCrit y with rfl | rfl <;> omega
    have h := hX.isMorseSmale_of_finrank_eq_one isMorse_circleCos (Module.finrank_self ℝ)
    have := h.finite_coe_morseBrokenTrajectorySpace (c := c) isMorse_circleCos hidx.le
    have : DiscreteTopology (TopCat.of (hX.morseBrokenTrajectorySpace c x y)) :=
      h.discreteTopology_morseBrokenTrajectorySpace isMorse_circleCos hidx.le
    obtain ⟨μ, hμ, hμ₁⟩ := exists_isFundamentalClassRel_forall_isRepresentingChain_zeroEquiv_eq
      (k := R) (X := TopCat.of (hX.morseBrokenTrajectorySpace c x y))
      (B := hX.morseBrokenTrajectorySpaceBoundary c x y) (toFinite _) (fun _ ↦ 1)
      (n := ((manifoldMorseIndex 𝓘(ℝ) circleCos x : ℤ) -
        manifoldMorseIndex 𝓘(ℝ) circleCos y - 1).toNat) (by omega)
    exact ⟨μ, fun _ ↦ ⟨hμ, fun a ha w ↦ (hμ₁ a ha w (by simp)).trans Units.val_one⟩⟩
  · exact ⟨0, fun h ↦ absurd h hxy⟩

include hdense in
/-- If a twisting chain system `S` of the cosine has coefficient `1` on both trajectories from the
maximum to the minimum, its `0`-chain there has augmentation `2`. When `2 ≠ 0`, its Barraud–Cornea
cocycle is therefore not that of a Brown model, by
`augment_chain_circleCos_eq_zero_of_brownModel_cocycle_eq`. -/
theorem augment_chain_circleCos_eq_two_of_forall_zeroEquiv_eq_one
    (S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ) circleCos ↦
      (manifoldMorseIndex 𝓘(ℝ) circleCos x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R)
    (hS : ∀ w, NormalizedCubicalChain.zeroEquiv _ R
      (S.chain circleCosMaxCrit circleCosMinCrit 0) w = 1) :
    NormalizedCubicalChain.augment _ R (S.chain circleCosMaxCrit circleCosMinCrit 0) = 2 := by
  have := (hX.isMorseSmale_of_finrank_eq_one isMorse_circleCos
    (Module.finrank_self ℝ)).finite_coe_morseBrokenTrajectorySpace (c := c) isMorse_circleCos
      manifoldMorseIndex_circleCosMaxCrit_eq_add_one.le
  have hcard : Nat.card (hX.morseBrokenTrajectorySpace c circleCosMaxCrit circleCosMinCrit) = 2 :=
    (Nat.card_eq_of_bijective _
      (hX.bijective_circleCosTrajectory (hdense circleCosMaxCrit circleCosMinCrit))).symm.trans
        (by simp)
  have haug := NormalizedCubicalChain.augment_eq_natCard_of_forall_zeroEquiv_eq_one (R := R)
    (X := hX.morseBrokenTrajectorySpace c circleCosMaxCrit circleCosMinCrit) hS
  exact_mod_cast haug.trans (congrArg Nat.cast hcard)

include hdense in
/-- **Representing fundamental classes of the trajectory spaces does not imply extending to the
Latour cells.** Over every commutative ring `R` with `2 ≠ 0`, such as `ℤ`, some twisting chain
system on the trajectory spaces of the cosine with coefficient `1` on both trajectories from the
maximum to the minimum represents fundamental classes of the trajectory spaces but does not extend
to the Latour cells. -/
theorem exists_representsFundamentalClasses_and_not_extendsToLatourCells_circleCos
    [Countable ι] (h2 : (2 : R) ≠ 0) :
    ∃ S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ) circleCos ↦
        (manifoldMorseIndex 𝓘(ℝ) circleCos x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R,
      hX.RepresentsFundamentalClasses hc S ∧
        (∀ w, NormalizedCubicalChain.zeroEquiv _ R
          (S.chain circleCosMaxCrit circleCosMinCrit 0) w = 1) ∧
        ¬ hX.ExtendsToLatourCells hc S := by
  have hidx := manifoldMorseIndex_circleCosMaxCrit_eq_add_one
  choose μ hμ using hX.exists_isFundamentalClassRel_zeroEquiv_eq_one_circleCos (c := c) (R := R)
  obtain ⟨S, hS⟩ := exists_isRepresenting_of_forall_morseBrokenTrajectorySpaceBoundary_eq_empty
    (hX := hX) hc hdense (fun x y _ ↦ hX.morseBrokenTrajectorySpaceBoundary_circleCos_eq_empty x y)
    μ
  have hone := (hμ circleCosMaxCrit circleCosMinCrit (by omega)).2 _
    ((TwistingChainSystem.isRepresenting_iff _ _).1 hS circleCosMaxCrit circleCosMinCrit (by omega))
  exact ⟨S, (hX.representsFundamentalClasses_iff hc).2 ⟨μ, fun x y hxy ↦ (hμ x y hxy).1, hS⟩, hone,
    fun hΓ ↦ h2 <|
      (hX.augment_chain_circleCos_eq_two_of_forall_zeroEquiv_eq_one hdense hc S hone).symm.trans
        (hX.augment_chain_circleCos_eq_zero_of_extendsToLatourCells hdense hc S hΓ)⟩

end IsAdaptedPseudoGradient

end TauCeti
