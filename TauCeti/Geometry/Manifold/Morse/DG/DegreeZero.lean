/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Basic
public import TauCeti.Geometry.Manifold.Morse.Boundary.Integral
public import TauCeti.Geometry.Manifold.Morse.DG.BarraudCornea
public import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Slice
public import TauCeti.Geometry.Manifold.Orientation.Basic
import TauCeti.Geometry.Manifold.Morse.Boundary.SignedAugmentation
import TauCeti.Geometry.Manifold.Morse.Boundary.SignedUniqueExtremum
import TauCeti.Geometry.Manifold.Morse.Boundary.UniqueExtremum
import TauCeti.Geometry.Manifold.Morse.CriticalPoints.Count

/-!
# The degree-zero part of the Barraud–Cornea cocycle

Let `f` be a Morse function on a compact boundaryless manifold `M`, with an adapted
pseudo-gradient `X`, and let `S` be a twisting chain system on the trajectory spaces `L(x, y)` of
`f`. Its Barraud–Cornea cocycle (`TauCeti.IsAdaptedPseudoGradient.barraudCorneaCocycle`) has as
entry at `(x, y)` the push-forward of the chain of `L(x, y)` into the chains `C^□_*(Ω_{y₀} Y; R)`
on the Moore loops, along the evaluation of broken trajectories into loops through a map
`θ : M → Y` that sends every critical point to `y₀`. This file computes the degree-zero
truncation of these entries, their image in the group ring `R[π₁(Y, y₀)]`
(`TauCeti.loopChainToGroupAlgebra`), which is the part of the cocycle seen by the classical complex
with local coefficients in the second page of its index spectral sequence.

* **The truncation of an entry counts loops.** The truncation of the entry at `(x, y)` only sees
  the `0`-chain `∑ r_u [u]` of `L(x, y)`, and it is `∑ r_u [θ ∘ u]`: every broken trajectory `u`
  contributes the class in `π₁(Y, y₀)` of the loop `θ ∘ u`, with the coefficient of `u`
  (`IsAdaptedPseudoGradient.loopChainToGroupAlgebra_barraudCorneaCocycle_m`).
* **Between consecutive indices it is the Morse differential with monodromy.** Under the
  Morse–Smale condition, if `ind x = ind y + 1`, the trajectory space `L(x, y)` is a finite set
  of unbroken trajectories from `x` to `y`, one point for each unparametrized trajectory
  (`IsAdaptedPseudoGradient.IsMorseSmale.finite_morseBrokenTrajectorySpace`,
  `IsAdaptedPseudoGradient.IsMorseSmale.natCard_morseBrokenTrajectorySpace`). If every trajectory
  carries the coefficient `1` in the chain of `S`, the truncated entry is the sum of the classes
  of the loops `θ ∘ u` over the trajectories `u`, and its augmentation is the number of
  trajectories. With coefficients in `ZMod 2` this is the coefficient of `y` in the mod-two Morse
  boundary of `x`
  (`IsMorseSmale.augmentation_loopChainToGroupAlgebra_barraudCorneaCocycle_m` and its form
  `..._eq_morseBoundaryCoeff`, in the namespace `TauCeti.IsAdaptedPseudoGradient`).

So the degree-zero part of the Barraud–Cornea cocycle is the Morse differential in which each
trajectory is weighted by the homotopy class of its loop. For instance, for the height function of
the circle, the two trajectories from the maximum to the minimum have loops of classes `g` and
`t g`, with `t` the image of a generator of `π₁(S¹)`, so the entry is `(1 + t) g` when both carry
the coefficient `1` (`TauCeti.fundamentalGroupHom_circleCosHalfLoop_neg_one` and
`TauCeti.IsAdaptedPseudoGradient.loopChainToGroupAlgebra_barraudCorneaCocycle_m_circleCos_eq_mul`,
in `TauCeti.Geometry.Manifold.Morse.DG.Circle.Basic`). With `θ` collapsing the upper arc (through
`π / 2`) between the critical points, `g = 1` and the entry is `1 + t` in `(ZMod 2)[π₁(S¹)]`
(in `TauCeti.Geometry.Manifold.Morse.DG.Circle.PathLoop`); collapsing the lower arc instead gives
`t g = 1` and the entry `1 + t⁻¹` (in `TauCeti.Geometry.Manifold.Morse.DG.Circle.TreeChange`).
For integral fundamental chains of the trajectory spaces the coefficients `r_u` are instead the
signs of the trajectories for orientations `𝔬` of the unstable manifolds, and the augmentation of
the truncated entry is the coefficient of `y` in the integral Morse boundary of `x` (in the
namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`,
`augmentation_loopChainToGroupAlgebra_barraudCorneaCocycle_m_eq_signedMorseBoundaryCoeff`).

* **At a unique minimum the augmentation vanishes modulo two.** If `q` is the only critical point
  of index `0`, every critical point of index `1` has exactly two trajectories to `q`
  (`IsAdaptedPseudoGradient.IsMorseSmale.ncard_morseTrajectorySlice_eq_two_of_unique_index_zero`).
  So with every trajectory weighted `1` and `2 = 0` in the coefficients, every entry `m x q` of the
  cocycle ending at `q` has augmentation zero: in index `1` it counts the two trajectories, and in
  every other index it has nonzero degree
  (`IsMorseSmale.loopChainAugmentation_barraudCorneaCocycle_m_eq_zero_of_unique_index_zero`). This
  is the condition on the cocycle at the lowest critical point in the reduction of the path-loop
  hypothesis of the Morse Brown model to that point (in the namespace
  `TauCeti.IsAdaptedPseudoGradient`,
  `exists_rowFiniteTwistedDifferential_eq_and_linearCombination_add_eq_of_augmentation`).
* **With integral signs it vanishes over every ring.** If instead every trajectory carries its
  sign, the two trajectories from a critical point of index `1` to `q` carry opposite signs
  (`IsAdaptedPseudoGradient.IsMorseSmale.signedMorseBoundaryCoeff_eq_zero_of_unique_index_zero`),
  so every entry `m x q` has augmentation zero with no condition on `2` (in the namespace
  `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`,
  `loopChainAugmentation_barraudCorneaCocycle_m_eq_zero_of_unique_index_zero_of_trajectorySign`).
* **At a unique maximum.** Dually, if `p` is the only critical point of index `n = dim M`, there
  are exactly two trajectories from `p` to each critical point of index `n - 1` (in the namespace
  `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`,
  `ncard_morseTrajectorySlice_eq_two_of_unique_index_finrank`). So modulo two every entry `m p y`
  of the cocycle starting at `p` has augmentation zero
  (`IsMorseSmale.loopChainAugmentation_barraudCorneaCocycle_m_eq_zero_of_unique_index_finrank`).
  With integral signs the two trajectories cancel when `M` is orientable
  (`IsAdaptedPseudoGradient.IsMorseSmale.signedMorseBoundaryCoeff_eq_zero_of_unique_index_finrank`),
  and then every entry `m p y` has augmentation zero over every commutative ring (in the namespace
  `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`,
  `loopChainAugmentation_barraudCorneaCocycle_m_eq_zero_of_unique_index_finrank_of_trajectorySign`).
  On the real projective plane the two trajectories from the maximum to the saddle carry the same
  sign, so the orientability hypothesis cannot be dropped.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `loopChainToGroupAlgebra_barraudCorneaCocycle_m`: the truncated entry is the sum, over the
  points `u` of the `0`-chain of `L(x, y)`, of the classes of the loops `θ ∘ u`.
* `IsMorseSmale.augmentation_loopChainToGroupAlgebra_barraudCorneaCocycle_m`: between consecutive
  indices, for a chain giving every trajectory the coefficient `1`, the truncated entry has
  augmentation the number of trajectories.
* `IsMorseSmale.augmentation_loopChainToGroupAlgebra_barraudCorneaCocycle_m_eq_morseBoundaryCoeff`:
  modulo two, it is the coefficient of the Morse boundary.
* `IsMorseSmale.loopChainAugmentation_barraudCorneaCocycle_m_eq_zero_of_unique_index_zero`: if `q`
  is the only critical point of index `0`, then modulo two every entry of the cocycle ending at `q`
  has augmentation zero.
* `IsMorseSmale.loopChainAugmentation_barraudCorneaCocycle_m_eq_zero_of_unique_index_finrank`: if
  `p` is the only critical point of index `n = dim M`, then modulo two every entry of the cocycle
  starting at `p` has augmentation zero.

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`, with integral signs:

* `augmentation_loopChainToGroupAlgebra_barraudCorneaCocycle_m_eq_signedMorseBoundaryCoeff`:
  between consecutive indices, for a chain giving every trajectory its sign, the truncated entry
  has augmentation the coefficient of the integral Morse boundary.
* `loopChainAugmentation_barraudCorneaCocycle_m_eq_zero_of_unique_index_zero_of_trajectorySign`:
  if `q` is the only critical point of index `0` and the trajectories carry their signs, then every
  entry of the cocycle ending at `q` has augmentation zero, over every commutative ring.
* `loopChainAugmentation_barraudCorneaCocycle_m_eq_zero_of_unique_index_finrank_of_trajectorySign`:
  if `M` is orientable, `p` is the only critical point of index `n = dim M` and the trajectories
  carry their signs, then every entry of the cocycle starting at `p` has augmentation zero, over
  every commutative ring.

## References

* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. (2) 166 (2007), 657–722, §2.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 3 and 5.
-/

public section

open Set
open scoped ContDiff Manifold

universe u

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}

namespace IsAdaptedPseudoGradient

variable (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ} (hf : IsMorse 𝓘(ℝ, E) f)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  {Y : Type u} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  {R : Type u} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  {ind : criticalPoints 𝓘(ℝ, E) f → ℤ} (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)

/-- **The truncated Barraud–Cornea cocycle counts loops.** The image in the group ring
`R[π₁(Y, y₀)]` of the entry at `(x, y)` of the Barraud–Cornea cocycle of `S` only sees the
`0`-chain `∑ r_u [u]` of the trajectory space `L(x, y)` in the chain of `S`: it is `∑ r_u [θ ∘ u]`,
each broken trajectory `u` contributing the class of its loop with the coefficient of `u`. -/
theorem loopChainToGroupAlgebra_barraudCorneaCocycle_m
    (S : TwistingChainSystem ind (hX.morseBrokenTrajectorySpaceComp hc) R)
    (x y : criticalPoints 𝓘(ℝ, E) f) :
    loopChainToGroupAlgebra Y y₀ R ((hX.barraudCorneaCocycle hf hdense hθ hc S).m x y) =
      (NormalizedCubicalChain.zeroEquiv _ R (S.chain x y 0)).sum fun w r ↦
        MonoidAlgebra.single (MooreLoopSpace.fundamentalGroupHom y₀
          (hX.morseLoopEvaluation hf hdense hθ x y
            (ContinuousMap.inclusion (morseBrokenTrajectorySpace_subset _ _) w))) r := by
  rw [barraudCorneaCocycle_m, loopChainToGroupAlgebra_cubicalChainSumMap]
  simp only [ContinuousMap.comp_apply]

namespace IsMorseSmale

variable {hX}

omit [Fintype (criticalPoints 𝓘(ℝ, E) f)] in
include hf hdense in
/-- Between critical points of consecutive index, the trajectory space has one point for each
unparametrized trajectory, also when no level of `c` lies between them: then there is no
trajectory at all. -/
private theorem natCard_morseBrokenTrajectorySpace_of_eq_add_one (h : hX.IsMorseSmale)
    {x y : criticalPoints 𝓘(ℝ, E) f}
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1) :
    Nat.card (hX.morseBrokenTrajectorySpace c x y) =
      Nat.card (Quotient (Flow.connectingOrbitSetoid hX.flow x y)) := by
  have hxy : (x : M) ≠ y := fun hxy ↦ by rw [hxy] at hind; omega
  by_cases hlt : f y < f x
  · -- A level of `c` lies between `f y` and `f x`, since the levels are dense there.
    obtain ⟨m, hm⟩ := exists_between hlt
    obtain ⟨-, hmc, i, rfl⟩ := mem_closure_iff.1 (hdense x y hm) _ isOpen_Ioo hm
    exact h.natCard_morseBrokenTrajectorySpace hf
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 x.property)
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 y.property) hxy hind.le ⟨i, hmc⟩
  · -- Without a drop in value there are no trajectories at all.
    have hL : IsEmpty (hX.morseBrokenTrajectorySpace c x y) :=
      ⟨fun w ↦ hlt (value_lt_of_mem_morseBrokenTrajectorySpace w.property)⟩
    rw [Nat.card_of_isEmpty, hX.natCard_orbitQuotient_eq_ncard_morseTrajectorySlice,
      eq_empty_of_forall_notMem fun z hz ↦ hlt (hX.value_lt_of_mem_morseTrajectorySlice hxy hz),
      ncard_empty]

/-- **Between consecutive indices the truncated Barraud–Cornea cocycle counts trajectories.**
Under the Morse–Smale condition, let `ind x = ind y + 1`, and let the chain of `S` give every
trajectory from `x` to `y` the coefficient `1`. Then the truncation of the entry at `(x, y)`, the
sum of the classes of the loops of the trajectories, has as augmentation the number of
unparametrized trajectories from `x` to `y`. -/
theorem augmentation_loopChainToGroupAlgebra_barraudCorneaCocycle_m (h : hX.IsMorseSmale)
    (S : TwistingChainSystem ind (hX.morseBrokenTrajectorySpaceComp hc) R)
    {x y : criticalPoints 𝓘(ℝ, E) f}
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1)
    (hS : ∀ w, NormalizedCubicalChain.zeroEquiv _ R (S.chain x y 0) w = 1) :
    MonoidAlgebra.augmentation R (FundamentalGroup Y y₀)
        (loopChainToGroupAlgebra Y y₀ R ((hX.barraudCorneaCocycle hf hdense hθ hc S).m x y)) =
      Nat.card (Quotient (Flow.connectingOrbitSetoid hX.flow x y)) := by
  rw [loopChainToGroupAlgebra_barraudCorneaCocycle_m, map_finsuppSum]
  simp only [MonoidAlgebra.augmentation_single]
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  set a := NormalizedCubicalChain.zeroEquiv _ R (S.chain x y 0)
  -- Every trajectory has the nonzero coefficient `1`, so the support of `a` is everything.
  have hsupp : (a.support : Set (hX.morseBrokenTrajectorySpace c x y)) = univ :=
    eq_univ_of_forall fun w ↦ by simp [hS w]
  rw [← natCard_morseBrokenTrajectorySpace_of_eq_add_one hf hdense h hind, ← ncard_univ, ← hsupp]
  simp [Finsupp.sum, hS]

/-- **Modulo two the truncated Barraud–Cornea cocycle is the Morse differential.** Under the
Morse–Smale condition, let `ind x = ind y + 1`, and let the chain of `S`, with coefficients in
`ZMod 2`, give every trajectory from `x` to `y` the coefficient `1`, as the chain of the finite set
`L(x, y)` with every point weighted `1` does. Then the augmentation of the truncation of the entry
at `(x, y)` is the coefficient of `y` in the mod-two Morse boundary of `x`. -/
theorem augmentation_loopChainToGroupAlgebra_barraudCorneaCocycle_m_eq_morseBoundaryCoeff
    {Y : Type} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
    (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀) (h : hX.IsMorseSmale)
    (S : TwistingChainSystem ind (hX.morseBrokenTrajectorySpaceComp hc) (ZMod 2))
    {x y : criticalPoints 𝓘(ℝ, E) f}
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1)
    (hS : ∀ w, NormalizedCubicalChain.zeroEquiv _ (ZMod 2) (S.chain x y 0) w = 1) :
    MonoidAlgebra.augmentation (ZMod 2) (FundamentalGroup Y y₀)
        (loopChainToGroupAlgebra Y y₀ (ZMod 2)
          ((hX.barraudCorneaCocycle hf hdense hθ hc S).m x y)) =
      h.morseBoundaryCoeff hf x y := by
  rw [h.augmentation_loopChainToGroupAlgebra_barraudCorneaCocycle_m hf hdense hθ hc S hind hS,
    h.morseBoundaryCoeff_eq_natCard hf hind]

/-- **At a unique minimum the cocycle has augmentation zero modulo two.** Under the Morse–Smale
condition, let the index of the twisting chain system `S` be the Morse index, let `2 = 0` in `R`,
and let `q` be the only critical point of index `0`. If the chain of `S` gives every trajectory
ending at `q` from a critical point of index `1` the coefficient `1`, as the mod-two fundamental
chains of the finite trajectory spaces do, then every entry `m x q` of the Barraud–Cornea cocycle
ending at `q` has augmentation zero: from a critical point of index `1` there are exactly two
trajectories to `q`, and every other entry has nonzero degree. -/
theorem loopChainAugmentation_barraudCorneaCocycle_m_eq_zero_of_unique_index_zero
    (h : hX.IsMorseSmale) (hind : ∀ x, ind x = manifoldMorseIndex 𝓘(ℝ, E) f x)
    (h2 : (2 : R) = 0) (S : TwistingChainSystem ind (hX.morseBrokenTrajectorySpaceComp hc) R)
    {q : criticalPoints 𝓘(ℝ, E) f}
    (huniq : ∀ y, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f y = 0 → manifoldMorseIndex 𝓘(ℝ, E) f y = 0 → y = q)
    (hS : ∀ x : criticalPoints 𝓘(ℝ, E) f,
      manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f q + 1 →
      ∀ w, NormalizedCubicalChain.zeroEquiv _ R (S.chain x q 0) w = 1)
    (x : criticalPoints 𝓘(ℝ, E) f) :
    loopChainAugmentation Y y₀ R ((hX.barraudCorneaCocycle hf hdense hθ hc S).m x q) = 0 := by
  by_cases hxq : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f q + 1
  · -- `q` has index `0`, so `x` has index `1` and there are two trajectories from `x` to `q`.
    have hq := manifoldMorseIndex_eq_zero_of_unique_index_zero (hf.contMDiff.of_le (by simp)) huniq
    rw [← augmentation_loopChainToGroupAlgebra,
      h.augmentation_loopChainToGroupAlgebra_barraudCorneaCocycle_m hf hdense hθ hc S hxq
        (hS x hxq),
      hX.natCard_orbitQuotient_eq_ncard_morseTrajectorySlice,
      h.ncard_morseTrajectorySlice_eq_two_of_unique_index_zero hf
        (mem_criticalPoints_iff_mfderiv_eq_zero.1 x.property) (by omega) huniq]
    exact_mod_cast h2
  · -- Otherwise the entry has nonzero degree, which the augmentation kills.
    exact (loopChainAugmentation Y y₀ R).map_eq_zero_of_mem_ne_zero
      ((hX.barraudCorneaCocycle hf hdense hθ hc S).mem_graded x q) (by rw [hind, hind]; omega)

/-- **At a unique maximum the cocycle has augmentation zero modulo two.** Under the Morse–Smale
condition, let the index of the twisting chain system `S` be the Morse index, let `2 = 0` in `R`,
and let `p` be the only critical point of index `n = dim M`. If the chain of `S` gives every
trajectory from `p` to a critical point of index `n - 1` the coefficient `1`, as the mod-two
fundamental chains of the finite trajectory spaces do, then every entry `m p y` of the
Barraud–Cornea cocycle starting at `p` has augmentation zero: to a critical point of index `n - 1`
there are exactly two trajectories from `p`, and every other entry has nonzero degree. -/
theorem loopChainAugmentation_barraudCorneaCocycle_m_eq_zero_of_unique_index_finrank
    (h : hX.IsMorseSmale) (hind : ∀ x, ind x = manifoldMorseIndex 𝓘(ℝ, E) f x)
    (h2 : (2 : R) = 0) (S : TwistingChainSystem ind (hX.morseBrokenTrajectorySpaceComp hc) R)
    {p : criticalPoints 𝓘(ℝ, E) f} (hp : manifoldMorseIndex 𝓘(ℝ, E) f p = Module.finrank ℝ E)
    (huniq : ∀ y, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f y = 0 →
      manifoldMorseIndex 𝓘(ℝ, E) f y = Module.finrank ℝ E → y = p)
    (hS : ∀ y : criticalPoints 𝓘(ℝ, E) f,
      manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f y + 1 →
      ∀ w, NormalizedCubicalChain.zeroEquiv _ R (S.chain p y 0) w = 1)
    (y : criticalPoints 𝓘(ℝ, E) f) :
    loopChainAugmentation Y y₀ R ((hX.barraudCorneaCocycle hf hdense hθ hc S).m p y) = 0 := by
  by_cases hpy : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f y + 1
  · -- `y` has index `n - 1`, and there are two trajectories from `p` to `y`.
    rw [← augmentation_loopChainToGroupAlgebra,
      h.augmentation_loopChainToGroupAlgebra_barraudCorneaCocycle_m hf hdense hθ hc S hpy
        (hS y hpy),
      hX.natCard_orbitQuotient_eq_ncard_morseTrajectorySlice,
      h.ncard_morseTrajectorySlice_eq_two_of_unique_index_finrank hf
        (mem_criticalPoints_iff_mfderiv_eq_zero.1 y.property) (by omega) huniq]
    exact_mod_cast h2
  · -- Otherwise the entry has nonzero degree, which the augmentation kills.
    exact (loopChainAugmentation Y y₀ R).map_eq_zero_of_mem_ne_zero
      ((hX.barraudCorneaCocycle hf hdense hθ hc S).mem_graded p y) (by rw [hind, hind]; omega)

/-- **Between consecutive indices the truncated Barraud–Cornea cocycle is the integral Morse
differential.** Under the Morse–Smale condition, let `ind x = ind y + 1`, and let the chain of `S`
give every trajectory from `x` to `y` its sign for the orientations `𝔬`, as the fundamental chains
of the oriented trajectory spaces of index difference one do. Then the augmentation of the
truncation of the entry at `(x, y)` is the coefficient of `y` in the integral Morse boundary of
`x`, the signed count of the trajectories. -/
theorem augmentation_loopChainToGroupAlgebra_barraudCorneaCocycle_m_eq_signedMorseBoundaryCoeff
    (h : hX.IsMorseSmale) (S : TwistingChainSystem ind (hX.morseBrokenTrajectorySpaceComp hc) R)
    (𝔬 : MorseOrientation f X) {x y : criticalPoints 𝓘(ℝ, E) f}
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1)
    (hS : ∀ w, NormalizedCubicalChain.zeroEquiv _ R (S.chain x y 0) w =
      hX.trajectorySign (𝔬.chart x) (𝔬.chart y) (𝔬.orientation x) (𝔬.orientation y) hind
        (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense x y) hind w)) :
    MonoidAlgebra.augmentation R (FundamentalGroup Y y₀)
        (loopChainToGroupAlgebra Y y₀ R ((hX.barraudCorneaCocycle hf hdense hθ hc S).m x y)) =
      hX.signedMorseBoundaryCoeff 𝔬 x y := by
  have := (h.finite_morseTrajectorySlice hf hind).to_subtype
  set a := NormalizedCubicalChain.zeroEquiv _ R (S.chain x y 0)
  rw [loopChainToGroupAlgebra_barraudCorneaCocycle_m, map_finsuppSum]
  simp only [MonoidAlgebra.augmentation_single]
  -- The sum over the support of `a` is the sum of all its values, the signs of the trajectories.
  rw [Finsupp.sum, ← finsum_eq_sum_of_support_subset a (Finsupp.fun_support_eq a).subset,
    finsum_congr hS, finsum_comp_equiv (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense x y) hind)
      (f := fun z : hX.morseTrajectorySlice x y ↦ ((hX.trajectorySign (𝔬.chart x) (𝔬.chart y)
        (𝔬.orientation x) (𝔬.orientation y) hind z : ℤ) : R)),
    signedMorseBoundaryCoeff_of_morseIndex_eq_add_one hind, signedTrajectoryCount_def,
    ← finsum_set_coe_eq_finsum_mem]
  exact (map_finsum (Int.castRingHom R) (Set.toFinite _)).symm

/-- **At a unique minimum the cocycle has augmentation zero.** Under the Morse–Smale condition, let
the index of the twisting chain system `S` be the Morse index, and let `q` be the only critical
point of index `0`. If the chain of `S` gives every trajectory ending at `q` from a critical point
of index `1` its sign for the orientations `𝔬`, as the integral fundamental chains of the oriented
trajectory spaces do, then every entry `m x q` of the Barraud–Cornea cocycle ending at `q` has
augmentation zero, with coefficients in any commutative ring: from a critical point of index `1`
the two trajectories to `q` carry opposite signs, and every other entry has nonzero degree. -/
theorem loopChainAugmentation_barraudCorneaCocycle_m_eq_zero_of_unique_index_zero_of_trajectorySign
    (h : hX.IsMorseSmale) (hind : ∀ x, ind x = manifoldMorseIndex 𝓘(ℝ, E) f x)
    (S : TwistingChainSystem ind (hX.morseBrokenTrajectorySpaceComp hc) R)
    (𝔬 : MorseOrientation f X) {q : criticalPoints 𝓘(ℝ, E) f}
    (huniq : ∀ y, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f y = 0 → manifoldMorseIndex 𝓘(ℝ, E) f y = 0 → y = q)
    (hS : ∀ (x : criticalPoints 𝓘(ℝ, E) f)
      (hxq : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f q + 1) (w),
      NormalizedCubicalChain.zeroEquiv _ R (S.chain x q 0) w =
        hX.trajectorySign (𝔬.chart x) (𝔬.chart q) (𝔬.orientation x) (𝔬.orientation q) hxq
          (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense x q) hxq w))
    (x : criticalPoints 𝓘(ℝ, E) f) :
    loopChainAugmentation Y y₀ R ((hX.barraudCorneaCocycle hf hdense hθ hc S).m x q) = 0 := by
  by_cases hxq : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f q + 1
  · -- In index `1` the augmentation is the integral boundary coefficient, which vanishes at `q`.
    rw [← augmentation_loopChainToGroupAlgebra,
      h.augmentation_loopChainToGroupAlgebra_barraudCorneaCocycle_m_eq_signedMorseBoundaryCoeff hf
        hdense hθ hc S 𝔬 hxq (hS x hxq),
      h.signedMorseBoundaryCoeff_eq_zero_of_unique_index_zero hf 𝔬 huniq, Int.cast_zero]
  · -- Otherwise the entry has nonzero degree, which the augmentation kills.
    exact (loopChainAugmentation Y y₀ R).map_eq_zero_of_mem_ne_zero
      ((hX.barraudCorneaCocycle hf hdense hθ hc S).mem_graded x q) (by rw [hind, hind]; omega)

/-- **At a unique maximum of an orientable manifold the cocycle has augmentation zero.** Under
the Morse–Smale condition, let `M` be orientable, let the index of the twisting chain system `S` be
the Morse index, and let `p` be the only critical point of index `n = dim M`. If the chain of `S`
gives every trajectory from `p` to a critical point of index `n - 1` its sign for the orientations
`𝔬`, as the integral fundamental chains of the oriented trajectory spaces do, then every entry
`m p y` of the Barraud–Cornea cocycle starting at `p` has augmentation zero, with coefficients in
any commutative ring: the orientation of `M` makes the two trajectories from `p` to a critical
point of index `n - 1` cancel, and every other entry has nonzero degree. On the real projective
plane the two trajectories from the maximum to the saddle carry the same sign, so orientability
cannot be dropped. -/
theorem
    loopChainAugmentation_barraudCorneaCocycle_m_eq_zero_of_unique_index_finrank_of_trajectorySign
    [Orientable 𝓘(ℝ, E) M] (h : hX.IsMorseSmale)
    (hind : ∀ x, ind x = manifoldMorseIndex 𝓘(ℝ, E) f x)
    (S : TwistingChainSystem ind (hX.morseBrokenTrajectorySpaceComp hc) R)
    (𝔬 : MorseOrientation f X) {p : criticalPoints 𝓘(ℝ, E) f}
    (hp : manifoldMorseIndex 𝓘(ℝ, E) f p = Module.finrank ℝ E)
    (huniq : ∀ y, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f y = 0 →
      manifoldMorseIndex 𝓘(ℝ, E) f y = Module.finrank ℝ E → y = p)
    (hS : ∀ (y : criticalPoints 𝓘(ℝ, E) f)
      (hpy : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f y + 1) (w),
      NormalizedCubicalChain.zeroEquiv _ R (S.chain p y 0) w =
        hX.trajectorySign (𝔬.chart p) (𝔬.chart y) (𝔬.orientation p) (𝔬.orientation y) hpy
          (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense p y) hpy w))
    (y : criticalPoints 𝓘(ℝ, E) f) :
    loopChainAugmentation Y y₀ R ((hX.barraudCorneaCocycle hf hdense hθ hc S).m p y) = 0 := by
  by_cases hpy : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f y + 1
  · -- In index `n - 1` the augmentation is the integral boundary coefficient, which vanishes.
    rw [← augmentation_loopChainToGroupAlgebra,
      h.augmentation_loopChainToGroupAlgebra_barraudCorneaCocycle_m_eq_signedMorseBoundaryCoeff hf
        hdense hθ hc S 𝔬 hpy (hS y hpy),
      h.signedMorseBoundaryCoeff_eq_zero_of_unique_index_finrank hf 𝔬 hp huniq, Int.cast_zero]
  · -- Otherwise the entry has nonzero degree, which the augmentation kills.
    exact (loopChainAugmentation Y y₀ R).map_eq_zero_of_mem_ne_zero
      ((hX.barraudCorneaCocycle hf hdense hθ hc S).mem_graded p y) (by rw [hind, hind]; omega)

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
