/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.FundamentalChain
public import TauCeti.Geometry.Manifold.Morse.Boundary.OneDimensional
public import TauCeti.Geometry.Manifold.Morse.DG.Circle.PathLoop
public import TauCeti.Geometry.Manifold.Morse.DG.Unbroken
public import TauCeti.Geometry.Manifold.Orientation.AddCircle
import TauCeti.Geometry.Manifold.Morse.Boundary.AddCircle

/-!
# The integral representing chain system of the height function of the circle

Let `X` be a pseudo-gradient adapted to the height function `circleCos` of the circle
`S¹ = ℝ ⧸ 2πℤ`, with its maximum at `0`, of Morse index `1`, and its minimum at `π`, of Morse
index `0`. Its trajectory space from the maximum to the minimum has two points, the trajectories
through the two half-circles (`TauCeti.IsAdaptedPseudoGradient.bijective_circleCosTrajectory`).
This file computes the integral twisting chain systems on the trajectory spaces which give each
trajectory its sign for a choice `𝔬` of orientations of the unstable manifolds, the representing
chain systems of the oriented trajectory spaces.

* **Such a system exists**, for every choice of orientations and every coefficient ring
  (`TauCeti.IsAdaptedPseudoGradient.exists_twistingChainSystem_circleCos`): the circle has no
  critical points whose indices differ by two, so no trajectory breaks, and the generic
  construction `IsMorseSmale.exists_twistingChainSystem_zeroEquiv_eq_trajectorySign` applies.
* **Its `0`-chain is the two signed points.** The two trajectories leave the maximum in opposite
  directions, so they have opposite signs: the `0`-chain of such a system on the trajectory space
  from the maximum to the minimum takes the values `r` and `-r` at the trajectories `γ₊` and `γ₋`
  through the upper and the lower half-circle, for a unit `r = ±1` of `ℤ`
  (`TauCeti.IsAdaptedPseudoGradient.exists_zeroEquiv_chain_circleCos_eq`), so it is
  `r ([γ₊] - [γ₋])`. Indeed the trajectory
  through a point `z` of the level `cos = 0` has sign `ε η sgn(-sin z)`, where `ε` is the
  fundamental sign of the maximum for the orientation of the circle and `η` the augmentation sign
  of the minimum (`TauCeti.IsAdaptedPseudoGradient.trajectorySign_coe_of_mvfderiv_eq`), and the two
  trajectories cross this level at `π / 2` and `-π / 2`, where `-sin` takes the values `-1` and
  `1`.

So the hypotheses on the coefficients of the twisting chain system in the computation of the DG
Morse homology of the circle hold for the integral representing systems. In particular, with
coefficients in the chains `C_*(Ω₀ S¹; R)` on the Moore loops of the circle, the DG local system of
the path fibration, the DG Morse complex of such a system has the homology of a point
(`TauCeti.IsAdaptedPseudoGradient.exists_twistedDifferential_eq_circleCos_of_trajectorySign`).
Through the collapse of the upper half-circle its Barraud–Cornea cocycle is the twisted Morse
differential `r (1 - t)` of the circle, with `t` the class of the loop once around the circle
(`loopChainToGroupAlgebra_barraudCorneaCocycle_m_circleCos_eq_single_sub_single`).

The lemmas in the namespace `TauCeti.IsAdaptedPseudoGradient` are abbreviated above where their
full names would not fit.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `exists_twistingChainSystem_circleCos`: an integral twisting chain system giving each trajectory
  its sign exists.
* `exists_zeroEquiv_chain_circleCos_eq`: its `0`-chain from the maximum to the minimum takes the
  values `r` and `-r` at the two trajectories, with `r = ±1`.
* `augment_chain_circleCos_eq_zero`: a `0`-chain with opposite values at the two trajectories has
  augmentation zero.
* `exists_twistedDifferential_eq_circleCos_of_trajectorySign`: its DG Morse complex with
  coefficients in `C_*(Ω₀ S¹; R)` has the homology of a point.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §5.2 (the representing chain
  systems, with their orientations (5.11)).
-/

public section

open Set
open scoped Manifold Real

namespace TauCeti

namespace IsAdaptedPseudoGradient

local instance morseDGCircleSignedTwoPiPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

variable {X : (x : AddCircle (2 * π)) → TangentSpace 𝓘(ℝ) x}
  (hX : IsAdaptedPseudoGradient circleCos X) {ι : Type*} {c : ι → ℝ} {R : Type*} [CommRing R]

/-- **The sign of a trajectory of the cosine.** The trajectory from the maximum to the minimum
through the class of `t` has sign `ε η sgn(-sin t)`, where `ε` is the fundamental sign of the
maximum for the positive orientation of the circle and `η` the augmentation sign of the minimum:
the derivative of the cosine in the positive direction is `-sin t`. -/
private theorem trajectorySign_circleCos_coe (𝔬 : MorseOrientation circleCos X) {t : ℝ}
    (hz : ((t : ℝ) : AddCircle (2 * π)) ∈
      hX.flow.unstableSet (circleCosMaxCrit : AddCircle (2 * π)) ∩
        hX.flow.stableSet (circleCosMinCrit : AddCircle (2 * π))) :
    hX.trajectorySign (𝔬.chart circleCosMaxCrit) (𝔬.chart circleCosMinCrit)
        (𝔬.orientation circleCosMaxCrit) (𝔬.orientation circleCosMinCrit)
        manifoldMorseIndex_circleCosMaxCrit_eq_add_one (t : AddCircle (2 * π)) =
      hX.fundamentalSign 𝔬
          ((AddCircle.orientation (2 * π)).reindex (finCongr (Module.finrank_self ℝ).symm))
          circleCosMaxCrit *
        𝔬.augmentationSign circleCosMinCrit * (SignType.sign (-Real.sin t) : ℤ) :=
  hX.trajectorySign_coe_of_mvfderiv_eq isMorse_circleCos 𝔬 _ hz (mvfderiv_circleCos_coe t)

/-- On the middle level `cos = 0` of the trajectories from the maximum to the minimum, a point is
`π / 2` or `-π / 2`. -/
private theorem eq_or_eq_neg_of_mem_morseTrajectorySlice {z : AddCircle (2 * π)}
    (hz : z ∈ hX.morseTrajectorySlice (circleCosMaxCrit : AddCircle (2 * π))
      (circleCosMinCrit : AddCircle (2 * π))) :
    z = ((π / 2 : ℝ) : AddCircle (2 * π)) ∨ z = ((-(π / 2) : ℝ) : AddCircle (2 * π)) := by
  have hcos : circleCos z = 0 := by
    rw [(hX.mem_morseTrajectorySlice.1 hz).2.2, coe_circleCosMaxCrit, coe_circleCosMinCrit,
      circleCos_zero, circleCos_pi]
    norm_num
  simpa [Real.arccos_zero] using
    eq_or_eq_neg_arccos_of_circleCos_eq hcos (by norm_num) (by norm_num)

/-- **The signs of the two trajectories of the cosine.** A trajectory from the maximum to the
minimum crosses the middle level `cos = 0` at `π / 2`, where its sign is `-ε η`, or at `-π / 2`,
where its sign is `ε η`; here `ε` is the fundamental sign of the maximum for the positive
orientation of the circle and `η` the augmentation sign of the minimum. -/
private theorem trajectorySign_circleCos_of_mem_morseTrajectorySlice
    (𝔬 : MorseOrientation circleCos X) {z : AddCircle (2 * π)}
    (hz : z ∈ hX.morseTrajectorySlice (circleCosMaxCrit : AddCircle (2 * π))
      (circleCosMinCrit : AddCircle (2 * π))) :
    z = ((π / 2 : ℝ) : AddCircle (2 * π)) ∧
        hX.trajectorySign (𝔬.chart circleCosMaxCrit) (𝔬.chart circleCosMinCrit)
            (𝔬.orientation circleCosMaxCrit) (𝔬.orientation circleCosMinCrit)
            manifoldMorseIndex_circleCosMaxCrit_eq_add_one z =
          -(hX.fundamentalSign 𝔬
              ((AddCircle.orientation (2 * π)).reindex (finCongr (Module.finrank_self ℝ).symm))
              circleCosMaxCrit * 𝔬.augmentationSign circleCosMinCrit) ∨
      z = ((-(π / 2) : ℝ) : AddCircle (2 * π)) ∧
        hX.trajectorySign (𝔬.chart circleCosMaxCrit) (𝔬.chart circleCosMinCrit)
            (𝔬.orientation circleCosMaxCrit) (𝔬.orientation circleCosMinCrit)
            manifoldMorseIndex_circleCosMaxCrit_eq_add_one z =
          hX.fundamentalSign 𝔬
              ((AddCircle.orientation (2 * π)).reindex (finCongr (Module.finrank_self ℝ).symm))
              circleCosMaxCrit * 𝔬.augmentationSign circleCosMinCrit := by
  have hsub := hX.morseTrajectorySlice_subset _ _ hz
  rcases hX.eq_or_eq_neg_of_mem_morseTrajectorySlice hz with rfl | rfl
  · refine Or.inl ⟨rfl, ?_⟩
    rw [hX.trajectorySign_circleCos_coe 𝔬 hsub, Real.sin_pi_div_two,
      sign_neg (by norm_num : (-1 : ℝ) < 0)]
    simp
  · refine Or.inr ⟨rfl, ?_⟩
    rw [hX.trajectorySign_circleCos_coe 𝔬 hsub, Real.sin_neg, Real.sin_pi_div_two, neg_neg,
      sign_pos (by norm_num : (0 : ℝ) < 1)]
    simp

/-- The product of the fundamental sign of the maximum and the augmentation sign of the minimum
is a unit of `ℤ`. -/
private theorem isUnit_fundamentalSign_mul_augmentationSign_circleCos
    (𝔬 : MorseOrientation circleCos X) :
    IsUnit (hX.fundamentalSign 𝔬
      ((AddCircle.orientation (2 * π)).reindex (finCongr (Module.finrank_self ℝ).symm))
      circleCosMaxCrit * 𝔬.augmentationSign circleCosMinCrit) := by
  rcases fundamentalSign_eq_one_or_eq_neg_one (hX := hX) (𝔬 := 𝔬)
      (oM := (AddCircle.orientation (2 * π)).reindex (finCongr (Module.finrank_self ℝ).symm))
      (p := circleCosMaxCrit) (by simp) with hf | hf <;>
    rcases 𝔬.augmentationSign_eq_one_or_eq_neg_one (q := circleCosMinCrit) (by simp) with
      ha | ha <;> simp [hf, ha]

variable (hdense : ∀ x y : criticalPoints 𝓘(ℝ) circleCos,
    Ioo (circleCos y) (circleCos x) ⊆ closure (range c))
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ) circleCos), c i ≠ circleCos x)

/-- **An integral representing chain system of the cosine exists.** For every pseudo-gradient
adapted to the cosine on the circle, every choice `𝔬` of orientations of the unstable manifolds and
every commutative ring `R`, some twisting chain system on the trajectory spaces, graded by the
Morse index, gives each trajectory between critical points of consecutive index its sign for `𝔬`.
The circle has no critical points whose indices differ by two, so no trajectory breaks. -/
theorem exists_twistingChainSystem_circleCos (𝔬 : MorseOrientation circleCos X) :
    ∃ S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ) circleCos ↦
        (manifoldMorseIndex 𝓘(ℝ) circleCos x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R,
      ∀ (x y : criticalPoints 𝓘(ℝ) circleCos)
        (hxy : manifoldMorseIndex 𝓘(ℝ) circleCos x = manifoldMorseIndex 𝓘(ℝ) circleCos y + 1)
        (w : hX.morseBrokenTrajectorySpace c x y),
        NormalizedCubicalChain.zeroEquiv _ R (S.chain x y 0) w =
          hX.trajectorySign (𝔬.chart x) (𝔬.chart y) (𝔬.orientation x) (𝔬.orientation y) hxy
            ((hX.isMorseSmale_of_finrank_eq_one isMorse_circleCos
              (Module.finrank_self ℝ)).morseBrokenTrajectorySpaceEquivSlice isMorse_circleCos
              (hdense x y) hxy w) := by
  have hA := hX.morseBrokenTrajectorySpaceComp_mem_morseBrokenTrajectorySpaceBoundary hc hdense
  -- The Morse indices are `0` and `1`, so no two differ by two.
  have hb (x y : criticalPoints 𝓘(ℝ) circleCos)
      (_ : (manifoldMorseIndex 𝓘(ℝ) circleCos y : ℤ) + 1 <
        manifoldMorseIndex 𝓘(ℝ) circleCos x) :
      hX.morseBrokenTrajectorySpaceBoundary c x y = ∅ :=
    hX.morseBrokenTrajectorySpaceBoundary_circleCos_eq_empty x y
  obtain ⟨S, -, hS⟩ := (hX.isMorseSmale_of_finrank_eq_one isMorse_circleCos
    (Module.finrank_self ℝ)).exists_twistingChainSystem_zeroEquiv_eq_trajectorySign
      isMorse_circleCos hdense hc hb 𝔬
      (TwistingChainSystem.ofCycles (R := R) hA hb 0 (fun _ _ ↦ zero_mem _) fun _ _ ↦ map_zero _)
  exact ⟨S, hS⟩

/-- **The representing chain system of the cosine is the two signed points.** Let `S` be a
twisting chain system on the trajectory spaces of a pseudo-gradient adapted to the cosine, graded
by the Morse index, giving each trajectory between critical points of consecutive index its sign
for orientations `𝔬` of the unstable manifolds. Then its `0`-chain on the trajectory space from the
maximum to the minimum takes the values `r` and `-r` at `γ₊` and `γ₋`, for a unit `r = ±1` of
`ℤ`, where `γ₊` and `γ₋` are the trajectories through the upper and the lower half-circle. These
are the only two points of the trajectory space
(`TauCeti.IsAdaptedPseudoGradient.bijective_circleCosTrajectory`), so the `0`-chain is
`r ([γ₊] - [γ₋])`: the two trajectories leave the maximum in opposite directions, so they have
opposite signs. -/
theorem exists_zeroEquiv_chain_circleCos_eq (𝔬 : MorseOrientation circleCos X)
    (S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ) circleCos ↦
      (manifoldMorseIndex 𝓘(ℝ) circleCos x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R)
    (hS : ∀ (x y : criticalPoints 𝓘(ℝ) circleCos)
      (hxy : manifoldMorseIndex 𝓘(ℝ) circleCos x = manifoldMorseIndex 𝓘(ℝ) circleCos y + 1)
      (w : hX.morseBrokenTrajectorySpace c x y),
      NormalizedCubicalChain.zeroEquiv _ R (S.chain x y 0) w =
        hX.trajectorySign (𝔬.chart x) (𝔬.chart y) (𝔬.orientation x) (𝔬.orientation y) hxy
          ((hX.isMorseSmale_of_finrank_eq_one isMorse_circleCos
            (Module.finrank_self ℝ)).morseBrokenTrajectorySpaceEquivSlice isMorse_circleCos
            (hdense x y) hxy w)) :
    ∃ r : ℤˣ, NormalizedCubicalChain.zeroEquiv _ R (S.chain circleCosMaxCrit circleCosMinCrit 0)
        (hX.circleCosTrajectory c 1) = ((r : ℤ) : R) ∧
      NormalizedCubicalChain.zeroEquiv _ R (S.chain circleCosMaxCrit circleCosMinCrit 0)
        (hX.circleCosTrajectory c (-1)) = -((r : ℤ) : R) := by
  set h := hX.isMorseSmale_of_finrank_eq_one isMorse_circleCos (Module.finrank_self ℝ)
  have hbij := hX.bijective_circleCosTrajectory (hdense circleCosMaxCrit circleCosMinCrit)
  -- The points of the trajectories on the middle level, and their signs.
  set e := h.morseBrokenTrajectorySpaceEquivSlice isMorse_circleCos
    (hdense circleCosMaxCrit circleCosMinCrit) manifoldMorseIndex_circleCosMaxCrit_eq_add_one
  set σ := fun w ↦ hX.trajectorySign (𝔬.chart circleCosMaxCrit) (𝔬.chart circleCosMinCrit)
    (𝔬.orientation circleCosMaxCrit) (𝔬.orientation circleCosMinCrit)
    manifoldMorseIndex_circleCosMaxCrit_eq_add_one (e w : AddCircle (2 * π))
  have hσ (w) := hX.trajectorySign_circleCos_of_mem_morseTrajectorySlice 𝔬 (e w).property
  -- The two trajectories cross the middle level at different points, so they have opposite signs.
  have hne : (e (hX.circleCosTrajectory c 1) : AddCircle (2 * π)) ≠
      e (hX.circleCosTrajectory c (-1)) := fun heq ↦
    absurd (hbij.1 (e.injective (Subtype.ext heq))) (by decide)
  have hopp : σ (hX.circleCosTrajectory c (-1)) = -σ (hX.circleCosTrajectory c 1) := by
    simp only [σ]
    rcases hσ (hX.circleCosTrajectory c 1) with ⟨h₁, s₁⟩ | ⟨h₁, s₁⟩ <;>
      rcases hσ (hX.circleCosTrajectory c (-1)) with ⟨h₂, s₂⟩ | ⟨h₂, s₂⟩
    · exact absurd (h₁.trans h₂.symm) hne
    · rw [s₁, s₂, neg_neg]
    · rw [s₁, s₂]
    · exact absurd (h₁.trans h₂.symm) hne
  have hunit : IsUnit (σ (hX.circleCosTrajectory c 1)) := by
    have hε := hX.isUnit_fundamentalSign_mul_augmentationSign_circleCos 𝔬
    simp only [σ]
    rcases hσ (hX.circleCosTrajectory c 1) with ⟨-, s₁⟩ | ⟨-, s₁⟩ <;> rw [s₁]
    exacts [hε.neg, hε]
  have hv (ε : ℤˣ) : NormalizedCubicalChain.zeroEquiv _ R
      (S.chain circleCosMaxCrit circleCosMinCrit 0) (hX.circleCosTrajectory c ε) =
        (σ (hX.circleCosTrajectory c ε) : R) :=
    hS circleCosMaxCrit circleCosMinCrit manifoldMorseIndex_circleCosMaxCrit_eq_add_one _
  refine ⟨hunit.unit, (hv 1).trans (by simp), (hv (-1)).trans ?_⟩
  rw [hopp, IsUnit.unit_spec, Int.cast_neg]

include hdense in
/-- **With opposite coefficients on the two trajectories from the maximum to the minimum, their
`0`-chain has augmentation zero.** The trajectory space from the maximum to the minimum consists of
the two trajectories `γ₊` and `γ₋` through the upper and the lower half-circle, so the augmentation
is the sum `r + (-r)` of their coefficients. -/
theorem augment_chain_circleCos_eq_zero {ind : criticalPoints 𝓘(ℝ) circleCos → ℤ}
    (S : TwistingChainSystem ind (hX.morseBrokenTrajectorySpaceComp hc) R) {r : R}
    (hS₁ : NormalizedCubicalChain.zeroEquiv _ R (S.chain circleCosMaxCrit circleCosMinCrit 0)
      (hX.circleCosTrajectory c 1) = r)
    (hS₂ : NormalizedCubicalChain.zeroEquiv _ R (S.chain circleCosMaxCrit circleCosMinCrit 0)
      (hX.circleCosTrajectory c (-1)) = -r) :
    NormalizedCubicalChain.augment _ R (S.chain circleCosMaxCrit circleCosMinCrit 0) = 0 := by
  have hbij := hX.bijective_circleCosTrajectory (hdense circleCosMaxCrit circleCosMinCrit)
  rw [NormalizedCubicalChain.augment_eq_sum_zeroEquiv]
  refine (Finsupp.sum_of_support_subset _ (s := Finset.univ.map ⟨_, hbij.1⟩)
      (fun w _ ↦ Finset.mem_map.2 ⟨_, Finset.mem_univ _, (hbij.2 w).choose_spec⟩) _
      (fun _ _ ↦ rfl)).trans ?_
  rw [Finset.sum_map, Fintype.sum_eq_add 1 (-1) (by decide) fun ε hε ↦
      ((Int.units_eq_one_or ε).elim hε.1 hε.2).elim]
  linear_combination hS₁ + hS₂

/-- **The DG Morse homology of the circle with coefficients in its loop chains, for an integral
representing chain system.** Let `θ` be a self-map of the circle homotopic to the identity
relative to `0` and sending both critical points of the cosine to `0`, such as the collapse of the
upper half-circle `TauCeti.circleCosArcCollapse`, and let `S` be a twisting chain system graded by
the Morse index which gives each trajectory its sign for orientations `𝔬` of the unstable
manifolds, as exists by `TauCeti.IsAdaptedPseudoGradient.exists_twistingChainSystem_circleCos`.
Then every cycle of the DG Morse complex with coefficients in `C_*(Ω₀ S¹; R)` whose coefficient of
the minimum has augmentation zero is a boundary: the DG Morse homology is that of the contractible
total space of the path fibration, as in
`TauCeti.IsAdaptedPseudoGradient.exists_twistedDifferential_eq_circleCos_of_homotopicRel`, with the
hypotheses there on the coefficients of `S` replaced by the condition that `S` gives each
trajectory its sign. -/
theorem exists_twistedDifferential_eq_circleCos_of_trajectorySign {R : Type} [CommRing R]
    {θ : C(AddCircle (2 * π), AddCircle (2 * π))}
    (hθ : ∀ x : criticalPoints 𝓘(ℝ) circleCos, θ x = 0)
    (hθ' : θ.HomotopicRel (ContinuousMap.id _) {0}) (𝔬 : MorseOrientation circleCos X)
    (S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ) circleCos ↦
      (manifoldMorseIndex 𝓘(ℝ) circleCos x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R)
    (hS : ∀ (x y : criticalPoints 𝓘(ℝ) circleCos)
      (hxy : manifoldMorseIndex 𝓘(ℝ) circleCos x = manifoldMorseIndex 𝓘(ℝ) circleCos y + 1)
      (w : hX.morseBrokenTrajectorySpace c x y),
      NormalizedCubicalChain.zeroEquiv _ R (S.chain x y 0) w =
        hX.trajectorySign (𝔬.chart x) (𝔬.chart y) (𝔬.orientation x) (𝔬.orientation y) hxy
          ((hX.isMorseSmale_of_finrank_eq_one isMorse_circleCos
            (Module.finrank_self ℝ)).morseBrokenTrajectorySpaceEquivSlice isMorse_circleCos
            (hdense x y) hxy w))
    {u : criticalPoints 𝓘(ℝ) circleCos → loopChainAlgebra (AddCircle (2 * π)) 0 R}
    (hu : twistedDifferential (hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).m
      (cubicalChainGrading (MooreLoopSpace (AddCircle (2 * π)) 0) R)
      (cubicalChainDifferential (MooreLoopSpace (AddCircle (2 * π)) 0) R) u = 0)
    (hε : loopChainAugmentation (AddCircle (2 * π)) 0 R (u circleCosMinCrit) = 0) :
    ∃ v, twistedDifferential (hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).m
      (cubicalChainGrading (MooreLoopSpace (AddCircle (2 * π)) 0) R)
      (cubicalChainDifferential (MooreLoopSpace (AddCircle (2 * π)) 0) R) v = u := by
  obtain ⟨r, hr₁, hr₂⟩ := hX.exists_zeroEquiv_chain_circleCos_eq hdense hc 𝔬 S hS
  exact hX.exists_twistedDifferential_eq_circleCos_of_homotopicRel hdense hθ hc S hθ' hr₁ hr₂
    (by simp) (r.isUnit.map (Int.castRingHom R)) hu hε

end IsAdaptedPseudoGradient

end TauCeti
