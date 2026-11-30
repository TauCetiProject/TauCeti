/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Circle.PathLoop
public import TauCeti.Geometry.Manifold.Morse.DG.CollapseMap

/-!
# Changing the tree changes the Barraud–Cornea cocycle of the circle by a gauge transformation

Let `X` be a pseudo-gradient adapted to the height function `circleCos` of the circle
`S¹ = ℝ ⧸ 2πℤ`, with its maximum at `0` and its minimum at `π`, and let `S` be a twisting chain
system on its trajectory spaces. The Barraud–Cornea cocycle
(`TauCeti.IsAdaptedPseudoGradient.barraudCorneaCocycle`) evaluates the trajectories into the Moore
loops of the circle at `0` through a self-map of the circle sending both critical points to `0`:
the collapse of an embedded tree joining the critical points. There are two such arcs, the upper
half-circle `[0, π]` and the lower one `[-π, 0]`. This file computes how the cocycle depends on
the choice.

* **The collapse of the lower half-circle.** The map `TauCeti.circleCosLowerArcCollapse` is the
  mirror image `x ↦ -θ(-x)` of the collapse `θ` of the upper half-circle
  (`TauCeti.circleCosArcCollapse`): it sends the lower half-circle to `0` and stretches the upper
  one once over the circle. It is homotopic to the identity relative to `0`
  (`TauCeti.homotopicRel_circleCosLowerArcCollapse`).
* **The two cocycles.** Let `r₊` and `r₋` be the coefficients in `S` of the trajectories from the
  maximum to the minimum through the upper and the lower half-circle, and `t` the class of the
  loop once around the circle. Through a collapse of the upper half-circle the image of the entry
  of the cocycle from the maximum to the minimum in `R[π₁(S¹, 0)] = R[t, t⁻¹]` is `r₊ + t r₋`
  (`..._circleCos_eq_single_one_add_single`, in
  `TauCeti.Geometry.Manifold.Morse.DG.Circle.PathLoop`), and through a collapse of the lower
  half-circle it is `t⁻¹ r₊ + r₋` (`..._circleCos_eq_single_inv_add_single_one`): `t⁻¹ r - r` for
  opposite coefficients `r` and `-r` (`..._circleCos_eq_single_inv_sub_single`), and `1 + t⁻¹`
  modulo two. So the second entry is the first multiplied on the right by the unit `t⁻¹`
  (`..._circleCos_eq_mul_single_inv`): a gauge transformation by `t⁻¹` at the minimum. The two
  entries agree only when `r₊ = r₋ = 0` (`..._circleCos_eq_iff`), since `t` has infinite order:
  changing the tree changes the cocycle.
* **The continuation cocycle between them.** The two collapses are joined by the homotopy
  `TauCeti.circleCosArcCollapseHomotopy`, which interpolates linearly between their displacements.
  Its track at the maximum is constant, of class `1`, and its track at the minimum runs once
  around the circle, of class `t⁻¹`
  (`TauCeti.fundamentalGroupHom_mooreTrackLoop_circleCosArcCollapseHomotopy_maxCrit`,
  `TauCeti.fundamentalGroupHom_mooreTrackLoop_circleCosArcCollapseHomotopy_minCrit`). So in degree
  zero the diagonal of the continuation cocycle of this homotopy
  (`TauCeti.IsAdaptedPseudoGradient.barraudCorneaCollapseCocycle`) is `1` at the maximum and `t⁻¹`
  at the minimum (`..._barraudCorneaCollapseCocycle_ν_circleCosMinCrit`), not the identity, and it
  intertwines the two entries: `m₀ ν_min = ν_max m₁`
  (`..._barraudCorneaCocycle_m_circleCos_mul_barraudCorneaCollapseCocycle_ν`). Under the
  Morse–Smale condition its continuation map identifies the two DG Morse homologies
  (`TauCeti.IsAdaptedPseudoGradient.dgMorseHomologyCollapseIso`): the twisted homology does not
  change, although the cocycle does.

The lemmas in the namespace `TauCeti.IsAdaptedPseudoGradient` are abbreviated above; their full
names begin with `loopChainToGroupAlgebra`.

## Main definitions

* `TauCeti.circleCosLowerArcCollapse`: the collapse of the lower half-circle.
* `TauCeti.circleCosArcCollapseHomotopy`: the homotopy from the collapse of the upper half-circle
  to the collapse of the lower one.

## Main results

* `TauCeti.circleCosLowerArcCollapse_coe_of_mem_Icc`,
  `TauCeti.homotopicRel_circleCosLowerArcCollapse`: the collapse of the lower half-circle and its
  homotopy to the identity.
* `TauCeti.fundamentalGroupHom_mooreTrackLoop_circleCosArcCollapseHomotopy_minCrit`: the track of
  the homotopy between the two collapses at the minimum has the class `t⁻¹`.

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `loopChainToGroupAlgebra_barraudCorneaCocycle_m_circleCos_eq_single_inv_add_single_one`: through
  a collapse of the lower half-circle the degree-zero entry of the cocycle is `t⁻¹ r₊ + r₋`;
  `..._eq_single_inv_sub_single` is its form `t⁻¹ r - r` for opposite coefficients.
* `loopChainToGroupAlgebra_barraudCorneaCocycle_m_circleCos_eq_mul_single_inv`,
  `loopChainToGroupAlgebra_barraudCorneaCocycle_m_circleCos_eq_iff`: the two entries differ by the
  unit `t⁻¹`, and they agree only when both coefficients vanish.
* `loopChainToGroupAlgebra_barraudCorneaCollapseCocycle_ν_circleCosMinCrit`,
  `loopChainToGroupAlgebra_barraudCorneaCocycle_m_circleCos_mul_barraudCorneaCollapseCocycle_ν`:
  the continuation cocycle of the homotopy between the collapses is `t⁻¹` at the minimum, and
  intertwines the two entries.

## References

* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. (2) 166 (2007), 657–722, §2.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 5 and 6.
-/

public section

open Function MonoidAlgebra Set
open scoped Manifold Real

namespace TauCeti

local instance morseDGCircleTreeChangeTwoPiPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-- The points `-π` and `π` of the circle `ℝ ⧸ 2πℤ` agree, as for `Real.Angle`. -/
private theorem coe_neg_pi : ((-π : ℝ) : AddCircle (2 * π)) = (π : ℝ) :=
  (AddCircle.coe_neg (p := 2 * π)).trans Real.Angle.neg_coe_pi

/-- The displacement of the collapse of the upper half-circle is `-π` at the minimum `π`. -/
private theorem circleCosArcCollapseShift_coe_pi :
    circleCosArcCollapseShift ((π : ℝ) : AddCircle (2 * π)) = -π := by
  rw [circleCosArcCollapseShift_coe ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩, sub_self,
    mul_zero, max_self, zero_sub]

/-! ### The collapse of the lower half-circle -/

/-- **The collapse of the lower half-circle.** The self-map `x ↦ x - σ(-x)` of the circle
`ℝ ⧸ 2πℤ`, for the displacement `σ` of the collapse of the upper half-circle
(`TauCeti.circleCosArcCollapseShift`); it is the mirror image `x ↦ -θ(-x)` of that collapse `θ`
(`TauCeti.circleCosLowerArcCollapse_apply`). It sends the lower half-circle `[-π, 0]`, the arc
joining the maximum `0` and the minimum `π` of the cosine through `-π / 2`, to `0`
(`TauCeti.circleCosLowerArcCollapse_coe_of_mem_Icc`), stretches the upper half-circle once over
the whole circle, and is homotopic to the identity relative to `0`
(`TauCeti.homotopicRel_circleCosLowerArcCollapse`). -/
noncomputable def circleCosLowerArcCollapse : C(AddCircle (2 * π), AddCircle (2 * π)) :=
  ⟨fun x ↦ x - (circleCosArcCollapseShift (-x) : AddCircle (2 * π)),
    continuous_id.sub ((AddCircle.continuous_mk' _).comp
      (circleCosArcCollapseShift.continuous.comp continuous_neg))⟩

/-- The collapse of the lower half-circle is the mirror image of the collapse of the upper
half-circle. -/
theorem circleCosLowerArcCollapse_apply (x : AddCircle (2 * π)) :
    circleCosLowerArcCollapse x = -circleCosArcCollapse (-x) := by
  rw [circleCosLowerArcCollapse, ContinuousMap.coe_mk, circleCosArcCollapse_apply, neg_add,
    neg_neg, sub_eq_add_neg]

/-- The collapse of the lower half-circle sends the lower half-circle `[-π, 0]` to `0`. -/
theorem circleCosLowerArcCollapse_coe_of_mem_Icc {φ : ℝ} (hφ : φ ∈ Icc (-π) 0) :
    circleCosLowerArcCollapse φ = 0 := by
  rw [circleCosLowerArcCollapse_apply, ← AddCircle.coe_neg,
    circleCosArcCollapse_coe_of_mem_Icc ⟨neg_nonneg.2 hφ.2, neg_le.1 hφ.1⟩, neg_zero]

/-- The collapse of the lower half-circle sends both critical points of the cosine to `0`. -/
theorem circleCosLowerArcCollapse_apply_criticalPoints (x : criticalPoints 𝓘(ℝ) circleCos) :
    circleCosLowerArcCollapse x = 0 := by
  rcases eq_circleCosMaxCrit_or_eq_circleCosMinCrit x with rfl | rfl
  · rw [coe_circleCosMaxCrit, ← AddCircle.coe_zero]
    exact circleCosLowerArcCollapse_coe_of_mem_Icc ⟨neg_nonpos.2 Real.pi_pos.le, le_rfl⟩
  · rw [coe_circleCosMinCrit, ← coe_neg_pi]
    exact circleCosLowerArcCollapse_coe_of_mem_Icc ⟨le_rfl, neg_nonpos.2 Real.pi_pos.le⟩

/-- **The collapse of the lower half-circle is homotopic to the identity relative to `0`**,
through the maps `x ↦ x - (1 - s) σ(-x)` for the displacement `σ` of the collapse of the upper
half-circle, which vanishes at `0`. -/
theorem homotopicRel_circleCosLowerArcCollapse :
    circleCosLowerArcCollapse.HomotopicRel (ContinuousMap.id _) {0} :=
  ⟨{ toFun := fun p ↦ p.2 - (((1 - (p.1 : ℝ)) * circleCosArcCollapseShift (-p.2) : ℝ) :
        AddCircle (2 * π))
     continuous_toFun := continuous_snd.sub <| (AddCircle.continuous_mk' _).comp <|
        (continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).mul
          (circleCosArcCollapseShift.continuous.comp continuous_snd.neg)
     map_zero_left x := by simp [circleCosLowerArcCollapse]
     map_one_left x := by simp
     prop' t x hx := by
       rw [mem_singleton_iff.1 hx]
       simp [circleCosLowerArcCollapse] }⟩

/-! ### The homotopy between the two collapses -/

/-- **The homotopy from the collapse of the upper half-circle to the collapse of the lower one**,
through the maps `x ↦ x + (1 - s) σ(x) - s σ(-x)`: the linear interpolation between their
displacements, for the displacement `σ` of the collapse of the upper half-circle. It fixes `0`,
and its track at the minimum `π` runs once around the circle, through the angles `2 π s`. -/
noncomputable def circleCosArcCollapseHomotopy :
    circleCosArcCollapse.Homotopy circleCosLowerArcCollapse where
  toFun p := p.2 + (((1 - (p.1 : ℝ)) * circleCosArcCollapseShift p.2 -
    (p.1 : ℝ) * circleCosArcCollapseShift (-p.2) : ℝ) : AddCircle (2 * π))
  continuous_toFun := continuous_snd.add <| (AddCircle.continuous_mk' _).comp <|
    ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).mul
      (circleCosArcCollapseShift.continuous.comp continuous_snd)).sub
        ((continuous_subtypeVal.comp continuous_fst).mul
          (circleCosArcCollapseShift.continuous.comp continuous_snd.neg))
  map_zero_left x := by simp [circleCosArcCollapse_apply]
  map_one_left x := by simp [circleCosLowerArcCollapse, sub_eq_add_neg]

/-- The homotopy between the two collapses at the time `s` and the point `x`. -/
theorem circleCosArcCollapseHomotopy_apply (s : unitInterval) (x : AddCircle (2 * π)) :
    circleCosArcCollapseHomotopy (s, x) = x + (((1 - (s : ℝ)) * circleCosArcCollapseShift x -
      (s : ℝ) * circleCosArcCollapseShift (-x) : ℝ) : AddCircle (2 * π)) :=
  (rfl)

/-- **The track of the homotopy between the two collapses at the maximum is trivial**: the
homotopy fixes `0`. -/
theorem fundamentalGroupHom_mooreTrackLoop_circleCosArcCollapseHomotopy_maxCrit
    (h₀ : circleCosArcCollapse (circleCosMaxCrit : AddCircle (2 * π)) = 0)
    (h₁ : circleCosLowerArcCollapse (circleCosMaxCrit : AddCircle (2 * π)) = 0) :
    MooreLoopSpace.fundamentalGroupHom 0 (circleCosArcCollapseHomotopy.mooreTrackLoop h₀ h₁) =
      1 := by
  have h : (circleCosArcCollapseHomotopy.mooreTrackLoop h₀ h₁).toPath =
      (1 : MooreLoopSpace (AddCircle (2 * π)) 0).toPath := by
    rw [MooreLoopSpace.toPath_one]
    ext s
    simp [MooreLoopSpace.toPath_apply, circleCosArcCollapseHomotopy_apply, coe_circleCosMaxCrit]
  rw [MooreLoopSpace.fundamentalGroupHom_apply, h, ← MooreLoopSpace.fundamentalGroupHom_apply,
    map_one]

/-- **The track of the homotopy between the two collapses at the minimum runs once around the
circle**, at the angles `2 π s`: in the convention of `MooreLoopSpace.fundamentalGroupHom` its class
is `t⁻¹`, the inverse of the class `t` of the loop once around the circle (`TauCeti.circleCosLoop`),
of winding number `-1`. -/
theorem fundamentalGroupHom_mooreTrackLoop_circleCosArcCollapseHomotopy_minCrit
    (h₀ : circleCosArcCollapse (circleCosMinCrit : AddCircle (2 * π)) = 0)
    (h₁ : circleCosLowerArcCollapse (circleCosMinCrit : AddCircle (2 * π)) = 0) :
    MooreLoopSpace.fundamentalGroupHom 0 (circleCosArcCollapseHomotopy.mooreTrackLoop h₀ h₁) =
      (MooreLoopSpace.fundamentalGroupHom 0 circleCosLoop)⁻¹ := by
  -- A lift of the fixed-interval loop of the track: it runs from `0` up to `2π`.
  let F : C(unitInterval, ℝ) := ⟨fun s ↦ 2 * π * s, by fun_prop⟩
  have hF : ((↑) : ℝ → AddCircle (2 * π)) ∘ F =
      (circleCosArcCollapseHomotopy.mooreTrackLoop h₀ h₁).toPath := by
    funext s
    simp only [comp_apply, MooreLoopSpace.toPath_apply, ContinuousMap.coe_mk, F,
      ContinuousMap.Homotopy.toMoorePath_mooreTrackLoop, ContinuousMap.Homotopy.length_mooreTrack,
      ContinuousMap.Homotopy.mooreTrack_apply, one_mul, circleCosArcCollapseHomotopy_apply,
      coe_circleCosMinCrit]
    rw [← AddCircle.coe_neg, coe_neg_pi, circleCosArcCollapseShift_coe_pi, ← AddCircle.coe_add,
      unitInterval.coe_toNNReal, projIcc_val]
    congr 1
    ring
  have h := AddCircle.windingNumber_eq_div _ F hF
  have hF0 : F 0 = 0 := by simp [F]
  have hF1 : F 1 = 2 * π := by simp [F]
  rw [hF0, hF1, sub_zero, div_self Real.two_pi_pos.ne'] at h
  -- Both sides have winding number `-1`.
  have hw : AddCircle.windingNumber (MooreLoopSpace.fundamentalGroupHom 0
      (circleCosArcCollapseHomotopy.mooreTrackLoop h₀ h₁)) = -1 := by
    rw [MooreLoopSpace.fundamentalGroupHom_apply, AddCircle.windingNumber, map_inv, toAdd_inv]
    exact_mod_cast congrArg Neg.neg h
  have ht :
      AddCircle.windingNumber (MooreLoopSpace.fundamentalGroupHom 0 circleCosLoop)⁻¹ = -1 := by
    rw [AddCircle.windingNumber, map_inv, toAdd_inv, ← AddCircle.windingNumber,
      windingNumber_fundamentalGroupHom_circleCosLoop]
  exact (AddCircle.windingNumberIso _).injective (Multiplicative.toAdd.injective (hw.trans ht.symm))

/-! ### The Barraud–Cornea cocycles of the two collapses -/

namespace IsAdaptedPseudoGradient

variable {X : (x : AddCircle (2 * π)) → TangentSpace 𝓘(ℝ) x}
  (hX : IsAdaptedPseudoGradient circleCos X) {ι : Type*} {c : ι → ℝ}
  {θ θ₀ θ₁ : C(AddCircle (2 * π), AddCircle (2 * π))}
  {R : Type} [CommRing R] {ind : criticalPoints 𝓘(ℝ) circleCos → ℤ}
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ) circleCos,
    Ioo (circleCos y) (circleCos x) ⊆ closure (range c))
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ) circleCos), c i ≠ circleCos x)
  (S : TwistingChainSystem ind (hX.morseBrokenTrajectorySpaceComp hc) R)

/-- **Through a collapse of the lower half-circle, the Barraud–Cornea cocycle of the cosine is
`t⁻¹ r₊ + r₋`.** Let `θ` be a self-map of the circle homotopic to the identity relative to `0` and
sending the lower half-circle `[-π, 0]` to `0`, such as `TauCeti.circleCosLowerArcCollapse`. Then
the image in the group ring `R[π₁(S¹, 0)]` of the entry of the Barraud–Cornea cocycle at `(0, π)` is
`t⁻¹ r₊ + r₋`, where `r₊` and `r₋` are the coefficients in `S` of the trajectories through the upper
and the lower half-circle and `t` is the class of the loop once around the circle: the trajectories
evaluate to loops of classes `t⁻¹` and `1`. -/
theorem loopChainToGroupAlgebra_barraudCorneaCocycle_m_circleCos_eq_single_inv_add_single_one
    (hθ : ∀ x : criticalPoints 𝓘(ℝ) circleCos, θ x = 0)
    (hθ' : θ.HomotopicRel (ContinuousMap.id _) {0})
    (harc : ∀ φ ∈ Icc (-π) 0, θ (φ : AddCircle (2 * π)) = 0) :
    loopChainToGroupAlgebra (AddCircle (2 * π)) 0 R
        ((hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).m circleCosMaxCrit
          circleCosMinCrit) =
      single (MooreLoopSpace.fundamentalGroupHom 0 circleCosLoop)⁻¹
          (NormalizedCubicalChain.zeroEquiv _ R
            (S.chain circleCosMaxCrit circleCosMinCrit 0) (hX.circleCosTrajectory c 1)) +
        single 1 (NormalizedCubicalChain.zeroEquiv _ R
          (S.chain circleCosMaxCrit circleCosMinCrit 0) (hX.circleCosTrajectory c (-1))) := by
  have h0 : θ 0 = 0 := hθ circleCosMaxCrit
  have hlower := fundamentalGroupHom_circleCosHalfLoop_neg_one_eq_one θ h0 (hθ circleCosMinCrit)
    harc
  -- The lower half-loop is trivial and `θ` fixes the class `t`, so the upper half-loop is `t⁻¹`.
  have hupper :
      MooreLoopSpace.fundamentalGroupHom 0 (circleCosHalfLoop θ h0 (hθ circleCosMinCrit) 1) =
        (MooreLoopSpace.fundamentalGroupHom 0 circleCosLoop)⁻¹ := by
    have h := fundamentalGroupHom_circleCosHalfLoop_neg_one θ h0 (hθ circleCosMinCrit)
    rw [hlower, FundamentalGroup.mapOfEq_apply_eq_self_of_homotopicRel h0 (mem_singleton _) hθ']
      at h
    exact eq_inv_of_mul_eq_one_right h.symm
  rw [hX.loopChainToGroupAlgebra_barraudCorneaCocycle_m_circleCos_eq_single_add_single hdense hθ hc
    S, hupper, hlower]

/-- **Through a collapse of the lower half-circle, the Barraud–Cornea cocycle of the cosine is
`(t⁻¹ - 1) r`** when `S` gives the trajectories from the maximum to the minimum through the upper
and the lower half-circle opposite coefficients `r` and `-r`, for every self-map `θ` homotopic to
the identity relative to `0` and sending the lower half-circle to `0`. Through a collapse of the
upper half-circle it is `(1 - t) r` instead
(`loopChainToGroupAlgebra_barraudCorneaCocycle_m_circleCos_eq_single_sub_single`). -/
theorem loopChainToGroupAlgebra_barraudCorneaCocycle_m_circleCos_eq_single_inv_sub_single
    (hθ : ∀ x : criticalPoints 𝓘(ℝ) circleCos, θ x = 0)
    (hθ' : θ.HomotopicRel (ContinuousMap.id _) {0})
    (harc : ∀ φ ∈ Icc (-π) 0, θ (φ : AddCircle (2 * π)) = 0) {r : R}
    (hS₁ : NormalizedCubicalChain.zeroEquiv _ R (S.chain circleCosMaxCrit circleCosMinCrit 0)
      (hX.circleCosTrajectory c 1) = r)
    (hS₂ : NormalizedCubicalChain.zeroEquiv _ R (S.chain circleCosMaxCrit circleCosMinCrit 0)
      (hX.circleCosTrajectory c (-1)) = -r) :
    loopChainToGroupAlgebra (AddCircle (2 * π)) 0 R
        ((hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).m circleCosMaxCrit
          circleCosMinCrit) =
      single (MooreLoopSpace.fundamentalGroupHom 0 circleCosLoop)⁻¹ r - single 1 r := by
  rw [hX.loopChainToGroupAlgebra_barraudCorneaCocycle_m_circleCos_eq_single_inv_add_single_one
    hdense hc S hθ hθ' harc, hS₁, hS₂, single_neg, ← sub_eq_add_neg]

/-- **Through a collapse of the lower half-circle, the Barraud–Cornea cocycle of the cosine is
`1 + t⁻¹` modulo two.** Over a ring of characteristic two, when `S` gives both trajectories from
the maximum to the minimum the coefficient `1`, the image in `R[π₁(S¹, 0)]` of the entry of the
Barraud–Cornea cocycle at `(0, π)` is `1 + t⁻¹`, for every self-map `θ` homotopic to the identity
relative to `0` and sending the lower half-circle to `0`, with `t` the class of the loop once
around the circle. -/
theorem loopChainToGroupAlgebra_barraudCorneaCocycle_m_circleCos_eq_single_add_single_inv_of_charTwo
    [CharP R 2] (hθ : ∀ x : criticalPoints 𝓘(ℝ) circleCos, θ x = 0)
    (hθ' : θ.HomotopicRel (ContinuousMap.id _) {0})
    (harc : ∀ φ ∈ Icc (-π) 0, θ (φ : AddCircle (2 * π)) = 0)
    (hS : ∀ w, NormalizedCubicalChain.zeroEquiv _ R (S.chain circleCosMaxCrit circleCosMinCrit 0) w
      = 1) :
    loopChainToGroupAlgebra (AddCircle (2 * π)) 0 R
        ((hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).m circleCosMaxCrit
          circleCosMinCrit) =
      single 1 1 + single (MooreLoopSpace.fundamentalGroupHom 0 circleCosLoop)⁻¹ 1 := by
  rw [hX.loopChainToGroupAlgebra_barraudCorneaCocycle_m_circleCos_eq_single_inv_sub_single hdense hc
      S hθ hθ' harc (hS _) ((hS _).trans CharTwo.neg_one_eq_one.symm), sub_eq_add_neg,
    ← single_neg, CharTwo.neg_eq, add_comm]

/-- **Changing the tree multiplies the Barraud–Cornea cocycle of the cosine by a unit.** Let `θ₀`
and `θ₁` be self-maps of the circle homotopic to the identity relative to `0`, the first sending
the upper half-circle to `0` and the second the lower one, such as `TauCeti.circleCosArcCollapse`
and `TauCeti.circleCosLowerArcCollapse`. For every twisting chain system `S`, the image in
`R[π₁(S¹, 0)]` of the entry of the cocycle for `θ₁` at `(0, π)` is the one for `θ₀` multiplied on
the right by `t⁻¹`, with `t` the class of the loop once around the circle:
`t⁻¹ r₊ + r₋ = (r₊ + t r₋) t⁻¹`. This is a gauge transformation by the unit `t⁻¹` at the
minimum. -/
theorem loopChainToGroupAlgebra_barraudCorneaCocycle_m_circleCos_eq_mul_single_inv
    (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ) circleCos, θ₀ x = 0)
    (hθ₀' : θ₀.HomotopicRel (ContinuousMap.id _) {0})
    (harc₀ : ∀ φ ∈ Icc 0 π, θ₀ (φ : AddCircle (2 * π)) = 0)
    (hθ₁ : ∀ x : criticalPoints 𝓘(ℝ) circleCos, θ₁ x = 0)
    (hθ₁' : θ₁.HomotopicRel (ContinuousMap.id _) {0})
    (harc₁ : ∀ φ ∈ Icc (-π) 0, θ₁ (φ : AddCircle (2 * π)) = 0) :
    loopChainToGroupAlgebra (AddCircle (2 * π)) 0 R
        ((hX.barraudCorneaCocycle isMorse_circleCos hdense hθ₁ hc S).m circleCosMaxCrit
          circleCosMinCrit) =
      loopChainToGroupAlgebra (AddCircle (2 * π)) 0 R
          ((hX.barraudCorneaCocycle isMorse_circleCos hdense hθ₀ hc S).m circleCosMaxCrit
            circleCosMinCrit) *
        single (MooreLoopSpace.fundamentalGroupHom 0 circleCosLoop)⁻¹ 1 := by
  rw [hX.loopChainToGroupAlgebra_barraudCorneaCocycle_m_circleCos_eq_single_inv_add_single_one
      hdense hc S hθ₁ hθ₁' harc₁,
    hX.loopChainToGroupAlgebra_barraudCorneaCocycle_m_circleCos_eq_single_one_add_single hdense
      hθ₀ hc S hθ₀' harc₀]
  simp only [add_mul, single_mul_single, one_mul, mul_one, mul_inv_cancel]

/-- **Changing the tree changes the Barraud–Cornea cocycle of the cosine.** Let `θ₀` and `θ₁` be
self-maps of the circle homotopic to the identity relative to `0`, collapsing the upper and the
lower half-circle respectively, as in
`loopChainToGroupAlgebra_barraudCorneaCocycle_m_circleCos_eq_mul_single_inv`. The entries of the
two cocycles at `(0, π)` agree in `R[π₁(S¹, 0)]` only when `S` gives both trajectories from the
maximum to the minimum the coefficient `0`: `r₊ + t r₋ = t⁻¹ r₊ + r₋` forces `r₊ = r₋ = 0`, since
the class `t` of the loop once around the circle has infinite order. So for a representing chain
system, whose coefficients are those of fundamental chains, the two cocycles differ. -/
theorem loopChainToGroupAlgebra_barraudCorneaCocycle_m_circleCos_eq_iff
    (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ) circleCos, θ₀ x = 0)
    (hθ₀' : θ₀.HomotopicRel (ContinuousMap.id _) {0})
    (harc₀ : ∀ φ ∈ Icc 0 π, θ₀ (φ : AddCircle (2 * π)) = 0)
    (hθ₁ : ∀ x : criticalPoints 𝓘(ℝ) circleCos, θ₁ x = 0)
    (hθ₁' : θ₁.HomotopicRel (ContinuousMap.id _) {0})
    (harc₁ : ∀ φ ∈ Icc (-π) 0, θ₁ (φ : AddCircle (2 * π)) = 0) :
    loopChainToGroupAlgebra (AddCircle (2 * π)) 0 R
        ((hX.barraudCorneaCocycle isMorse_circleCos hdense hθ₀ hc S).m circleCosMaxCrit
          circleCosMinCrit) =
      loopChainToGroupAlgebra (AddCircle (2 * π)) 0 R
        ((hX.barraudCorneaCocycle isMorse_circleCos hdense hθ₁ hc S).m circleCosMaxCrit
          circleCosMinCrit) ↔
      NormalizedCubicalChain.zeroEquiv _ R (S.chain circleCosMaxCrit circleCosMinCrit 0)
          (hX.circleCosTrajectory c 1) = 0 ∧
        NormalizedCubicalChain.zeroEquiv _ R (S.chain circleCosMaxCrit circleCosMinCrit 0)
          (hX.circleCosTrajectory c (-1)) = 0 := by
  -- In `R[t, t⁻¹]`, `r₊ + t r₋ = t⁻¹ r₊ + r₋` forces `r₊ = r₋ = 0`: compare the coefficients of
  -- `t⁻¹` and of `t`, using that `1`, `t` and `t⁻¹` are distinct.
  have key (a b : R) : single 1 a + single (MooreLoopSpace.fundamentalGroupHom 0 circleCosLoop) b =
      single (MooreLoopSpace.fundamentalGroupHom 0 circleCosLoop)⁻¹ a + single 1 b ↔
        a = 0 ∧ b = 0 := by
    set t := MooreLoopSpace.fundamentalGroupHom 0 circleCosLoop
    have ht : ¬IsOfFinOrder t := not_isOfFinOrder_fundamentalGroupHom_circleCosLoop
    have h1 : t ≠ 1 := fun h ↦ ht (h ▸ IsOfFinOrder.one)
    have h1' : t⁻¹ ≠ 1 := inv_ne_one.2 h1
    have hinv : t ≠ t⁻¹ := fun h ↦ ht <| isOfFinOrder_iff_pow_eq_one.2
      ⟨2, two_pos, by rw [pow_two, ← mul_inv_cancel t, ← h]⟩
    refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨ha, hb⟩ ↦ by simp only [ha, hb, single_zero]⟩
    · have h' := congrArg (fun z : MonoidAlgebra R _ ↦ z.coeff t⁻¹) h
      simp only [coeff_add, coeff_single, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne h1', Finsupp.single_eq_of_ne hinv.symm, add_zero] at h'
      exact h'.symm
    · have h' := congrArg (fun z : MonoidAlgebra R _ ↦ z.coeff t) h
      simp only [coeff_add, coeff_single, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne hinv, zero_add, add_zero] at h'
      exact h'
  rw [hX.loopChainToGroupAlgebra_barraudCorneaCocycle_m_circleCos_eq_single_one_add_single hdense
      hθ₀ hc S hθ₀' harc₀,
    hX.loopChainToGroupAlgebra_barraudCorneaCocycle_m_circleCos_eq_single_inv_add_single_one
      hdense hc S hθ₁ hθ₁' harc₁]
  exact key _ _

/-! ### The continuation cocycle between the two collapses -/

variable [DecidableEq (criticalPoints 𝓘(ℝ) circleCos)]

/-- **The continuation cocycle from the collapse of the upper half-circle to the collapse of the
lower one is `t⁻¹` at the minimum.** For the homotopy `TauCeti.circleCosArcCollapseHomotopy`
between the two collapses and every marked homotopy `T` of `S`, the diagonal entry at the minimum
of the continuation cocycle of the homotopy (`barraudCorneaCollapseCocycle`), read in
`R[π₁(S¹, 0)]`, is `t⁻¹`, with `t` the class of the loop once around the circle: the class of the
track of the homotopy at the minimum. So the continuation cocycle is not the identity. -/
theorem loopChainToGroupAlgebra_barraudCorneaCollapseCocycle_ν_circleCosMinCrit
    (T : S.MarkedHomotopy
      (hX.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp isMorse_circleCos
        hdense hc)) :
    loopChainToGroupAlgebra (AddCircle (2 * π)) 0 R
        ((hX.barraudCorneaCollapseCocycle isMorse_circleCos hdense
          circleCosArcCollapse_apply_criticalPoints circleCosLowerArcCollapse_apply_criticalPoints
          hc circleCosArcCollapseHomotopy T).ν circleCosMinCrit circleCosMinCrit) =
      single (MooreLoopSpace.fundamentalGroupHom 0 circleCosLoop)⁻¹ 1 := by
  rw [loopChainToGroupAlgebra_barraudCorneaCollapseCocycle_ν_self,
    fundamentalGroupHom_mooreTrackLoop_circleCosArcCollapseHomotopy_minCrit]

/-- **The continuation cocycle from the collapse of the upper half-circle to the collapse of the
lower one is `1` at the maximum**: the homotopy `TauCeti.circleCosArcCollapseHomotopy` fixes the
maximum `0`, so its track there is trivial. -/
theorem loopChainToGroupAlgebra_barraudCorneaCollapseCocycle_ν_circleCosMaxCrit
    (T : S.MarkedHomotopy
      (hX.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp isMorse_circleCos
        hdense hc)) :
    loopChainToGroupAlgebra (AddCircle (2 * π)) 0 R
        ((hX.barraudCorneaCollapseCocycle isMorse_circleCos hdense
          circleCosArcCollapse_apply_criticalPoints circleCosLowerArcCollapse_apply_criticalPoints
          hc circleCosArcCollapseHomotopy T).ν circleCosMaxCrit circleCosMaxCrit) = 1 := by
  rw [loopChainToGroupAlgebra_barraudCorneaCollapseCocycle_ν_self,
    fundamentalGroupHom_mooreTrackLoop_circleCosArcCollapseHomotopy_maxCrit, one_def]

/-- **The continuation cocycle between the two collapses intertwines their Barraud–Cornea
cocycles.** In `R[π₁(S¹, 0)]`, the entry `m₀` from the maximum to the minimum of the cocycle for
the collapse of the upper half-circle, the entry `m₁` of the cocycle for the collapse of the lower
one, and the diagonal entries `ν_max = 1` and `ν_min = t⁻¹` of the continuation cocycle of the
homotopy `TauCeti.circleCosArcCollapseHomotopy` between them satisfy `m₀ ν_min = ν_max m₁`. -/
theorem loopChainToGroupAlgebra_barraudCorneaCocycle_m_circleCos_mul_barraudCorneaCollapseCocycle_ν
    (T : S.MarkedHomotopy
      (hX.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp isMorse_circleCos
        hdense hc)) :
    loopChainToGroupAlgebra (AddCircle (2 * π)) 0 R
          ((hX.barraudCorneaCocycle isMorse_circleCos hdense
            circleCosArcCollapse_apply_criticalPoints hc S).m circleCosMaxCrit circleCosMinCrit) *
        loopChainToGroupAlgebra (AddCircle (2 * π)) 0 R
          ((hX.barraudCorneaCollapseCocycle isMorse_circleCos hdense
            circleCosArcCollapse_apply_criticalPoints
            circleCosLowerArcCollapse_apply_criticalPoints hc circleCosArcCollapseHomotopy T).ν
              circleCosMinCrit circleCosMinCrit) =
      loopChainToGroupAlgebra (AddCircle (2 * π)) 0 R
          ((hX.barraudCorneaCollapseCocycle isMorse_circleCos hdense
            circleCosArcCollapse_apply_criticalPoints
            circleCosLowerArcCollapse_apply_criticalPoints hc circleCosArcCollapseHomotopy T).ν
              circleCosMaxCrit circleCosMaxCrit) *
        loopChainToGroupAlgebra (AddCircle (2 * π)) 0 R
          ((hX.barraudCorneaCocycle isMorse_circleCos hdense
            circleCosLowerArcCollapse_apply_criticalPoints hc S).m circleCosMaxCrit
              circleCosMinCrit) := by
  rw [loopChainToGroupAlgebra_barraudCorneaCollapseCocycle_ν_circleCosMinCrit,
    loopChainToGroupAlgebra_barraudCorneaCollapseCocycle_ν_circleCosMaxCrit, one_mul,
    hX.loopChainToGroupAlgebra_barraudCorneaCocycle_m_circleCos_eq_mul_single_inv hdense hc S
      circleCosArcCollapse_apply_criticalPoints homotopicRel_circleCosArcCollapse
      (fun _ ↦ circleCosArcCollapse_coe_of_mem_Icc)
      circleCosLowerArcCollapse_apply_criticalPoints homotopicRel_circleCosLowerArcCollapse
      (fun _ ↦ circleCosLowerArcCollapse_coe_of_mem_Icc)]

end IsAdaptedPseudoGradient

end TauCeti
