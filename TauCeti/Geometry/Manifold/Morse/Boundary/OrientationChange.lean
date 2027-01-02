/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.SignedChainComplex
public import TauCeti.LinearAlgebra.Orientation.Basic

/-!
# Changing the orientations of the integral Morse complex

Let `f` be a Morse function on a compact boundaryless manifold `M` and `X` a pseudo-gradient
adapted to `f`. The integral Morse boundary `TauCeti.IsAdaptedPseudoGradient.signedMorseBoundary`
depends on orientation data `𝔬 : TauCeti.MorseOrientation f X`: a Morse chart at every critical
point, in which `X` is linear, and an orientation of the unstable manifold read in that chart. This
file shows that any two choices `𝔬` and `𝔬'` give isomorphic integral Morse chain complexes,
through explicit sign changes of the generators, and that these isomorphisms compose.

The charts of `𝔬` and `𝔬'` at a critical point `p` may differ. They are compared by the change of
negative coordinates `TauCeti.MorseChart.negativeChange`, along which the orientation chosen by `𝔬`
is transported into the chart of `𝔬'`. The transported orientation either agrees with the one
chosen by `𝔬'` or is its opposite; the **reversal set** `TauCeti.MorseOrientation.reversalSet 𝔬 𝔬'`
consists of the critical points where it is the opposite. The signed counts of trajectories do not
depend on the charts once orientations are transported
(`TauCeti.IsAdaptedPseudoGradient.signedTrajectoryCount_map_negativeChange`), and reversing an
orientation at either end of a trajectory reverses its sign. Hence the boundary coefficient of `q`
in the boundary of `p` changes by one sign for each of `p` and `q` in the reversal set
(`TauCeti.IsAdaptedPseudoGradient.signedMorseBoundaryCoeff_reversalSet`), and the boundary for
`𝔬'` is the conjugate of the boundary for `𝔬` by the involution `Finsupp.signReversal` of the
chains negating the coefficients on the reversal set
(`TauCeti.IsAdaptedPseudoGradient.signedMorseBoundary_eq_signReversal_comp`, and its graded form
`TauCeti.IsAdaptedPseudoGradient.signedMorseBoundaryAt_eq_signReversal_comp`). In particular a
boundary coefficient vanishes for one choice of orientation data exactly when it does for any other
(`TauCeti.IsAdaptedPseudoGradient.signedMorseBoundaryCoeff_eq_zero_iff_eq_zero`), and the integral
boundary squares to zero for one choice exactly when it does for any other.

For a Morse–Smale pseudo-gradient the sign reversals are therefore the components of an isomorphism
of integral Morse chain complexes
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseComplexIso`), and so of their homologies,
through `HomologicalComplex.homologyMapIso`. These isomorphisms form a transitive system: the one
from a choice of orientation data to itself is the identity
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseComplexIso_self`), and the one from `𝔬` to
`𝔬''` is the composite of those from `𝔬` to `𝔬'` and from `𝔬'` to `𝔬''`
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseComplexIso_trans`), because the reversal
sets do (`TauCeti.MorseOrientation.mem_reversalSet_iff_xor`). So the integral Morse homology of
`(f, X)` is determined, up to canonical isomorphism, by `f` and `X` alone.

Equivalently, `𝔬'` is obtained from `𝔬` by transporting its orientations into the charts of `𝔬'`
(`TauCeti.MorseOrientation.transport`), which keeps the integral boundary
(`TauCeti.IsAdaptedPseudoGradient.signedMorseBoundary_transport`), and then reversing them on the
reversal set (`TauCeti.MorseOrientation.transport_reverse_reversalSet`).

When the charts agree, the reversal set of `𝔬` and `𝔬.reverse S` is `S`
(`TauCeti.MorseOrientation.reversalSet_reverse`), and the conjugation above is
`TauCeti.IsAdaptedPseudoGradient.signedMorseBoundary_reverse`.

## Main definitions

* `TauCeti.MorseOrientation.transport`: the orientations of `𝔬` carried into the Morse charts of
  `𝔬'`.
* `TauCeti.MorseOrientation.reversalSet`: the critical points at which two choices of orientation
  data orient the unstable manifold oppositely.
* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseComplexIso`: the isomorphism of
  integral Morse chain complexes for two choices of orientation data.

## Main results

* `TauCeti.MorseOrientation.transport_reverse_reversalSet`: the orientations of `𝔬`, transported
  into the charts of `𝔬'` and reversed on the reversal set, are those of `𝔬'`.
* `TauCeti.IsAdaptedPseudoGradient.signedMorseBoundary_transport`: transporting orientation data
  keeps the integral boundary.
* `TauCeti.MorseOrientation.mem_reversalSet_iff_xor`: reversal sets compose by symmetric
  difference.
* `TauCeti.MorseOrientation.augmentationSign_reversalSet` and
  `TauCeti.MorseOrientation.signedMorseAugmentation_eq_comp_signReversal`: the augmentation signs
  and the augmentation for two choices of orientation data.
* `TauCeti.IsAdaptedPseudoGradient.trajectorySign_transport` and
  `TauCeti.IsAdaptedPseudoGradient.trajectorySign_reversalSet`: the sign of a single trajectory
  under a transport and for two choices of orientation data.
* `TauCeti.IsAdaptedPseudoGradient.signedMorseBoundaryCoeff_reversalSet`: the boundary
  coefficients for two choices of orientation data.
* `TauCeti.IsAdaptedPseudoGradient.signedMorseBoundaryCoeff_eq_zero_iff_eq_zero`: whether a
  boundary coefficient vanishes does not depend on the orientation data.
* `TauCeti.IsAdaptedPseudoGradient.signedMorseBoundary_eq_signReversal_comp` and
  `TauCeti.IsAdaptedPseudoGradient.signedMorseBoundaryAt_eq_signReversal_comp`: the boundaries for
  two choices of orientation data are conjugate.
* `signedMorseBoundary_comp_signedMorseBoundary_eq_zero_iff_eq_zero`, in the namespace
  `TauCeti.IsAdaptedPseudoGradient`: whether the integral boundary squares to zero does not depend
  on the orientation data.
* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseComplexIso_self`,
  `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseComplexIso_trans` and
  `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseComplexIso_symm`: the isomorphisms form a
  transitive system.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.2 (orientations) and §2.4 (the Morse complex over `ℤ`).
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 4 (independence of the Morse complex with integer coefficients from the choice of
  orientations).
-/

public section

open CategoryTheory Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace MorseOrientation

variable (𝔬 𝔬' : MorseOrientation f X)

/-- The **reversal set** of two choices of orientation data: the critical points `p` at which the
orientation of the unstable manifold chosen by `𝔬'` is not the orientation chosen by `𝔬`,
transported along the change of negative coordinates from the Morse chart of `𝔬` at `p` to that of
`𝔬'`. At these points the two orientations are opposite
(`TauCeti.MorseOrientation.orientation_eq_neg_of_mem_reversalSet`). -/
def reversalSet : Set (criticalPoints 𝓘(ℝ, E) f) :=
  {p | 𝔬'.orientation p ≠
    Orientation.map _ ((𝔬.chart p).negativeChange (𝔬'.chart p)) (𝔬.orientation p)}

variable {𝔬 𝔬'} {p : criticalPoints 𝓘(ℝ, E) f}

/-- The defining property of the reversal set. -/
theorem mem_reversalSet_iff :
    p ∈ 𝔬.reversalSet 𝔬' ↔ 𝔬'.orientation p ≠
      Orientation.map _ ((𝔬.chart p).negativeChange (𝔬'.chart p)) (𝔬.orientation p) :=
  Iff.rfl

/-- Off the reversal set, `𝔬'` chooses the orientation of `𝔬` transported into its chart. -/
theorem orientation_eq_of_notMem_reversalSet (hp : p ∉ 𝔬.reversalSet 𝔬') :
    𝔬'.orientation p =
      Orientation.map _ ((𝔬.chart p).negativeChange (𝔬'.chart p)) (𝔬.orientation p) :=
  not_not.1 hp

/-- On the reversal set, `𝔬'` chooses the opposite of the orientation of `𝔬` transported into its
chart. -/
theorem orientation_eq_neg_of_mem_reversalSet (hp : p ∈ 𝔬.reversalSet 𝔬') :
    𝔬'.orientation p =
      -Orientation.map _ ((𝔬.chart p).negativeChange (𝔬'.chart p)) (𝔬.orientation p) :=
  (Orientation.ne_iff_eq_neg_of_card_eq_finrank _ _
    (𝔬'.chart p).card_fin_manifoldMorseIndex_eq_finrank).1 hp

/-- `𝔬'` chooses the orientation of `𝔬` transported into its chart, reversed exactly on the
reversal set. -/
theorem orientation_eq_ite [Decidable (p ∈ 𝔬.reversalSet 𝔬')] :
    𝔬'.orientation p = if p ∈ 𝔬.reversalSet 𝔬' then
      -Orientation.map _ ((𝔬.chart p).negativeChange (𝔬'.chart p)) (𝔬.orientation p) else
      Orientation.map _ ((𝔬.chart p).negativeChange (𝔬'.chart p)) (𝔬.orientation p) := by
  split_ifs with hp
  exacts [orientation_eq_neg_of_mem_reversalSet hp, orientation_eq_of_notMem_reversalSet hp]

variable (𝔬) in
/-- Orientation data reverse themselves nowhere. -/
@[simp]
theorem reversalSet_self : 𝔬.reversalSet 𝔬 = ∅ :=
  eq_empty_iff_forall_notMem.2 fun p hp ↦ hp <| by
    rw [MorseChart.negativeChange_self, Orientation.map_refl, Equiv.refl_apply]

variable (𝔬) in
/-- **Reversing the orientations on `S` has reversal set `S`.** -/
@[simp]
theorem reversalSet_reverse (S : Set (criticalPoints 𝓘(ℝ, E) f)) [DecidablePred (· ∈ S)] :
    𝔬.reversalSet (𝔬.reverse S) = S := by
  ext p
  -- The charts of `𝔬.reverse S` are those of `𝔬` by definition; `change` states the membership
  -- with the charts of `𝔬`, since rewriting `reverse_chart` inside the dependent types fails.
  change (if p ∈ S then -𝔬.orientation p else 𝔬.orientation p) ≠
    Orientation.map _ ((𝔬.chart p).negativeChange (𝔬.chart p)) (𝔬.orientation p) ↔ p ∈ S
  rw [MorseChart.negativeChange_self, Orientation.map_refl, Equiv.refl_apply]
  by_cases hp : p ∈ S
  · simpa [hp] using (Module.Ray.ne_neg_self (𝔬.orientation p)).symm
  · simp [hp]

variable (𝔬 𝔬') in
/-- **Transport of orientation data to other Morse charts.** The orientation data with the Morse
charts of `𝔬'` and, at each critical point `p`, the orientation of `𝔬` carried along the change of
negative coordinates `(𝔬.chart p).negativeChange (𝔬'.chart p)` from the chart of `𝔬` to that of
`𝔬'`. Both orient the unstable manifold of `p` in the same way, so the integral boundary does not
change (`TauCeti.IsAdaptedPseudoGradient.signedMorseBoundaryCoeff_transport`). -/
-- The body is exposed: the type of `orientation` depends on `chart`, and stating
-- `transport_orientation` needs `(𝔬.transport 𝔬').chart` to reduce to `𝔬'.chart`.
@[expose]
noncomputable def transport : MorseOrientation f X where
  chart := 𝔬'.chart
  coord_mfderiv_chart := 𝔬'.coord_mfderiv_chart
  orientation p := Orientation.map _ ((𝔬.chart p).negativeChange (𝔬'.chart p)) (𝔬.orientation p)

variable (𝔬 𝔬') in
/-- Transported orientation data have the Morse charts of the target data. -/
@[simp]
theorem transport_chart : (𝔬.transport 𝔬').chart = 𝔬'.chart :=
  rfl

variable (𝔬 𝔬') in
/-- The orientation of the transported data at `p` is the orientation of `𝔬` carried along the
change of negative coordinates. -/
@[simp]
theorem transport_orientation (p : criticalPoints 𝓘(ℝ, E) f) :
    (𝔬.transport 𝔬').orientation p =
      Orientation.map _ ((𝔬.chart p).negativeChange (𝔬'.chart p)) (𝔬.orientation p) :=
  rfl

variable (𝔬 𝔬') in
/-- **Two choices of orientation data differ by a transport and a reversal**: reversing the
orientations of `𝔬`, transported into the Morse charts of `𝔬'`, at the points of the reversal
set gives `𝔬'`, since two orientations of a finite-dimensional real vector space are equal or
opposite. -/
theorem transport_reverse_reversalSet [DecidablePred (· ∈ 𝔬.reversalSet 𝔬')] :
    (𝔬.transport 𝔬').reverse (𝔬.reversalSet 𝔬') = 𝔬' := by
  -- `reverse_eq_mk` reverses on the reversal set itself, with another decidability instance.
  classical
  convert (𝔬.transport 𝔬').reverse_eq_mk 𝔬'.orientation
  · exact mem_reversalSet_iff
  · rfl

/-! ### The augmentation -/

variable (𝔬 𝔬') in
/-- **Transporting orientation data keeps the augmentation signs.** -/
@[simp]
theorem augmentationSign_transport (q : criticalPoints 𝓘(ℝ, E) f) :
    (𝔬.transport 𝔬').augmentationSign q = 𝔬.augmentationSign q := by
  by_cases hq : manifoldMorseIndex 𝓘(ℝ, E) f q = 0
  · have : IsEmpty (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)) := by rw [hq]; infer_instance
    rw [augmentationSign_of_morseIndex_eq_zero _ hq, augmentationSign_of_morseIndex_eq_zero _ hq]
    -- The transported data have the charts of `𝔬'` and the orientations of `𝔬` carried along
    -- the changes of negative coordinates, by definition (`transport_chart`,
    -- `transport_orientation`). Carrying the basis of the chart of `𝔬` along with them keeps the
    -- sign; and with an empty index type every basis has the positive orientation, so the sign
    -- does not depend on the basis.
    exact congrArg Units.val <| (Orientation.signBasis_eq_of_orientation_eq _
      ((Module.finBasisOfFinrankEq ℝ _ (𝔬.chart q).finrank_negativeWeight_fun).map
        ((𝔬.chart q).negativeChange (𝔬'.chart q)))
      (Module.finBasisOfFinrankEq ℝ _ (𝔬'.chart q).finrank_negativeWeight_fun)
      (by rw [Module.Basis.orientation_isEmpty, Module.Basis.orientation_isEmpty])).trans
        (Orientation.signBasis_map _ _ _)
  · simp [hq]

variable (𝔬 𝔬') in
/-- **Changing the orientation data changes the augmentation signs** at the critical points of the
reversal set. -/
theorem augmentationSign_reversalSet [DecidablePred (· ∈ 𝔬.reversalSet 𝔬')]
    (q : criticalPoints 𝓘(ℝ, E) f) :
    𝔬'.augmentationSign q = (if q ∈ 𝔬.reversalSet 𝔬' then -1 else 1) * 𝔬.augmentationSign q := by
  conv_lhs => rw [← transport_reverse_reversalSet 𝔬 𝔬']
  rw [augmentationSign_reverse, augmentationSign_transport]

variable (𝔬 𝔬') in
/-- **Transporting orientation data keeps the augmentation.** -/
@[simp]
theorem signedMorseAugmentation_transport (R : Type*) [Ring R] :
    (𝔬.transport 𝔬').signedMorseAugmentation R = 𝔬.signedMorseAugmentation R :=
  Finsupp.lhom_ext fun q a ↦ by
    rw [signedMorseAugmentation_single, signedMorseAugmentation_single, augmentationSign_transport]

variable (𝔬 𝔬') in
/-- **Changing the orientation data composes the augmentation with the sign reversal** of the
chains on the reversal set. -/
theorem signedMorseAugmentation_eq_comp_signReversal (R : Type*) [Ring R]
    [DecidablePred (· ∈ 𝔬.reversalSet 𝔬')] :
    𝔬'.signedMorseAugmentation R =
      𝔬.signedMorseAugmentation R ∘ₗ (Finsupp.signReversal R (𝔬.reversalSet 𝔬')).toLinearMap := by
  conv_lhs => rw [← transport_reverse_reversalSet 𝔬 𝔬']
  rw [signedMorseAugmentation_reverse, signedMorseAugmentation_transport]

variable [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]

/-- **Reversal sets compose by symmetric difference.** For three choices of orientation data, a
critical point lies in the reversal set of `𝔬` and `𝔬''` exactly when it lies in one, and only one,
of the reversal sets of `𝔬` and `𝔬'` and of `𝔬'` and `𝔬''`. -/
theorem mem_reversalSet_iff_xor (hX : IsAdaptedPseudoGradient f X) (hf : IsMorse 𝓘(ℝ, E) f)
    {𝔬'' : MorseOrientation f X} :
    p ∈ 𝔬.reversalSet 𝔬'' ↔ Xor (p ∈ 𝔬.reversalSet 𝔬') (p ∈ 𝔬'.reversalSet 𝔬'') := by
  have htrans := hX.negativeChange_trans_negativeChange (𝔬.coord_mfderiv_chart p)
    (𝔬'.coord_mfderiv_chart p) hf (𝔬''.coord_mfderiv_chart p)
  have hne := (Module.Ray.ne_neg_self
    (Orientation.map _ ((𝔬.chart p).negativeChange (𝔬''.chart p)) (𝔬.orientation p))).symm
  -- The hypotheses make the changes of negative coordinates compose (`htrans`). Write the
  -- orientation of `𝔬''` as a signed transport of that of `𝔬'`, and that of `𝔬'` as a signed
  -- transport of that of `𝔬`.
  rw [mem_reversalSet_iff]
  by_cases h₁ : p ∈ 𝔬.reversalSet 𝔬' <;> by_cases h₂ : p ∈ 𝔬'.reversalSet 𝔬''
  · rw [orientation_eq_neg_of_mem_reversalSet h₂, orientation_eq_neg_of_mem_reversalSet h₁,
      Orientation.map_neg, ← Orientation.map_trans, htrans]
    simp only [h₁, h₂, xor_self, iff_false, not_not]
    exact neg_neg
      (Orientation.map _ ((𝔬.chart p).negativeChange (𝔬''.chart p)) (𝔬.orientation p))
  · rw [orientation_eq_of_notMem_reversalSet h₂, orientation_eq_neg_of_mem_reversalSet h₁,
      Orientation.map_neg, ← Orientation.map_trans, htrans]
    simpa [h₁, h₂] using hne
  · rw [orientation_eq_neg_of_mem_reversalSet h₂, orientation_eq_of_notMem_reversalSet h₁,
      ← Orientation.map_trans, htrans]
    simpa [h₁, h₂] using hne
  · rw [orientation_eq_of_notMem_reversalSet h₂, orientation_eq_of_notMem_reversalSet h₁,
      ← Orientation.map_trans, htrans]
    simp [h₁, h₂]

/-- The reversal set does not depend on the order of the two choices of orientation data. -/
theorem reversalSet_comm (hX : IsAdaptedPseudoGradient f X) (hf : IsMorse 𝓘(ℝ, E) f) :
    𝔬'.reversalSet 𝔬 = 𝔬.reversalSet 𝔬' := by
  ext p
  have h := mem_reversalSet_iff_xor (𝔬 := 𝔬) (𝔬' := 𝔬') (𝔬'' := 𝔬) (p := p) hX hf
  rw [reversalSet_self, mem_empty_iff_false, false_iff, xor_iff_not_iff, not_not] at h
  exact h.symm

end MorseOrientation

namespace IsAdaptedPseudoGradient

variable [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  {hX : IsAdaptedPseudoGradient f X} {𝔬 𝔬' : MorseOrientation f X} {hf : IsMorse 𝓘(ℝ, E) f}

variable (hf) in
include hf in
/-- **Transporting orientation data keeps the boundary coefficients**: the signed counts of
trajectories do not depend on the Morse charts, once the orientations are carried along the
changes of negative coordinates. -/
@[simp]
theorem signedMorseBoundaryCoeff_transport (p q : criticalPoints 𝓘(ℝ, E) f) :
    hX.signedMorseBoundaryCoeff (𝔬.transport 𝔬') p q = hX.signedMorseBoundaryCoeff 𝔬 p q := by
  by_cases hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1
  · rw [signedMorseBoundaryCoeff_of_morseIndex_eq_add_one hpq,
      signedMorseBoundaryCoeff_of_morseIndex_eq_add_one hpq]
    exact signedTrajectoryCount_map_negativeChange (𝔬.coord_mfderiv_chart p)
      (𝔬'.coord_mfderiv_chart p) (𝔬.coord_mfderiv_chart q) (𝔬'.coord_mfderiv_chart q) hf _ _ hpq
  · simp [hpq]

/-- **Transporting orientation data keeps the integral boundary.** -/
@[simp]
theorem signedMorseBoundary_transport (R : Type*) [Ring R] :
    hX.signedMorseBoundary (𝔬.transport 𝔬') hf R = hX.signedMorseBoundary 𝔬 hf R :=
  Finsupp.lhom_ext fun p a ↦ Finsupp.ext fun q ↦ by
    rw [signedMorseBoundary_single_apply, signedMorseBoundary_single_apply,
      signedMorseBoundaryCoeff_transport hf]

/-- **Transporting orientation data keeps the graded integral boundary.** -/
@[simp]
theorem signedMorseBoundaryAt_transport (R : Type*) [Ring R] (n : ℕ) :
    hX.signedMorseBoundaryAt (𝔬.transport 𝔬') hf R n = hX.signedMorseBoundaryAt 𝔬 hf R n :=
  Finsupp.lhom_ext fun p a ↦ Finsupp.ext fun q ↦ by
    rw [signedMorseBoundaryAt_single_apply, signedMorseBoundaryAt_single_apply,
      signedMorseBoundaryCoeff_transport hf]

variable (hf) in
include hf in
/-- **Transporting orientation data keeps the sign of every trajectory**: on a trajectory from `p`
to `q`, the sign for the orientations of `𝔬` carried into the Morse charts of `𝔬'` is the sign for
`𝔬`. -/
theorem trajectorySign_transport {p q : criticalPoints 𝓘(ℝ, E) f}
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1) {y : M}
    (hy : y ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q) :
    hX.trajectorySign ((𝔬.transport 𝔬').chart p) ((𝔬.transport 𝔬').chart q)
        ((𝔬.transport 𝔬').orientation p) ((𝔬.transport 𝔬').orientation q) hpq y =
      hX.trajectorySign (𝔬.chart p) (𝔬.chart q) (𝔬.orientation p) (𝔬.orientation q) hpq y :=
  trajectorySign_map_negativeChange (𝔬.coord_mfderiv_chart p) (𝔬'.coord_mfderiv_chart p)
    (𝔬.coord_mfderiv_chart q) (𝔬'.coord_mfderiv_chart q) hf _ _ hpq hy

variable (𝔬 𝔬' hf) in
include hf in
/-- **Changing the orientation data changes the sign of a trajectory.** For two choices `𝔬` and
`𝔬'` of orientation data, possibly in different Morse charts, the sign of a trajectory from `p` to
`q` for `𝔬'` is its sign for `𝔬` multiplied by `-1` for each of `p` and `q` in the reversal set of
`𝔬` and `𝔬'`. -/
theorem trajectorySign_reversalSet [DecidablePred (· ∈ 𝔬.reversalSet 𝔬')]
    {p q : criticalPoints 𝓘(ℝ, E) f}
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1) {y : M}
    (hy : y ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q) :
    hX.trajectorySign (𝔬'.chart p) (𝔬'.chart q) (𝔬'.orientation p) (𝔬'.orientation q) hpq y =
      (if p ∈ 𝔬.reversalSet 𝔬' then -1 else 1) * (if q ∈ 𝔬.reversalSet 𝔬' then -1 else 1) *
        hX.trajectorySign (𝔬.chart p) (𝔬.chart q) (𝔬.orientation p) (𝔬.orientation q) hpq y := by
  conv_lhs => rw [← MorseOrientation.transport_reverse_reversalSet 𝔬 𝔬']
  rw [trajectorySign_reverse, trajectorySign_transport hf hpq hy]

variable (𝔬 𝔬' hf) in
include hf in
/-- **Changing the orientation data changes the signs of the boundary coefficients.** For two
choices `𝔬` and `𝔬'` of orientation data, the coefficient of `q` in the boundary of `p` for `𝔬'` is
the coefficient for `𝔬` multiplied by `-1` for each of `p` and `q` in the reversal set of `𝔬` and
`𝔬'`. -/
theorem signedMorseBoundaryCoeff_reversalSet [DecidablePred (· ∈ 𝔬.reversalSet 𝔬')]
    (p q : criticalPoints 𝓘(ℝ, E) f) :
    hX.signedMorseBoundaryCoeff 𝔬' p q =
      (if p ∈ 𝔬.reversalSet 𝔬' then -1 else 1) * (if q ∈ 𝔬.reversalSet 𝔬' then -1 else 1) *
        hX.signedMorseBoundaryCoeff 𝔬 p q := by
  by_cases hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1
  · rw [signedMorseBoundaryCoeff_of_morseIndex_eq_add_one hpq,
      signedMorseBoundaryCoeff_of_morseIndex_eq_add_one hpq,
      ← signedTrajectoryCount_map_negativeChange (𝔬.coord_mfderiv_chart p)
        (𝔬'.coord_mfderiv_chart p) (𝔬.coord_mfderiv_chart q) (𝔬'.coord_mfderiv_chart q) hf]
    -- Write the orientations of `𝔬'` as signed transports of those of `𝔬`.
    rw [MorseOrientation.orientation_eq_ite (𝔬 := 𝔬) (p := p),
      MorseOrientation.orientation_eq_ite (𝔬 := 𝔬) (p := q)]
    split_ifs <;> simp
  · simp [hpq]

variable (𝔬 𝔬' hf) in
/-- **Changing the orientation data conjugates the boundary.** For two choices `𝔬` and `𝔬'` of
orientation data, the integral Morse boundary for `𝔬'` is the conjugate of that for `𝔬` by the
involution `Finsupp.signReversal` negating the coefficients on the reversal set of `𝔬` and `𝔬'`. -/
theorem signedMorseBoundary_eq_signReversal_comp (R : Type*) [Ring R]
    [DecidablePred (· ∈ 𝔬.reversalSet 𝔬')] :
    hX.signedMorseBoundary 𝔬' hf R =
      (Finsupp.signReversal R (𝔬.reversalSet 𝔬')).toLinearMap ∘ₗ hX.signedMorseBoundary 𝔬 hf R ∘ₗ
        (Finsupp.signReversal R (𝔬.reversalSet 𝔬')).toLinearMap :=
  Finsupp.lhom_ext fun p a ↦ Finsupp.ext fun q ↦ by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [Finsupp.signReversal_single, Finsupp.signReversal_apply, signedMorseBoundary_single_apply,
      signedMorseBoundary_single_apply, signedMorseBoundaryCoeff_reversalSet 𝔬 𝔬' hf]
    split_ifs <;> simp

variable (𝔬 𝔬' hf) in
/-- **Changing the orientation data conjugates the graded boundary.** For two choices `𝔬` and `𝔬'`
of orientation data, the graded integral Morse boundary for `𝔬'` is the conjugate of that for `𝔬`
by the involutions `Finsupp.signReversal` of the graded chains negating the coefficients of the
points of the reversal set of `𝔬` and `𝔬'`. -/
theorem signedMorseBoundaryAt_eq_signReversal_comp (R : Type*) [Ring R]
    [DecidablePred (· ∈ 𝔬.reversalSet 𝔬')] (n : ℕ) :
    hX.signedMorseBoundaryAt 𝔬' hf R n =
      (Finsupp.signReversal R {q | ↑q ∈ 𝔬.reversalSet 𝔬'}).toLinearMap ∘ₗ
        hX.signedMorseBoundaryAt 𝔬 hf R n ∘ₗ
          (Finsupp.signReversal R {p | ↑p ∈ 𝔬.reversalSet 𝔬'}).toLinearMap :=
  Finsupp.lhom_ext fun p a ↦ Finsupp.ext fun q ↦ by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [Finsupp.signReversal_single, Finsupp.signReversal_apply, signedMorseBoundaryAt_single_apply,
      signedMorseBoundaryAt_single_apply, signedMorseBoundaryCoeff_reversalSet 𝔬 𝔬' hf]
    split_ifs <;> simp_all

variable (𝔬 𝔬' hf) in
/-- **Whether the integral boundary squares to zero does not depend on the orientation data.** -/
theorem signedMorseBoundary_comp_signedMorseBoundary_eq_zero_iff_eq_zero (R : Type*) [Ring R] :
    hX.signedMorseBoundary 𝔬' hf R ∘ₗ hX.signedMorseBoundary 𝔬' hf R = 0 ↔
      hX.signedMorseBoundary 𝔬 hf R ∘ₗ hX.signedMorseBoundary 𝔬 hf R = 0 := by
  classical
  -- The sign reversal is an involution, so the boundary for `𝔬'` is the image of that for `𝔬`
  -- under the ring automorphism of conjugation by it.
  have h : hX.signedMorseBoundary 𝔬' hf R =
      (Finsupp.signReversal R (𝔬.reversalSet 𝔬')).conjRingEquiv (hX.signedMorseBoundary 𝔬 hf R) :=
    LinearMap.ext fun c ↦ by
      rw [LinearEquiv.conjRingEquiv_apply_apply, Finsupp.signReversal_symm,
        signedMorseBoundary_eq_signReversal_comp 𝔬 𝔬' hf, LinearMap.comp_apply,
        LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [h, ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, ← map_mul,
    map_eq_zero_iff _ (RingEquiv.injective _)]

variable (𝔬 𝔬' hf) in
include hf in
/-- **Whether a boundary coefficient vanishes does not depend on the orientation data**: changing
the orientation data changes each coefficient of the integral boundary at most by a sign
(`TauCeti.IsAdaptedPseudoGradient.signedMorseBoundaryCoeff_reversalSet`). -/
theorem signedMorseBoundaryCoeff_eq_zero_iff_eq_zero (p q : criticalPoints 𝓘(ℝ, E) f) :
    hX.signedMorseBoundaryCoeff 𝔬' p q = 0 ↔ hX.signedMorseBoundaryCoeff 𝔬 p q = 0 := by
  classical
  rw [signedMorseBoundaryCoeff_reversalSet 𝔬 𝔬' hf]
  split_ifs <;> simp

/-! ### The isomorphism of integral Morse chain complexes -/

namespace IsMorseSmale

variable (h : hX.IsMorseSmale) {R : Type*} [Ring R]

variable (𝔬 𝔬' hf R) in
/-- **The integral Morse complex does not depend on the orientation data.** For a Morse–Smale
pseudo-gradient and two choices `𝔬` and `𝔬'` of orientation data, the integral Morse chain complexes
are isomorphic. In each degree the isomorphism negates the coefficients of the critical points of
the reversal set of `𝔬` and `𝔬'`
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseComplexIso_hom_f_apply`). It induces an
isomorphism of integral Morse homologies through `HomologicalComplex.homologyMapIso`. -/
noncomputable def signedMorseComplexIso [DecidablePred (· ∈ 𝔬.reversalSet 𝔬')] :
    h.signedMorseComplex 𝔬 hf R ≅ h.signedMorseComplex 𝔬' hf R :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (Finsupp.signReversal R {p : {p : criticalPoints 𝓘(ℝ, E) f //
      manifoldMorseIndex 𝓘(ℝ, E) f p = n} | ↑p ∈ 𝔬.reversalSet 𝔬'}).toModuleIso) <| by
    rintro _ n rfl
    rw [signedMorseComplex_d, signedMorseComplex_d]
    refine ModuleCat.hom_ext (LinearMap.ext fun (c : {p : criticalPoints 𝓘(ℝ, E) f //
      manifoldMorseIndex 𝓘(ℝ, E) f p = n + 1} →₀ R) ↦ ?_)
    -- The terms of `signedMorseComplex` are the graded chain modules only by definition, so the
    -- goal is stated on the underlying chains.
    change hX.signedMorseBoundaryAt 𝔬' hf R n (Finsupp.signReversal R _ c) =
      Finsupp.signReversal R _ (hX.signedMorseBoundaryAt 𝔬 hf R n c)
    rw [signedMorseBoundaryAt_eq_signReversal_comp 𝔬 𝔬' hf R n, LinearMap.comp_apply,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
      Finsupp.signReversal_signReversal]

variable [DecidablePred (· ∈ 𝔬.reversalSet 𝔬')]

/-- The orientation-change isomorphism negates the coefficients of a chain on the reversal set. -/
@[simp]
theorem signedMorseComplexIso_hom_f_apply (n : ℕ)
    (c : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ R) :
    (h.signedMorseComplexIso 𝔬 𝔬' hf R).hom.f n c = Finsupp.signReversal R
      {p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} |
        ↑p ∈ 𝔬.reversalSet 𝔬'} c :=
  (rfl)

/-- The inverse of the orientation-change isomorphism also negates the coefficients of a chain on
the reversal set. -/
@[simp]
theorem signedMorseComplexIso_inv_f_apply (n : ℕ)
    (c : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ R) :
    (h.signedMorseComplexIso 𝔬 𝔬' hf R).inv.f n c = Finsupp.signReversal R
      {p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} |
        ↑p ∈ 𝔬.reversalSet 𝔬'} c :=
  -- The inverse component is the inverse of the sign reversal, which is the sign reversal.
  DFunLike.congr_fun Finsupp.signReversal_symm c

/-- **The orientation-change isomorphism from orientation data to themselves is the identity.** -/
@[simp]
theorem signedMorseComplexIso_self [DecidablePred (· ∈ 𝔬.reversalSet 𝔬)] :
    h.signedMorseComplexIso 𝔬 𝔬 hf R = Iso.refl _ := by
  ext n : 2
  refine ModuleCat.hom_ext (LinearMap.ext fun c ↦ ?_)
  -- The component in degree `n` is, by definition, the sign reversal of the graded chains on the
  -- empty reversal set.
  exact DFunLike.congr_fun (Finsupp.signReversal_eq_refl (R := R) (A := R)
    (S := {p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} |
      ↑p ∈ 𝔬.reversalSet 𝔬}) fun p hp ↦ by simp at hp) c

/-- **The orientation-change isomorphisms compose.** For three choices `𝔬`, `𝔬'` and `𝔬''` of
orientation data, the isomorphism from `𝔬` to `𝔬'` followed by that from `𝔬'` to `𝔬''` is the
isomorphism from `𝔬` to `𝔬''`. -/
theorem signedMorseComplexIso_trans {𝔬'' : MorseOrientation f X}
    [DecidablePred (· ∈ 𝔬'.reversalSet 𝔬'')] [DecidablePred (· ∈ 𝔬.reversalSet 𝔬'')] :
    h.signedMorseComplexIso 𝔬 𝔬' hf R ≪≫ h.signedMorseComplexIso 𝔬' 𝔬'' hf R =
      h.signedMorseComplexIso 𝔬 𝔬'' hf R := by
  ext n : 2
  refine ModuleCat.hom_ext (LinearMap.ext fun c ↦ ?_)
  -- The components in degree `n` are, by definition, sign reversals of the graded chains, which
  -- compose by symmetric difference of the reversal sets.
  exact DFunLike.congr_fun (Finsupp.signReversal_trans_signReversal (R := R) (A := R)
    (S := {p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} |
      ↑p ∈ 𝔬.reversalSet 𝔬'})
    (T := {p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} |
      ↑p ∈ 𝔬'.reversalSet 𝔬''})
    (U := {p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} |
      ↑p ∈ 𝔬.reversalSet 𝔬''})
    fun _ ↦ MorseOrientation.mem_reversalSet_iff_xor hX hf) c

/-- **The orientation-change isomorphisms are inverse to each other.** -/
theorem signedMorseComplexIso_symm [DecidablePred (· ∈ 𝔬'.reversalSet 𝔬)] :
    (h.signedMorseComplexIso 𝔬 𝔬' hf R).symm = h.signedMorseComplexIso 𝔬' 𝔬 hf R := by
  ext n : 2
  refine ModuleCat.hom_ext (LinearMap.ext fun c ↦ ?_)
  -- The components in degree `n` are, by definition, inverse sign reversals of the graded chains
  -- on the same reversal set.
  exact DFunLike.congr_fun ((Finsupp.signReversal_symm (R := R) (A := R)).trans
    (Finsupp.signReversal_congr (R := R) (A := R)
      (S := {p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} |
        ↑p ∈ 𝔬.reversalSet 𝔬'})
      (T := {p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} |
        ↑p ∈ 𝔬'.reversalSet 𝔬})
      fun _ ↦ by rw [MorseOrientation.reversalSet_comm hX hf])) c

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
