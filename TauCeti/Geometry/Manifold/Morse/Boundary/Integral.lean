/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Sign
public import TauCeti.LinearAlgebra.Finsupp.IntMatrixMap

/-!
# The integral Morse boundary

Let `f` be a Morse function on a compact boundaryless manifold `M` and `X` a pseudo-gradient
adapted to `f`. The integral Morse boundary counts the trajectories of `X` between critical points
of consecutive index with signs, once the unstable manifold of every critical point is oriented.
This file packages these choices and defines the boundary, over `ℤ` and more generally over any
ring of coefficients.

A `TauCeti.MorseOrientation f X` chooses, at every critical point `p` of `f`, a Morse chart in
which `X` is linear and an orientation of its space of coordinates of negative weight, which is an
orientation of the unstable manifold of `p` at `p`. Such choices always exist
(`TauCeti.IsAdaptedPseudoGradient.nonempty_morseOrientation`).

The coefficient of `q` in the boundary of `p`
(`TauCeti.IsAdaptedPseudoGradient.signedMorseBoundaryCoeff`) is the signed count of the
trajectories from `p` to `q` (`TauCeti.IsAdaptedPseudoGradient.signedTrajectoryCount`) when
`ind p = ind q + 1`, and `0` otherwise. The boundary
(`TauCeti.IsAdaptedPseudoGradient.signedMorseBoundary`) is its linear extension to the free
`R`-module on the critical points, for any ring `R`. It lowers the index by one and the critical
value; in particular it anticommutes with the sign `p ↦ (-1) ^ ind p • p`
(`TauCeti.IsAdaptedPseudoGradient.signedMorseBoundary_comp_signEquiv`). It is compatible with
every change of coefficients along an additive map
(`TauCeti.IsAdaptedPseudoGradient.mapRange_signedMorseBoundary`); in particular the integral
boundary is the boundary with coefficients in `ℤ`. Under the Morse–Smale condition, the boundary
with coefficients in `ZMod 2` is the mod-two Morse boundary, whatever the orientations
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseBoundary_eq_morseBoundary`), so that the
integral boundary reduces modulo two to the mod-two boundary.

The definitions and the signed-sum formulas hold for any adapted pseudo-gradient. A trajectory
with a nonbijective comparison contributes `0`, and `finsum` returns `0` on infinite support.
For Morse–Smale data the coefficient counts finitely many trajectories with signs in `{±1}`.

Reversing the orientations at the critical points of a set `S` (`TauCeti.MorseOrientation.reverse`)
conjugates the boundary by the involution of the chains that negates the coefficients of the
points of `S` (`Finsupp.signReversal`,
`TauCeti.IsAdaptedPseudoGradient.signedMorseBoundary_reverse`). Any two choices of orientations
in the same Morse charts differ in this way (`TauCeti.MorseOrientation.exists_reverse_eq`), so
the boundaries they define are isomorphic.

That the integral boundary squares to zero, which needs the orientations of the compactified
spaces of index-two trajectories, is not proved here but in
`TauCeti.Geometry.Manifold.Morse.Boundary.SignedDifferential`
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseBoundary_comp_signedMorseBoundary`);
the mod-two statement is
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.morseBoundary_comp_morseBoundary`.

## Main definitions

* `TauCeti.MorseOrientation f X`: Morse charts in which `X` is linear, with orientations of their
  unstable coordinates, at all critical points of `f`.
* `TauCeti.MorseOrientation.reverse`: the reversal of these orientations on a set of critical
  points.
* `TauCeti.IsAdaptedPseudoGradient.signedMorseBoundaryCoeff`: the signed count of the trajectories
  from `p` to `q`, or `0` unless `ind p = ind q + 1`.
* `TauCeti.IsAdaptedPseudoGradient.signedMorseBoundary`: the Morse boundary with coefficients in a
  ring `R`.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.nonempty_morseOrientation`: orientation data exist.
* `TauCeti.IsAdaptedPseudoGradient.signedMorseBoundaryCoeff_eq_finsum_mem`: the boundary
  coefficient as a sum of trajectory signs over the trajectory slice.
* `TauCeti.IsAdaptedPseudoGradient.signedMorseBoundaryCoeff_eq_one_or_eq_neg_one_of_ncard_eq_one`:
  a single trajectory between critical points of consecutive index counts `±1`.
* `TauCeti.IsAdaptedPseudoGradient.map_finsum_trajectorySign_smul`: an additive map commutes
  with a signed sum if the images of the unsigned terms vanish together. In particular one
  can evaluate a signed sum of linear equivalences pointwise or sum a constant family by
  multiplying by the signed boundary coefficient.
* `TauCeti.IsAdaptedPseudoGradient.morseIndex_eq_add_one_of_signedMorseBoundaryCoeff_ne_zero`:
  the boundary lowers the index by one. Its form for the coefficients of `signedMorseBoundary`
  is `morseIndex_eq_add_one_of_signedMorseBoundary_single_apply_ne_zero`, in the same namespace.
* `TauCeti.IsAdaptedPseudoGradient.value_lt_of_signedMorseBoundaryCoeff_ne_zero`: the boundary
  lowers the critical value.
* `TauCeti.IsAdaptedPseudoGradient.signedMorseBoundary_comp_signEquiv`: the boundary anticommutes
  with the parity sign.
* `TauCeti.IsAdaptedPseudoGradient.mapRange_signedMorseBoundary`: change of coefficients.
* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseBoundary_eq_morseBoundary`: with
  coefficients in `ZMod 2` it is the mod-two Morse boundary.
* `TauCeti.MorseOrientation.reverse_eq_mk` and `TauCeti.MorseOrientation.exists_reverse_eq`: two
  choices of orientations in the same charts differ by a reversal.
* `TauCeti.IsAdaptedPseudoGradient.trajectorySign_reverse`: reversing orientations at the critical
  points of `S` multiplies the sign of a trajectory by `-1` for each of its ends in `S`.
* `TauCeti.IsAdaptedPseudoGradient.signedMorseBoundary_reverse`: reversing orientations conjugates
  the boundary by `Finsupp.signReversal`.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.2 (orientations) and §2.4 (the Morse complex over `ℤ`).
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 4 (the Morse complex with integer coefficients and its independence of the choice of
  orientations).
-/

public section

open Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

variable (f X) in
/-- **Orientation data for the integral Morse boundary.** At every critical point `p` of `f`, a
Morse chart in which `X` is the linear field `z ↦ (-wᵢ zᵢ)ᵢ`, and an orientation of its space of
coordinates of negative weight. The chart identifies this space with the tangent space at `p` of
the unstable manifold of `p`, so the orientation orients the unstable manifold. -/
@[ext]
structure MorseOrientation where
  /-- The Morse chart at each critical point. -/
  chart (p : criticalPoints 𝓘(ℝ, E) f) : MorseChart E f p
  /-- In each chart, `X` is the linear field `z ↦ (-wᵢ zᵢ)ᵢ`. -/
  coord_mfderiv_chart (p : criticalPoints 𝓘(ℝ, E) f) : ∀ y ∈ (chart p).toChart.source,
    (chart p).coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chart p).toChart y (X y)) =
      fun i ↦ -((chart p).weight i * (chart p).coord ((chart p).toChart y) i)
  /-- The orientation of the coordinates of negative weight of each chart. -/
  orientation (p : criticalPoints 𝓘(ℝ, E) f) :
    Orientation ℝ ({i // (chart p).weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p))

namespace MorseOrientation

variable (𝔬 : MorseOrientation f X) (S : Set (criticalPoints 𝓘(ℝ, E) f)) [DecidablePred (· ∈ S)]

/-- The orientation data with the same Morse charts and the orientations reversed at the critical
points of `S`. -/
-- The body is exposed: the type of `orientation` depends on `chart`, and stating
-- `reverse_orientation` needs `(𝔬.reverse S).chart` to reduce to `𝔬.chart`.
@[expose]
def reverse : MorseOrientation f X where
  chart := 𝔬.chart
  coord_mfderiv_chart := 𝔬.coord_mfderiv_chart
  orientation p := if p ∈ S then -𝔬.orientation p else 𝔬.orientation p

/-- Reversing orientations keeps the Morse charts. -/
@[simp]
theorem reverse_chart : (𝔬.reverse S).chart = 𝔬.chart :=
  rfl

/-- The reversed orientation at a critical point: negated on `S`, unchanged off `S`. -/
@[simp]
theorem reverse_orientation (p : criticalPoints 𝓘(ℝ, E) f) :
    (𝔬.reverse S).orientation p = if p ∈ S then -𝔬.orientation p else 𝔬.orientation p :=
  rfl

/-- Reversing the orientations on the empty set changes nothing. -/
@[simp]
theorem reverse_empty : 𝔬.reverse ∅ = 𝔬 := by
  cases 𝔬
  simp [reverse]

/-- Reversing the orientations on `S` twice gives back the original orientations. -/
@[simp]
theorem reverse_reverse : (𝔬.reverse S).reverse S = 𝔬 := by
  cases 𝔬 with
  | mk chart h o =>
    simp only [reverse]
    congr 1
    funext p
    by_cases hS : p ∈ S
    · simp only [hS, ↓reduceIte]
      exact neg_neg (o p)
    · simp only [hS, ↓reduceIte]
      rfl

/-- **Orientations in the same Morse charts differ by a reversal**: reversing the orientations of
`𝔬` at the critical points where they disagree with orientations `o` in the same charts gives the
orientation data with orientations `o`, since any two orientations of a finite-dimensional real
vector space are equal or opposite. -/
theorem reverse_eq_mk (o : (p : criticalPoints 𝓘(ℝ, E) f) →
      Orientation ℝ ({i // (𝔬.chart p).weight i < 0} → ℝ)
        (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)))
    [DecidablePred (· ∈ {p | o p ≠ 𝔬.orientation p})] :
    𝔬.reverse {p | o p ≠ 𝔬.orientation p} = ⟨𝔬.chart, 𝔬.coord_mfderiv_chart, o⟩ := by
  simp only [reverse]
  congr 1
  funext p
  by_cases hp : o p = 𝔬.orientation p
  · simp only [Set.mem_ofPred_eq, hp, ne_eq, not_true_eq_false, ↓reduceIte]
  · simp only [Set.mem_ofPred_eq, hp, ne_eq, not_false_eq_true, ↓reduceIte]
    exact (((o p).eq_or_eq_neg (𝔬.orientation p)
      (Nat.card_eq_fintype_card.trans
        (𝔬.chart p).card_fin_manifoldMorseIndex_eq_finrank)).resolve_left hp).symm

open scoped Classical in
/-- **Any two choices of orientations in the same Morse charts differ by a reversal**, on the set
of critical points where they disagree (`TauCeti.MorseOrientation.reverse_eq_mk`). -/
theorem exists_reverse_eq {𝔬' : MorseOrientation f X} (h : 𝔬.chart = 𝔬'.chart) :
    ∃ S : Set (criticalPoints 𝓘(ℝ, E) f), 𝔬.reverse S = 𝔬' := by
  obtain ⟨chart', hc', o⟩ := 𝔬'
  obtain rfl : 𝔬.chart = chart' := h
  exact ⟨{p | o p ≠ 𝔬.orientation p}, by convert 𝔬.reverse_eq_mk o⟩

end MorseOrientation

namespace IsAdaptedPseudoGradient

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  (hX : IsAdaptedPseudoGradient f X) (𝔬 : MorseOrientation f X)

/-- The coefficient of the critical point `q` in the integral Morse boundary of the critical point
`p`: `TauCeti.IsAdaptedPseudoGradient.signedTrajectoryCount` when `ind p = ind q + 1`, and `0`
otherwise. When `X` is Morse–Smale, this is the number of trajectories from `p` to `q` counted
with their signs. In general, it is `0` if infinitely many trajectories have a nonzero sign. -/
noncomputable def signedMorseBoundaryCoeff (p q : criticalPoints 𝓘(ℝ, E) f) : ℤ :=
  if hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1 then
    hX.signedTrajectoryCount (𝔬.chart p) (𝔬.chart q) (𝔬.orientation p) (𝔬.orientation q) hpq
  else 0

variable {hX 𝔬}

/-- For critical points of consecutive index, the boundary coefficient is the signed count of the
trajectories. -/
theorem signedMorseBoundaryCoeff_of_morseIndex_eq_add_one {p q : criticalPoints 𝓘(ℝ, E) f}
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1) :
    hX.signedMorseBoundaryCoeff 𝔬 p q =
      hX.signedTrajectoryCount (𝔬.chart p) (𝔬.chart q) (𝔬.orientation p) (𝔬.orientation q) hpq :=
  dite_eq_left hpq

/-- For critical points of consecutive index, the boundary coefficient is the sum of the signs over
the trajectory slice, written with the index condition inside. This is the shape in which signed
counts of broken trajectories split as sums over intermediate critical points. -/
theorem signedMorseBoundaryCoeff_eq_finsum_mem {p q : criticalPoints 𝓘(ℝ, E) f}
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1) :
    hX.signedMorseBoundaryCoeff 𝔬 p q =
      ∑ᶠ z ∈ hX.morseTrajectorySlice p q,
        if h : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1 then
          hX.trajectorySign (𝔬.chart p) (𝔬.chart q) (𝔬.orientation p) (𝔬.orientation q) h z
        else 0 := by
  rw [signedMorseBoundaryCoeff_of_morseIndex_eq_add_one hpq, signedTrajectoryCount_def]
  exact finsum_mem_congr rfl fun _ _ ↦ by rw [dite_eq_left hpq]

/-- **A single trajectory counts `±1`.** If `X` is Morse–Smale and exactly one trajectory joins
critical points `p` and `q` of consecutive index, then the boundary coefficient of `q` in the
boundary of `p` is `±1`, the sign of that trajectory. This is the situation of a pair of critical
points about to die, or just born, in a generic one-parameter family. -/
theorem signedMorseBoundaryCoeff_eq_one_or_eq_neg_one_of_ncard_eq_one (hMS : hX.IsMorseSmale)
    (hf : IsMorse 𝓘(ℝ, E) f) {p q : criticalPoints 𝓘(ℝ, E) f}
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1)
    (h1 : (hX.morseTrajectorySlice p q).ncard = 1) :
    hX.signedMorseBoundaryCoeff 𝔬 p q = 1 ∨ hX.signedMorseBoundaryCoeff 𝔬 p q = -1 := by
  obtain ⟨y, hy⟩ := ncard_eq_one.1 h1
  have hmem := (mem_morseTrajectorySlice _).1 (hy.symm ▸ mem_singleton y)
  rw [signedMorseBoundaryCoeff_of_morseIndex_eq_add_one hpq, signedTrajectoryCount_def, hy,
    finsum_mem_singleton]
  exact trajectorySign_eq_one_or_eq_neg_one (𝔬.coord_mfderiv_chart p) (𝔬.coord_mfderiv_chart q)
    hMS hf ⟨hmem.1, hmem.2.1⟩

/-- The boundary coefficient vanishes between critical points whose indices do not differ by
one. -/
@[simp]
theorem signedMorseBoundaryCoeff_eq_zero_of_morseIndex_ne_add_one
    {p q : criticalPoints 𝓘(ℝ, E) f}
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f p ≠ manifoldMorseIndex 𝓘(ℝ, E) f q + 1) :
    hX.signedMorseBoundaryCoeff 𝔬 p q = 0 :=
  dite_eq_right hpq

/-- Along a boundary coefficient `∂(p, q)`, which vanishes unless `ind p = ind q + 1`, the sign
`(-1) ^ (k * ind p)` is `(-1) ^ (k * ind q) * (-1) ^ k`. -/
theorem neg_one_pow_mul_morseIndex_mul_signedMorseBoundaryCoeff (k : ℕ)
    (p q : criticalPoints 𝓘(ℝ, E) f) :
    (-1 : ℤ) ^ (k * manifoldMorseIndex 𝓘(ℝ, E) f p) * hX.signedMorseBoundaryCoeff 𝔬 p q =
      (-1) ^ (k * manifoldMorseIndex 𝓘(ℝ, E) f q) * (-1) ^ k *
        hX.signedMorseBoundaryCoeff 𝔬 p q := by
  by_cases h : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1
  · rw [h, mul_add, mul_one, pow_add]
  · rw [signedMorseBoundaryCoeff_eq_zero_of_morseIndex_ne_add_one h, mul_zero, mul_zero]

/-- **The integral boundary lowers the index by one**: a nonzero boundary coefficient joins
critical points whose indices differ by one. -/
theorem morseIndex_eq_add_one_of_signedMorseBoundaryCoeff_ne_zero
    {p q : criticalPoints 𝓘(ℝ, E) f} (hpq : hX.signedMorseBoundaryCoeff 𝔬 p q ≠ 0) :
    manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1 := by
  by_contra h
  exact hpq (signedMorseBoundaryCoeff_eq_zero_of_morseIndex_ne_add_one h)

/-- A nonzero boundary coefficient joins critical points with strictly decreasing critical
value. -/
theorem value_lt_of_signedMorseBoundaryCoeff_ne_zero {p q : criticalPoints 𝓘(ℝ, E) f}
    (hpq : hX.signedMorseBoundaryCoeff 𝔬 p q ≠ 0) : f q < f p := by
  have hind := morseIndex_eq_add_one_of_signedMorseBoundaryCoeff_ne_zero hpq
  rw [signedMorseBoundaryCoeff_of_morseIndex_eq_add_one hind, signedTrajectoryCount_def] at hpq
  obtain ⟨z, hz, -⟩ := exists_ne_zero_of_finsum_mem_ne_zero hpq
  have hne : (p : M) ≠ q := fun he ↦ by
    rw [he] at hind
    omega
  exact hX.value_lt_of_mem_morseTrajectorySlice hne hz

/-- The boundary coefficient vanishes unless the critical value drops. -/
theorem signedMorseBoundaryCoeff_eq_zero_of_value_le {p q : criticalPoints 𝓘(ℝ, E) f}
    (hpq : f p ≤ f q) : hX.signedMorseBoundaryCoeff 𝔬 p q = 0 := by
  by_contra hne
  exact (value_lt_of_signedMorseBoundaryCoeff_ne_zero hne).not_ge hpq

/-- **Reversing orientations changes the signs of the trajectories.** Reversing the orientations
at the critical points of `S` multiplies the sign of a trajectory from `p` to `q` by `-1` for each
of `p` and `q` that lies in `S`. -/
theorem trajectorySign_reverse (S : Set (criticalPoints 𝓘(ℝ, E) f)) [DecidablePred (· ∈ S)]
    {p q : criticalPoints 𝓘(ℝ, E) f}
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1) (y : M) :
    hX.trajectorySign ((𝔬.reverse S).chart p) ((𝔬.reverse S).chart q)
        ((𝔬.reverse S).orientation p) ((𝔬.reverse S).orientation q) hpq y =
      (if p ∈ S then -1 else 1) * (if q ∈ S then -1 else 1) *
        hX.trajectorySign (𝔬.chart p) (𝔬.chart q) (𝔬.orientation p) (𝔬.orientation q) hpq y := by
  rw [MorseOrientation.reverse_orientation, MorseOrientation.reverse_orientation]
  by_cases hp : p ∈ S <;> by_cases hq : q ∈ S <;> simp [hp, hq, MorseOrientation.reverse_chart]

/-- **Reversing orientations changes the signs of the boundary coefficients.** Reversing the
orientations at the critical points of `S` multiplies the coefficient of `q` in the boundary of `p`
by `-1` for each of `p` and `q` that lies in `S`: the coefficient is negated when exactly one of
`p` and `q` lies in `S`, and unchanged otherwise. -/
theorem signedMorseBoundaryCoeff_reverse (S : Set (criticalPoints 𝓘(ℝ, E) f))
    [DecidablePred (· ∈ S)] (p q : criticalPoints 𝓘(ℝ, E) f) :
    hX.signedMorseBoundaryCoeff (𝔬.reverse S) p q =
      (if p ∈ S then -1 else 1) * (if q ∈ S then -1 else 1) *
        hX.signedMorseBoundaryCoeff 𝔬 p q := by
  by_cases hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1
  · rw [signedMorseBoundaryCoeff_of_morseIndex_eq_add_one hpq,
      signedMorseBoundaryCoeff_of_morseIndex_eq_add_one hpq, MorseOrientation.reverse_orientation,
      MorseOrientation.reverse_orientation]
    by_cases hp : p ∈ S <;> by_cases hq : q ∈ S <;>
      simp [hp, hq, MorseOrientation.reverse_chart]
  · simp [hpq]

/-! ### Signed sums on a trajectory slice -/

/-- Applying an additive map commutes with a signed sum when the images of the unsigned terms
vanish together. If the summand has infinite support and one image is nonzero, every nonzero
sign gives a nonzero image, so the image sum also has infinite support. -/
theorem map_finsum_trajectorySign_smul {p q : criticalPoints 𝓘(ℝ, E) f}
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1)
    {A B G : Type*} [AddCommGroup A] [AddCommGroup B] [FunLike G A B] [AddMonoidHomClass G A B]
    (g : G) (v : hX.morseTrajectorySlice p q → A) (w : hX.morseTrajectorySlice p q → B)
    (hg : ∀ y, g (v y) = w y) (hw : ∀ y z, w y = 0 → w z = 0) :
    g (∑ᶠ y : hX.morseTrajectorySlice p q,
        hX.trajectorySign (𝔬.chart p) (𝔬.chart q) (𝔬.orientation p) (𝔬.orientation q) hpq y • v y) =
      ∑ᶠ y : hX.morseTrajectorySlice p q,
        hX.trajectorySign (𝔬.chart p) (𝔬.chart q) (𝔬.orientation p) (𝔬.orientation q) hpq y •
          w y := by
  let σ (y : hX.morseTrajectorySlice p q) :=
    hX.trajectorySign (𝔬.chart p) (𝔬.chart q) (𝔬.orientation p) (𝔬.orientation q) hpq y
  by_cases h : (Function.support fun y ↦ σ y • v y).Finite
  · rw [map_finsum g h]
    exact finsum_congr fun y ↦ by rw [map_zsmul, hg]
  rw [finsum_of_infinite_support h, map_zero]
  by_cases hz : ∀ y, w y = 0
  · exact (finsum_eq_zero_of_forall_eq_zero fun y ↦ by rw [hz, smul_zero]).symm
  refine (finsum_of_infinite_support (Set.Infinite.mono ?_ h)).symm
  intro y hy
  have hb : Function.Bijective (hX.trajectoryComparison (𝔬.chart p) (𝔬.chart q) y) := by
    by_contra hn
    exact hy (by simp [σ, trajectorySign_of_not_bijective hn])
  have hu : IsUnit (σ y) :=
    Int.isUnit_iff.2 (trajectorySign_eq_one_or_eq_neg_one_of_bijective hb)
  exact fun hzero ↦ hz fun z ↦ hw y z (hu.smul_eq_zero.mp hzero)

/-- Evaluation commutes with the signed sum of linear equivalences, even on an infinite
trajectory slice. This applies to transport along trajectories in either direction. -/
theorem finsum_trajectorySign_smul_apply {p q : criticalPoints 𝓘(ℝ, E) f}
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1)
    {S : Type*} [Semiring S] {A B : Type*} [AddCommGroup A] [Module S A]
    [AddCommGroup B] [Module S B] (T : hX.morseTrajectorySlice p q → A ≃ₗ[S] B) (a : A) :
    (∑ᶠ y : hX.morseTrajectorySlice p q,
        hX.trajectorySign (𝔬.chart p) (𝔬.chart q) (𝔬.orientation p) (𝔬.orientation q) hpq y •
          (T y).toLinearMap) a =
      ∑ᶠ y : hX.morseTrajectorySlice p q,
        hX.trajectorySign (𝔬.chart p) (𝔬.chart q) (𝔬.orientation p) (𝔬.orientation q) hpq y •
          T y a :=
  map_finsum_trajectorySign_smul (𝔬 := 𝔬) hpq (LinearMap.applyₗ' ℤ a)
    (fun y ↦ (T y).toLinearMap) (fun y ↦ T y a) (fun _ ↦ rfl)
    fun y z hy ↦ (T z).map_eq_zero_iff.mpr ((T y).map_eq_zero_iff.mp hy)

/-- The signed sum of a constant family is the action of `signedMorseBoundaryCoeff`. -/
theorem finsum_trajectorySign_smul_const {p q : criticalPoints 𝓘(ℝ, E) f}
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1)
    {A : Type*} [AddCommGroup A] (a : A) :
    ∑ᶠ y : hX.morseTrajectorySlice p q,
        hX.trajectorySign (𝔬.chart p) (𝔬.chart q) (𝔬.orientation p) (𝔬.orientation q) hpq y • a =
      hX.signedMorseBoundaryCoeff 𝔬 p q • a := by
  rw [signedMorseBoundaryCoeff_of_morseIndex_eq_add_one hpq, signedTrajectoryCount_def,
    ← finsum_set_coe_eq_finsum_mem]
  have h := map_finsum_trajectorySign_smul (hX := hX) (𝔬 := 𝔬) hpq
    ((smulAddHom ℤ A).flip a) (fun _ ↦ (1 : ℤ)) (fun _ ↦ a)
    (fun _ ↦ one_smul ℤ a) (fun _ _ ha ↦ ha)
  simp only [zsmul_eq_mul, mul_one] at h
  exact h.symm

/-! ### The signed boundary -/

section Boundary

variable (hX 𝔬) in
/-- **The Morse boundary with coefficients in a ring `R`.** The `R`-linear endomorphism of the free
module on the critical points of `f` sending a critical point `p` to the sum of the critical points
`q` with `ind q = ind p - 1`, each weighted by `signedMorseBoundaryCoeff`. When `X` is
Morse–Smale, that weight is the number of trajectories from `p` to `q` counted with their signs,
and for `R = ℤ` this is the integral Morse boundary. -/
noncomputable def signedMorseBoundary (hf : IsMorse 𝓘(ℝ, E) f) (R : Type*) [Ring R] :
    (criticalPoints 𝓘(ℝ, E) f →₀ R) →ₗ[R] (criticalPoints 𝓘(ℝ, E) f →₀ R) :=
  haveI := hf.finite_criticalPoints.to_subtype
  Finsupp.intMatrixMap R (hX.signedMorseBoundaryCoeff 𝔬)

variable (hf : IsMorse 𝓘(ℝ, E) f) {R : Type*} [Ring R]

/-- The coefficient of `q` in the Morse boundary of a chain `c` is the sum over the critical
points `p` of `c p` times the boundary coefficient `signedMorseBoundaryCoeff` of `q` in the
boundary of `p`. -/
theorem signedMorseBoundary_apply (c : criticalPoints 𝓘(ℝ, E) f →₀ R)
    (q : criticalPoints 𝓘(ℝ, E) f) :
    hX.signedMorseBoundary 𝔬 hf R c q =
      c.sum fun p a ↦ a * (hX.signedMorseBoundaryCoeff 𝔬 p q : R) :=
  haveI := hf.finite_criticalPoints.to_subtype
  Finsupp.intMatrixMap_apply _ c q

/-- The coefficient of `q` in the Morse boundary of `a • p` is `a` times the boundary coefficient
`signedMorseBoundaryCoeff` of `q` in the boundary of `p`. -/
@[simp]
theorem signedMorseBoundary_single_apply (p q : criticalPoints 𝓘(ℝ, E) f) (a : R) :
    hX.signedMorseBoundary 𝔬 hf R (Finsupp.single p a) q =
      a * (hX.signedMorseBoundaryCoeff 𝔬 p q : R) :=
  haveI := hf.finite_criticalPoints.to_subtype
  Finsupp.intMatrixMap_single_apply _ p a q

variable {hf} in
/-- **The integral boundary lowers the index by one**: a nonzero coefficient of the boundary of a
critical point joins critical points whose indices differ by one. -/
theorem morseIndex_eq_add_one_of_signedMorseBoundary_single_apply_ne_zero
    {p q : criticalPoints 𝓘(ℝ, E) f} {a : R}
    (h : hX.signedMorseBoundary 𝔬 hf R (Finsupp.single p a) q ≠ 0) :
    manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1 := by
  refine morseIndex_eq_add_one_of_signedMorseBoundaryCoeff_ne_zero (hX := hX) (𝔬 := 𝔬) fun h0 ↦
    h ?_
  rw [signedMorseBoundary_single_apply, h0, Int.cast_zero, mul_zero]

/-- **`∂² = 0` on the boundary coefficients.** If the integral Morse boundary squares to zero, then
for all critical points `r` and `q` the products of the boundary coefficients from `r` to `p` and
from `p` to `q` sum to zero over `p`: this sum is the coefficient of `q` in `∂ ∂ r`. -/
theorem finsum_signedMorseBoundaryCoeff_mul_eq_zero
    (hsq : hX.signedMorseBoundary 𝔬 hf ℤ ∘ₗ hX.signedMorseBoundary 𝔬 hf ℤ = 0)
    (r q : criticalPoints 𝓘(ℝ, E) f) :
    ∑ᶠ p, hX.signedMorseBoundaryCoeff 𝔬 r p * hX.signedMorseBoundaryCoeff 𝔬 p q = 0 := by
  have := hf.finite_criticalPoints.to_subtype
  have := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) f)
  have h := DFunLike.congr_fun (LinearMap.congr_fun hsq (Finsupp.single r 1)) q
  rw [LinearMap.comp_apply, LinearMap.zero_apply, signedMorseBoundary_apply,
    Finsupp.sum_fintype _ _ fun _ ↦ zero_mul _] at h
  rw [finsum_eq_sum_of_fintype]
  simpa [signedMorseBoundary_single_apply] using h

/-- The integral Morse boundary of a critical point of index `0` vanishes: no critical point has
index one less. -/
theorem signedMorseBoundary_single_eq_zero_of_morseIndex_eq_zero {p : criticalPoints 𝓘(ℝ, E) f}
    (hp : manifoldMorseIndex 𝓘(ℝ, E) f p = 0) (a : R) :
    hX.signedMorseBoundary 𝔬 hf R (Finsupp.single p a) = 0 := by
  ext q
  rw [signedMorseBoundary_single_apply, signedMorseBoundaryCoeff_eq_zero_of_morseIndex_ne_add_one
    (by omega), Int.cast_zero, mul_zero, FunLike.coe_zero, Pi.zero_apply]

/-- **Change of coefficients.** An additive map `g : R → R'`, for instance a ring homomorphism,
applied to the coefficients of the chains, intertwines the Morse boundaries with coefficients in `R`
and in `R'`: the boundary coefficients are integers, and `g` commutes with integer multiples. -/
theorem mapRange_signedMorseBoundary {R' F : Type*} [Ring R'] [FunLike F R R']
    [AddMonoidHomClass F R R'] (g : F) (c : criticalPoints 𝓘(ℝ, E) f →₀ R) :
    Finsupp.mapRange g (map_zero g) (hX.signedMorseBoundary 𝔬 hf R c) =
      hX.signedMorseBoundary 𝔬 hf R' (Finsupp.mapRange g (map_zero g) c) :=
  haveI := hf.finite_criticalPoints.to_subtype
  Finsupp.mapRange_intMatrixMap _ g c

/-- **Reversing orientations conjugates the boundary.** The Morse boundary for the orientations
reversed at the critical points of `S` is the conjugate of the original boundary by the
involution `Finsupp.signReversal` negating the coefficients on `S`. In particular, the two
boundaries are isomorphic. -/
theorem signedMorseBoundary_reverse (S : Set (criticalPoints 𝓘(ℝ, E) f))
    [DecidablePred (· ∈ S)] :
    hX.signedMorseBoundary (𝔬.reverse S) hf R =
      (Finsupp.signReversal R S).toLinearMap ∘ₗ hX.signedMorseBoundary 𝔬 hf R ∘ₗ
        (Finsupp.signReversal R S).toLinearMap :=
  haveI := hf.finite_criticalPoints.to_subtype
  Finsupp.intMatrixMap_eq_signReversal_comp _ S S (signedMorseBoundaryCoeff_reverse S)

/-- **The integral boundary anticommutes with the parity sign.** The boundary lowers the Morse
index by one, so composing it with the sign change `p ↦ (-1) ^ ind p • p` (`Finsupp.signEquiv`)
on either side gives opposite results. This is the identity that makes the Koszul sign of a
tensor product of Morse complexes cancel the mixed terms of its square. -/
theorem signedMorseBoundary_comp_signEquiv :
    hX.signedMorseBoundary 𝔬 hf R ∘ₗ (Finsupp.signEquiv (A := R) R
        fun p : criticalPoints 𝓘(ℝ, E) f ↦ (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f p).toLinearMap =
      -((Finsupp.signEquiv (A := R) R
        fun p : criticalPoints 𝓘(ℝ, E) f ↦ (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f p).toLinearMap ∘ₗ
          hX.signedMorseBoundary 𝔬 hf R) := by
  refine Finsupp.lhom_ext fun p a ↦ Finsupp.ext fun q ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.neg_apply,
    Finsupp.signEquiv_single, FunLike.coe_neg, Pi.neg_apply, Finsupp.signEquiv_apply,
    signedMorseBoundary_single_apply]
  by_cases hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1
  · simp [hpq, pow_succ, mul_assoc]
  · simp [signedMorseBoundaryCoeff_eq_zero_of_morseIndex_ne_add_one hpq]

/-- **The mod-two reduction of the boundary coefficients.** Under the Morse–Smale condition, the
integral boundary coefficient `signedMorseBoundaryCoeff` of `q` in the boundary of `p`, reduced
modulo two, is the coefficient of `q` in the mod-two Morse boundary of `p`, whatever the
orientations. -/
theorem IsMorseSmale.intCast_signedMorseBoundaryCoeff (h : hX.IsMorseSmale)
    (p q : criticalPoints 𝓘(ℝ, E) f) :
    (hX.signedMorseBoundaryCoeff 𝔬 p q : ZMod 2) = h.morseBoundaryCoeff hf p q := by
  by_cases hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1
  · rw [signedMorseBoundaryCoeff_of_morseIndex_eq_add_one hpq,
      h.morseBoundaryCoeff_eq_intCast_signedTrajectoryCount hf (𝔬.coord_mfderiv_chart p)
        (𝔬.coord_mfderiv_chart q)]
  · rw [signedMorseBoundaryCoeff_eq_zero_of_morseIndex_ne_add_one hpq,
      h.morseBoundaryCoeff_eq_zero_of_morseIndex_ne_add_one hf hpq, Int.cast_zero]

/-- **With coefficients in `ZMod 2`, the Morse boundary is the mod-two Morse boundary.** Under the
Morse–Smale condition, the signs of the trajectories disappear modulo two, so the boundary does
not depend on the orientations. Together with
`TauCeti.IsAdaptedPseudoGradient.mapRange_signedMorseBoundary`, this says that the integral
boundary reduces modulo two to the mod-two boundary. -/
theorem IsMorseSmale.signedMorseBoundary_eq_morseBoundary (h : hX.IsMorseSmale) :
    hX.signedMorseBoundary 𝔬 hf (ZMod 2) = h.morseBoundary hf :=
  Finsupp.lhom_ext fun p a ↦ Finsupp.ext fun q ↦ by
    rw [signedMorseBoundary_single_apply, h.morseBoundary_single_apply,
      h.intCast_signedMorseBoundaryCoeff hf]

end Boundary

omit [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M] in
/-- **Orientation data exist.** For an adapted pseudo-gradient, every critical point has a Morse
chart in which the pseudo-gradient is linear, and every finite-dimensional real vector space has
an orientation. -/
theorem nonempty_morseOrientation (hX : IsAdaptedPseudoGradient f X) :
    Nonempty (MorseOrientation f X) := by
  choose φ hφ using fun p : criticalPoints 𝓘(ℝ, E) f ↦
    hX.exists_morseChart p (mem_criticalPoints_iff_mfderiv_eq_zero.1 p.property)
  exact ⟨⟨φ, hφ, fun p ↦ (φ p).negativeOrientation⟩⟩

end IsAdaptedPseudoGradient

end TauCeti
