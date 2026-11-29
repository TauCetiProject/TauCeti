/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Basic
public import TauCeti.Geometry.Manifold.Morse.Boundary.SignedAugmentation
public import TauCeti.Geometry.Manifold.Morse.Boundary.SignedChainComplex
public import TauCeti.Geometry.Manifold.Morse.Boundary.SignedUniqueExtremum
public import TauCeti.Geometry.Manifold.Morse.Sphere.PseudoGradient

/-!
# The Morse complexes and trajectory signs of the height function on the sphere

Let `v` be a unit vector in an `(n + 1)`-dimensional real inner product space and `X` any
pseudo-gradient adapted to the height function `sphereHeight v` on the unit sphere `Sⁿ`. The
critical points of the height function are the north pole `v`, of index `n`, and the south pole
`-v`, of index `0`. This file computes the mod-two and the integral Morse complexes and the signed
trajectory counts of the pair `(sphereHeight v, X)`.

* `X` is Morse–Smale, whatever its choice, since both critical points have extremal index.
* The trajectories from the north pole to the south pole cross the middle level on the equator
  `⟪x, v⟫ = 0`. On the circle `S¹` the equator consists of two points.
* The mod-two Morse boundary vanishes. For `n ≠ 1` the indices of the two poles do not differ by
  one, so no trajectory is counted. For `n = 1` the two trajectories from the north pole to the
  south pole cancel modulo two.
* With orientations of the unstable manifolds, for `n = 1` the two trajectories on `S¹` from `v`
  to `-v` carry opposite signs `+1` and `-1`, so every signed trajectory count vanishes.

So both the mod-two and the integral Morse differentials of the height function vanish, recovering
the homology of `Sⁿ` in degrees `n` and `0`.

The integral Morse boundary vanishes as well, for every adapted pseudo-gradient and every choice
`𝔬` of orientations of the unstable manifolds. Again only `n = 1` needs an argument: the south
pole is then the only critical point of index `0`, so the two trajectories from the north pole to
it carry opposite signs (`IsMorseSmale.signedMorseBoundaryCoeff_eq_zero_of_unique_index_zero`). So
the integral Morse complex of the height function, with coefficients in any ring `R`, is the free
`R`-module on the two poles with zero differential, and its homology is free of rank one in
degrees `0` and `n` (of rank two in degree `0` for `n = 0`) and zero elsewhere: over `ℤ` it is the
integral homology of `Sⁿ`.

## Main declarations

* `TauCeti.IsAdaptedPseudoGradient.isMorseSmale_sphereHeight`: every pseudo-gradient adapted to the
  height function is Morse–Smale.
* `TauCeti.IsAdaptedPseudoGradient.morseTrajectorySlice_sphereHeight`: the trajectories from the
  north pole to the south pole are read on the equator.
* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.morseBoundary_sphereHeight`: the mod-two Morse
  boundary of the height function is zero.
* `TauCeti.IsAdaptedPseudoGradient.exists_trajectorySign_sphereHeight_eq_one_and_eq_neg_one` and
  `TauCeti.IsAdaptedPseudoGradient.signedTrajectoryCount_sphereHeight`: between any
  consecutive-index critical points on `Sⁿ` (which occurs only for `n = 1`, `p = v`, and `q = -v`),
  the two trajectories carry opposite signs `+1` and `-1`, and every signed trajectory count
  vanishes.
* `TauCeti.IsAdaptedPseudoGradient.signedMorseBoundary_sphereHeight`: its integral Morse boundary
  is zero, with coefficients in any ring.
* `TauCeti.IsAdaptedPseudoGradient.free_homology_signedMorseComplex_sphereHeight` and
  `TauCeti.IsAdaptedPseudoGradient.finrank_homology_signedMorseComplex_sphereHeight`: its integral
  Morse homology is free, of rank one in degrees `0` and `n`.

## References

* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 4 (the Morse complex, and its computation for the height function on the sphere).
* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.3 (orientations, signed trajectory counts, and the integral
  Morse complex).
-/

public section

open Metric Module Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]

namespace IsAdaptedPseudoGradient

variable [FiniteDimensional ℝ E] {v : sphere (0 : E) 1}
  {X : (x : sphere (0 : E) 1) → TangentSpace (𝓡 n) x}

/-- **The height function is Morse–Smale for every pseudo-gradient.** Every pseudo-gradient adapted
to the height function on the sphere satisfies the Morse–Smale condition. -/
theorem isMorseSmale_sphereHeight (hX : IsAdaptedPseudoGradient (sphereHeight v) X) :
    hX.IsMorseSmale :=
  IsMorseSmale.of_manifoldMorseIndex_eq_zero_or_eq_finrank (isMorse_sphereHeight v) fun x hx ↦ by
    rcases (mfderiv_sphereHeight_eq_zero_iff v x).1 hx with rfl | rfl
    · exact Or.inr (by simp)
    · exact Or.inl (by simp)

/-- **The trajectories from the north pole to the south pole cross the equator.** The middle-level
slice of the trajectories from `v` to `-v` is the set of points of height zero. -/
theorem morseTrajectorySlice_sphereHeight (hX : IsAdaptedPseudoGradient (sphereHeight v) X) :
    hX.morseTrajectorySlice v (-v) = {x | sphereHeight v x = 0} := by
  have h := hX.unstableSet_inter_stableSet_inter_setOf_sphereHeight_eq
    (a := 0) (by norm_num)
  ext x
  rw [← h, mem_morseTrajectorySlice, sphereHeight_self, sphereHeight_neg_self, add_neg_cancel,
    zero_div]
  simp only [mem_inter_iff, mem_ofPred_eq, and_assoc]

omit [FiniteDimensional ℝ E] in
private theorem eq_poles_of_manifoldMorseIndex_eq_add_one {p q : sphere (0 : E) 1}
    (hp : mfderiv (𝓡 n) 𝓘(ℝ) (sphereHeight v) p = 0)
    (hq : mfderiv (𝓡 n) 𝓘(ℝ) (sphereHeight v) q = 0)
    (hpq : manifoldMorseIndex (𝓡 n) (sphereHeight v) p =
      manifoldMorseIndex (𝓡 n) (sphereHeight v) q + 1) :
    p = v ∧ q = -v ∧ n = 1 := by
  rcases (mfderiv_sphereHeight_eq_zero_iff v p).1 hp with hpv | hpv <;>
    rcases (mfderiv_sphereHeight_eq_zero_iff v q).1 hq with hqv | hqv <;>
    simp only [hpv, hqv, manifoldMorseIndex_sphereHeight_self,
      manifoldMorseIndex_sphereHeight_neg] at hpq <;>
    try omega
  exact ⟨hpv, hqv, hpq⟩

/-- **Opposite trajectory signs on the sphere.** Between any critical points `p` and `q` of
consecutive index for `sphereHeight v` on `Sⁿ` (which occurs only for `n = 1`, `p = v`, and
`q = -v`), the two trajectories from `p` to `q` carry opposite signs `+1` and `-1` for any Morse
charts in which `X` is linear and any orientations. -/
theorem exists_trajectorySign_sphereHeight_eq_one_and_eq_neg_one
    (hX : IsAdaptedPseudoGradient (sphereHeight v) X) {p q : sphere (0 : E) 1}
    {φp : MorseChart (EuclideanSpace ℝ (Fin n)) (sphereHeight v) p}
    {φq : MorseChart (EuclideanSpace ℝ (Fin n)) (sphereHeight v) q}
    (hφp : ∀ y ∈ φp.toChart.source,
      φp.coord (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) φp.toChart y (X y)) =
        fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
    (hφq : ∀ y ∈ φq.toChart.source,
      φq.coord (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) φq.toChart y (X y)) =
        fun i ↦ -(φq.weight i * φq.coord (φq.toChart y) i))
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ)
      (Fin (manifoldMorseIndex (𝓡 n) (sphereHeight v) p)))
    (oq : Orientation ℝ ({i // φq.weight i < 0} → ℝ)
      (Fin (manifoldMorseIndex (𝓡 n) (sphereHeight v) q)))
    (hpq : manifoldMorseIndex (𝓡 n) (sphereHeight v) p =
      manifoldMorseIndex (𝓡 n) (sphereHeight v) q + 1) :
    ∃ y₁ ∈ hX.morseTrajectorySlice p q, ∃ y₂ ∈ hX.morseTrajectorySlice p q,
      hX.trajectorySign φp φq op oq hpq y₁ = 1 ∧ hX.trajectorySign φp φq op oq hpq y₂ = -1 := by
  obtain ⟨hpv, hqv, rfl⟩ := eq_poles_of_manifoldMorseIndex_eq_add_one
    ((φp.mfderiv_eq_zero_iff φp.mem_source).2 rfl)
    ((φq.mfderiv_eq_zero_iff φq.mem_source).2 rfl) hpq
  subst p q
  refine (hX.isMorseSmale_sphereHeight
    ).exists_trajectorySign_eq_one_and_eq_neg_one_of_unique_index_zero
    (isMorse_sphereHeight v) hφp hφq op oq (manifoldMorseIndex_sphereHeight_neg v) hpq
    fun y hy hy0 ↦ ?_
  rcases (mfderiv_sphereHeight_eq_zero_iff v y).1 hy with rfl | rfl
  · simp only [manifoldMorseIndex_sphereHeight_self] at hy0
    omega
  · rfl

/-- **Signed trajectory counts of the height function on the sphere vanish.** Between any critical
points `p` and `q` of consecutive index on `Sⁿ` (which occurs only for `n = 1`, `p = v`, and
`q = -v`), the signed count of trajectories of `sphereHeight v` vanishes. -/
theorem signedTrajectoryCount_sphereHeight (hX : IsAdaptedPseudoGradient (sphereHeight v) X)
    {p q : sphere (0 : E) 1}
    {φp : MorseChart (EuclideanSpace ℝ (Fin n)) (sphereHeight v) p}
    {φq : MorseChart (EuclideanSpace ℝ (Fin n)) (sphereHeight v) q}
    (hφp : ∀ y ∈ φp.toChart.source,
      φp.coord (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) φp.toChart y (X y)) =
        fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ)
      (Fin (manifoldMorseIndex (𝓡 n) (sphereHeight v) p)))
    (oq : Orientation ℝ ({i // φq.weight i < 0} → ℝ)
      (Fin (manifoldMorseIndex (𝓡 n) (sphereHeight v) q)))
    (hpq : manifoldMorseIndex (𝓡 n) (sphereHeight v) p =
      manifoldMorseIndex (𝓡 n) (sphereHeight v) q + 1) :
    hX.signedTrajectoryCount φp φq op oq hpq = 0 := by
  obtain ⟨hpv, hqv, rfl⟩ := eq_poles_of_manifoldMorseIndex_eq_add_one
    ((φp.mfderiv_eq_zero_iff φp.mem_source).2 rfl)
    ((φq.mfderiv_eq_zero_iff φq.mem_source).2 rfl) hpq
  subst p q
  exact hX.signedTrajectoryCount_eq_zero_of_mem_stableSet (φ := φp) (φq := φq) (op := op)
    (oq := oq) (hpq := hpq) hφp (isMorse_sphereHeight v) (manifoldMorseIndex_sphereHeight_self v)
    fun _ _ hy ↦ by simpa [stableSet_sphereHeight_neg] using hy

namespace IsMorseSmale

variable {hX : IsAdaptedPseudoGradient (sphereHeight v) X} (h : hX.IsMorseSmale)
  (hf : IsMorse (𝓡 n) (sphereHeight v))

/-- Every coefficient of the mod-two Morse boundary of the height function on the sphere vanishes.
-/
@[simp]
theorem morseBoundaryCoeff_sphereHeight (p q : criticalPoints (𝓡 n) (sphereHeight v)) :
    h.morseBoundaryCoeff hf p q = 0 := by
  obtain ⟨p, hp⟩ := p
  obtain ⟨q, hq⟩ := q
  by_cases hind : manifoldMorseIndex (𝓡 n) (sphereHeight v) p =
      manifoldMorseIndex (𝓡 n) (sphereHeight v) q + 1
  swap
  · exact h.morseBoundaryCoeff_eq_zero_of_morseIndex_ne_add_one hf hind
  rw [h.morseBoundaryCoeff_eq_ncard hf hind]
  -- The indices `n` and `0` of the poles differ by one only from `v` to `-v`, and only for `n = 1`.
  obtain ⟨hpv, hqv, rfl⟩ := eq_poles_of_manifoldMorseIndex_eq_add_one
    (mem_criticalPoints_iff_mfderiv_eq_zero.1 hp)
    (mem_criticalPoints_iff_mfderiv_eq_zero.1 hq) hind
  subst p q
  rw [hX.morseTrajectorySlice_sphereHeight, ncard_setOf_sphereHeight_eq_zero Fact.out _,
    ZMod.natCast_self]

/-- **The mod-two Morse boundary of the height function on the sphere is zero.** For every
pseudo-gradient adapted to the height function, the mod-two Morse complex is the free
`ZMod 2`-module on the two poles with zero differential. -/
@[simp]
theorem morseBoundary_sphereHeight : h.morseBoundary hf = 0 := by
  ext p q
  simp

end IsMorseSmale

/-! ### The integral Morse complex -/

variable {hX : IsAdaptedPseudoGradient (sphereHeight v) X}
  (𝔬 : MorseOrientation (sphereHeight v) X)

/-- Every coefficient of the integral Morse boundary of the height function on the sphere vanishes,
whatever the orientations of the unstable manifolds. -/
@[simp]
theorem signedMorseBoundaryCoeff_sphereHeight (p q : criticalPoints (𝓡 n) (sphereHeight v)) :
    hX.signedMorseBoundaryCoeff 𝔬 p q = 0 := by
  obtain ⟨q, hq⟩ := q
  by_cases hind : manifoldMorseIndex (𝓡 n) (sphereHeight v) p =
      manifoldMorseIndex (𝓡 n) (sphereHeight v) q + 1
  swap
  · exact signedMorseBoundaryCoeff_eq_zero_of_morseIndex_ne_add_one hind
  have hp : (p : sphere (0 : E) 1) = v ∨ (p : sphere (0 : E) 1) = -v := by
    simpa using p.property
  rw [criticalPoints_sphereHeight, mem_insert_iff, mem_singleton_iff] at hq
  -- The indices `n` and `0` of the poles differ by one only from `v` to `-v`, and only for `n = 1`.
  obtain ⟨rfl, hn⟩ : q = -v ∧ n = 1 := by
    rcases hp with hp | hp <;> rcases hq with rfl | rfl <;>
      simp only [hp, manifoldMorseIndex_sphereHeight_self, manifoldMorseIndex_sphereHeight_neg]
        at hind <;> first | omega | exact ⟨rfl, hind⟩
  -- The south pole is then the only critical point of index `0`.
  refine (hX.isMorseSmale_sphereHeight).signedMorseBoundaryCoeff_eq_zero_of_unique_index_zero
    (isMorse_sphereHeight v) 𝔬 (fun y hy hy0 ↦ ?_) p
  rcases (mfderiv_sphereHeight_eq_zero_iff v y).1 hy with rfl | rfl
  · simp [hn] at hy0
  · rfl

/-- **The integral Morse boundary of the height function on the sphere is zero.** For every
pseudo-gradient adapted to the height function and every choice of orientations of the unstable
manifolds, the integral Morse complex, with coefficients in any ring, is the free module on the two
poles with zero differential. -/
@[simp]
theorem signedMorseBoundary_sphereHeight (hf : IsMorse (𝓡 n) (sphereHeight v)) (R : Type*)
    [Ring R] : hX.signedMorseBoundary 𝔬 hf R = 0 := by
  ext p q
  simp

/-- **The integral Morse homology of the sphere is free.** For every pseudo-gradient adapted to the
height function and every choice of orientations, the integral Morse homology, with coefficients in
any ring, is a free module in each degree, since the integral Morse boundary vanishes. -/
theorem free_homology_signedMorseComplex_sphereHeight (hf : IsMorse (𝓡 n) (sphereHeight v))
    {R : Type*} [Ring R]
    (hsq : hX.signedMorseBoundary 𝔬 hf R ∘ₗ hX.signedMorseBoundary 𝔬 hf R = 0) (k : ℕ) :
    Module.Free R ((hX.signedMorseComplex 𝔬 hf R hsq).homology k) :=
  free_homology_signedMorseComplex_of_signedMorseBoundary_eq_zero hsq
    (signedMorseBoundary_sphereHeight 𝔬 hf R) k

/-- **The integral Morse homology of the sphere.** For every pseudo-gradient adapted to the height
function on `Sⁿ` and every choice of orientations of the unstable manifolds, the integral Morse
homology, with coefficients in any ring with the strong rank condition such as `ℤ`, has rank one in
degrees `0` and `n` and vanishes in every other degree; for `n = 0` it has rank two in degree `0`.
Over `ℤ` it is the integral homology of `Sⁿ`. -/
theorem finrank_homology_signedMorseComplex_sphereHeight (hf : IsMorse (𝓡 n) (sphereHeight v))
    {R : Type*} [Ring R] [StrongRankCondition R]
    (hsq : hX.signedMorseBoundary 𝔬 hf R ∘ₗ hX.signedMorseBoundary 𝔬 hf R = 0) (k : ℕ) :
    finrank R ((hX.signedMorseComplex 𝔬 hf R hsq).homology k) =
      (if k = n then 1 else 0) + if k = 0 then 1 else 0 := by
  rw [finrank_homology_signedMorseComplex_of_signedMorseBoundary_eq_zero hsq
    (signedMorseBoundary_sphereHeight 𝔬 hf R), criticalCount_sphereHeight]
  split_ifs <;> norm_num

end IsAdaptedPseudoGradient

end TauCeti
