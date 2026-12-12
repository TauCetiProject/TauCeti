/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Bockstein
public import TauCeti.Geometry.Manifold.Morse.Boundary.ChainComplex
public import TauCeti.Geometry.Manifold.Morse.Boundary.Diffeomorph
public import TauCeti.Geometry.Manifold.Morse.Boundary.IndexOne
public import TauCeti.Geometry.Manifold.Morse.Boundary.NonorientableDuality
public import TauCeti.Geometry.Manifold.Morse.Boundary.SignedChainComplex
public import TauCeti.Geometry.Manifold.Morse.Boundary.SignedCochainComplex
public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Projectivization
public import TauCeti.Geometry.Manifold.Projectivization.Signs
import TauCeti.Algebra.Homology.ModuleCat.HomologyOfDEqZero
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.Geometry.Manifold.Morse.Boundary.SignedDifferential
import TauCeti.LinearAlgebra.Finsupp.LSum

/-!
# The Morse complex of the real projective plane

On the real projective plane `ℝℙ² = ℙ ℝ (Fin 3 → ℝ)`, the moment function
`[v] ↦ (∑ i, w i * v i ^ 2) / ∑ i, v i ^ 2` with three distinct weights `w` is a Morse function
(`TauCeti.isMorse_projectiveMomentFunction`) with one critical point of each index `0`, `1` and
`2` (`TauCeti.criticalCount_projectiveMomentFunction_real`): a minimum, a saddle and a maximum.
This file computes the trajectories between them, the mod-two Morse complex and the integral Morse
boundary, for pseudo-gradients `X` adapted to this function.

* `X` is Morse–Smale, whatever its choice. The saddle is the only critical point whose index is
  neither `0` nor `2`, so `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.of_subsingleton` applies.
  The same holds for `f ∘ σ`, for every diffeomorphism `σ` of `ℝℙ²`, whose critical points are
  the preimages `σ⁻¹ [eₗ]` of the coordinate points, with the same indices.
* There are exactly two trajectories from the maximum to the saddle and exactly two from the
  saddle to the minimum. The stable manifold of the saddle is a line, whose two halves both come
  from the only critical point of index `2`; its unstable manifold is a line, whose two halves both
  go to the only critical point of index `0`.
* So the mod-two Morse boundary vanishes, and the mod-two Morse complex is `𝔽₂ → 𝔽₂ → 𝔽₂` with
  zero differentials. Its homology is `𝔽₂` in degrees `0`, `1` and `2` and zero above, the
  mod-two homology of `ℝℙ²`.

Over `ℤ` the same two pairs of trajectories give the differentials `±2` from the maximum to the
saddle and `0` from the saddle to the minimum, recovering `H₁(ℝℙ²; ℤ) = ℤ/2`: the two trajectories
into the saddle carry the same sign and the two out of it opposite signs. Those signs come from
orientations of the unstable manifolds, which the mod-two complex does not see.

* The differential `d₁` from the saddle to the minimum vanishes, for every adapted pseudo-gradient
  and every choice of orientations
  (`signedMorseBoundary_single_eq_zero_projectiveMomentFunction_real`), since the minimum is the
  only critical point of index `0`.
* The differential `d₂` from the maximum to the saddle is `±2` for every adapted pseudo-gradient
  commuting with the sign changes of the homogeneous coordinates, such as the one of
  `TauCeti.exists_isAdaptedPseudoGradient_projectiveMomentFunction_mfderiv_smul`, and every choice
  of orientations (`signedMorseBoundary_single_eq_two_or_eq_neg_two_projectiveMomentFunction_real`).
  Let `[e_a]` be the maximum and `[e_b]` the saddle. The reflection `σ` negating the `b`-th
  homogeneous coordinate fixes both and exchanges the two trajectories between them: its fixed
  points other than `[e_b]` form the line `v b = 0`, invariant under the flow, so no trajectory
  into `[e_b]` meets them. In the affine charts, `σ` acts on the tangent space at the saddle by `-1`
  and at the maximum by a reflection, so it reverses the orientations of both unstable manifolds,
  and by `TauCeti.IsAdaptedPseudoGradient.trajectorySign_apply_eq_mul_mul_trajectorySign` the two
  trajectories have the same sign.

So a multiple `n` of the saddle is a boundary exactly when `n` is even
(`single_mem_range_signedMorseBoundary_iff_even_projectiveMomentFunction_real`): this is the
computation `H₁(ℝℙ²; ℤ) = ℤ/2` on the level of the integral Morse boundary.

Every adapted pseudo-gradient of the moment function is Morse–Smale
(`isMorseSmale_projectiveMomentFunction_real`), so the integral Morse chain complex
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseComplex` is defined, and its homology is
that of `ℝℙ²`:

* `H₀ = R` with coefficients in any ring `R`, for every adapted pseudo-gradient;
* `H₁ = ℤ/2` and `H₂ = 0` over `ℤ`, for the adapted pseudo-gradients commuting with the sign
  changes of the homogeneous coordinates: the differential `d₂`, which sends the maximum to `±2`
  times the saddle, is injective and its image consists of the chains with even coefficient at the
  saddle (`injective_signedMorseBoundaryAt_one_projectiveMomentFunction_real`,
  `mem_range_signedMorseBoundaryAt_one_iff_projectiveMomentFunction_real`). Modulo two all three
  homology groups are instead `ZMod 2`.

The integral Morse cochain complex
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCochainComplex`, `Hom_ℤ(CM_*(f; ℤ), R)`, is
then defined too, and its cohomology is that of `ℝℙ²`:

* `H⁰ = R` with coefficients in any ring `R`, for every adapted pseudo-gradient, since the
  coboundary out of degree `0` is the transpose of `d₁ = 0`;
* `H¹ = 0` and `H² = ℤ/2` over `ℤ`, for the adapted pseudo-gradients commuting with the sign
  changes: the coboundary out of degree `1` multiplies the value at the saddle by `±2`, so it is
  injective and its image consists of the cochains with even value at the maximum.

So the torsion of `H₁` reappears in `H²`, as the universal coefficient theorem predicts. It is
detected by the coefficients `ℤ/2`: the reduction modulo two `H²(ℝℙ²; ℤ) → H²(ℝℙ²; ℤ/2)` and the
Bockstein map `H¹(ℝℙ²; ℤ/2) → H²(ℝℙ²; ℤ)` are bijective, by the long exact cohomology sequence of
`0 → ℤ --2--> ℤ → ℤ/2 → 0` (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseBockstein`),
since `H¹(ℝℙ²; ℤ) = 0`, `H³(ℝℙ²; ℤ) = 0` and `H²(ℝℙ²; ℤ)` is killed by `2`. Moreover `H⁰ = ℤ`
differs from `H₂ = 0`: Poincaré duality with untwisted coefficients fails on the nonorientable
`ℝℙ²`. With coefficients in the orientation local system `o(Tℝℙ²)` it holds: the Morse homology of
`-f` in degree `2` with coefficients in `o(Tℝℙ²)` is `R` over any ring `R`, for every adapted
pseudo-gradient and all orientations, since by Poincaré duality with coefficients in the orientation
system (`IsMorseSmale.signedMorseCohomologyEquivNegSignLocalSystemHomology` in the namespace
`TauCeti.IsAdaptedPseudoGradient`) it is the integral Morse cohomology `H⁰ = R` of `f`.

## Main declarations

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `isMorseSmale_projectiveMomentFunction_comp_real`, `isMorseSmale_projectiveMomentFunction_real`:
  every pseudo-gradient adapted to the moment function on `ℝℙ²`, or to its composite with a
  diffeomorphism of `ℝℙ²`, is Morse–Smale.
* `ncard_morseTrajectorySlice_projectiveMomentFunction_real`: between critical points whose indices
  differ by one there are exactly two trajectories.
* `exists_morseTrajectorySlice_eq_pair_projectiveMomentFunction_real`: for a pseudo-gradient
  commuting with the sign changes, they are exchanged by the reflection negating the homogeneous
  coordinate of the target.
* `IsMorseSmale.morseBoundary_projectiveMomentFunction_real`: the mod-two Morse boundary is zero.
* `IsMorseSmale.finrank_homology_morseComplex_projectiveMomentFunction_real`: the mod-two Morse
  homology has dimension `1` in degrees `0`, `1` and `2` and dimension `0` above.
* `signedMorseBoundary_single_eq_zero_projectiveMomentFunction_real`: the integral Morse boundary
  of the saddle is zero.
* `signedMorseBoundaryCoeff_eq_two_or_eq_neg_two_projectiveMomentFunction_real`,
  `signedMorseBoundary_single_eq_two_or_eq_neg_two_projectiveMomentFunction_real`: for a
  pseudo-gradient commuting with the sign changes, the integral Morse boundary of the maximum is
  `±2` times the saddle.
* `single_mem_range_signedMorseBoundary_iff_even_projectiveMomentFunction_real`: a multiple `n` of
  the saddle is an integral Morse boundary exactly when `n` is even.
* `exists_isAdaptedPseudoGradient_signedMorseBoundary_single_projectiveMomentFunction_real`: some
  adapted pseudo-gradient has `d₂ = ±2` for all orientations.
* `signedMorseBoundary_comp_signedMorseBoundary_projectiveMomentFunction_real`: the integral Morse
  boundary squares to zero.
* `nonempty_linearEquiv_homology_zero_signedMorseComplex_projectiveMomentFunction_real`,
  `nonempty_linearEquiv_homology_one_signedMorseComplex_projectiveMomentFunction_real`,
  `isZero_homology_two_signedMorseComplex_projectiveMomentFunction_real`: the integral Morse
  homology in degree `0` is `R` over any ring; over `ℤ`, for pseudo-gradients commuting with the
  sign changes, it is `ℤ/2` in degree `1` and `0` in degree `2`, and so in every degree `p ≥ 2`
  (`isZero_homology_signedMorseComplex_projectiveMomentFunction_real_of_two_le`).
* `mem_range_lcomp_signedMorseBoundaryAt_one_iff_projectiveMomentFunction_real`: over `ℤ`, for
  pseudo-gradients commuting with the sign changes, an integral cochain of index two is a
  coboundary exactly when its value at the maximum is even.
* `nonempty_linearEquiv_homology_zero_signedMorseCochainComplex_projectiveMomentFunction_real`,
  `isZero_homology_one_signedMorseCochainComplex_projectiveMomentFunction_real`,
  `nonempty_linearEquiv_homology_two_signedMorseCochainComplex_projectiveMomentFunction_real`: the
  integral Morse cohomology in degree `0` is `R` over any ring; over `ℤ`, for pseudo-gradients
  commuting with the sign changes, it is `0` in degree `1` and `ℤ/2` in degree `2`.
* `bijective_signedMorseCohomologyCoeffMap_two_projectiveMomentFunction_real`,
  `bijective_signedMorseBockstein_one_projectiveMomentFunction_real`: for pseudo-gradients
  commuting with the sign changes, the reduction modulo two is bijective in degree `2`, and so is
  the Bockstein map from degree `1` to degree `2`.
* `nonempty_linearEquiv_homology_neg_two_twistedMorseComplex_neg_projectiveMomentFunction_real`:
  the Morse homology of `-f` in degree `2` with coefficients in the orientation local system is
  `R` over any ring.

## References

* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 4 (the Morse complex, and its computation for the real projective plane).
* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2 (the Morse complex of `ℝℙ²`).
-/

public section

open Function Module
open scoped ContDiff LinearAlgebra.Projectivization Manifold

namespace TauCeti

variable {w : Fin 3 → ℝ}

namespace IsAdaptedPseudoGradient

variable {X : (x : ℙ ℝ (Fin 3 → ℝ)) → TangentSpace 𝓘(ℝ, Fin 2 → ℝ) x}

/-- **The moment function of `ℝℙ²` composed with a diffeomorphism is Morse–Smale for every
pseudo-gradient.** For distinct weights and a diffeomorphism `σ` of `ℝℙ²`, the function `f ∘ σ` has
a single critical point whose index is neither `0` nor `2`, the preimage of the saddle of `f`. -/
theorem isMorseSmale_projectiveMomentFunction_comp_real (hw : Injective w)
    (σ : ℙ ℝ (Fin 3 → ℝ) ≃ₘ^∞⟮𝓘(ℝ, Fin 2 → ℝ), 𝓘(ℝ, Fin 2 → ℝ)⟯ ℙ ℝ (Fin 3 → ℝ))
    {Y : (x : ℙ ℝ (Fin 3 → ℝ)) → TangentSpace 𝓘(ℝ, Fin 2 → ℝ) x}
    (hY : IsAdaptedPseudoGradient (projectiveMomentFunction ℝ w ∘ σ) Y) : hY.IsMorseSmale := by
  refine IsMorseSmale.of_subsingleton
    ((isMorse_comp_diffeomorph_iff σ).2 (isMorse_projectiveMomentFunction hw)) ?_
  have hsub := subsingleton_setOf_manifoldMorseIndex_projectiveMomentFunction_real hw 1
  -- `σ` sends a critical point of `f ∘ σ` of index neither `0` nor `2` to the saddle of `f`.
  have h1 (z : ℙ ℝ (Fin 3 → ℝ))
      (hz : mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ) (projectiveMomentFunction ℝ w ∘ σ) z = 0 ∧
        manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w ∘ σ) z ≠ 0 ∧
        manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w ∘ σ) z ≠
          Module.finrank ℝ (Fin 2 → ℝ)) :
      σ z ∈ {x | mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ) (projectiveMomentFunction ℝ w) x = 0 ∧
        manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) x = 1} := by
    obtain ⟨hz, hz0, hz2⟩ := hz
    obtain ⟨l, hl⟩ :=
      exists_apply_eq_mk_single_of_mfderiv_projectiveMomentFunction_comp_eq_zero σ hw hz
    rw [manifoldMorseIndex_projectiveMomentFunction_comp_of_apply_eq_mk_single σ hl, ← hl]
      at hz0 hz2
    rw [Module.finrank_fin_fun] at hz2
    have hle : manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) (σ z) ≤ 2 :=
      manifoldMorseIndex_le_finrank.trans_eq (Module.finrank_fin_fun ℝ)
    exact ⟨hl ▸ mfderiv_projectiveMomentFunction_mk_single_eq_zero l, by omega⟩
  exact fun x hx y hy ↦ σ.injective (hsub (h1 x hx) (h1 y hy))

/-- **The moment function on `ℝℙ²` is Morse–Smale for every pseudo-gradient.** For distinct
weights, every pseudo-gradient adapted to the moment function on the real projective plane
satisfies the Morse–Smale condition: its saddle is its only critical point of index neither `0`
nor `2`. -/
theorem isMorseSmale_projectiveMomentFunction_real (hw : Injective w)
    (hX : IsAdaptedPseudoGradient (projectiveMomentFunction ℝ w) X) : hX.IsMorseSmale :=
  isMorseSmale_projectiveMomentFunction_comp_real hw (Diffeomorph.refl _ _ _) hX

/-- **Two trajectories between consecutive indices on `ℝℙ²`.** For distinct weights and every
pseudo-gradient adapted to the moment function on the real projective plane, there are exactly two
trajectories from a critical point `p` to a critical point `q` of index one less: from the maximum
to the saddle, and from the saddle to the minimum. -/
theorem ncard_morseTrajectorySlice_projectiveMomentFunction_real (hw : Injective w)
    (hX : IsAdaptedPseudoGradient (projectiveMomentFunction ℝ w) X) {p q : ℙ ℝ (Fin 3 → ℝ)}
    (hp : mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ) (projectiveMomentFunction ℝ w) p = 0)
    (hq : mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ) (projectiveMomentFunction ℝ w) q = 0)
    (hpq : manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) p =
      manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) q + 1) :
    (hX.morseTrajectorySlice p q).ncard = 2 := by
  have h := hX.isMorseSmale_projectiveMomentFunction_real hw
  have hf := isMorse_projectiveMomentFunction (𝕜 := ℝ) hw
  have hsub := subsingleton_setOf_manifoldMorseIndex_projectiveMomentFunction_real hw
  have hle : manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) p ≤ 2 :=
    manifoldMorseIndex_le_finrank.trans_eq (Module.finrank_fin_fun ℝ)
  -- Either `p` is the maximum and `q` the saddle, or `q` is the minimum and `p` the saddle.
  obtain hp2 | hq0 : manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) p = 2 ∨
      manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) q = 0 := by omega
  · refine h.ncard_morseTrajectorySlice_eq_two_of_unique_index_finrank hf hq
      (by rw [Module.finrank_fin_fun]; omega) fun y hy hy2 ↦ hsub 2 ⟨hy, ?_⟩ ⟨hp, hp2⟩
    rwa [Module.finrank_fin_fun] at hy2
  · exact h.ncard_morseTrajectorySlice_eq_two_of_unique_index_zero hf hp (by omega)
      fun y hy hy0 ↦ hsub 0 ⟨hy, hy0⟩ ⟨hq, hq0⟩

namespace IsMorseSmale

variable {hX : IsAdaptedPseudoGradient (projectiveMomentFunction ℝ w) X} (h : hX.IsMorseSmale)
  (hf : IsMorse 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w))

/-- **The mod-two Morse boundary of `ℝℙ²` is zero.** For every pseudo-gradient adapted to the
moment function on the real projective plane, the mod-two Morse complex is the free
`ZMod 2`-module on the minimum, the saddle and the maximum, with zero differential. -/
@[simp]
theorem morseBoundary_projectiveMomentFunction_real : h.morseBoundary hf = 0 := by
  have hw := isMorse_projectiveMomentFunction_iff.1 hf
  exact h.morseBoundary_eq_zero_of_finrank_eq_two hf (Module.finrank_fin_fun ℝ)
    (subsingleton_setOf_manifoldMorseIndex_projectiveMomentFunction_real hw 2)
    (subsingleton_setOf_manifoldMorseIndex_projectiveMomentFunction_real hw 0)

/-- **The mod-two Morse homology of `ℝℙ²`.** For distinct weights, so that the moment function on
the real projective plane is Morse, and every pseudo-gradient adapted to it, the mod-two Morse
homology has dimension `1` in degrees `0`, `1` and `2`, and dimension `0` in higher degrees. -/
theorem finrank_homology_morseComplex_projectiveMomentFunction_real (n : ℕ) :
    finrank (ZMod 2) ((h.morseComplex hf).homology n) = if n ≤ 2 then 1 else 0 := by
  rw [h.finrank_homology_morseComplex_of_morseBoundary_eq_zero hf
      (h.morseBoundary_projectiveMomentFunction_real hf),
    criticalCount_projectiveMomentFunction_real (isMorse_projectiveMomentFunction_iff.1 hf)]
  split_ifs <;> simp

end IsMorseSmale

/-- **The integral Morse boundary of the saddle of `ℝℙ²` is zero.** For every pseudo-gradient
adapted to the moment function on the real projective plane and every choice of orientations of
the unstable manifolds, the two trajectories from the saddle to the minimum carry opposite signs,
so the Morse boundary of the saddle vanishes, with coefficients in any ring. -/
theorem signedMorseBoundary_single_eq_zero_projectiveMomentFunction_real
    (hX : IsAdaptedPseudoGradient (projectiveMomentFunction ℝ w) X)
    (hf : IsMorse 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w)) {R : Type*} [Ring R]
    (𝔬 : MorseOrientation (projectiveMomentFunction ℝ w) X)
    {p : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w)}
    (hp : manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) p = 1) (a : R) :
    hX.signedMorseBoundary 𝔬 hf R (Finsupp.single p a) = 0 :=
  have hw := isMorse_projectiveMomentFunction_iff.1 hf
  IsMorseSmale.signedMorseBoundary_single_eq_zero_of_unique_index_zero
    (hX.isMorseSmale_projectiveMomentFunction_real hw) hf 𝔬 hp
    (subsingleton_setOf_manifoldMorseIndex_projectiveMomentFunction_real hw 0) a

/-- **`∂² = 0` on `ℝℙ²`.** For every pseudo-gradient adapted to the moment function on the real
projective plane and every choice of orientations of the unstable manifolds, the integral Morse
boundary squares to zero, with coefficients in any ring. -/
theorem signedMorseBoundary_comp_signedMorseBoundary_projectiveMomentFunction_real
    (hX : IsAdaptedPseudoGradient (projectiveMomentFunction ℝ w) X)
    (hf : IsMorse 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w))
    (𝔬 : MorseOrientation (projectiveMomentFunction ℝ w) X) (R : Type*) [Ring R] :
    hX.signedMorseBoundary 𝔬 hf R ∘ₗ hX.signedMorseBoundary 𝔬 hf R = 0 :=
  (hX.isMorseSmale_projectiveMomentFunction_real (isMorse_projectiveMomentFunction_iff.1 hf))
    |>.signedMorseBoundary_comp_signedMorseBoundary hf 𝔬

/-- For distinct weights, the moment function on `ℝℙ²` has exactly one critical point of each index
`k ≤ 2`. -/
theorem exists_forall_eq_projectiveMomentFunction_real (hw : Injective w) {k : ℕ}
    (hk : k ≤ 2) :
    ∃ p : {p : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) //
        manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) p = k}, ∀ q, q = p :=
  Nat.card_eq_one_iff_exists.1 <| by
    rw [natCard_criticalPoints_manifoldMorseIndex_eq_toNat_criticalCount,
      criticalCount_projectiveMomentFunction_real hw, ite_eq_left_iff.2 fun h ↦ absurd hk h,
      ENat.toNat_one]

/-- A chain supported on critical points of index `k`, when `p` is the only one, is a multiple of
`p`. -/
private theorem eq_single_of_forall_eq_projectiveMomentFunction_real {k : ℕ}
    {p : {p : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) //
      manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) p = k}}
    (hp : ∀ q, q = p) {R : Type*} [Zero R]
    (c : {p : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) //
      manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) p = k} →₀ R) :
    c = Finsupp.single p (c p) :=
  letI : Unique _ := ⟨⟨p⟩, hp⟩
  Finsupp.unique_single c

/-- **`H₀(ℝℙ²) = R`.** For every pseudo-gradient adapted to the moment function on the real
projective plane and every choice of orientations, the integral Morse homology in degree `0`, with
coefficients in any ring `R`, is `R`, since the minimum is the only critical point of index `0`. -/
theorem nonempty_linearEquiv_homology_zero_signedMorseComplex_projectiveMomentFunction_real
    (hX : IsAdaptedPseudoGradient (projectiveMomentFunction ℝ w) X)
    (hf : IsMorse 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w))
    (𝔬 : MorseOrientation (projectiveMomentFunction ℝ w) X) {R : Type*} [Ring R] :
    Nonempty
      ((hX.isMorseSmale_projectiveMomentFunction_real (isMorse_projectiveMomentFunction_iff.1 hf)
        |>.signedMorseComplex 𝔬 hf R).homology 0 ≃ₗ[R] R) := by
  have hMS :=
    hX.isMorseSmale_projectiveMomentFunction_real (isMorse_projectiveMomentFunction_iff.1 hf)
  have hw := isMorse_projectiveMomentFunction_iff.1 hf
  obtain ⟨p, hp⟩ := exists_forall_eq_projectiveMomentFunction_real hw (k := 0) (by norm_num)
  exact hMS.nonempty_linearEquiv_homology_zero_signedMorseComplex
    (IsMorseSmale.signedMorseBoundaryAt_zero_eq_zero_of_unique_index_zero hf
      (hX.isMorseSmale_projectiveMomentFunction_real hw)
      (subsingleton_setOf_manifoldMorseIndex_projectiveMomentFunction_real hw 0)) p hp

/-! ### The integral boundary of the maximum -/

section Maximum

variable {X : (x : ℙ ℝ (Fin 3 → ℝ)) → TangentSpace 𝓘(ℝ, Fin 2 → ℝ) x}
  (hX : IsAdaptedPseudoGradient (projectiveMomentFunction ℝ w) X)
  (hXε : ∀ (ε : Fin 3 → ℤˣ) x,
    mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) (ε • ·) x (X x) = X (ε • x))

/-- The reflection negating the `b`-th homogeneous coordinate, as a diffeomorphism of `ℝℙ²`. -/
private noncomputable abbrev reflection (b : Fin 3) :
    ℙ ℝ (Fin 3 → ℝ) ≃ₘ^∞⟮𝓘(ℝ, Fin 2 → ℝ), 𝓘(ℝ, Fin 2 → ℝ)⟯ ℙ ℝ (Fin 3 → ℝ) :=
  Diffeomorph.constSmul 𝓘(ℝ, Fin 2 → ℝ) ∞ (Pi.mulSingle b (-1) : Fin 3 → ℤˣ)

private theorem comp_reflection (b : Fin 3) :
    projectiveMomentFunction ℝ w ∘ reflection b = projectiveMomentFunction ℝ w :=
  funext fun x ↦ by
    rw [Function.comp_apply, Diffeomorph.constSmul_apply, projectiveMomentFunction_smul]

include hXε in
private theorem mfderiv_reflection (b : Fin 3) (y : ℙ ℝ (Fin 3 → ℝ)) :
    mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) (reflection b) y (X y) = X (reflection b y) := by
  rw [Diffeomorph.coe_constSmul]
  exact hXε _ y

include hXε in
/-- **The reflection moves every point of a trajectory into a coordinate point.** On a trajectory
of `X` from another point to the coordinate point `[e_b]`, the reflection negating the `b`-th
coordinate fixes no point: its fixed points other than `[e_b]` lie on the line `v b = 0`, which is
invariant under the flow and closed, so a trajectory through one of them cannot tend to `[e_b]`. -/
private theorem reflection_ne_of_mem_morseTrajectorySlice {p : ℙ ℝ (Fin 3 → ℝ)} {b : Fin 3}
    (hpb : p ≠ Projectivization.mk ℝ (Pi.single b 1 : Fin 3 → ℝ) (by simp)) {y : ℙ ℝ (Fin 3 → ℝ)}
    (hy : y ∈ hX.morseTrajectorySlice p
      (Projectivization.mk ℝ (Pi.single b 1 : Fin 3 → ℝ) (by simp))) :
    reflection b y ≠ y := by
  intro hfix
  obtain ⟨-, hys, hyv⟩ := hX.mem_morseTrajectorySlice.1 hy
  have hlt := hX.value_lt_of_mem_morseTrajectorySlice hpb hy
  rw [Diffeomorph.constSmul_apply] at hfix
  -- The fixed point `y` of the reflection lies above `[e_b]`, so it is off the affine open at `b`,
  -- and its trajectory stays on the closed line `v b = 0`, which does not contain `[e_b]`.
  have hyb : y ∉ Projectivization.affineOpen b := fun hmem ↦ by
    rw [eq_mk_single_of_mulSingle_neg_one_smul_eq hfix hmem] at hyv
    linarith
  exact notMem_affineOpen_of_notMem_affineOpen_of_mem_stableSet hX
    (mem_criticalPoints_iff_mfderiv_eq_zero.1
      (mk_single_mem_criticalPoints_projectiveMomentFunction (𝕜 := ℝ) w b))
    (hXε _) hyb hys ((Projectivization.mk_single_mem_affineOpen_iff b b).2 rfl)

include hXε in
/-- **The two trajectories into a coordinate point are exchanged by a reflection.** Let `p` be a
critical point of the moment function on `ℝℙ²` whose index is one more than that of the coordinate
point `[e_b]`, and let `σ_b` negate the `b`-th homogeneous coordinate. Then the middle-level slice
of the trajectories from `p` to `[e_b]` is `{y, σ_b y}` for a point `y` not fixed by `σ_b`: there
are two trajectories (`ncard_morseTrajectorySlice_projectiveMomentFunction_real`), `σ_b` fixes
both critical points and permutes the trajectories between them, and it fixes none of them. -/
theorem exists_morseTrajectorySlice_eq_pair_projectiveMomentFunction_real (hw : Injective w)
    {p : ℙ ℝ (Fin 3 → ℝ)} {b : Fin 3}
    (hp : mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ) (projectiveMomentFunction ℝ w) p = 0)
    (hpq : manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) p =
      manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w)
        (Projectivization.mk ℝ (Pi.single b 1 : Fin 3 → ℝ) (by simp)) + 1) :
    ∃ y, hX.morseTrajectorySlice p (Projectivization.mk ℝ (Pi.single b 1 : Fin 3 → ℝ) (by simp)) =
        {y, (Pi.mulSingle b (-1) : Fin 3 → ℤˣ) • y} ∧
      (Pi.mulSingle b (-1) : Fin 3 → ℤˣ) • y ≠ y := by
  set q := Projectivization.mk ℝ (Pi.single b 1 : Fin 3 → ℝ) (by simp)
  have hq : mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ) (projectiveMomentFunction ℝ w) q = 0 :=
    mem_criticalPoints_iff_mfderiv_eq_zero.1
      (mk_single_mem_criticalPoints_projectiveMomentFunction (𝕜 := ℝ) w b)
  obtain ⟨a, rfl⟩ : ∃ a, Projectivization.mk ℝ (Pi.single a 1 : Fin 3 → ℝ) (by simp) = p := by
    simpa [criticalPoints_projectiveMomentFunction hw] using
      mem_criticalPoints_iff_mfderiv_eq_zero.2 hp
  have hpb : Projectivization.mk ℝ (Pi.single a 1 : Fin 3 → ℝ) (by simp) ≠ q := fun h ↦ by
    rw [h] at hpq
    omega
  -- The reflection fixes both critical points, so it permutes the trajectories between them.
  have hσ (c : Fin 3) : reflection b (Projectivization.mk ℝ (Pi.single c 1 : Fin 3 → ℝ) (by simp)) =
      Projectivization.mk ℝ (Pi.single c 1 : Fin 3 → ℝ) (by simp) := by
    rw [Diffeomorph.constSmul_apply, signs_smul_mk_single]
  have hσq : reflection b q = q := hσ b
  have hcard := hX.ncard_morseTrajectorySlice_projectiveMomentFunction_real hw hp hq hpq
  obtain ⟨y, hy⟩ := Set.nonempty_of_ncard_ne_zero
    (s := hX.morseTrajectorySlice (Projectivization.mk ℝ (Pi.single a 1 : Fin 3 → ℝ) (by simp)) q)
    (by omega)
  have hσy : reflection b y ∈ hX.morseTrajectorySlice
      (Projectivization.mk ℝ (Pi.single a 1 : Fin 3 → ℝ) (by simp)) q := by
    rw [← hσ a, ← hσq, ← image_morseTrajectorySlice_diffeomorph (comp_reflection b) hX hX
      (mfderiv_reflection hXε b)]
    exact Set.mem_image_of_mem _ hy
  have hne : reflection b y ≠ y := reflection_ne_of_mem_morseTrajectorySlice hX hXε hpb hy
  rw [Diffeomorph.constSmul_apply] at hσy hne
  refine ⟨y, (Set.eq_of_subset_of_ncard_le (Set.pair_subset hy hσy)
    (by rw [hcard, Set.ncard_pair hne.symm]) (Set.finite_of_ncard_ne_zero (by omega))).symm, hne⟩

/-- In the affine chart at `a`, the reflection negating another coordinate `b` changes the sign of
exactly one affine coordinate, so as a linear map of `ℝ²` it has negative determinant. -/
private theorem det_chartSigns_mulSingle_neg_one_neg {a b : Fin 3} (hab : a ≠ b) :
    LinearMap.det (DistribMulAction.toLinearEquiv ℝ (Fin 2 → ℝ)
      (chartSigns (Pi.mulSingle b (-1) : Fin 3 → ℤˣ) a) : (Fin 2 → ℝ) →ₗ[ℝ] Fin 2 → ℝ) < 0 := by
  set c := chartSigns (Pi.mulSingle b (-1) : Fin 3 → ℤˣ) a
  -- The change of signs is diagonal, with exactly one entry `-1` since `a ≠ b`.
  have hS : LinearMap.toMatrix' (DistribMulAction.toLinearEquiv ℝ (Fin 2 → ℝ) c :
      (Fin 2 → ℝ) →ₗ[ℝ] Fin 2 → ℝ) = Matrix.diagonal fun j ↦ ((c j : ℤ) : ℝ) := by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp [LinearMap.toMatrix'_apply, Units.smul_def]
    · simp [LinearMap.toMatrix'_apply, hij]
  rw [← LinearMap.det_toMatrix', hS, Matrix.det_diagonal]
  have := congrArg (fun u : ℤˣ ↦ ((u : ℤ) : ℝ)) (prod_chartSigns_mulSingle_neg_one_of_ne hab)
  push_cast at this
  rw [this]
  norm_num

include hX in
/-- At the maximum `[e_a]`, the reflection negating another coordinate `b` acts on the unstable
frame of the orientation data by a linear map reversing their orientation: its derivative is
conjugate to the change of signs of the affine coordinates at `a`, which has a single sign `-1`. -/
private theorem exists_mfderiv_reflection_unstableFrame_of_eq_two
    (hf : IsMorse 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w))
    (𝔬 : MorseOrientation (projectiveMomentFunction ℝ w) X)
    {p : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w)}
    (hp : manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) p = 2) {a b : Fin 3}
    (ha : Projectivization.mk ℝ (Pi.single a 1 : Fin 3 → ℝ) (by simp) = p) (hab : a ≠ b) :
    ∃ L : ({i // (𝔬.chart p).weight i < 0} → ℝ) ≃ₗ[ℝ] ({i // (𝔬.chart p).weight i < 0} → ℝ),
      (∀ v, mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) (reflection b) p
          (hX.unstableFrame (𝔬.chart p) p v) = hX.unstableFrame (𝔬.chart p) p (L v)) ∧
        Orientation.map _ L (𝔬.orientation p) =
          Units.map (Int.castRingHom ℝ).toMonoidHom (-1) • 𝔬.orientation p := by
  set ε : Fin 3 → ℤˣ := Pi.mulSingle b (-1)
  -- At `p` the unstable frame is an isomorphism `F` onto the tangent space, since `ind p = 2`.
  have hmem : (p : ℙ ℝ (Fin 3 → ℝ)) ∈ hX.flow.unstableSet p :=
    (hX.mem_unstableSet_inter_stableSet_self
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 p.property)).1
  have hinj := hX.injective_unstableFrame_of_mem (𝔬.coord_mfderiv_chart p) hf hmem
  have hdim : finrank ℝ ({i // (𝔬.chart p).weight i < 0} → ℝ) =
      finrank ℝ (TangentSpace 𝓘(ℝ, Fin 2 → ℝ) (p : ℙ ℝ (Fin 3 → ℝ))) := by
    rw [(𝔬.chart p).finrank_negativeWeight_fun, hp]
    exact (finrank_fin_fun ℝ).symm
  set F := LinearEquiv.ofBijective (hX.unstableFrame (𝔬.chart p) p).toLinearMap
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj⟩
  -- The derivative `A` of the affine chart at `a` is an isomorphism, and it turns the derivative
  -- of the reflection at `p` into the change of signs `S` of the affine coordinates.
  have hpa : (p : ℙ ℝ (Fin 3 → ℝ)) ∈ Projectivization.affineOpen a := by
    rw [← ha]
    simp
  obtain ⟨A, hA⟩ := isInvertible_mfderiv_chart
    (Projectivization.affineOpenPartialHomeomorph_mem_maximalAtlas (𝕜' := ℝ) a)
    (y := (p : ℙ ℝ (Fin 3 → ℝ))) (by simpa using hpa)
  set S := DistribMulAction.toLinearEquiv ℝ (Fin 2 → ℝ) (chartSigns ε a)
  set G : ({i // (𝔬.chart p).weight i < 0} → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) := F.trans A.toLinearEquiv
  refine ⟨G.trans (S.trans G.symm), fun v ↦ A.injective ?_, ?_⟩
  · have hfix : ε • (p : ℙ ℝ (Fin 3 → ℝ)) = p := by
      rw [← ha, signs_smul_mk_single]
    have h := mvfderiv_affineChart_mfderiv_signs_smul ε a hpa (F v)
    rw [hfix, ← Projectivization.coe_affineOpenPartialHomeomorph] at h
    have hAz (z : TangentSpace 𝓘(ℝ, Fin 2 → ℝ) (p : ℙ ℝ (Fin 3 → ℝ))) :
        A z = mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ)
          (Projectivization.affineOpenPartialHomeomorph (K := ℝ) a) (p : ℙ ℝ (Fin 3 → ℝ)) z :=
      DFunLike.congr_fun hA z
    rw [Diffeomorph.coe_constSmul]
    -- `mvfderiv` is `mfderiv` with values read in the model space, and `G v = A (F v)`.
    have hGv : mvfderiv 𝓘(ℝ, Fin 2 → ℝ) (Projectivization.affineOpenPartialHomeomorph (K := ℝ) a)
        (p : ℙ ℝ (Fin 3 → ℝ)) (F v) = G v := (hAz (F v)).symm
    refine (hAz _).trans (h.trans ?_)
    rw [hGv]
    -- The right side is `A (F (G⁻¹ (S (G v)))) = G (G⁻¹ (S (G v)))`, and `S` changes the signs.
    exact (G.apply_symm_apply (S (G v))).symm
  · rw [Orientation.intCast_units_smul_eq_ite, ite_eq_right (by decide),
      Orientation.map_eq_neg_iff_det_neg _ _
        (by rw [Fintype.card_fin, (𝔬.chart p).finrank_negativeWeight_fun])]
    -- The map is the conjugate of `S` by `G`, by unfolding the compositions.
    have hconj : ((G.trans (S.trans G.symm) :
          ({i // (𝔬.chart p).weight i < 0} → ℝ) ≃ₗ[ℝ] ({i // (𝔬.chart p).weight i < 0} → ℝ)) :
          ({i // (𝔬.chart p).weight i < 0} → ℝ) →ₗ[ℝ] ({i // (𝔬.chart p).weight i < 0} → ℝ)) =
        (G.symm : (Fin 2 → ℝ) →ₗ[ℝ] _) ∘ₗ (S : (Fin 2 → ℝ) →ₗ[ℝ] Fin 2 → ℝ) ∘ₗ
          (G.symm.symm : _ →ₗ[ℝ] Fin 2 → ℝ) := rfl
    rw [hconj, LinearMap.det_conj]
    exact det_chartSigns_mulSingle_neg_one_neg hab

include hX in
/-- At the saddle `[e_b]`, the reflection negating the coordinate `b` acts on the tangent space by
`-1`, hence on the one-dimensional unstable frame by `-1`, reversing the orientation. -/
private theorem exists_mfderiv_reflection_unstableFrame_of_eq_one
    (𝔬 : MorseOrientation (projectiveMomentFunction ℝ w) X)
    {q : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w)}
    (hq : manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) q = 1) {b : Fin 3}
    (hb : Projectivization.mk ℝ (Pi.single b 1 : Fin 3 → ℝ) (by simp) = q) :
    ∃ L : ({i // (𝔬.chart q).weight i < 0} → ℝ) ≃ₗ[ℝ] ({i // (𝔬.chart q).weight i < 0} → ℝ),
      (∀ v, mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) (reflection b) q
          (hX.unstableFrame (𝔬.chart q) q v) = hX.unstableFrame (𝔬.chart q) q (L v)) ∧
        Orientation.map _ L (𝔬.orientation q) =
          Units.map (Int.castRingHom ℝ).toMonoidHom (-1) • 𝔬.orientation q := by
  have hd (u : TangentSpace 𝓘(ℝ, Fin 2 → ℝ) (q : ℙ ℝ (Fin 3 → ℝ))) :
      mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) (reflection b) q u = -u := by
    revert u
    rw [← hb, Diffeomorph.coe_constSmul]
    exact mfderiv_mulSingle_neg_one_smul_mk_single b
  refine ⟨LinearEquiv.neg ℝ, fun v ↦ by rw [hd, LinearEquiv.neg_apply, map_neg], ?_⟩
  have hdim : Module.finrank ℝ ({i // (𝔬.chart q).weight i < 0} → ℝ) = 1 := by
    rw [(𝔬.chart q).finrank_negativeWeight_fun, hq]
  rw [Orientation.intCast_units_smul_eq_ite, ite_eq_right (by decide),
    Orientation.map_eq_neg_iff_det_neg _ _ (by rw [Fintype.card_fin, hdim, hq])]
  have hneg : ((LinearEquiv.neg ℝ : ({i // (𝔬.chart q).weight i < 0} → ℝ) ≃ₗ[ℝ] _) :
      ({i // (𝔬.chart q).weight i < 0} → ℝ) →ₗ[ℝ] _) = (-1 : ℝ) • LinearMap.id := by
    ext
    simp
  rw [hneg, LinearMap.det_smul, LinearMap.det_id, hdim]
  norm_num

include hX hXε in
/-- **The integral boundary coefficient of the maximum of `ℝℙ²` at the saddle is `±2`.** For an
adapted pseudo-gradient of the moment function on the real projective plane which commutes with
the sign changes of the homogeneous coordinates, and for every choice of orientations of the
unstable manifolds, the two trajectories from the maximum `p` to the saddle `q` carry the same
sign, so the coefficient of `q` in the integral Morse boundary of `p` is `2` or `-2`. -/
theorem signedMorseBoundaryCoeff_eq_two_or_eq_neg_two_projectiveMomentFunction_real
    (hf : IsMorse 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w))
    (𝔬 : MorseOrientation (projectiveMomentFunction ℝ w) X)
    {p q : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w)}
    (hp : manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) p = 2)
    (hq : manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) q = 1) :
    hX.signedMorseBoundaryCoeff 𝔬 p q = 2 ∨ hX.signedMorseBoundaryCoeff 𝔬 p q = -2 := by
  have hw := isMorse_projectiveMomentFunction_iff.1 hf
  have hpq : manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) p =
      manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) q + 1 := by omega
  obtain ⟨a, ha⟩ : ∃ a, Projectivization.mk ℝ (Pi.single a 1 : Fin 3 → ℝ) (by simp) = p := by
    simpa [criticalPoints_projectiveMomentFunction hw] using p.property
  obtain ⟨b, hb⟩ : ∃ b, Projectivization.mk ℝ (Pi.single b 1 : Fin 3 → ℝ) (by simp) = q := by
    simpa [criticalPoints_projectiveMomentFunction hw] using q.property
  have hpb : (p : ℙ ℝ (Fin 3 → ℝ)) ≠ q := fun h ↦ by
    rw [Subtype.ext h] at hp
    omega
  have hab : a ≠ b := by
    rintro rfl
    exact hpb (ha.symm.trans hb)
  -- The reflection negating the coordinate of the saddle fixes both critical points and preserves
  -- the signs of the trajectories between them.
  have hσp : reflection b p = p := by
    rw [← ha, Diffeomorph.constSmul_apply, signs_smul_mk_single]
  have hσq : reflection b q = q := by
    rw [← hb, Diffeomorph.constSmul_apply, signs_smul_mk_single]
  obtain ⟨Lp, hLp, hup⟩ := exists_mfderiv_reflection_unstableFrame_of_eq_two hX hf 𝔬 hp ha hab
  obtain ⟨Lq, hLq, huq⟩ := exists_mfderiv_reflection_unstableFrame_of_eq_one hX 𝔬 hq hb
  have hsign {y : ℙ ℝ (Fin 3 → ℝ)} (hy : y ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q) :
      hX.trajectorySign (𝔬.chart p) (𝔬.chart q) (𝔬.orientation p) (𝔬.orientation q) hpq
          (reflection b y) =
        hX.trajectorySign (𝔬.chart p) (𝔬.chart q) (𝔬.orientation p) (𝔬.orientation q) hpq y := by
    rw [trajectorySign_apply_eq_mul_mul_trajectorySign hX hf (reflection b) (comp_reflection b)
      (mfderiv_reflection hXε b) 𝔬 hσp hσq Lp Lq hLp hLq hup huq hpq hy]
    simp
  -- There are two trajectories, exchanged by the reflection.
  obtain ⟨y, hslice, hne⟩ := exists_morseTrajectorySlice_eq_pair_projectiveMomentFunction_real hX
    hXε hw (mem_criticalPoints_iff_mfderiv_eq_zero.1 p.property) (hb ▸ hpq)
  rw [hb] at hslice
  have hmem := hX.mem_morseTrajectorySlice.1 (hslice ▸ Set.mem_insert y _)
  rw [signedMorseBoundaryCoeff_of_morseIndex_eq_add_one hpq, signedTrajectoryCount_def, hslice,
    finsum_mem_pair hne.symm]
  have hsy := hsign ⟨hmem.1, hmem.2.1⟩
  rw [Diffeomorph.constSmul_apply] at hsy
  rw [hsy]
  rcases trajectorySign_eq_one_or_eq_neg_one (𝔬.coord_mfderiv_chart p) (𝔬.coord_mfderiv_chart q)
    (hX.isMorseSmale_projectiveMomentFunction_real hw) hf ⟨hmem.1, hmem.2.1⟩ with h | h <;>
    rw [h] <;> norm_num

include hX hXε in
/-- **The differential `d₂ = ±2` of `ℝℙ²`.** For an adapted pseudo-gradient of the moment function
on the real projective plane which commutes with the sign changes of the homogeneous coordinates,
and for every choice of orientations of the unstable manifolds, the integral Morse boundary of the
maximum `p` is twice the saddle `q`, up to sign. -/
theorem signedMorseBoundary_single_eq_two_or_eq_neg_two_projectiveMomentFunction_real
    (hf : IsMorse 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w))
    (𝔬 : MorseOrientation (projectiveMomentFunction ℝ w) X)
    {p q : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w)}
    (hp : manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) p = 2)
    (hq : manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) q = 1) :
    hX.signedMorseBoundary 𝔬 hf ℤ (Finsupp.single p 1) = Finsupp.single q 2 ∨
      hX.signedMorseBoundary 𝔬 hf ℤ (Finsupp.single p 1) = Finsupp.single q (-2) := by
  have hw := isMorse_projectiveMomentFunction_iff.1 hf
  -- The saddle is the only critical point of index one, so the boundary of `p` lives on it.
  have hoff (r : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w)) (hr : r ≠ q) :
      hX.signedMorseBoundaryCoeff 𝔬 p r = 0 := by
    refine signedMorseBoundaryCoeff_eq_zero_of_morseIndex_ne_add_one fun h ↦ hr (Subtype.ext ?_)
    exact subsingleton_setOf_manifoldMorseIndex_projectiveMomentFunction_real hw 1
      ⟨mem_criticalPoints_iff_mfderiv_eq_zero.1 r.property, by omega⟩
      ⟨mem_criticalPoints_iff_mfderiv_eq_zero.1 q.property, hq⟩
  rcases signedMorseBoundaryCoeff_eq_two_or_eq_neg_two_projectiveMomentFunction_real hX hXε hf 𝔬
    hp hq with h | h
  · refine Or.inl (Finsupp.ext fun r ↦ ?_)
    rcases eq_or_ne r q with rfl | hr
    · simp [h]
    · simp [hoff r hr, hr.symm]
  · refine Or.inr (Finsupp.ext fun r ↦ ?_)
    rcases eq_or_ne r q with rfl | hr
    · simp [h]
    · simp [hoff r hr, hr.symm]

include hX hXε in
/-- **The boundaries on the saddle of `ℝℙ²`.** For an adapted pseudo-gradient of the moment function
on the real projective plane which commutes with the sign changes of the homogeneous coordinates,
and for every choice of orientations, the multiple `n • q` of the saddle `q` is the integral Morse
boundary of a chain exactly when `n` is even. The chains of index one are the multiples of `q`, and
they are cycles (`signedMorseBoundary_single_eq_zero_projectiveMomentFunction_real`), so modulo
boundaries they form `ℤ / 2`, the first homology of `ℝℙ²`. -/
theorem single_mem_range_signedMorseBoundary_iff_even_projectiveMomentFunction_real
    (hf : IsMorse 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w))
    (𝔬 : MorseOrientation (projectiveMomentFunction ℝ w) X)
    {q : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w)}
    (hq : manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) q = 1) (n : ℤ) :
    Finsupp.single q n ∈ LinearMap.range (hX.signedMorseBoundary 𝔬 hf ℤ) ↔ Even n := by
  have hw := isMorse_projectiveMomentFunction_iff.1 hf
  constructor
  · -- Every boundary coefficient at the saddle is `0` or `±2`.
    rintro ⟨c, hc⟩
    have hn := congrArg (· q) hc
    simp only [signedMorseBoundary_apply, Finsupp.single_eq_same] at hn
    rw [← hn, Finsupp.sum]
    refine Finset.even_sum _ fun r _ ↦ Even.mul_left ?_ _
    by_cases hr : manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) r = 2
    · rcases signedMorseBoundaryCoeff_eq_two_or_eq_neg_two_projectiveMomentFunction_real hX hXε hf
        𝔬 hr hq with h | h <;> simp [h]
    · rw [signedMorseBoundaryCoeff_eq_zero_of_morseIndex_ne_add_one (by omega)]
      exact Even.zero
  · -- The maximum has boundary `±2 q`.
    rintro ⟨k, rfl⟩
    have h2 := criticalCount_projectiveMomentFunction_real hw 2
    rw [criticalCount_def, ite_eq_left (by norm_num)] at h2
    obtain ⟨p, hp, hp2⟩ := Set.nonempty_of_encard_ne_zero (by rw [h2]; norm_num)
    rcases signedMorseBoundary_single_eq_two_or_eq_neg_two_projectiveMomentFunction_real hX hXε hf
      𝔬 (p := ⟨p, hp⟩) hp2 hq with h | h
    · refine ⟨Finsupp.single ⟨p, hp⟩ k, ?_⟩
      rw [← mul_one k, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, h, Finsupp.smul_single]
      congr 1
      ring
    · refine ⟨Finsupp.single ⟨p, hp⟩ (-k), ?_⟩
      rw [← mul_one (-k), ← smul_eq_mul, ← Finsupp.smul_single, map_smul, h, Finsupp.smul_single]
      congr 1
      ring

/-- **An adapted pseudo-gradient of `ℝℙ²` with `d₂ = ±2`.** For distinct weights, the moment
function on the real projective plane has an adapted pseudo-gradient for which, whatever the
orientations of the unstable manifolds, the integral Morse boundary of the maximum is twice the
saddle, up to sign. -/
theorem exists_isAdaptedPseudoGradient_signedMorseBoundary_single_projectiveMomentFunction_real
    (hw : Injective w) :
    ∃ (X : (x : ℙ ℝ (Fin 3 → ℝ)) → TangentSpace 𝓘(ℝ, Fin 2 → ℝ) x)
      (hX : IsAdaptedPseudoGradient (projectiveMomentFunction ℝ w) X),
      ∀ (𝔬 : MorseOrientation (projectiveMomentFunction ℝ w) X)
        {p q : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w)},
        manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) p = 2 →
        manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) q = 1 →
        hX.signedMorseBoundary 𝔬 (isMorse_projectiveMomentFunction hw) ℤ (Finsupp.single p 1) =
            Finsupp.single q 2 ∨
          hX.signedMorseBoundary 𝔬 (isMorse_projectiveMomentFunction hw) ℤ
            (Finsupp.single p 1) = Finsupp.single q (-2) := by
  obtain ⟨X, hX, hXε⟩ := exists_isAdaptedPseudoGradient_projectiveMomentFunction_mfderiv_smul hw
  exact ⟨X, hX, fun 𝔬 _ _ hp hq ↦
    signedMorseBoundary_single_eq_two_or_eq_neg_two_projectiveMomentFunction_real hX hXε
      (isMorse_projectiveMomentFunction hw) 𝔬 hp hq⟩

/-! ### The integral Morse homology of `ℝℙ²` -/

include hX hXε in
/-- **The boundaries in degree one of `ℝℙ²`.** For an adapted pseudo-gradient of the moment
function on the real projective plane which commutes with the sign changes of the homogeneous
coordinates, and every choice of orientations, a graded chain `c` of index one is an integral
Morse boundary exactly when its coefficient at the saddle `q` is even. -/
theorem mem_range_signedMorseBoundaryAt_one_iff_projectiveMomentFunction_real
    (hf : IsMorse 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w))
    (𝔬 : MorseOrientation (projectiveMomentFunction ℝ w) X)
    (q : {q : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) //
      manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) q = 1})
    (c : {q : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) //
      manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) q = 1} →₀ ℤ) :
    c ∈ LinearMap.range (hX.signedMorseBoundaryAt 𝔬 hf ℤ 1) ↔ 2 ∣ c q := by
  have hw := isMorse_projectiveMomentFunction_iff.1 hf
  have hcoeff (p : {p : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) //
      manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) p = 1 + 1}) :=
    signedMorseBoundaryCoeff_eq_two_or_eq_neg_two_projectiveMomentFunction_real hX hXε hf 𝔬
      p.property q.property
  constructor
  · -- Every coefficient of the boundary at the saddle is `±2`.
    rintro ⟨y, rfl⟩
    rw [signedMorseBoundaryAt_apply, Finsupp.sum]
    refine Finset.dvd_sum fun p _ ↦ Dvd.dvd.mul_left ?_ _
    rcases hcoeff p with h | h <;> simp [h]
  · -- The maximum has boundary `±2 q`, and the chains of index one are the multiples of `q`.
    rintro ⟨k, hk⟩
    obtain ⟨p, -⟩ := exists_forall_eq_projectiveMomentFunction_real hw (k := 2) le_rfl
    obtain ⟨q', hq'⟩ := exists_forall_eq_projectiveMomentFunction_real hw (k := 1) (by norm_num)
    have hq (r) : r = q := (hq' r).trans (hq' q).symm
    rw [eq_single_of_forall_eq_projectiveMomentFunction_real hq c, hk]
    rcases hcoeff p with h | h <;>
      [refine ⟨Finsupp.single p k, ?_⟩; refine ⟨Finsupp.single p (-k), ?_⟩] <;>
    · ext r
      rw [hq r, signedMorseBoundaryAt_single_apply, h, Finsupp.single_eq_same]
      push_cast
      ring

include hX hXε in
/-- **The differential `d₂` of `ℝℙ²` is injective over `ℤ`.** For an adapted pseudo-gradient of the
moment function on the real projective plane which commutes with the sign changes of the
homogeneous coordinates, and every choice of orientations, the graded integral Morse boundary from
index two to index one, which sends the maximum to `±2` times the saddle, is injective. -/
theorem injective_signedMorseBoundaryAt_one_projectiveMomentFunction_real
    (hf : IsMorse 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w))
    (𝔬 : MorseOrientation (projectiveMomentFunction ℝ w) X) :
    Injective (hX.signedMorseBoundaryAt 𝔬 hf ℤ 1) := by
  have hw := isMorse_projectiveMomentFunction_iff.1 hf
  obtain ⟨p, hp⟩ := exists_forall_eq_projectiveMomentFunction_real hw (k := 2) le_rfl
  obtain ⟨q, -⟩ := exists_forall_eq_projectiveMomentFunction_real hw (k := 1) (by norm_num)
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro c hc0
  have h0 := congrArg (· q) hc0
  simp only [FunLike.coe_zero, Pi.zero_apply] at h0
  rw [eq_single_of_forall_eq_projectiveMomentFunction_real hp c, signedMorseBoundaryAt_single_apply,
    Int.cast_id] at h0
  rw [eq_single_of_forall_eq_projectiveMomentFunction_real hp c,
    mul_eq_zero.1 h0 |>.resolve_right ?_, Finsupp.single_zero]
  rcases signedMorseBoundaryCoeff_eq_two_or_eq_neg_two_projectiveMomentFunction_real hX hXε hf 𝔬
    p.property q.property with h | h <;> simp [h]

include hX hXε in
/-- **`H₁(ℝℙ²; ℤ) = ℤ/2`.** For an adapted pseudo-gradient of the moment function on the real
projective plane which commutes with the sign changes of the homogeneous coordinates, such as the
one of `TauCeti.exists_isAdaptedPseudoGradient_projectiveMomentFunction_mfderiv_smul`, and every
choice of orientations, the integral Morse homology in degree `1` is `ℤ/2`: every chain of index
one is a cycle, and it is a boundary exactly when its coefficient at the saddle is even. -/
theorem nonempty_linearEquiv_homology_one_signedMorseComplex_projectiveMomentFunction_real
    (hf : IsMorse 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w))
    (𝔬 : MorseOrientation (projectiveMomentFunction ℝ w) X) :
    Nonempty
      ((hX.isMorseSmale_projectiveMomentFunction_real (isMorse_projectiveMomentFunction_iff.1 hf)
        |>.signedMorseComplex 𝔬 hf ℤ).homology 1 ≃ₗ[ℤ] ZMod 2) := by
  have hMS :=
    hX.isMorseSmale_projectiveMomentFunction_real (isMorse_projectiveMomentFunction_iff.1 hf)
  have hw := isMorse_projectiveMomentFunction_iff.1 hf
  obtain ⟨q, -⟩ := exists_forall_eq_projectiveMomentFunction_real hw (k := 1) (by norm_num)
  set K := hMS.signedMorseComplex 𝔬 hf ℤ
  have hm : (ComplexShape.down ℕ).next 1 = 0 := ChainComplex.next_nat_succ 0
  -- Every chain of index one is a cycle, since the minimum is unique, so the homology in degree
  -- one is the quotient of the chains by the boundaries.
  have hd0 : K.d 1 0 = 0 := hMS.signedMorseComplex_d_eq_zero_of_signedMorseBoundaryAt_eq_zero 0
    (IsMorseSmale.signedMorseBoundaryAt_zero_eq_zero_of_unique_index_zero hf
      (hX.isMorseSmale_projectiveMomentFunction_real hw)
      (subsingleton_setOf_manifoldMorseIndex_projectiveMomentFunction_real hw 0))
  -- The coefficient at the saddle modulo two vanishes exactly on the boundaries.
  let ψ : ({q : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) //
      manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) q = 1} →₀ ℤ) →ₗ[ℤ]
      ZMod 2 :=
    (Int.castAddHom (ZMod 2)).toIntLinearMap ∘ₗ FunLike.evalLinearMap _ _ q
  have hψ_apply (c) : ψ c = (c q : ZMod 2) := by simp [ψ]
  have hψ : Surjective ψ := fun a ↦ ⟨Finsupp.single q (a.cast : ℤ), by
    rw [hψ_apply, Finsupp.single_eq_same, ZMod.intCast_zmod_cast]⟩
  have hexact : Function.Exact (hX.signedMorseBoundaryAt 𝔬 hf ℤ 1) ψ := fun c ↦ by
    rw [hψ_apply, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_ofNat,
      ← mem_range_signedMorseBoundaryAt_one_iff_projectiveMomentFunction_real hX hXε hf 𝔬 q c,
      LinearMap.mem_range, Set.mem_range]
  -- The differential of `K` into degree one is the graded integral Morse boundary, and the terms
  -- of `K` are the chain modules by definition (`signedMorseComplex_X`).
  have hd : (K.d (1 + 1) 1).hom = hX.signedMorseBoundaryAt 𝔬 hf ℤ 1 :=
    LinearMap.ext (hMS.signedMorseComplex_d_apply 1)
  rw [← hd, ← ChainComplex.prev ℕ 1] at hexact
  exact ⟨(K.homologyLinearEquivQuotOfOutgoingDEqZero rfl hm hd0).trans
    (hexact.linearEquivOfSurjective hψ)⟩

include hX hXε in
/-- **`H₂(ℝℙ²; ℤ) = 0`.** For an adapted pseudo-gradient of the moment function on the real
projective plane which commutes with the sign changes of the homogeneous coordinates, and every
choice of orientations, the integral Morse homology in degree `2` vanishes: the differential `d₂`
sends the maximum to `±2` times the saddle, so it has no nonzero cycles. Over `ZMod 2` this
homology is instead `ZMod 2`
(`IsMorseSmale.finrank_homology_morseComplex_projectiveMomentFunction_real`). -/
theorem isZero_homology_two_signedMorseComplex_projectiveMomentFunction_real
    (hf : IsMorse 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w))
    (𝔬 : MorseOrientation (projectiveMomentFunction ℝ w) X) :
    CategoryTheory.Limits.IsZero
      ((hX.isMorseSmale_projectiveMomentFunction_real (isMorse_projectiveMomentFunction_iff.1 hf)
        |>.signedMorseComplex 𝔬 hf ℤ).homology 2) := by
  have hMS :=
    hX.isMorseSmale_projectiveMomentFunction_real (isMorse_projectiveMomentFunction_iff.1 hf)
  -- The differential out of degree two is injective, so there are no nonzero cycles.
  refine (hMS.signedMorseComplex 𝔬 hf ℤ).isZero_homology_of_injective_d
    (ChainComplex.next_nat_succ 1) fun a b hab ↦ ?_
  exact injective_signedMorseBoundaryAt_one_projectiveMomentFunction_real hX hXε hf 𝔬 <|
    (hMS.signedMorseComplex_d_apply 1 a).symm.trans (hab.trans (hMS.signedMorseComplex_d_apply 1 b))

include hX hXε in
/-- **`Hₚ(ℝℙ²; ℤ) = 0` for `p ≥ 2`.** For an adapted pseudo-gradient of the moment function on the
real projective plane which commutes with the sign changes of the homogeneous coordinates, and
every choice of orientations, the integral Morse homology vanishes in every degree `p ≥ 2`: in
degree `2` by `isZero_homology_two_signedMorseComplex_projectiveMomentFunction_real`, and above the
dimension because there are no chains. -/
theorem isZero_homology_signedMorseComplex_projectiveMomentFunction_real_of_two_le
    (hf : IsMorse 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w))
    (𝔬 : MorseOrientation (projectiveMomentFunction ℝ w) X) {p : ℕ} (hp : 2 ≤ p) :
    CategoryTheory.Limits.IsZero
      ((hX.isMorseSmale_projectiveMomentFunction_real (isMorse_projectiveMomentFunction_iff.1 hf)
        |>.signedMorseComplex 𝔬 hf ℤ).homology p) := by
  obtain rfl | hp := hp.eq_or_lt
  · exact isZero_homology_two_signedMorseComplex_projectiveMomentFunction_real hX hXε hf 𝔬
  · exact IsMorseSmale.isZero_homology_signedMorseComplex_of_finrank_lt _
      (by rwa [Module.finrank_fin_fun])

/-! ### The integral Morse cohomology of `ℝℙ²` -/

/-- **`H⁰(ℝℙ²; R) = R`.** For every pseudo-gradient adapted to the moment function on the real
projective plane and every choice of orientations, the Morse cohomology in degree `0` with
coefficients in any ring `R` is `R`: the coboundary out of degree `0` vanishes, since the minimum is
the only critical point of index `0`, and a cochain of index `0` is its value at the minimum. Over
`ℤ`, for the pseudo-gradients commuting with the sign changes of the homogeneous coordinates, this
differs from the homology `H₂ = 0` of the complementary degree
(`isZero_homology_two_signedMorseComplex_projectiveMomentFunction_real`): Poincaré duality fails on
the nonorientable `ℝℙ²`. -/
theorem nonempty_linearEquiv_homology_zero_signedMorseCochainComplex_projectiveMomentFunction_real
    (hf : IsMorse 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w))
    (𝔬 : MorseOrientation (projectiveMomentFunction ℝ w) X) {R : Type*} [Ring R] :
    Nonempty
      ((hX.isMorseSmale_projectiveMomentFunction_real (isMorse_projectiveMomentFunction_iff.1 hf)
        |>.signedMorseCochainComplex 𝔬 hf R).homology 0 ≃ₗ[R] R) := by
  have hMS :=
    hX.isMorseSmale_projectiveMomentFunction_real (isMorse_projectiveMomentFunction_iff.1 hf)
  have hw := isMorse_projectiveMomentFunction_iff.1 hf
  obtain ⟨p, hp⟩ := exists_forall_eq_projectiveMomentFunction_real hw (k := 0) (by norm_num)
  exact hMS.nonempty_linearEquiv_homology_zero_signedMorseCochainComplex
    (IsMorseSmale.signedMorseBoundaryAt_zero_eq_zero_of_unique_index_zero hf
      (hX.isMorseSmale_projectiveMomentFunction_real hw)
      (subsingleton_setOf_manifoldMorseIndex_projectiveMomentFunction_real hw 0)) p hp

/-- The coboundary from degree `1` to degree `2` of `ℝℙ²` sends an integral cochain `b` to the
cochain whose value at the maximum `p` is the boundary coefficient `±2` of `p` at the saddle `q`
times the value of `b` at `q`. -/
private theorem signedMorseBoundaryAt_one_comp_projectiveMomentFunction_real
    (hf : IsMorse 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w))
    (𝔬 : MorseOrientation (projectiveMomentFunction ℝ w) X)
    (b : ({q : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) //
      manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) q = 1} →₀ ℤ) →ₗ[ℤ] ℤ)
    (p : {p : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) //
      manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) p = 1 + 1})
    (q : {q : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) //
      manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) q = 1}) :
    (b ∘ₗ hX.signedMorseBoundaryAt 𝔬 hf ℤ 1) (Finsupp.single p 1) =
      hX.signedMorseBoundaryCoeff 𝔬 p q * b (Finsupp.single q 1) := by
  have hw := isMorse_projectiveMomentFunction_iff.1 hf
  obtain ⟨q', hq'⟩ := exists_forall_eq_projectiveMomentFunction_real hw (k := 1) (by norm_num)
  have hq (r) : r = q := (hq' r).trans (hq' q).symm
  rw [LinearMap.comp_apply, eq_single_of_forall_eq_projectiveMomentFunction_real hq
    (hX.signedMorseBoundaryAt 𝔬 hf ℤ 1 _), signedMorseBoundaryAt_single_apply, one_mul, Int.cast_id,
    Finsupp.map_single_int, smul_eq_mul]

include hX hXε in
/-- **`H¹(ℝℙ²; ℤ) = 0`.** For an adapted pseudo-gradient of the moment function on the real
projective plane which commutes with the sign changes of the homogeneous coordinates, and every
choice of orientations, the integral Morse cohomology in degree `1` vanishes: the coboundary out of
degree `1` multiplies the value at the saddle by `±2`, so it is injective. The torsion of
`H₁ = ℤ/2` (`nonempty_linearEquiv_homology_one_signedMorseComplex_projectiveMomentFunction_real`)
appears in `H²` instead. -/
theorem isZero_homology_one_signedMorseCochainComplex_projectiveMomentFunction_real
    (hf : IsMorse 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w))
    (𝔬 : MorseOrientation (projectiveMomentFunction ℝ w) X) :
    CategoryTheory.Limits.IsZero
      ((hX.isMorseSmale_projectiveMomentFunction_real (isMorse_projectiveMomentFunction_iff.1 hf)
        |>.signedMorseCochainComplex 𝔬 hf ℤ).homology 1) := by
  have hMS :=
    hX.isMorseSmale_projectiveMomentFunction_real (isMorse_projectiveMomentFunction_iff.1 hf)
  have hw := isMorse_projectiveMomentFunction_iff.1 hf
  obtain ⟨p, -⟩ := exists_forall_eq_projectiveMomentFunction_real hw (k := 2) le_rfl
  obtain ⟨q, hq⟩ := exists_forall_eq_projectiveMomentFunction_real hw (k := 1) (by norm_num)
  refine (hMS.signedMorseCochainComplex 𝔬 hf ℤ).isZero_homology_of_injective_d
    (CochainComplex.next ℕ 1) fun (a b : ({q : criticalPoints 𝓘(ℝ, Fin 2 → ℝ)
      (projectiveMomentFunction ℝ w) // manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ)
        (projectiveMomentFunction ℝ w) q = 1} →₀ ℤ) →ₗ[ℤ] ℤ) hab ↦ ?_
  replace hab := (hMS.signedMorseCochainComplex_d_apply 1 a).symm.trans
    (hab.trans (hMS.signedMorseCochainComplex_d_apply 1 b))
  -- The coboundaries of `a` and `b` agree at the maximum, so `a` and `b` agree at the saddle.
  have hp := LinearMap.congr_fun hab (Finsupp.single p 1)
  rw [signedMorseBoundaryAt_one_comp_projectiveMomentFunction_real hX hf 𝔬 a p q,
    signedMorseBoundaryAt_one_comp_projectiveMomentFunction_real hX hf 𝔬 b p q] at hp
  have hne : hX.signedMorseBoundaryCoeff 𝔬 p q ≠ 0 := by
    rcases signedMorseBoundaryCoeff_eq_two_or_eq_neg_two_projectiveMomentFunction_real hX hXε hf
      𝔬 p.property q.property with h | h <;> simp [h]
  have hab' : a (Finsupp.single q 1) = b (Finsupp.single q 1) := mul_left_cancel₀ hne hp
  exact Finsupp.lhom_ext_of_forall_eq hq hab'

include hX hXε in
/-- **The coboundaries in degree two of `ℝℙ²`.** For an adapted pseudo-gradient of the moment
function on the real projective plane which commutes with the sign changes of the homogeneous
coordinates, and every choice of orientations, an integral cochain `a` of index two is the
coboundary `b ∘ ∂` of a cochain of index one exactly when its value at the maximum `p` is even. -/
theorem mem_range_lcomp_signedMorseBoundaryAt_one_iff_projectiveMomentFunction_real
    (hf : IsMorse 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w))
    (𝔬 : MorseOrientation (projectiveMomentFunction ℝ w) X)
    (p : {p : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) //
      manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) p = 1 + 1})
    (a : ({p : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) //
      manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) p = 1 + 1} →₀ ℤ) →ₗ[ℤ] ℤ) :
    a ∈ LinearMap.range (LinearMap.lcomp ℤ ℤ (hX.signedMorseBoundaryAt 𝔬 hf ℤ 1)) ↔
      2 ∣ a (Finsupp.single p 1) := by
  have hw := isMorse_projectiveMomentFunction_iff.1 hf
  obtain ⟨p', hp'⟩ := exists_forall_eq_projectiveMomentFunction_real hw (k := 2) le_rfl
  obtain ⟨q, -⟩ := exists_forall_eq_projectiveMomentFunction_real hw (k := 1) (by norm_num)
  have hcoeff := signedMorseBoundaryCoeff_eq_two_or_eq_neg_two_projectiveMomentFunction_real hX hXε
    hf 𝔬 p.property q.property
  -- A cochain of index two is determined by its value at the maximum, the only point of index two.
  have hp (r) : r = p := (hp' r).trans (hp' p).symm
  constructor
  · -- A coboundary takes the value `±2` times the value at the saddle at the maximum.
    rintro ⟨b, rfl⟩
    rw [LinearMap.lcomp_apply',
      signedMorseBoundaryAt_one_comp_projectiveMomentFunction_real hX hf 𝔬 b p q]
    rcases hcoeff with h | h <;> simp [h]
  · -- A value `2k` at the maximum is the coboundary of `±k` times the value at the saddle.
    rintro ⟨k, hk⟩
    rcases hcoeff with h | h <;>
      [refine ⟨k • FunLike.evalLinearMap _ _ q, Finsupp.lhom_ext_of_forall_eq hp ?_⟩;
        refine ⟨(-k) • FunLike.evalLinearMap _ _ q, Finsupp.lhom_ext_of_forall_eq hp ?_⟩] <;>
    · rw [LinearMap.lcomp_apply',
        signedMorseBoundaryAt_one_comp_projectiveMomentFunction_real hX hf 𝔬 _ p q, h, hk]
      simp only [LinearMap.smul_apply, FunLike.evalLinearMap_apply, Finsupp.single_eq_same]
      ring

include hX hXε in
/-- **`H²(ℝℙ²; ℤ) = ℤ/2`.** For an adapted pseudo-gradient of the moment function on the real
projective plane which commutes with the sign changes of the homogeneous coordinates, and every
choice of orientations, the integral Morse cohomology in degree `2` is `ℤ/2`: every cochain of index
two is a cocycle, and it is a coboundary exactly when its value at the maximum is even. So the
integral Morse cohomology of `ℝℙ²` is `ℤ`, `0` and `ℤ/2` in degrees `0`, `1` and `2`, while its
integral Morse homology is `ℤ`, `ℤ/2` and `0`. -/
theorem nonempty_linearEquiv_homology_two_signedMorseCochainComplex_projectiveMomentFunction_real
    (hf : IsMorse 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w))
    (𝔬 : MorseOrientation (projectiveMomentFunction ℝ w) X) :
    Nonempty
      ((hX.isMorseSmale_projectiveMomentFunction_real (isMorse_projectiveMomentFunction_iff.1 hf)
        |>.signedMorseCochainComplex 𝔬 hf ℤ).homology 2 ≃ₗ[ℤ] ZMod 2) := by
  have hMS :=
    hX.isMorseSmale_projectiveMomentFunction_real (isMorse_projectiveMomentFunction_iff.1 hf)
  have hw := isMorse_projectiveMomentFunction_iff.1 hf
  obtain ⟨p, -⟩ := exists_forall_eq_projectiveMomentFunction_real hw (k := 2) le_rfl
  set K := hMS.signedMorseCochainComplex 𝔬 hf ℤ
  -- There are no cochains of index three, so every cochain of index two is a cocycle and the
  -- cohomology in degree two is the quotient of the cochains by the coboundaries.
  have hd : K.d 2 3 = 0 := (hMS.isZero_signedMorseCochainComplex_X_of_finrank_lt
    (by rw [Module.finrank_fin_fun]; norm_num)).eq_of_tgt _ _
  -- The value at the maximum modulo two vanishes exactly on the coboundaries.
  let ψ : (({p : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) //
      manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) p = 1 + 1} →₀ ℤ) →ₗ[ℤ] ℤ)
      →ₗ[ℤ] ZMod 2 :=
    (Int.castAddHom (ZMod 2)).toIntLinearMap ∘ₗ LinearMap.applyₗ (Finsupp.single p 1)
  have hψ_apply (a) : ψ a = (a (Finsupp.single p 1) : ZMod 2) := rfl
  have hψ : Function.Surjective ψ := fun x ↦ ⟨(x.cast : ℤ) • FunLike.evalLinearMap _ _ p, by
    rw [hψ_apply, LinearMap.smul_apply, FunLike.evalLinearMap_apply, Finsupp.single_eq_same,
        smul_eq_mul,
      mul_one, ZMod.intCast_zmod_cast]⟩
  have hexact : Function.Exact (LinearMap.lcomp ℤ ℤ (hX.signedMorseBoundaryAt 𝔬 hf ℤ 1)) ψ :=
    fun a ↦ by
      rw [hψ_apply, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_ofNat,
        ← mem_range_lcomp_signedMorseBoundaryAt_one_iff_projectiveMomentFunction_real hX hXε hf 𝔬
          p a, LinearMap.mem_range, Set.mem_range]
  -- The coboundary of `K` into degree two is the transpose of the graded integral Morse boundary,
  -- and the terms of `K` are the modules of additive maps by definition
  -- (`signedMorseCochainComplex_X`).
  have hd' : (K.d 1 (1 + 1)).hom = LinearMap.lcomp ℤ ℤ (hX.signedMorseBoundaryAt 𝔬 hf ℤ 1) :=
    (congrArg ModuleCat.Hom.hom (hMS.signedMorseCochainComplex_d 1)).trans (ModuleCat.hom_ofHom _)
  rw [← hd'] at hexact
  exact ⟨(K.homologyLinearEquivQuotOfOutgoingDEqZero (by simp) (by simp) hd).trans
    (hexact.linearEquivOfSurjective hψ)⟩

include hX hXε in
/-- On `ℝℙ²`, the integral Morse cohomology in degree `2` is killed by `2`. -/
private theorem two_nsmul_eq_zero_homology_two_projectiveMomentFunction_real
    (hf : IsMorse 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w))
    (𝔬 : MorseOrientation (projectiveMomentFunction ℝ w) X)
    (y : (hX.isMorseSmale_projectiveMomentFunction_real (isMorse_projectiveMomentFunction_iff.1 hf)
      |>.signedMorseCochainComplex 𝔬 hf ℤ).homology 2) : 2 • y = 0 := by
  obtain ⟨e⟩ :=
    nonempty_linearEquiv_homology_two_signedMorseCochainComplex_projectiveMomentFunction_real hX hXε
      hf 𝔬
  refine e.injective ?_
  rw [map_nsmul, map_zero]
  generalize e y = x
  revert x
  decide

include hX hXε in
/-- **Reduction modulo two is bijective on `H²(ℝℙ²)`.** For an adapted pseudo-gradient of the moment
function on the real projective plane which commutes with the sign changes of the homogeneous
coordinates, and every choice of orientations, the reduction of the coefficients modulo two
`H²(ℝℙ²; ℤ) → H²(ℝℙ²; ℤ/2)` is bijective. It is injective because `H²(ℝℙ²; ℤ) = ℤ/2` has no
nonzero multiple of `2`, and surjective because the Bockstein map into `H³(ℝℙ²; ℤ) = 0` vanishes.
So the nonzero class of `H²(ℝℙ²; ℤ/2)` is the reduction of the nonzero torsion class of
`H²(ℝℙ²; ℤ)`. -/
theorem bijective_signedMorseCohomologyCoeffMap_two_projectiveMomentFunction_real
    (hf : IsMorse 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w))
    (𝔬 : MorseOrientation (projectiveMomentFunction ℝ w) X) :
    Function.Bijective
      (hX.isMorseSmale_projectiveMomentFunction_real (isMorse_projectiveMomentFunction_iff.1 hf)
        |>.signedMorseCohomologyCoeffMap 𝔬 hf (Int.castRingHom (ZMod 2)) 2).hom := by
  have hMS :=
    hX.isMorseSmale_projectiveMomentFunction_real (isMorse_projectiveMomentFunction_iff.1 hf)
  refine ⟨(injective_iff_map_eq_zero _).2 fun y hy ↦ ?_, fun x ↦ ?_⟩
  · -- A class reducing to zero is `2` times a class, hence zero.
    obtain ⟨y', rfl⟩ := (hMS.signedMorseCohomologyCoeffMap_eq_zero_iff 2 y).1 hy
    exact two_nsmul_eq_zero_homology_two_projectiveMomentFunction_real hX
      hXε hf 𝔬 y'
  · -- Every class has vanishing Bockstein, which lies in `H³(ℝℙ²; ℤ) = 0`.
    have h3 : Subsingleton ((hMS.signedMorseCochainComplex 𝔬 hf ℤ).homology 3) :=
      ModuleCat.isZero_iff_subsingleton.1
        (hMS.isZero_homology_signedMorseCochainComplex_of_finrank_lt
          (by rw [Module.finrank_fin_fun]; norm_num))
    exact (hMS.signedMorseBockstein_eq_zero_iff 2 rfl x).1 (Subsingleton.elim _ _)

include hX hXε in
/-- **The Bockstein map `H¹(ℝℙ²; ℤ/2) → H²(ℝℙ²; ℤ)` is bijective.** For an adapted pseudo-gradient
of the moment function on the real projective plane which commutes with the sign changes of the
homogeneous coordinates, and every choice of orientations, the Bockstein map of the coefficient
sequence `0 → ℤ --2--> ℤ → ℤ/2 → 0` is bijective from degree `1` to degree `2`. It is injective
because `H¹(ℝℙ²; ℤ) = 0`, so no class modulo two of degree `1` but zero is a reduction, and
surjective because `H²(ℝℙ²; ℤ) = ℤ/2` is killed by `2`. -/
theorem bijective_signedMorseBockstein_one_projectiveMomentFunction_real
    (hf : IsMorse 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w))
    (𝔬 : MorseOrientation (projectiveMomentFunction ℝ w) X) :
    Function.Bijective
      (hX.isMorseSmale_projectiveMomentFunction_real (isMorse_projectiveMomentFunction_iff.1 hf)
        |>.signedMorseBockstein 𝔬 hf 2 1 2 rfl).hom := by
  have hMS :=
    hX.isMorseSmale_projectiveMomentFunction_real (isMorse_projectiveMomentFunction_iff.1 hf)
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun y ↦ ?_⟩
  · -- A class with vanishing Bockstein is the reduction of a class of `H¹(ℝℙ²; ℤ) = 0`.
    obtain ⟨y, rfl⟩ := (hMS.signedMorseBockstein_eq_zero_iff 2 rfl x).1 hx
    have h1 : Subsingleton ((hMS.signedMorseCochainComplex 𝔬 hf ℤ).homology 1) :=
      ModuleCat.isZero_iff_subsingleton.1
        (isZero_homology_one_signedMorseCochainComplex_projectiveMomentFunction_real hX hXε hf 𝔬)
    rw [Subsingleton.elim y 0, map_zero]
  · exact (hMS.exists_signedMorseBockstein_eq_iff 2 rfl y).2
      (two_nsmul_eq_zero_homology_two_projectiveMomentFunction_real hX hXε
        hf 𝔬 y)

end Maximum

/-! ### Homology with coefficients in the orientation system -/

/-- **The orientation-twisted top homology of `ℝℙ²` is `R`.** For every pseudo-gradient `X`
adapted to the moment function `f` on the real projective plane, all orientations `𝔬` of the
unstable manifolds of `X` and `o'` of those of `-X`, and every ring `R`, the Morse homology of
`-f` in degree `2` with coefficients in the orientation local system `o(Tℝℙ²)`, the cohomology of
the Morse complex with local coefficients in degree `-2`, is `R`. By Poincaré duality with
coefficients in the orientation system
(`IsMorseSmale.signedMorseCohomologyEquivNegSignLocalSystemHomology`) it is the integral Morse
cohomology of `f` in degree `0`. Without the twist, the integral Morse homology of `ℝℙ²` in degree
`2` vanishes (`isZero_homology_two_signedMorseComplex_projectiveMomentFunction_real`, for the
pseudo-gradients commuting with the sign changes of the homogeneous coordinates): untwisted
Poincaré duality fails on the nonorientable `ℝℙ²`, while the twisted form holds. -/
theorem nonempty_linearEquiv_homology_neg_two_twistedMorseComplex_neg_projectiveMomentFunction_real
    (hX : IsAdaptedPseudoGradient (projectiveMomentFunction ℝ w) X)
    (hf : IsMorse 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w))
    (𝔬 : MorseOrientation (projectiveMomentFunction ℝ w) X)
    (o' : ∀ p : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (-projectiveMomentFunction ℝ w),
      Orientation ℝ ({i // ((𝔬.chart (Set.equivOfEq criticalPoints_neg p)).neg
        (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
          (Set.equivOfEq criticalPoints_neg p).property)).weight i < 0} → ℝ)
        (Fin (manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (-projectiveMomentFunction ℝ w) p)))
    {R : Type} [Ring R] :
    Nonempty ((((hX.isMorseSmale_projectiveMomentFunction_real
      (isMorse_projectiveMomentFunction_iff.1 hf)).neg hf).twistedMorseComplex hf.neg (𝔬.neg hf o')
      (VectorBundleOrientationCover.signLocalSystem (Fin 2 → ℝ)
        (TangentSpace 𝓘(ℝ, Fin 2 → ℝ) : ℙ ℝ (Fin 3 → ℝ) → Type) R
        (Fintype.card_fin (finrank ℝ (Fin 2 → ℝ))))).homology (-2) ≃ₗ[R] R) := by
  obtain ⟨e⟩ :=
    nonempty_linearEquiv_homology_zero_signedMorseCochainComplex_projectiveMomentFunction_real hX hf
      𝔬 (R := R)
  have hMS :=
    hX.isMorseSmale_projectiveMomentFunction_real (isMorse_projectiveMomentFunction_iff.1 hf)
  -- Poincaré duality with coefficients in the orientation system, for `0 + 2 = dim ℝℙ²`.
  exact ⟨(hMS.signedMorseCohomologyEquivNegSignLocalSystemHomology 𝔬 hf o' (i := 0) (k := 2)
    (by simp)).symm.trans e⟩

end IsAdaptedPseudoGradient

end TauCeti
