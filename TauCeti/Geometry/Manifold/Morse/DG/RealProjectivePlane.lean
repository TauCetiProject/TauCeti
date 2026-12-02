/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.RealProjectivePlane
public import TauCeti.Geometry.Manifold.Morse.DG.Constant

/-!
# DG Morse homology of the real projective plane with trivial coefficients

On the real projective plane `ℝℙ² = ℙ ℝ (Fin 3 → ℝ)`, the moment function
`[v] ↦ (∑ i, w i * v i ^ 2) / ∑ i, v i ^ 2` with three distinct weights `w` is a Morse function
with a minimum, a saddle and a maximum, and every adapted pseudo-gradient `X` is Morse–Smale
(`TauCeti.IsAdaptedPseudoGradient.isMorseSmale_projectiveMomentFunction_real`). Let `S` be a
twisting chain system on its spaces of broken trajectories, graded by the Morse index, that gives
each trajectory between critical points of consecutive index its sign for orientations `𝔬` of the
unstable manifolds, and evaluate its Barraud–Cornea cocycle into the Moore loops of a space `Y` at
`y₀` through a map `θ` sending the three critical points to `y₀`.

This file computes the DG Morse homology of `ℝℙ²` with coefficients in the trivial DG local system
on `(Y, y₀)`, the classical local system with constant fibre. Through the grading bridge
`C^{-n} = C_n`, it is the singular homology of `ℝℙ²`. In the namespace
`TauCeti.IsAdaptedPseudoGradient`:

* in degree `0` it is `R`, with coefficients in any commutative ring `R`
  (`nonempty_linearEquiv_homology_zero_dgMorseComplex_projectiveMomentFunction_real`);
* over `ℤ`, for pseudo-gradients commuting with the sign changes of the homogeneous coordinates,
  such as the one of `TauCeti.exists_isAdaptedPseudoGradient_projectiveMomentFunction_mfderiv_smul`,
  it is `ℤ/2` in degree `-1`
  (`nonempty_linearEquiv_homology_neg_one_dgMorseComplex_projectiveMomentFunction_real`)
  and `0` in degree `-2`
  (`isZero_homology_neg_two_dgMorseComplex_projectiveMomentFunction_real`);
* in every other degree it vanishes, with coefficients in any commutative ring
  (`isZero_homology_dgMorseComplex_projectiveMomentFunction_real`).

With trivial coefficients the DG Morse complex is the integral Morse complex extended along
`n ↦ -n` (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.dgMorseComplexConstantIso`), whose
homology on `ℝℙ²` is computed in `TauCeti.Geometry.Manifold.Morse.Boundary.RealProjectivePlane`:
the two trajectories into the saddle carry the same sign and the two out of it opposite signs, so
the differentials are `±2` from the maximum to the saddle and `0` from the saddle to the minimum.
In degree `-2` the DG Morse homology `0` differs from the cohomology `H⁰(ℝℙ²; ℤ) = ℤ` of the
complementary degree: Poincaré duality with untwisted coefficients fails on the nonorientable
`ℝℙ²`. With coefficients in `ZMod 2` instead, every degree from `0` to `-2` carries `ZMod 2`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `nonempty_linearEquiv_homology_zero_dgMorseComplex_projectiveMomentFunction_real`: `H₀ = R`.
* `nonempty_linearEquiv_homology_neg_one_dgMorseComplex_projectiveMomentFunction_real`:
  `H₁ = ℤ/2`.
* `isZero_homology_neg_two_dgMorseComplex_projectiveMomentFunction_real`: `H₂ = 0`.
* `isZero_homology_dgMorseComplex_projectiveMomentFunction_real`: the other degrees vanish.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 5.
* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2 (the Morse complex of `ℝℙ²`).
-/

public section

open CategoryTheory Limits Function Set
open scoped ContDiff LinearAlgebra.Projectivization Manifold

universe u

namespace TauCeti

namespace IsAdaptedPseudoGradient

variable {w : Fin 3 → ℝ} {X : (x : ℙ ℝ (Fin 3 → ℝ)) → TangentSpace 𝓘(ℝ, Fin 2 → ℝ) x}
  (hX : IsAdaptedPseudoGradient (projectiveMomentFunction ℝ w) X)
  (hf : IsMorse 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w))
  [Fintype (criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w))]
  {ι : Type*} {c : ι → ℝ}
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w),
    Ioo (projectiveMomentFunction ℝ w y) (projectiveMomentFunction ℝ w x) ⊆ closure (range c))
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w)),
    c i ≠ projectiveMomentFunction ℝ w x)
  (𝔬 : MorseOrientation (projectiveMomentFunction ℝ w) X)

/-! ### Coefficients in any commutative ring -/

section CommRing

variable {Y : TopCat.{u}} {θ : C(ℙ ℝ (Fin 3 → ℝ), Y)} {y₀ : Y} {R : Type u} [CommRing R]
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w), θ x = y₀)
  (S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) ↦
    (manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) x : ℤ))
    (hX.morseBrokenTrajectorySpaceComp hc) R)
  (hS : ∀ (x y : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w))
    (hxy : manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) x =
      manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) y + 1)
    (t : hX.morseBrokenTrajectorySpace c x y),
    NormalizedCubicalChain.zeroEquiv _ R (S.chain x y 0) t =
      hX.trajectorySign (𝔬.chart x) (𝔬.chart y) (𝔬.orientation x) (𝔬.orientation y) hxy
        ((hX.isMorseSmale_projectiveMomentFunction_real
          (isMorse_projectiveMomentFunction_iff.1 hf)).morseBrokenTrajectorySpaceEquivSlice hf
            (hdense x y) hxy t))

include hS in
/-- **`H₀(ℝℙ²; R) = R` in DG Morse homology.** For every pseudo-gradient adapted to the moment
function on the real projective plane, and a twisting chain system giving each trajectory between
consecutive indices its sign, the DG Morse homology of degree `0` with coefficients in the trivial
DG local system `R` is `R`, over any commutative ring `R`. -/
theorem nonempty_linearEquiv_homology_zero_dgMorseComplex_projectiveMomentFunction_real :
    Nonempty ((hX.dgMorseComplex hf hdense hθ hc S
      (classicalDGLocalSystem y₀ ((LocalCoefficientSystem.constantFunctor Y).obj
        (ModuleCat.of R R)))).homology 0 ≃ₗ[R] R) := by
  have h := hX.isMorseSmale_projectiveMomentFunction_real
    (isMorse_projectiveMomentFunction_iff.1 hf)
  obtain ⟨e⟩ := nonempty_linearEquiv_homology_zero_signedMorseComplex_projectiveMomentFunction_real
    hX hf 𝔬 (h.signedMorseBoundary_comp_signedMorseBoundary_eq_zero_of_twistingChainSystem hf
      hdense hc S 𝔬 hS)
  exact ⟨(h.dgMorseComplexConstantHomologyIso hf hdense hθ hc S 𝔬 hS 0).toLinearEquiv.trans e⟩

include hS in
/-- **DG Morse homology of `ℝℙ²` vanishes outside the degrees `-2` to `0`.** For every
pseudo-gradient adapted to the moment function on the real projective plane, and a twisting chain
system giving each trajectory between consecutive indices its sign, the DG Morse homology with
coefficients in the trivial DG local system `R` vanishes in degrees below `-2` and in positive
degrees, over any commutative ring `R`: there are no critical points of index above `2`. -/
theorem isZero_homology_dgMorseComplex_projectiveMomentFunction_real {n : ℤ}
    (hn : n < -2 ∨ 0 < n) :
    IsZero ((hX.dgMorseComplex hf hdense hθ hc S
      (classicalDGLocalSystem y₀ ((LocalCoefficientSystem.constantFunctor Y).obj
        (ModuleCat.of R R)))).homology n) := by
  have h := hX.isMorseSmale_projectiveMomentFunction_real
    (isMorse_projectiveMomentFunction_iff.1 hf)
  rcases hn with hn | hn
  · -- In degree `-k` with `k > 2`, the integral Morse homology of degree `k` vanishes.
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -(k : ℤ) := ⟨(-n).toNat, by omega⟩
    exact (isZero_homology_signedMorseComplex_of_finrank_lt _
      (by rw [Module.finrank_fin_fun]; omega)).of_iso
        (h.dgMorseComplexConstantHomologyIso hf hdense hθ hc S 𝔬 hS k)
  · -- In positive degrees the Morse complex with local coefficients vanishes.
    exact (isZero_homology_twistedMorseComplex_of_pos hf _ hn).of_iso
      (HomologicalComplex.homologyMapIso (h.dgMorseComplexClassicalIso hf hdense hθ hc S 𝔬 hS _) n)

end CommRing

/-! ### Integer coefficients -/

section Int

variable (hXε : ∀ (ε : Fin 3 → ℤˣ) x,
    mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) (ε • ·) x (X x) = X (ε • x))
  {Y : TopCat.{0}} {θ : C(ℙ ℝ (Fin 3 → ℝ), Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w), θ x = y₀)
  (S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) ↦
    (manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) x : ℤ))
    (hX.morseBrokenTrajectorySpaceComp hc) ℤ)
  (hS : ∀ (x y : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w))
    (hxy : manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) x =
      manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) y + 1)
    (t : hX.morseBrokenTrajectorySpace c x y),
    NormalizedCubicalChain.zeroEquiv _ ℤ (S.chain x y 0) t =
      hX.trajectorySign (𝔬.chart x) (𝔬.chart y) (𝔬.orientation x) (𝔬.orientation y) hxy
        ((hX.isMorseSmale_projectiveMomentFunction_real
          (isMorse_projectiveMomentFunction_iff.1 hf)).morseBrokenTrajectorySpaceEquivSlice hf
            (hdense x y) hxy t))

include hXε hS in
/-- **`H₁(ℝℙ²; ℤ) = ℤ/2` in DG Morse homology.** For an adapted pseudo-gradient of the moment
function on the real projective plane which commutes with the sign changes of the homogeneous
coordinates, and a twisting chain system with integer coefficients giving each trajectory between
consecutive indices its sign, the DG Morse homology of degree `-1` with coefficients in the trivial
DG local system `ℤ` is `ℤ/2`. -/
theorem nonempty_linearEquiv_homology_neg_one_dgMorseComplex_projectiveMomentFunction_real :
    Nonempty ((hX.dgMorseComplex hf hdense hθ hc S
      (classicalDGLocalSystem y₀ ((LocalCoefficientSystem.constantFunctor Y).obj
        (ModuleCat.of ℤ ℤ)))).homology (-1) ≃ₗ[ℤ] ZMod 2) := by
  have h := hX.isMorseSmale_projectiveMomentFunction_real
    (isMorse_projectiveMomentFunction_iff.1 hf)
  obtain ⟨e⟩ := nonempty_linearEquiv_homology_one_signedMorseComplex_projectiveMomentFunction_real
    hX hXε hf 𝔬 (h.signedMorseBoundary_comp_signedMorseBoundary_eq_zero_of_twistingChainSystem hf
      hdense hc S 𝔬 hS)
  exact ⟨(h.dgMorseComplexConstantHomologyIso hf hdense hθ hc S 𝔬 hS 1).toLinearEquiv.trans e⟩

include hXε hS in
/-- **`H₂(ℝℙ²; ℤ) = 0` in DG Morse homology.** For an adapted pseudo-gradient of the moment
function on the real projective plane which commutes with the sign changes of the homogeneous
coordinates, and a twisting chain system with integer coefficients giving each trajectory between
consecutive indices its sign, the DG Morse homology of degree `-2` with coefficients in the trivial
DG local system `ℤ` vanishes: the differential from the maximum to the saddle is `±2`. -/
theorem isZero_homology_neg_two_dgMorseComplex_projectiveMomentFunction_real :
    IsZero ((hX.dgMorseComplex hf hdense hθ hc S
      (classicalDGLocalSystem y₀ ((LocalCoefficientSystem.constantFunctor Y).obj
        (ModuleCat.of ℤ ℤ)))).homology (-2)) := by
  have h := hX.isMorseSmale_projectiveMomentFunction_real
    (isMorse_projectiveMomentFunction_iff.1 hf)
  exact (isZero_homology_two_signedMorseComplex_projectiveMomentFunction_real hX hXε hf 𝔬
    (h.signedMorseBoundary_comp_signedMorseBoundary_eq_zero_of_twistingChainSystem hf hdense hc S
      𝔬 hS)).of_iso (h.dgMorseComplexConstantHomologyIso hf hdense hθ hc S 𝔬 hS 2)

end Int

end IsAdaptedPseudoGradient

end TauCeti
