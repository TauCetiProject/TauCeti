/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.LocalCoefficient.RealProjectivePlane
public import TauCeti.Geometry.Manifold.Morse.Boundary.RealProjectivePlane
public import TauCeti.Geometry.Manifold.Morse.DG.Constant
public import TauCeti.Geometry.Manifold.Morse.DG.Covering
public import TauCeti.Geometry.Manifold.Morse.DG.TopColumn
import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Representing

/-!
# DG Morse homology of the real projective plane

On the real projective plane `ℝℙ² = ℙ ℝ (Fin 3 → ℝ)`, the moment function
`[v] ↦ (∑ i, w i * v i ^ 2) / ∑ i, v i ^ 2` with three distinct weights `w` is a Morse function
with a minimum, a saddle and a maximum, and every adapted pseudo-gradient `X` is Morse–Smale
(`TauCeti.IsAdaptedPseudoGradient.isMorseSmale_projectiveMomentFunction_real`). Let `S` be a
twisting chain system on its spaces of broken trajectories, graded by the Morse index, that gives
each trajectory between critical points of consecutive index its sign for orientations `𝔬` of the
unstable manifolds, and evaluate its Barraud–Cornea cocycle into the Moore loops of a space `Y` at
`y₀` through a map `θ` sending the three critical points to `y₀`.

This file computes the DG Morse homology of `ℝℙ²` with coefficients in the trivial DG local system
on `(Y, y₀)`, the classical local system with constant fibre. Through the grading
`C^{-n} = C_n`, the groups computed match the singular homology of `ℝℙ²`, which is `ℤ, ℤ/2, 0` in
degrees `0, 1, 2`; no comparison isomorphism with singular homology is proved here. In the
namespace `TauCeti.IsAdaptedPseudoGradient`:

* in degree `0` it is `R`, with coefficients in any commutative ring `R`
  (`nonempty_linearEquiv_homology_zero_dgMorseComplex_projectiveMomentFunction_real`);
* over `ℤ`, for pseudo-gradients commuting with the reflection negating the saddle coordinate,
  such as the one of `TauCeti.exists_isAdaptedPseudoGradient_projectiveMomentFunction_mfderiv_smul`,
  it is `ℤ/2` in degree `-1`
  (`nonempty_linearEquiv_homology_neg_one_dgMorseComplex_projectiveMomentFunction_real`)
  and `0` in degree `-2`
  (`isZero_homology_neg_two_dgMorseComplex_projectiveMomentFunction_real`);
* in every other degree it vanishes, with coefficients in any commutative ring and indeed in the
  DG local system of any local system on `Y`, for every twisting chain system, signed or not
  (`isZero_homology_dgMorseComplex_projectiveMomentFunction_real_of_lt_neg_two_or_pos`).

With trivial coefficients the DG Morse complex is the integral Morse complex extended along
`n ↦ -n` (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.dgMorseComplexConstantIso`), whose
homology on `ℝℙ²` is computed in `TauCeti.Geometry.Manifold.Morse.Boundary.RealProjectivePlane`:
the two trajectories into the saddle carry the same sign and the two out of it opposite signs, so
the differentials are `±2` from the maximum to the saddle and `0` from the saddle to the minimum.
In degree `-2` the DG Morse homology `0` differs from the cohomology `H⁰(ℝℙ²; ℤ) = ℤ` of the
complementary degree: Poincaré duality with untwisted coefficients fails on the nonorientable
`ℝℙ²`. With coefficients in `ZMod 2` instead, every degree from `0` to `-2` carries `ZMod 2`.

**The double cover.** Evaluate the cocycle into the Moore loops of `ℝℙ²` itself through a map `θ`
homotopic to the identity, and take as coefficients the chains `C_*(F')` on the fibre of the
Moore-path replacement of the double cover `S² → ℝℙ²`
(`TauCeti.RealProjectiveSpace.sphereProjectivizationCover`), the coefficients of the fibration
theorem of Barraud, Damian, Humilière and Oancea. Over any commutative ring `R`, the DG Morse
homology is `R` in degrees `0` and `-2` and vanishes in all other degrees under equivariance
with the saddle reflection. Equivariance with the minimum reflection also suffices for degree `0`
(`nonempty_linearEquiv_homology_zero_fibrationLocalSystem_sphereProjectivizationCover`,
`nonempty_linearEquiv_homology_neg_two_fibrationLocalSystem_sphereProjectivizationCover`,
`isZero_homology_fibrationLocalSystem_sphereProjectivizationCover`). Through the
grading `C^{-n} = C_n` this is the homology of the total space `S²` of the cover, as the fibration
theorem `H_*(B; C_*(F')) ≅ H_*(E)` predicts. Over `ℤ` it is neither the homology `ℤ, ℤ/2, 0` of
`ℝℙ²` nor the homology `ℤ², (ℤ/2)², 0` that trivial actions on the fibre would give, in degrees
`0, -1, -2`. The DG Morse homology is the Morse homology with coefficients in the permutation
local system of the cover
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.dgMorseComplexCoveringHomologyIso`), whose
differentials are `±(1 + t)` out of the maximum and `±(1 - t)` out of the saddle, `t` the
antipode of the fibres
(`TauCeti.Geometry.Manifold.Morse.Boundary.LocalCoefficient.RealProjectivePlane`).

**Without hypotheses on the chain system.** The Morse indices on the surface `ℝℙ²` differ by at
most two, so over every commutative ring some twisting chain system gives every trajectory between
critical points of consecutive index its sign
(`IsMorseSmale.exists_twistingChainSystem_zeroEquiv_chain_eq_trajectorySign`, in the namespace
`TauCeti.IsAdaptedPseudoGradient`). Hence, for pseudo-gradients commuting with the reflection
negating the saddle coordinate, some twisting chain system with these signed counts makes the DG
Morse homology with trivial coefficients `ℤ, ℤ/2, 0` in degrees `0, -1, -2`
(`exists_twistingChainSystem_homology_dgMorseComplex_projectiveMomentFunction_real`), and, over
every commutative ring `R`, some twisting chain system with these signed counts makes the DG
Morse homology with coefficients in the fibre chains of `S² → ℝℙ²` the homology of `S²`
(`exists_twistingChainSystem_homology_fibrationLocalSystem_sphereProjectivizationCover`).

**The orientation system.** Take as coefficients the orientation local system `o(Tℝℙ²)` with
coefficients in a commutative ring `R` (`TauCeti.VectorBundleOrientationCover.signLocalSystem`),
read at `y₀` as a DG local system concentrated in degree zero, and the opposite function `-f`, whose
pseudo-gradient `-X` is Morse–Smale with orientation data `𝔬.neg hf o'` and whose single maximum is
the minimum of `f`. With a twisting chain system giving each trajectory of `-X` between consecutive
indices its sign, and its Barraud–Cornea cocycle evaluated through a map `θ` homotopic to the
identity, the DG Morse homology in degree `-2` is `R`
(`nonempty_linearEquiv_homology_neg_two_signLocalSystem_neg_projectiveMomentFunction_real`), while
with trivial coefficients `ℤ` it vanishes
(`isZero_homology_neg_two_dgMorseComplex_projectiveMomentFunction_real`, for `f`). The differential
out of degree `-2` vanishes
(`dgMorseComplex_d_neg_two_eq_zero_signLocalSystem_neg_projectiveMomentFunction_real`): through the
identification with the Morse complex with local coefficients
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.dgMorseComplexClassicalHomotopyIso`) and Poincaré
duality with coefficients in the orientation system, it is the coboundary of `f` out of degree `0`,
the transpose of the boundary from the saddle to the minimum, whose two trajectories carry opposite
signs. So the component at the maximum
(`TauCeti.IsAdaptedPseudoGradient.dgMorseMaxComponent`), whose nonvanishing is the Morse-side
condition of Barraud, Damian, Humilière and Oancea for living over the fundamental class (their
Proposition 2.5), is an isomorphism from the top homology onto the fibre of `o(Tℝℙ²)` at `y₀`
(`bijective_dgMorseMaxComponent_signLocalSystem_neg_projectiveMomentFunction_real`): a generator
`[ℝℙ²]_or` of the twisted top homology is sent to a generator of the fibre, though `ℝℙ²` has no
untwisted integral fundamental class.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `nonempty_linearEquiv_homology_zero_dgMorseComplex_projectiveMomentFunction_real`: `H₀ = R`.
* `nonempty_linearEquiv_homology_neg_one_dgMorseComplex_projectiveMomentFunction_real`:
  `H₁ = ℤ/2`.
* `isZero_homology_neg_two_dgMorseComplex_projectiveMomentFunction_real`: `H₂ = 0`.
* `isZero_homology_dgMorseComplex_projectiveMomentFunction_real_of_lt_neg_two_or_pos`: the other
  degrees vanish.
* `nonempty_linearEquiv_homology_zero_fibrationLocalSystem_sphereProjectivizationCover`,
  `nonempty_linearEquiv_homology_neg_two_fibrationLocalSystem_sphereProjectivizationCover`,
  `isZero_homology_fibrationLocalSystem_sphereProjectivizationCover`: with
  coefficients in the fibre chains of the double cover `S² → ℝℙ²`, the homology is that of `S²`.
* `exists_twistingChainSystem_homology_dgMorseComplex_projectiveMomentFunction_real`,
  `exists_twistingChainSystem_homology_fibrationLocalSystem_sphereProjectivizationCover`: the
  same computations for some twisting chain system giving each trajectory between consecutive
  indices its sign.
* `nonempty_linearEquiv_homology_neg_two_signLocalSystem_neg_projectiveMomentFunction_real`: with
  coefficients in the orientation system, the top homology is `R`.
* `dgMorseComplex_d_neg_two_eq_zero_signLocalSystem_neg_projectiveMomentFunction_real`: the
  differential out of the top degree vanishes.
* `bijective_dgMorseMaxComponent_signLocalSystem_neg_projectiveMomentFunction_real`: the component
  at the maximum identifies the top homology with the fibre of the orientation system.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 5.
* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2 (the Morse complex of `ℝℙ²`).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.4 (classes living over the fundamental
  class, and the orientation system of a nonorientable base).
-/

public section

open CategoryTheory Limits Function Set
open scoped ContDiff LinearAlgebra.Projectivization Manifold

universe u w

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
    hX hf 𝔬 (R := R)
  exact ⟨(h.dgMorseComplexConstantHomologyIso hf hdense hθ hc S 𝔬 hS 0).toLinearEquiv.trans e⟩

/-- **DG Morse homology of `ℝℙ²` vanishes outside the degrees `-2` to `0`.** For every
pseudo-gradient adapted to the moment function on the real projective plane, and every twisting
chain system on its trajectory spaces, the DG Morse homology with coefficients in the DG local
system of any local system `L` on `Y`, for instance the trivial one with fibre `R`, vanishes in
degrees below `-2` and in positive degrees, over any commutative ring `R`: `ℝℙ²` has
dimension `2`. -/
theorem isZero_homology_dgMorseComplex_projectiveMomentFunction_real_of_lt_neg_two_or_pos
    (L : LocalCoefficientSystem.{u, u, w} R Y) {n : ℤ} (hn : n < -2 ∨ 0 < n) :
    IsZero ((hX.dgMorseComplex hf hdense hθ hc S (classicalDGLocalSystem y₀ L)).homology n) := by
  rcases hn with hn | hn
  · exact isZero_homology_dgMorseComplex_classical_of_lt_neg_finrank hf hdense hθ hc S L
      (by rw [Module.finrank_fin_fun]; omega)
  · exact isZero_homology_dgMorseComplex_classical_of_pos hf hdense hθ hc S L hn

end CommRing

/-! ### Integer coefficients -/

variable (hX₁ : ∀ b : Fin 3, manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w)
      (Projectivization.mk ℝ (Pi.single b 1 : Fin 3 → ℝ)
        (Pi.single_ne_zero_iff.2 one_ne_zero)) = 1 →
    ∀ x, mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ)
      ((Pi.mulSingle b (-1) : Fin 3 → ℤˣ) • ·) x (X x) = X ((Pi.mulSingle b (-1) : Fin 3 → ℤˣ) • x))

section Int

variable {Y : TopCat.{0}} {θ : C(ℙ ℝ (Fin 3 → ℝ), Y)} {y₀ : Y}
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

include hX₁ hS in
/-- **`H₁(ℝℙ²; ℤ) = ℤ/2` in DG Morse homology.** For an adapted pseudo-gradient of the moment
function on the real projective plane which commutes with the reflection negating the saddle
coordinate, and a twisting chain system with integer coefficients giving each trajectory between
consecutive indices its sign, the DG Morse homology of degree `-1` with coefficients in the trivial
DG local system `ℤ` is `ℤ/2`. -/
theorem nonempty_linearEquiv_homology_neg_one_dgMorseComplex_projectiveMomentFunction_real :
    Nonempty ((hX.dgMorseComplex hf hdense hθ hc S
      (classicalDGLocalSystem y₀ ((LocalCoefficientSystem.constantFunctor Y).obj
        (ModuleCat.of ℤ ℤ)))).homology (-1) ≃ₗ[ℤ] ZMod 2) := by
  have h := hX.isMorseSmale_projectiveMomentFunction_real
    (isMorse_projectiveMomentFunction_iff.1 hf)
  obtain ⟨e⟩ := nonempty_linearEquiv_homology_one_signedMorseComplex_projectiveMomentFunction_real
    hX hX₁ hf 𝔬
  exact ⟨(h.dgMorseComplexConstantHomologyIso hf hdense hθ hc S 𝔬 hS 1).toLinearEquiv.trans e⟩

include hX₁ hS in
/-- **`H₂(ℝℙ²; ℤ) = 0` in DG Morse homology.** For an adapted pseudo-gradient of the moment
function on the real projective plane which commutes with the reflection negating the saddle
coordinate, and a twisting chain system with integer coefficients giving each trajectory between
consecutive indices its sign, the DG Morse homology of degree `-2` with coefficients in the trivial
DG local system `ℤ` vanishes: the differential from the maximum to the saddle is `±2`. -/
theorem isZero_homology_neg_two_dgMorseComplex_projectiveMomentFunction_real :
    IsZero ((hX.dgMorseComplex hf hdense hθ hc S
      (classicalDGLocalSystem y₀ ((LocalCoefficientSystem.constantFunctor Y).obj
        (ModuleCat.of ℤ ℤ)))).homology (-2)) := by
  have h := hX.isMorseSmale_projectiveMomentFunction_real
    (isMorse_projectiveMomentFunction_iff.1 hf)
  exact (isZero_homology_two_signedMorseComplex_projectiveMomentFunction_real hX hX₁ hf 𝔬).of_iso
      (h.dgMorseComplexConstantHomologyIso hf hdense hθ hc S 𝔬 hS 2)

end Int

/-! ### Coefficients in the fibre chains of the double cover -/

section DoubleCover

open RealProjectiveSpace

variable (hX₀₁ : (∀ b : Fin 3, manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w)
      (Projectivization.mk ℝ (Pi.single b 1 : Fin 3 → ℝ)
        (Pi.single_ne_zero_iff.2 one_ne_zero)) = 0 →
    ∀ x, mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ)
      ((Pi.mulSingle b (-1) : Fin 3 → ℤˣ) • ·) x (X x) =
        X ((Pi.mulSingle b (-1) : Fin 3 → ℤˣ) • x)) ∨
    (∀ b : Fin 3, manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w)
      (Projectivization.mk ℝ (Pi.single b 1 : Fin 3 → ℝ)
        (Pi.single_ne_zero_iff.2 one_ne_zero)) = 1 →
    ∀ x, mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ)
      ((Pi.mulSingle b (-1) : Fin 3 → ℤˣ) • ·) x (X x) =
        X ((Pi.mulSingle b (-1) : Fin 3 → ℤˣ) • x)))
  {θ : C(ℙ ℝ (Fin 3 → ℝ), TopCat.of (ℙ ℝ (Fin 3 → ℝ)))} {y₀ : TopCat.of (ℙ ℝ (Fin 3 → ℝ))}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w), θ x = y₀)
  {R : Type} [CommRing R]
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
  (H : θ.Homotopy (ContinuousMap.id (ℙ ℝ (Fin 3 → ℝ))))

include hX₀₁ hS H in
/-- **`H₀(ℝℙ²; C_*(F')) = R` for the double cover.** For an adapted pseudo-gradient of the moment
function commuting with the minimum or saddle reflection, a twisting chain system
giving each trajectory between consecutive indices its sign, and its Barraud–Cornea cocycle
evaluated through a map `θ` homotopic to the identity, the DG Morse homology of degree `0` with
coefficients in the chains `C_*(F')` on the fibre of the Moore-path replacement of the double cover
`S² → ℝℙ²` is `R`, over any commutative ring `R`: the homology `H₀(S²)` of the total space. -/
theorem nonempty_linearEquiv_homology_zero_fibrationLocalSystem_sphereProjectivizationCover :
    Nonempty ((hX.dgMorseComplex hf hdense hθ hc S
      (fibrationLocalSystem R (sphereProjectivizationCover 2).hom y₀)).homology 0 ≃ₗ[R] R) := by
  obtain ⟨e⟩ :=
    nonempty_linearEquiv_homology_zero_twistedMorseComplex_sphereProjectivizationCover hX hX₀₁ hf
      𝔬 R
  exact ⟨((hX.isMorseSmale_projectiveMomentFunction_real
    (isMorse_projectiveMomentFunction_iff.1 hf)).dgMorseComplexCoveringHomologyIso hf
      hdense hθ hc S 𝔬 hS H (isCoveringMap_sphereProjectivizationCover 2) 0).toLinearEquiv.trans e⟩

include hX₁ hS H in
/-- **`H₂(ℝℙ²; C_*(F')) = R` for the double cover.** For an adapted pseudo-gradient of the moment
function commuting with the saddle reflection, a twisting chain system
giving each trajectory between consecutive indices its sign, and its Barraud–Cornea cocycle
evaluated through a map `θ` homotopic to the identity, the DG Morse homology of degree `-2` with
coefficients in the chains `C_*(F')` on the fibre of the Moore-path replacement of the double cover
`S² → ℝℙ²` is `R`, over any commutative ring `R`: the homology `H₂(S²)` of the total space, while
with trivial coefficients `ℤ` the DG Morse homology of degree `-2` vanishes
(`isZero_homology_neg_two_dgMorseComplex_projectiveMomentFunction_real`). -/
theorem nonempty_linearEquiv_homology_neg_two_fibrationLocalSystem_sphereProjectivizationCover :
    Nonempty ((hX.dgMorseComplex hf hdense hθ hc S
      (fibrationLocalSystem R (sphereProjectivizationCover 2).hom y₀)).homology (-2) ≃ₗ[R] R) := by
  obtain ⟨e⟩ :=
    nonempty_linearEquiv_homology_neg_two_twistedMorseComplex_sphereProjectivizationCover hX hX₁ hf
      𝔬 R
  exact ⟨((hX.isMorseSmale_projectiveMomentFunction_real
    (isMorse_projectiveMomentFunction_iff.1 hf)).dgMorseComplexCoveringHomologyIso hf
      hdense hθ hc S 𝔬 hS H (isCoveringMap_sphereProjectivizationCover 2) (-2)).toLinearEquiv.trans
        e⟩

include hX₁ hS H in
/-- **`H_*(ℝℙ²; C_*(F'))` vanishes outside the degrees `0` and `-2` for the double cover.** For an
adapted pseudo-gradient commuting with the saddle reflection,
a twisting chain system giving each trajectory between consecutive indices its sign,
and its Barraud–Cornea cocycle evaluated through a map `θ` homotopic to the identity, the DG Morse
homology with coefficients in the chains `C_*(F')` on the fibre of the Moore-path replacement of
the double cover `S² → ℝℙ²` vanishes in every degree other than `0` and `-2`, over any commutative
ring `R`: in degree `-1` it is the homology `H₁(S²) = 0` of the total space. -/
theorem isZero_homology_fibrationLocalSystem_sphereProjectivizationCover {n : ℤ}
    (hn₀ : n ≠ 0) (hn₂ : n ≠ -2) :
    IsZero ((hX.dgMorseComplex hf hdense hθ hc S
      (fibrationLocalSystem R (sphereProjectivizationCover 2).hom y₀)).homology n) := by
  set h := hX.isMorseSmale_projectiveMomentFunction_real (isMorse_projectiveMomentFunction_iff.1 hf)
  refine IsZero.of_iso ?_ (h.dgMorseComplexCoveringHomologyIso hf hdense hθ hc S 𝔬 hS
    H (isCoveringMap_sphereProjectivizationCover 2) n)
  rcases lt_trichotomy n (-1) with hn | rfl | hn
  · exact h.isZero_homology_twistedMorseComplex_of_lt_neg_finrank hf
      (by rw [Module.finrank_fin_fun]; omega)
  · exact isZero_homology_neg_one_twistedMorseComplex_sphereProjectivizationCover hX hX₁ hf 𝔬 R
  · exact h.isZero_homology_twistedMorseComplex_of_pos hf (by omega)

end DoubleCover

end IsAdaptedPseudoGradient

/-! ### Without hypotheses on the chain system -/

namespace IsAdaptedPseudoGradient

variable {w : Fin 3 → ℝ} {X : (x : ℙ ℝ (Fin 3 → ℝ)) → TangentSpace 𝓘(ℝ, Fin 2 → ℝ) x}
  (hX : IsAdaptedPseudoGradient (projectiveMomentFunction ℝ w) X)
  (hf : IsMorse 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w))
  [Fintype (criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w))]
  {ι : Type} [Countable ι] {c : ι → ℝ}
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w),
    Ioo (projectiveMomentFunction ℝ w y) (projectiveMomentFunction ℝ w x) ⊆ closure (range c))
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w)),
    c i ≠ projectiveMomentFunction ℝ w x)
  (hX₁ : ∀ b : Fin 3, manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w)
      (Projectivization.mk ℝ (Pi.single b 1 : Fin 3 → ℝ)
        (Pi.single_ne_zero_iff.2 one_ne_zero)) = 1 →
    ∀ x, mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ)
      ((Pi.mulSingle b (-1) : Fin 3 → ℤˣ) • ·) x (X x) = X ((Pi.mulSingle b (-1) : Fin 3 → ℤˣ) • x))
  (𝔬 : MorseOrientation (projectiveMomentFunction ℝ w) X)

include hX hf hdense hc in
/-- On the surface `ℝℙ²` the Morse indices of two critical points differ by at most two, so
twisting chain systems giving every rigid trajectory its sign exist over every commutative ring
(`IsMorseSmale.exists_twistingChainSystem_zeroEquiv_chain_eq_trajectorySign`). -/
private theorem exists_zeroEquiv_chain_eq_trajectorySign_projectiveMomentFunction_real
    (R : Type*) [CommRing R] :
    ∃ S : TwistingChainSystem
        (fun x : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) ↦
          (manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) x : ℤ))
        (hX.morseBrokenTrajectorySpaceComp hc) R,
      ∀ (x y : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w))
        (hxy : manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) x =
          manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) y + 1)
        (t : hX.morseBrokenTrajectorySpace c x y),
        NormalizedCubicalChain.zeroEquiv _ R (S.chain x y 0) t =
          hX.trajectorySign (𝔬.chart x) (𝔬.chart y) (𝔬.orientation x) (𝔬.orientation y) hxy
            ((hX.isMorseSmale_projectiveMomentFunction_real
              (isMorse_projectiveMomentFunction_iff.1 hf)).morseBrokenTrajectorySpaceEquivSlice hf
                (hdense x y) hxy t) :=
  IsMorseSmale.exists_twistingChainSystem_zeroEquiv_chain_eq_trajectorySign
    (hX.isMorseSmale_projectiveMomentFunction_real (isMorse_projectiveMomentFunction_iff.1 hf))
    hf hc hdense 𝔬 (fun _ _ ↦ (manifoldMorseIndex_le_finrank.trans
      (Module.finrank_fin_fun ℝ).le).trans (Nat.le_add_left 2 _)) R

include hX₁ in
/-- **The DG Morse homology of `ℝℙ²` with integer coefficients, with no hypothesis on chains.** For
an adapted pseudo-gradient of the moment function on the real projective plane which commutes with
the reflection negating the saddle coordinate, and every Morse orientation `𝔬`, some twisting
chain system with integer coefficients on its trajectory spaces gives every trajectory between
critical points of consecutive index its sign for `𝔬`, and makes the DG Morse homology with
coefficients in the trivial DG local system `ℤ` equal to `ℤ`, `ℤ/2` and `0` in degrees `0`, `-1`
and `-2`: through the grading `C^{-n} = C_n`, the homology `ℤ, ℤ/2, 0` of `ℝℙ²`. -/
theorem exists_twistingChainSystem_homology_dgMorseComplex_projectiveMomentFunction_real
    {Y : TopCat.{0}} {θ : C(ℙ ℝ (Fin 3 → ℝ), Y)} {y₀ : Y}
    (hθ : ∀ x : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w), θ x = y₀) :
    ∃ S : TwistingChainSystem
        (fun x : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) ↦
          (manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) x : ℤ))
        (hX.morseBrokenTrajectorySpaceComp hc) ℤ,
      (∀ (x y : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w))
        (hxy : manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) x =
          manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) y + 1)
        (t : hX.morseBrokenTrajectorySpace c x y),
        NormalizedCubicalChain.zeroEquiv _ ℤ (S.chain x y 0) t =
          hX.trajectorySign (𝔬.chart x) (𝔬.chart y) (𝔬.orientation x) (𝔬.orientation y) hxy
            ((hX.isMorseSmale_projectiveMomentFunction_real
              (isMorse_projectiveMomentFunction_iff.1 hf)).morseBrokenTrajectorySpaceEquivSlice hf
                (hdense x y) hxy t)) ∧
      Nonempty ((hX.dgMorseComplex hf hdense hθ hc S (classicalDGLocalSystem y₀
        ((LocalCoefficientSystem.constantFunctor Y).obj (ModuleCat.of ℤ ℤ)))).homology 0 ≃ₗ[ℤ]
          ℤ) ∧
      Nonempty ((hX.dgMorseComplex hf hdense hθ hc S (classicalDGLocalSystem y₀
        ((LocalCoefficientSystem.constantFunctor Y).obj (ModuleCat.of ℤ ℤ)))).homology (-1) ≃ₗ[ℤ]
          ZMod 2) ∧
      IsZero ((hX.dgMorseComplex hf hdense hθ hc S (classicalDGLocalSystem y₀
        ((LocalCoefficientSystem.constantFunctor Y).obj (ModuleCat.of ℤ ℤ)))).homology (-2)) := by
  obtain ⟨S, hS⟩ :=
    exists_zeroEquiv_chain_eq_trajectorySign_projectiveMomentFunction_real hX hf
      hdense hc 𝔬 ℤ
  exact ⟨S, hS,
    nonempty_linearEquiv_homology_zero_dgMorseComplex_projectiveMomentFunction_real hX hf hdense
      hc 𝔬 hθ S hS,
    nonempty_linearEquiv_homology_neg_one_dgMorseComplex_projectiveMomentFunction_real hX hf hdense
      hc 𝔬 hX₁ hθ S hS,
    isZero_homology_neg_two_dgMorseComplex_projectiveMomentFunction_real hX hf hdense hc 𝔬 hX₁ hθ S
      hS⟩

include hX₁ in
/-- **The DG Morse homology of `ℝℙ²` with coefficients in the fibre chains of `S² → ℝℙ²`, with no
hypothesis on chains.** For an adapted pseudo-gradient of the moment function commuting with the
reflection negating the saddle coordinate, a map `θ` homotopic to the identity, every Morse
orientation `𝔬` and every commutative ring `R`, some twisting chain system on the trajectory spaces
gives every trajectory between critical points of consecutive index its sign for `𝔬`, and makes
the DG Morse homology with coefficients in the chains `C_*(F')` on the fibre of the Moore-path
replacement of the double cover `S² → ℝℙ²` equal to `R` in degrees `0` and `-2` and zero in every
other degree: through the grading `C^{-n} = C_n`, the homology of the total space `S²`, as the
fibration theorem predicts. -/
theorem exists_twistingChainSystem_homology_fibrationLocalSystem_sphereProjectivizationCover
    {θ : C(ℙ ℝ (Fin 3 → ℝ), TopCat.of (ℙ ℝ (Fin 3 → ℝ)))} {y₀ : TopCat.of (ℙ ℝ (Fin 3 → ℝ))}
    (hθ : ∀ x : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w), θ x = y₀)
    (H : θ.Homotopy (ContinuousMap.id (ℙ ℝ (Fin 3 → ℝ)))) (R : Type) [CommRing R] :
    ∃ S : TwistingChainSystem
        (fun x : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) ↦
          (manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) x : ℤ))
        (hX.morseBrokenTrajectorySpaceComp hc) R,
      (∀ (x y : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w))
        (hxy : manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) x =
          manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) y + 1)
        (t : hX.morseBrokenTrajectorySpace c x y),
        NormalizedCubicalChain.zeroEquiv _ R (S.chain x y 0) t =
          hX.trajectorySign (𝔬.chart x) (𝔬.chart y) (𝔬.orientation x) (𝔬.orientation y) hxy
            ((hX.isMorseSmale_projectiveMomentFunction_real
              (isMorse_projectiveMomentFunction_iff.1 hf)).morseBrokenTrajectorySpaceEquivSlice hf
                (hdense x y) hxy t)) ∧
      Nonempty ((hX.dgMorseComplex hf hdense hθ hc S (fibrationLocalSystem R
        (RealProjectiveSpace.sphereProjectivizationCover 2).hom y₀)).homology 0 ≃ₗ[R] R) ∧
      Nonempty ((hX.dgMorseComplex hf hdense hθ hc S (fibrationLocalSystem R
        (RealProjectiveSpace.sphereProjectivizationCover 2).hom y₀)).homology (-2) ≃ₗ[R] R) ∧
      ∀ n : ℤ, n ≠ 0 → n ≠ -2 → IsZero ((hX.dgMorseComplex hf hdense hθ hc S (fibrationLocalSystem R
        (RealProjectiveSpace.sphereProjectivizationCover 2).hom y₀)).homology n) := by
  obtain ⟨S, hS⟩ :=
    exists_zeroEquiv_chain_eq_trajectorySign_projectiveMomentFunction_real hX hf
      hdense hc 𝔬 R
  exact ⟨S, hS,
    nonempty_linearEquiv_homology_zero_fibrationLocalSystem_sphereProjectivizationCover hX hf
      hdense hc 𝔬 (Or.inr hX₁) hθ S hS H,
    nonempty_linearEquiv_homology_neg_two_fibrationLocalSystem_sphereProjectivizationCover hX hf
      hdense hc 𝔬 hX₁ hθ S hS H,
    fun _ hn₀ hn₂ ↦ isZero_homology_fibrationLocalSystem_sphereProjectivizationCover hX hf hdense hc
      𝔬 hX₁ hθ S hS H hn₀ hn₂⟩

end IsAdaptedPseudoGradient

/-! ### Coefficients in the orientation system -/

namespace IsAdaptedPseudoGradient

section Orientation

variable {w : Fin 3 → ℝ} {X : (x : ℙ ℝ (Fin 3 → ℝ)) → TangentSpace 𝓘(ℝ, Fin 2 → ℝ) x}
  (hX : IsAdaptedPseudoGradient (projectiveMomentFunction ℝ w) X)
  (hf : IsMorse 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w))
  (𝔬 : MorseOrientation (projectiveMomentFunction ℝ w) X)
  [Fintype (criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (-projectiveMomentFunction ℝ w))]
  {ι : Type*} {c : ι → ℝ}
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (-projectiveMomentFunction ℝ w),
    Ioo ((-projectiveMomentFunction ℝ w) y) ((-projectiveMomentFunction ℝ w) x) ⊆
      closure (range c))
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (-projectiveMomentFunction ℝ w)),
    c i ≠ (-projectiveMomentFunction ℝ w) x)
  (o' : ∀ p : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (-projectiveMomentFunction ℝ w),
    Orientation ℝ ({i // ((𝔬.chart (Set.equivOfEq criticalPoints_neg p)).neg
      (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
        (Set.equivOfEq criticalPoints_neg p).property)).weight i < 0} → ℝ)
      (Fin (manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (-projectiveMomentFunction ℝ w) p)))
  {θ : C(ℙ ℝ (Fin 3 → ℝ), TopCat.of (ℙ ℝ (Fin 3 → ℝ)))} {y₀ : TopCat.of (ℙ ℝ (Fin 3 → ℝ))}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (-projectiveMomentFunction ℝ w), θ x = y₀)
  {R : Type} [CommRing R]
  (S : TwistingChainSystem
    (fun x : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (-projectiveMomentFunction ℝ w) ↦
      (manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (-projectiveMomentFunction ℝ w) x : ℤ))
    ((hX.neg hf).morseBrokenTrajectorySpaceComp hc) R)
  (hS : ∀ (x y : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (-projectiveMomentFunction ℝ w))
    (hxy : manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (-projectiveMomentFunction ℝ w) x =
      manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (-projectiveMomentFunction ℝ w) y + 1)
    (t : (hX.neg hf).morseBrokenTrajectorySpace c x y),
    NormalizedCubicalChain.zeroEquiv _ R (S.chain x y 0) t =
      (hX.neg hf).trajectorySign ((𝔬.neg hf o').chart x) ((𝔬.neg hf o').chart y)
        ((𝔬.neg hf o').orientation x) ((𝔬.neg hf o').orientation y) hxy
        (((hX.isMorseSmale_projectiveMomentFunction_real
          (isMorse_projectiveMomentFunction_iff.1 hf)).neg hf).morseBrokenTrajectorySpaceEquivSlice
            hf.neg (hdense x y) hxy t))
  (H : θ.Homotopy (ContinuousMap.id (ℙ ℝ (Fin 3 → ℝ))))

include hS H in
/-- **`H₂(ℝℙ²; o(Tℝℙ²)) = R` in DG Morse homology.** For every pseudo-gradient `X` adapted to the
moment function `f` on the real projective plane, orientations `𝔬` and `o'` of the unstable
manifolds of `X` and `-X`, and a twisting chain system on the trajectory spaces of `-X` giving each
trajectory between consecutive indices its sign, with its Barraud–Cornea cocycle evaluated through
a map `θ` homotopic to the identity, the DG Morse homology of `-f` in degree `-2` with coefficients
in the orientation local system of `ℝℙ²` is `R`, over any commutative ring `R`. With trivial
coefficients `ℤ` it vanishes, for `f` and the pseudo-gradients commuting with the sign changes of
the homogeneous coordinates (`isZero_homology_neg_two_dgMorseComplex_projectiveMomentFunction_real`
in this namespace). -/
theorem nonempty_linearEquiv_homology_neg_two_signLocalSystem_neg_projectiveMomentFunction_real :
    Nonempty (((hX.neg hf).dgMorseComplex hf.neg hdense hθ hc S
      (classicalDGLocalSystem y₀ (VectorBundleOrientationCover.signLocalSystem (Fin 2 → ℝ)
        (TangentSpace 𝓘(ℝ, Fin 2 → ℝ) : ℙ ℝ (Fin 3 → ℝ) → Type) R
        (Fintype.card_fin (Module.finrank ℝ (Fin 2 → ℝ)))))).homology (-2) ≃ₗ[R] R) := by
  obtain ⟨e⟩ :=
    nonempty_linearEquiv_homology_neg_two_twistedMorseComplex_neg_projectiveMomentFunction_real
      hX hf 𝔬 o' (R := R)
  exact ⟨((HomologicalComplex.homologyFunctor _ _ (-2)).mapIso
    (((hX.isMorseSmale_projectiveMomentFunction_real
      (isMorse_projectiveMomentFunction_iff.1 hf)).neg hf).dgMorseComplexClassicalHomotopyIso
        hf.neg hdense hθ hc S (𝔬.neg hf o') hS H _)).toLinearEquiv.trans e⟩

include hS H in
/-- **The top-degree chains of `ℝℙ²` with coefficients in the orientation system are cycles.** In
the setting of
`nonempty_linearEquiv_homology_neg_two_signLocalSystem_neg_projectiveMomentFunction_real`, the
differential of the DG Morse complex of `-f` out of degree `-2` vanishes: the two trajectories of
`-X` out of its maximum, the minimum of `f`, cancel in the orientation system. -/
theorem dgMorseComplex_d_neg_two_eq_zero_signLocalSystem_neg_projectiveMomentFunction_real :
    ((hX.neg hf).dgMorseComplex hf.neg hdense hθ hc S
      (classicalDGLocalSystem y₀ (VectorBundleOrientationCover.signLocalSystem (Fin 2 → ℝ)
        (TangentSpace 𝓘(ℝ, Fin 2 → ℝ) : ℙ ℝ (Fin 3 → ℝ) → Type) R
        (Fintype.card_fin (Module.finrank ℝ (Fin 2 → ℝ)))))).d (-2) (-2 + 1) = 0 := by
  have hMS := hX.isMorseSmale_projectiveMomentFunction_real
    (isMorse_projectiveMomentFunction_iff.1 hf)
  have hw := isMorse_projectiveMomentFunction_iff.1 hf
  set Φ := (hMS.neg hf).dgMorseComplexClassicalHomotopyIso hf.neg hdense hθ hc S (𝔬.neg hf o') hS H
    (VectorBundleOrientationCover.signLocalSystem (Fin 2 → ℝ)
      (TangentSpace 𝓘(ℝ, Fin 2 → ℝ) : ℙ ℝ (Fin 3 → ℝ) → Type) R
      (Fintype.card_fin (Module.finrank ℝ (Fin 2 → ℝ))))
  -- The coboundary of `f` out of degree `0` vanishes, since the boundary into the minimum does.
  have h0 := hMS.signedMorseCochainComplex_d_eq_zero_of_signedMorseBoundaryAt_eq_zero (hf := hf)
    (𝔬 := 𝔬) (R := R) 0 (IsMorseSmale.signedMorseBoundaryAt_zero_eq_zero_of_unique_index_zero hf
      hMS (subsingleton_setOf_manifoldMorseIndex_projectiveMomentFunction_real hw 0))
  -- By Poincaré duality with coefficients in the orientation system, so does the differential of
  -- the Morse complex of `-f` with local coefficients out of degree `-2`.
  have hT := hMS.signedMorseCochainComplex_d_comp_signedCochainToSignLocalSystemChainHom 𝔬 hf o'
    (R := R) 0 (-2) (-2 + 1) rfl
  rw [h0, zero_comp] at hT
  have := hMS.isIso_signedCochainToSignLocalSystemChainHom 𝔬 hf o' (R := R) (i := 0) (j := -2)
    (by simp)
  have hT' := (cancel_epi _).1 (hT.symm.trans comp_zero.symm)
  -- The DG Morse complex is isomorphic to the Morse complex with local coefficients.
  rw [← cancel_mono (Φ.hom.f (-2 + 1)), zero_comp, ← Φ.hom.comm, hT', comp_zero]

include hS H in
/-- **The component at the maximum identifies `H₂(ℝℙ²; o(Tℝℙ²))` with the fibre.** In the setting
of `nonempty_linearEquiv_homology_neg_two_signLocalSystem_neg_projectiveMomentFunction_real`, the
component at the maximum `x_max` of `-f` (`TauCeti.IsAdaptedPseudoGradient.dgMorseMaxComponent`) is
a bijection from the DG Morse homology of degree `-2` with coefficients in the orientation local
system onto the fibre of that system at `y₀`, a copy of `R`. So a generator of the twisted top
homology, the twisted fundamental class `[ℝℙ²]_or`, has as component at the maximum a generator of
the fibre: it satisfies the Morse-side condition of Barraud, Damian, Humilière and Oancea for living
over the fundamental class (their Proposition 2.5). -/
theorem bijective_dgMorseMaxComponent_signLocalSystem_neg_projectiveMomentFunction_real
    {xmax : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (-projectiveMomentFunction ℝ w)}
    (hmax : manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (-projectiveMomentFunction ℝ w) xmax =
      Module.finrank ℝ (Fin 2 → ℝ)) :
    Function.Bijective ((hX.neg hf).dgMorseMaxComponent hf.neg hdense hθ hc S
      (classicalDGLocalSystem y₀ (VectorBundleOrientationCover.signLocalSystem (Fin 2 → ℝ)
        (TangentSpace 𝓘(ℝ, Fin 2 → ℝ) : ℙ ℝ (Fin 3 → ℝ) → Type) R
        (Fintype.card_fin (Module.finrank ℝ (Fin 2 → ℝ))))) hmax (-2)) := by
  have hw := isMorse_projectiveMomentFunction_iff.1 hf
  refine ⟨injective_dgMorseMaxComponent_classical _ hf.neg hdense hθ hc S _ hmax (fun x hx ↦ ?_)
    (by simp), surjective_dgMorseMaxComponent_classical _ hf.neg hdense hθ hc S _ hmax (by simp)
      (dgMorseComplex_d_neg_two_eq_zero_signLocalSystem_neg_projectiveMomentFunction_real hX hf
        𝔬 hdense hc o' hθ S hS H)⟩
  -- A critical point of index `2` for `-f` is a critical point of index `0` for `f`, and `f` has a
  -- single minimum.
  have hmin (y : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (-projectiveMomentFunction ℝ w))
      (hy : manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (-projectiveMomentFunction ℝ w) y =
        Module.finrank ℝ (Fin 2 → ℝ)) :
      (y : ℙ ℝ (Fin 3 → ℝ)) ∈ {x | mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ) (projectiveMomentFunction ℝ w) x =
        0 ∧ manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) x = 0} :=
    ⟨mem_criticalPoints_iff_mfderiv_eq_zero.1 (Set.equivOfEq criticalPoints_neg y).property,
      (hf.manifoldMorseIndex_neg_eq_iff (Set.equivOfEq criticalPoints_neg y).property
        (add_zero _)).1 hy⟩
  exact Subtype.ext (subsingleton_setOf_manifoldMorseIndex_projectiveMomentFunction_real hw 0
    (hmin x hx) (hmin xmax hmax))

end Orientation

end IsAdaptedPseudoGradient

end TauCeti
