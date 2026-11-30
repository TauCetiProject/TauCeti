/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.BettiNumber
public import TauCeti.AlgebraicTopology.Singular.Fibration.Sphere.SpectralSequence
public import TauCeti.AlgebraicTopology.Singular.Sphere
public import TauCeti.Topology.Circle.PowerCover

/-!
# The Serre spectral sequence of the power maps of the circle

Let `p : E ⟶ S¹` be a Serre fibration over the unit circle of a two-dimensional Euclidean space
whose fibres are totally disconnected, such as a covering map, and give `S¹` its CW structure with
one `0`-cell, the pole, and one `1`-cell. Its Serre spectral sequence
(`TauCeti.TopCat.sphereSerreSpectralSequence`) has the two columns `0` and `1`, and in each column
only the row `0` survives, the fibres having no homology in positive degrees. So the classical
second page `E²`, which is already the last one, has at most two nonzero objects, and they are the
homology of the total space
(`TauCeti.TopCat.isZero_sphereSerreSpectralSequence_page_X_of_totallyDisconnectedSpace`,
`TauCeti.TopCat.sphereSerreSpectralSequencePageXIsoHomologyZero`,
`TauCeti.TopCat.sphereSerreSpectralSequencePageXIsoHomologyTop`):

`E²_{0,0} ≅ H₀(E; R)`, `E²_{1,0} ≅ H₁(E; R)`, and `E²_{k,q} = 0` otherwise.

For the `m`-fold covering `z ↦ zᵐ` of the circle (`Circle.powCoverSphere`), the total space is the
circle again, so `E²_{0,0} ≅ R` and `E²_{1,0} ≅ R`
(`TauCeti.TopCat.powCoverSerreSpectralSequenceSecondPageXIsoPole`,
`TauCeti.TopCat.powCoverSerreSpectralSequenceSecondPageXIsoTopCell`): the spectral sequence
converges to the homology of the circle. On the first page, by contrast, the column `0` is the
homology of the fibre over the pole, the free module on its `m` points
(`TauCeti.TopCat.powCoverSerreSpectralSequenceFirstPageXIsoPole`; the fibre of
`Circle.powCoverSphere m` over `x` is the fibre of `Circle.powCover m` over
`sphereHomeomorphCircle x`, which has `m` points by `Circle.natCard_preimage_powCover`).
Classically `E²_{k,q} = H_k(S¹; H_q(F; R))` is the homology of the circle with coefficients in the
free module on the fibre, on which the generator of `π₁(S¹)` acts by the cyclic permutation of the
`m` roots, for the double cover by their swap, and `E²_{0,0}` is the module of coinvariants of this
action. With the trivial action the second page would instead be `H_*(S¹; Rᵐ)`, of rank `m` in both
columns: the homology of `m` disjoint circles.

In Mathlib's cohomological indexing, used by `TauCeti.filteredSpaceSpectralSequence`, the classical
`E²` is the page numbered `3` and the classical position `(k, q)` is `(1 - q - 2k, k - 1)`, so
`E²_{0,0}` and `E²_{1,0}` sit at `(1, -1)` and `(-1, 0)`.

## Main definitions

* `TauCeti.TopCat.powCoverSerreSpectralSequence m R`: the Serre spectral sequence of the power map
  `Circle.powCoverSphere m`.

## Main results

* `TauCeti.TopCat.isZero_powCoverSerreSpectralSequence_page_three_X`: for the `m`-fold covering
  of the circle, `E²` vanishes outside the positions `(0, 0)` and `(1, 0)`.
* `TauCeti.TopCat.powCoverSerreSpectralSequenceSecondPageXIsoPole`,
  `TauCeti.TopCat.powCoverSerreSpectralSequenceSecondPageXIsoTopCell`: for the `m`-fold covering
  of the circle, `E²_{0,0} ≅ R` and `E²_{1,0} ≅ R`.
* `TauCeti.TopCat.powCoverSerreSpectralSequenceFirstPageXIsoPole`: for the `m`-fold covering,
  `E¹_{0,0}` is the free module on the fibre over the pole, which has `m` points.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* A. Hatcher,
  [*Spectral Sequences in Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf),
  Chapter 1 (the Serre spectral sequence with local coefficients).
-/

public section

noncomputable section

open CategoryTheory Limits Set Metric

namespace TauCeti

namespace TopCat

section PowCover

variable (m : ℕ) [NeZero m] (R : Type) [Ring R]

/-- **The Serre spectral sequence of the `m`-fold covering `z ↦ zᵐ` of the circle**, for the CW
structure on the circle with one `0`-cell and one `1`-cell. -/
abbrev powCoverSerreSpectralSequence :=
  sphereSerreSpectralSequence (rfl : Fintype.card (Fin 2) = 1 + 1) (Circle.powCoverSphere m) R

/-- **The second page of the Serre spectral sequence of the `m`-fold covering of the circle**
vanishes outside the classical positions `(0, 0)` and `(1, 0)`. -/
theorem isZero_powCoverSerreSpectralSequence_page_three_X (pq : ℤ × ℤ) (h₀ : pq ≠ (1, -1))
    (h₁ : pq ≠ (-1, 0)) : IsZero (((powCoverSerreSpectralSequence m R).page 3).X pq) :=
  isZero_sphereSerreSpectralSequence_page_X_of_totallyDisconnectedSpace rfl R le_rfl
    (Circle.mem_serreFibrations_powCoverSphere m) 3 (by lia) pq h₀ (by simpa using h₁)

/-- **The object `E²_{0,0}` of the Serre spectral sequence of the `m`-fold covering of the circle**
is `H₀(S¹; R) ≅ R`. -/
def powCoverSerreSpectralSequenceSecondPageXIsoPole :
    ((powCoverSerreSpectralSequence m R).page 3).X (1, -1) ≅ ModuleCat.of R R :=
  sphereSerreSpectralSequencePageXIsoHomologyZero rfl R
      (Circle.mem_serreFibrations_powCoverSphere m) (1, -1) rfl rfl ≪≫
    asIso ((_root_.TopCat.of Circle).singularHomology₀ε (ModuleCat.of R R))

/-- **The object `E²_{1,0}` of the Serre spectral sequence of the `m`-fold covering of the circle**
is `H₁(S¹; R) ≅ R`. -/
def powCoverSerreSpectralSequenceSecondPageXIsoTopCell :
    ((powCoverSerreSpectralSequence m R).page 3).X (-1, 0) ≅ ModuleCat.of R R :=
  sphereSerreSpectralSequencePageXIsoHomologyTop rfl _ R
      (AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace _ 1 _ _
        one_ne_zero) (-1, 0) rfl rfl ≪≫
    Circle.homeomorphSphere.toHomotopyEquiv.singularHomologySphereIso (ModuleCat.of R R)
      Complex.finrank_real_complex le_rfl

/-- **The object `E¹_{0,0}` of the Serre spectral sequence of the `m`-fold covering of the circle**
is `H₀` of the fibre over the pole, the free module on its points. -/
def powCoverSerreSpectralSequenceFirstPageXIsoPole :
    ((powCoverSerreSpectralSequence m R).page 2).X (1, -1) ≅
      ModuleCat.of R (Circle.powCoverSphere m ⁻¹' {spherePolePoint rfl} →₀ R) :=
  sphereSerreSpectralSequenceFirstPageXIsoPole rfl _ R le_rfl 0 (1, -1) rfl rfl ≪≫
    (singularHomologyZeroLinearEquivFinsuppOfTotallyDisconnectedSpace R _).toModuleIso

end PowCover

end TopCat

end TauCeti
