/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Quaternion.Matching.Character
public import TauCeti.RepresentationTheory.Smooth.CompactMatrixCoefficients
import TauCeti.NumberTheory.LocalField.EllipticCharacter

/-!
# The character identity and matrix coefficients of cuspidal representations

Let `D` be a quaternion algebra over a nonarchimedean local field `K`, `ρ` a representation of `Dˣ`
on a finite projective module and `π` a smooth representation of `GL₂(K)`. When `D` is a division
algebra, the local Jacquet–Langlands correspondence is characterized by the identity
`Θ_π(g) = -tr ρ(u)` at matching regular elliptic elements
(`TauCeti.QuaternionAlgebra.HasMatchingCharacter`).

Suppose that `π` is compact modulo the centre, with finite projective invariants, over a commutative
ring `A` such that the compact open subgroups of `GL₂(K)` of pro-order invertible in `A` form a
neighbourhood basis of `1` (`TauCeti.HasCofinalUnitProOrder`), for instance `ℂ`. Then the character
of `π` at the elliptic elements is a finite sum `∑_x φ(x⁻¹ g x)` of values of a matrix coefficient
`φ(y) = l(π(y) v)`, whenever the pair `l`, `v` satisfies a normalized orthogonality relation. Here
`x` runs over the chosen representatives `x.out` of the cosets of an open subgroup `H`. So the
identity can be stated without distributions, for every `D`: it holds for `ρ` and `π` if and only if
`∑_x φ(x⁻¹ g x) = -tr ρ(u)` at all matching regular elliptic `u` and `g`. If `π` is complex,
irreducible and admissible, then there are such pairs, by
`Representation.HasCompactMatrixCoefficientsModCenter.exists_openSubgroup_forall_finsum_smul_eq`,
and for these the summands only depend on the cosets. This file does not show that a given `π` has
such a `ρ`.

## Main results

* `TauCeti.QuaternionAlgebra.hasMatchingCharacter_iff_finsum_matrixCoefficient`: the character
  identity in terms of a matrix coefficient.

## References

* H. Jacquet, R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Mathematics 114,
  Springer (1970), §15 and §16.
-/

public section

open Matrix Module Representation Representation.HasCompactMatrixCoefficientsModCenter
  _root_.QuaternionAlgebra
open scoped Quaternion

namespace TauCeti.QuaternionAlgebra

/-- **The character identity of the local Jacquet–Langlands correspondence in terms of a matrix
coefficient.** Let `π` be a smooth representation of `GL₂(K)` over a commutative ring that is
compact modulo the centre, with finite projective invariants, and suppose that the compact open
subgroups of `GL₂(K)` of pro-order invertible in this ring form a neighbourhood basis of `1`. Let
`H` be an open subgroup that contains the centre, and let the smooth linear form `l` and the vector
`v` satisfy the normalized orthogonality relation `∑_x l(π(x⁻¹) w) π(x) v = w`, where `x` runs over
the chosen representatives `x.out` of the cosets in `GL₂(K) ⧸ H`. Then a representation `ρ` of the
unit group of a quaternion algebra `ℍ[K,c₁,c₂,c₃]` on a finite projective module satisfies the
character identity with `π` if and only if
`∑_x φ(x⁻¹ g x) = -tr ρ(u)`, for the same representatives `x`, at all matching regular elliptic
elements `u` and `g`, for the matrix coefficient `φ(y) = l(π(y) v)`. -/
theorem hasMatchingCharacter_iff_finsum_matrixCoefficient {A K V W : Type*} [CommRing A] [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [AddCommGroup V]
    [Module A V] [AddCommGroup W] [Module A W] [Module.Finite A W] [Module.Projective A W]
    {c₁ c₂ c₃ : K} (ρ : Representation A ℍ[K,c₁,c₂,c₃]ˣ W) {π : Representation A (GL (Fin 2) K) V}
    [π.HasCompactMatrixCoefficientsModCenter] [π.HasFiniteProjectiveInvariants]
    (hG : HasCofinalUnitProOrder A (GL (Fin 2) K)) (H : OpenSubgroup (GL (Fin 2) K))
    (hH : Subgroup.center (GL (Fin 2) K) ≤ H) {l : Dual A V} (hl : l ∈ π.dual.smoothVectors) {v : V}
    (hv : ∀ w, ∑ᶠ x : GL (Fin 2) K ⧸ (H : Subgroup (GL (Fin 2) K)),
      l (π x.out⁻¹ w) • π x.out v = w) :
    HasMatchingCharacter ρ π hG ↔
      ∀ (u : ℍ[K,c₁,c₂,c₃]ˣ) (g : GL (Fin 2) K), IsMatching (u : ℍ[K,c₁,c₂,c₃]) g.val →
        Irreducible g.val.charpoly → g.val.charpoly.Separable →
          ∑ᶠ x : GL (Fin 2) K ⧸ (H : Subgroup (GL (Fin 2) K)),
            π.matrixCoefficient l v (x.out⁻¹ * g * x.out) =
              -LinearMap.projectiveTrace A W (ρ u) :=
  hasMatchingCharacter_iff_of_hasCharacterValueAt fun _ hg _ ↦
    hasCharacterValueAt_finsum_matrixCoefficient_of_irreducible_charpoly hG H hH hl hv hg

end TauCeti.QuaternionAlgebra
