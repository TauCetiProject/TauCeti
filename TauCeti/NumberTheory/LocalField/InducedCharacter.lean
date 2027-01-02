/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.ParabolicQuotient
public import TauCeti.RepresentationTheory.Smooth.Induction.Normalized.GL2.PrincipalSeries
public import TauCeti.RepresentationTheory.Smooth.TraceDistribution.FixedPoints
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Charpoly
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic

/-!
# The characters of parabolically induced representations at elliptic elements

Let `K` be a nonarchimedean local field. An element of `GL m K` whose characteristic polynomial is
irreducible stabilizes no proper nonzero subspace of `K^m`, so it has no fixed point on the quotient
by a proper standard parabolic subgroup `P`. Hence the character of every representation smoothly
induced from `P` vanishes there. In particular this holds for the principal series of `GL₂(K)`.

## Main results

* `Representation.hasCharacterValueAt_smoothVectors_coind_blockTriangularGroup_zero`: the character
  of a representation induced from a proper standard parabolic subgroup is `0` at elliptic elements.
* `Representation.hasCharacterValueAt_smoothVectors_coind_upperTriangularGroup_zero`: the case of
  the upper triangular Borel subgroup.
* `TauCeti.hasFiniteProjectiveInvariants_gl2SmoothPrincipalSeries`: the principal series of `GL₂(K)`
  has finite projective invariants, so that it has a character.

## References

* H. Jacquet, R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Mathematics 114,
  Springer (1970), §7.
* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §56.
-/

public section

open Matrix Representation TauCeti

variable {A K m V : Type*} [CommRing A] [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Fintype m] [AddCommGroup V] [Module A V]

namespace Representation

/-- **The character of a parabolically induced representation vanishes at elliptic elements.** Here
`P` is the group of block upper triangular matrices for a ranking `b` of the indices which takes at
least two values, and `σ` is a representation of `P`. -/
theorem hasCharacterValueAt_smoothVectors_coind_blockTriangularGroup_zero {α : Type*}
    [DecidableEq m] [LinearOrder α] {b : m → α} (σ : Representation A (blockTriangularGroup K b) V)
    [HasFiniteProjectiveInvariants
      (V := (σ.coind (blockTriangularGroup K b).subtype).smoothVectors.toSubmodule)
      (σ.coind (blockTriangularGroup K b).subtype).smoothVectors.toRepresentation]
    (hG : HasCofinalUnitProOrder A (GL m K)) {i j : m} (hij : b i < b j) {g : GL m K}
    (hg : Irreducible (g : Matrix m m K).charpoly) :
    HasCharacterValueAt
      (V := (σ.coind (blockTriangularGroup K b).subtype).smoothVectors.toSubmodule)
      (σ.coind (blockTriangularGroup K b).subtype).smoothVectors.toRepresentation hG g 0 :=
  σ.hasCharacterValueAt_smoothVectors_coind_zero hG (smul_ne_self_of_irreducible_charpoly hij hg)

/-- The character of a representation induced from the upper triangular Borel subgroup, for instance
of a principal series representation of `GL₂(K)`, vanishes at elliptic elements. -/
theorem hasCharacterValueAt_smoothVectors_coind_upperTriangularGroup_zero [LinearOrder m]
    [Nontrivial m] (σ : Representation A (upperTriangularGroup m K) V)
    [HasFiniteProjectiveInvariants
      (V := (σ.coind (upperTriangularGroup m K).subtype).smoothVectors.toSubmodule)
      (σ.coind (upperTriangularGroup m K).subtype).smoothVectors.toRepresentation]
    (hG : HasCofinalUnitProOrder A (GL m K)) {g : GL m K}
    (hg : Irreducible (g : Matrix m m K).charpoly) :
    HasCharacterValueAt
      (V := (σ.coind (upperTriangularGroup m K).subtype).smoothVectors.toSubmodule)
      (σ.coind (upperTriangularGroup m K).subtype).smoothVectors.toRepresentation hG g 0 := by
  have : IsClosed (upperTriangularGroup m K : Set (GL m K)) := isClosed_upperTriangularGroup m K
  refine σ.hasCharacterValueAt_smoothVectors_coind_zero hG ?_
  obtain ⟨i, j, hij⟩ := exists_pair_lt m
  rw [← blockTriangularGroup_eq_upperTriangularGroup_of_strictMono strictMono_id]
  exact smul_ne_self_of_irreducible_charpoly (b := id) hij hg

end Representation

namespace TauCeti

/-- The principal series `I(χ₁, χ₂)` of `GL₂(K)` attached to smooth characters has finite projective
invariants under compact open subgroups of invertible pro-order. -/
theorem hasFiniteProjectiveInvariants_gl2SmoothPrincipalSeries {r : Aˣ} {χ₁ χ₂ : Kˣ →* Aˣ}
    (h₁ : IsSmoothCharacter χ₁) (h₂ : IsSmoothCharacter χ₂) :
    HasFiniteProjectiveInvariants (V := GL2SmoothPrincipalSeriesSpace r χ₁ χ₂)
      (gl2SmoothPrincipalSeries r χ₁ χ₂) := by
  have : (ofLinearCharacter (gl2InducingChar r χ₁ χ₂)).IsSmooth :=
    isSmooth_ofLinearCharacter_iff.2 (isSmoothCharacter_gl2InducingChar h₁ h₂)
  have : (ofLinearCharacter (gl2InducingChar r χ₁ χ₂)).HasFiniteProjectiveInvariants :=
    inferInstance
  have : IsClosed (GL2Borel K : Set (GL (Fin 2) K)) := isClosed_upperTriangularGroup _ K
  infer_instance

end TauCeti
