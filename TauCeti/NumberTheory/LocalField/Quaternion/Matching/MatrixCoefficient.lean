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

Let `D` be a quaternion algebra over a nonarchimedean local field `K`, `ρ` a finite-dimensional
complex representation of `Dˣ` and `π` an irreducible cuspidal representation of `GL₂(K)`. The local
Jacquet–Langlands correspondence is characterized by the identity `Θ_π(g) = -tr ρ(u)` at matching
regular elliptic elements (`TauCeti.QuaternionAlgebra.HasMatchingCharacter`). The character of `π`
at the elliptic elements is a finite sum `∑_x φ(x⁻¹ g x)` of values of a matrix coefficient `φ` of
`π`, so the identity can be stated without distributions: `∑_x φ(x⁻¹ g x) = -tr ρ(u)`. So, up to
sign, the orbital sums of the matrix coefficient `φ` at elliptic elements are the character of the
representation of `Dˣ` that corresponds to `π`.

## Main results

* `TauCeti.QuaternionAlgebra.exists_forall_hasMatchingCharacter_iff_finsum_matrixCoefficient`: the
  character identity in terms of a matrix coefficient.

## References

* H. Jacquet, R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Mathematics 114,
  Springer (1970), §15 and §16.
-/

public section

open Matrix Module Representation _root_.QuaternionAlgebra
open scoped Quaternion

namespace TauCeti.QuaternionAlgebra

/-- **The character identity of the local Jacquet–Langlands correspondence in terms of a matrix
coefficient.** Let `π` be an irreducible smooth complex representation of `GL₂(K)` that is compact
modulo the centre, with finite-dimensional invariants, and let `l ≠ 0` be a smooth linear form.
There are an open subgroup `H` containing the centre and a vector `v` such that the matrix
coefficient `φ(y) = l(π(y) v)` is invariant under conjugation by `H`, and a finite-dimensional
representation `ρ` of `Dˣ` satisfies the character identity with `π` if and only if
`∑_x φ(x⁻¹ g x) = -tr ρ(u)` at all matching regular elliptic elements `u` and `g`. Here `x` runs
over `GL₂(K) ⧸ H`. -/
theorem exists_forall_hasMatchingCharacter_iff_finsum_matrixCoefficient {K V : Type*} [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [AddCommGroup V]
    [Module ℂ V] (π : Representation ℂ (GL (Fin 2) K) V)
    [π.HasCompactMatrixCoefficientsModCenter] [π.IsIrreducible] [π.HasFiniteProjectiveInvariants]
    (hG : HasCofinalUnitProOrder ℂ (GL (Fin 2) K)) {l : Dual ℂ V}
    (hl : l ∈ π.dual.smoothVectors) (hl0 : l ≠ 0) :
    ∃ (H : OpenSubgroup (GL (Fin 2) K)) (v : V), Subgroup.center (GL (Fin 2) K) ≤ H ∧
      (∀ h ∈ H, ∀ y, π.matrixCoefficient l v (h * y * h⁻¹) = π.matrixCoefficient l v y) ∧
      ∀ {c₁ c₂ c₃ : K} {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
        (ρ : Representation ℂ ℍ[K,c₁,c₂,c₃]ˣ W),
        HasMatchingCharacter ρ π hG ↔
          ∀ (u : ℍ[K,c₁,c₂,c₃]ˣ) (g : GL (Fin 2) K), IsMatching (u : ℍ[K,c₁,c₂,c₃]) g.val →
            Irreducible g.val.charpoly → g.val.charpoly.Separable →
              ∑ᶠ x : GL (Fin 2) K ⧸ (H : Subgroup (GL (Fin 2) K)),
                π.matrixCoefficient l v (x.out⁻¹ * g * x.out) = -ρ.character u := by
  obtain ⟨H, v, hH, hconj, hval⟩ :=
    exists_forall_hasCharacterValueAt_finsum_matrixCoefficient π hG hl hl0
  refine ⟨H, v, hH, hconj, fun ρ ↦ ?_⟩
  simpa only [LinearMap.projectiveTrace_eq_trace, character] using
    hasMatchingCharacter_iff_of_hasCharacterValueAt (ρ := ρ) fun g hg _ ↦ hval g hg

end TauCeti.QuaternionAlgebra
