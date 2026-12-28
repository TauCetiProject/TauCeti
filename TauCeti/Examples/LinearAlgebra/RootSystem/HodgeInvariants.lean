/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Base
public import TauCeti.LinearAlgebra.RootSystem.HodgeInvariants
import Mathlib.RingTheory.ZMod
import TauCeti.Examples.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl
import TauCeti.LinearAlgebra.LinearMap.Ker

/-!
# Checks for the Hodge invariants of a cocharacter

* The zero cocharacter has both Hodge invariants equal to `0`.
* For the split group `GL₂` and the cocharacter `μ = (1, 0)`, the rational invariant is
  `μ^◇ = (1, 0)`, and the integral invariant is `μ^♯ = 1` in `π₁(GL₂) = ℤ`, where the class of
  `(a, b)` is `a + b`.
* For the norm-one torus of a quadratic extension, whose Galois group acts on the cocharacter
  lattice `ℤ` through the sign, the cocharacter `μ = 1` has `μ^◇ = 0`, while `μ^♯` is the nonzero
  element of `ℤ/2`. So the rational invariant does not determine the integral one.
-/

public section

open RootPairing Representation TauCeti TauCeti.GeneralLinear TensorProduct

section Zero

variable {ι M N Γ : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  [Group Γ] [TopologicalSpace Γ] [SeparatelyContinuousMul Γ] [CompactSpace Γ] [Finite ι]
  [P.flip.IsReduced] (b : P.Base) (μ : Γ →* P.Aut) [IsSmooth (P.dualGaloisRepresentation μ)]

example : P.hodgeSharp μ 0 = 0 ∧ b.hodgeDiamond μ 0 = 0 := by simp

end Zero

namespace TauCeti.Examples.HodgeInvariants

section GL2

/-- The cocharacter `t ↦ diag(t, 1)` of the diagonal torus of `GL₂`, with coordinates `(1, 0)`. -/
abbrev glTwoCocharacter : ULift (Fin 2) → ℤ := fun a ↦ ![1, 0] a.down

/-- The cocharacter `(1, 0)` of `GL₂` is dominant. -/
theorem glTwoCocharacter_mem_dominantChamber :
    glTwoCocharacter ∈
      dominantChamber (diagonalRootDatum.{0} 2).flip (diagonalRootBase.{0} 1).flip := by
  refine (mem_dominantChamber _ _ _).mpr fun p hp ↦ ?_
  rw [Base.flip_support, mem_diagonalRootBase_support] at hp
  obtain ⟨i, rfl⟩ := hp
  simp only [coroot', flip_toLinearMap, LinearMap.flip_flip, flip_coroot]
  rw [← root', diagonalRootDatum_root'_apply]
  fin_cases i
  simp [glTwoCocharacter]

/-- For split `GL₂`, `(1, 0)^◇ = (1, 0)`. -/
example {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [SeparatelyContinuousMul Γ] [CompactSpace Γ] :
    (diagonalRootBase.{0} 1).hodgeDiamond (1 : Γ →* (diagonalRootDatum.{0} 2).Aut)
      glTwoCocharacter = 1 ⊗ₜ glTwoCocharacter := by
  rw [Base.hodgeDiamond_one,
    dominantRepresentative_eq_self_iff.mpr glTwoCocharacter_mem_dominantChamber]

/-- For split `GL₂`, `π₁(GL₂)_Γ` is `ℤ` with `(a, b)^♯ = a + b`; in particular
`(1, 0)^♯ = 1`. -/
example {Γ : Type*} [Monoid Γ] :
    ∃ e : Coinvariants ((diagonalRootDatum.{0} 2).fundamentalGroupRepresentation
        (1 : Γ →* (diagonalRootDatum.{0} 2).Aut)) ≃ₗ[ℤ] ℤ,
      (∀ x, e (hodgeSharp _ 1 x) = x ⟨0⟩ + x ⟨1⟩) ∧ e (hodgeSharp _ 1 glTwoCocharacter) = 1 := by
  let f : (ULift.{0} (Fin 2) → ℤ) →ₗ[ℤ] ℤ := LinearMap.proj ⟨0⟩ + LinearMap.proj ⟨1⟩
  have hker : LinearMap.ker ((diagonalRootDatum.{0} 2).hodgeSharp (1 : Γ →* _)) =
      LinearMap.ker f := by
    rw [ker_hodgeSharp, coinvariantsKer_eq_bot, sup_bot_eq]
    ext x
    simpa [f] using mem_corootSpan_diagonalRootDatum_two_iff
  have he := LinearMap.equivOfSurjectiveOfKerEq_apply (hodgeSharp _ 1) f (hodgeSharp_surjective _ 1)
    (fun n ↦ ⟨fun a ↦ ![n, 0] a.down, by simp [f]⟩) hker
  exact ⟨_, fun x ↦ (he x).trans (by simp [f]), (he _).trans (by simp [f, glTwoCocharacter])⟩

end GL2

section NormOneTorus

variable {ι : Type*} (P : RootPairing ι ℤ ℤ ℤ)

/-- The Galois action of a quadratic extension on the root datum of its norm-one torus: the
nontrivial element, here `-1 : ℤˣ`, acts on the character lattice `ℤ` by `-1`. -/
noncomputable def normOneTorusAction : ℤˣ →* P.Aut where
  toFun u := if u = 1 then 1 else RootPairing.Equiv.neg P
  map_one' := ite_eq_left rfl
  map_mul' u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
      simp

/-- The nontrivial element acts on the cocharacter lattice `ℤ` by `-1`. -/
theorem dualGaloisRepresentation_normOneTorusAction_neg_one :
    P.dualGaloisRepresentation (normOneTorusAction P) (-1) = -1 := by
  ext
  simp [normOneTorusAction]

variable [IsEmpty ι]

/-- For the norm-one torus of a quadratic extension, the rational invariant of `μ = 1` is `0`. -/
example (b : P.Base) [P.flip.IsReduced] : b.hodgeDiamond (normOneTorusAction P) 1 = 0 := by
  have h := (mem_invariants _ _).mp (b.hodgeDiamond_mem_invariants (normOneTorusAction P) 1) (-1)
  have := HasUniqueDiv.of_module_rat (ℚ ⊗[ℤ] ℤ)
  simpa [dualGaloisRepresentation_normOneTorusAction_neg_one, neg_eq_self] using h

/-- For the norm-one torus of a quadratic extension, `π₁_Γ` is `ℤ/2` and `μ^♯` is the class of `μ`
modulo `2`. In particular the integral invariant of `μ = 1` is not zero. -/
theorem exists_coinvariants_normOneTorusAction_equiv :
    ∃ e : Coinvariants (P.fundamentalGroupRepresentation (normOneTorusAction P)) ≃ₗ[ℤ] ZMod 2,
      (∀ x : ℤ, e (P.hodgeSharp (normOneTorusAction P) x) = x) ∧
        P.hodgeSharp (normOneTorusAction P) 1 ≠ 0 := by
  let f : ℤ →ₗ[ℤ] ZMod 2 := (Int.castAddHom (ZMod 2)).toIntLinearMap
  have hker : LinearMap.ker (P.hodgeSharp (normOneTorusAction P)) = LinearMap.ker f := by
    have h := dualGaloisRepresentation_normOneTorusAction_neg_one P
    have hP : P.corootSpan ℤ = ⊥ := by simp [corootSpan]
    rw [ker_hodgeSharp, hP, bot_sup_eq, coinvariantsKer_eq_span_two_smul_top (fun u ↦ ?_) h]
    · ext x
      rw [smul_eq_mul, Ideal.mul_top, ← Nat.cast_two, ← ZMod.ker_intCastRingHom, RingHom.mem_ker,
        LinearMap.mem_ker]
      simp [f]
    · rcases Int.units_eq_one_or u with rfl | rfl
      · exact .inl (map_one _)
      · exact .inr h
  have he := LinearMap.equivOfSurjectiveOfKerEq_apply (P.hodgeSharp (normOneTorusAction P)) f
    (P.hodgeSharp_surjective _) (by simpa [f] using ZMod.intCast_surjective) hker
  refine ⟨_, fun x ↦ (he x).trans (by simp [f]), fun h ↦ ?_⟩
  have h1 := he 1
  rw [h, map_zero] at h1
  simp [f] at h1

end NormOneTorus

end TauCeti.Examples.HodgeInvariants
