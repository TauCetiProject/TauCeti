/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Base
public import TauCeti.LinearAlgebra.RootSystem.HodgeInvariants
import TauCeti.LinearAlgebra.RootSystem.Neg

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
  [P.flip.IsReduced] (b : P.Base) (μ : Γ →* P.Aut) [IsSmooth (dualGaloisRepresentation μ)]

example : hodgeSharp μ 0 = 0 ∧ hodgeDiamond b μ 0 = 0 := by simp

end Zero

namespace TauCeti.Examples.HodgeInvariants

/-- A surjection from cocharacters with the same kernel as `x ↦ x^♯` computes the coinvariants of
the algebraic fundamental group. -/
private theorem exists_linearEquiv_hodgeSharp_eq {ι M N Γ A : Type*} [AddCommGroup M]
    [AddCommGroup N] [AddCommGroup A] {P : RootPairing ι ℤ M N} [Monoid Γ] {μ : Γ →* P.Aut}
    (f : N →ₗ[ℤ] A) (hf : Function.Surjective f)
    (hker : LinearMap.ker (hodgeSharp μ) = LinearMap.ker f) :
    ∃ e : Coinvariants (fundamentalGroupRepresentation μ) ≃ₗ[ℤ] A,
      ∀ x, e (hodgeSharp μ x) = f x := by
  refine ⟨((hodgeSharp μ).quotKerEquivOfSurjective (hodgeSharp_surjective μ)).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ hker ≪≫ₗ f.quotKerEquivOfSurjective hf, fun x ↦ ?_⟩
  have hx : ((hodgeSharp μ).quotKerEquivOfSurjective (hodgeSharp_surjective μ)).symm
      (hodgeSharp μ x) = Submodule.Quotient.mk x := by
    rw [LinearEquiv.symm_apply_eq, LinearMap.quotKerEquivOfSurjective_apply_mk]
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, hx, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]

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

instance : (diagonalRootDatum.{0} 2).flip.IsReduced := flip_isReduced _

/-- For split `GL₂`, `(1, 0)^◇ = (1, 0)`. -/
example {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [SeparatelyContinuousMul Γ] [CompactSpace Γ] :
    hodgeDiamond (diagonalRootBase.{0} 1) (1 : Γ →* (diagonalRootDatum.{0} 2).Aut)
      glTwoCocharacter = 1 ⊗ₜ glTwoCocharacter := by
  rw [hodgeDiamond_one, dominantRepresentative_eq_self_iff.mpr glTwoCocharacter_mem_dominantChamber]

/-- For split `GL₂`, `π₁(GL₂)_Γ` is `ℤ` with `(a, b)^♯ = a + b`; in particular
`(1, 0)^♯ = 1`. -/
example {Γ : Type*} [Monoid Γ] :
    ∃ e : Coinvariants (fundamentalGroupRepresentation
        (1 : Γ →* (diagonalRootDatum.{0} 2).Aut)) ≃ₗ[ℤ] ℤ,
      (∀ x, e (hodgeSharp 1 x) = x ⟨0⟩ + x ⟨1⟩) ∧ e (hodgeSharp 1 glTwoCocharacter) = 1 := by
  obtain ⟨e, he⟩ := exists_linearEquiv_hodgeSharp_eq (μ := (1 : Γ →* (diagonalRootDatum.{0} 2).Aut))
    (LinearMap.proj ⟨0⟩ + LinearMap.proj ⟨1⟩) (fun n ↦ ⟨fun a ↦ ![n, 0] a.down, by simp⟩) <| by
      rw [ker_hodgeSharp]
      refine le_antisymm (sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_))
        fun x hx ↦ Submodule.mem_sup_left ?_
      · rintro _ ⟨p, rfl⟩
        obtain ⟨⟨⟨i⟩, ⟨j⟩⟩, hij⟩ := p
        fin_cases i <;> fin_cases j <;> simp_all [diagonalRootDatum_coroot, diagonalCoroot_apply]
      · rintro _ ⟨⟨σ, y⟩, rfl⟩
        simp
      · -- A cocharacter `(a, -a)` is `a` times the simple coroot `(1, -1)`.
        have h : x = x ⟨0⟩ • (diagonalRootDatum.{0} 2).coroot (diagonalSimpleRootIndex 1 0) := by
          have hx' : x ⟨0⟩ + x ⟨1⟩ = 0 := by simpa using hx
          ext ⟨k⟩
          rw [Pi.smul_apply, diagonalRootDatum_coroot_diagonalSimpleRootIndex_apply]
          fin_cases k
          · simp
          · simp; omega
        rw [h]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  exact ⟨e, fun x ↦ by simp [he], by simp [he, glTwoCocharacter]⟩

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
    dualGaloisRepresentation (normOneTorusAction P) (-1) = -LinearMap.id := by
  ext
  simp [normOneTorusAction]

variable [IsEmpty ι]

/-- For the norm-one torus of a quadratic extension, the rational invariant of `μ = 1` is `0`. -/
example (b : P.Base) [P.flip.IsReduced] : hodgeDiamond b (normOneTorusAction P) 1 = 0 := by
  have h := hodgeDiamond_mem_invariants b (normOneTorusAction P) 1 (-1)
  rw [baseChange_apply, dualGaloisRepresentation_normOneTorusAction_neg_one,
    LinearMap.baseChange_neg, LinearMap.baseChange_id, LinearMap.neg_apply, LinearMap.id_apply,
    neg_eq_iff_add_eq_zero, ← two_smul ℚ, smul_eq_zero] at h
  exact h.resolve_left two_ne_zero

/-- For the norm-one torus of a quadratic extension, `π₁_Γ` is `ℤ/2` and `μ^♯` is the class of `μ`
modulo `2`. In particular the integral invariant of `μ = 1` is not zero. -/
example :
    ∃ e : Coinvariants (fundamentalGroupRepresentation (normOneTorusAction P)) ≃ₗ[ℤ] ZMod 2,
      (∀ x : ℤ, e (hodgeSharp (normOneTorusAction P) x) = x) ∧
        hodgeSharp (normOneTorusAction P) 1 ≠ 0 := by
  obtain ⟨e, he⟩ := exists_linearEquiv_hodgeSharp_eq (μ := normOneTorusAction P)
    (Int.castAddHom (ZMod 2)).toIntLinearMap ZMod.intCast_surjective <| by
      rw [ker_hodgeSharp]
      refine le_antisymm (sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_))
        fun x hx ↦ Submodule.mem_sup_right ?_
      · rintro _ ⟨i, rfl⟩
        exact isEmptyElim i
      · rintro _ ⟨⟨σ, y⟩, rfl⟩
        rcases Int.units_eq_one_or σ with rfl | rfl
        · simp
        · simp [dualGaloisRepresentation_normOneTorusAction_neg_one, CharTwo.neg_eq]
      · obtain ⟨k, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x 2).mp hx
        have h := Coinvariants.sub_mem_ker (ρ := dualGaloisRepresentation (normOneTorusAction P))
          (-1) (-k)
        rw [dualGaloisRepresentation_normOneTorusAction_neg_one] at h
        simpa [two_mul] using h
  refine ⟨e, fun x ↦ by simp [he], fun h ↦ ?_⟩
  have h1 := he 1
  rw [h, map_zero] at h1
  simp at h1

end NormOneTorus

end TauCeti.Examples.HodgeInvariants
