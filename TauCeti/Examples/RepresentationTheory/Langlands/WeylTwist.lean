/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Parity
public import TauCeti.RepresentationTheory.Langlands.WeylTwist

/-!
# Checks for the twisted Weyl action

For `GL₂` let `X₁`, `X₂` be the classes of the cocharacters `(1, 0)`, `(0, 1)`. The twisted action
of the reflection is `X₁ ↦ q⁻¹ X₂`, `X₂ ↦ q X₁`. So `q X₁ + X₂`, the unnormalized Satake transform
of the double coset of `diag(ϖ, 1)`, is invariant. For `q² ≠ 1` it is not invariant under the
opposite twist, that of `q⁻¹`.
-/

public section

open RootPairing TauCeti TauCeti.GeneralLinear

namespace TauCeti.Examples.WeylTwist

variable {k : Type*}

/-- The class `X₁` of the cocharacter `t ↦ diag(t, 1)` of `GL₂`. -/
@[expose] def x₁ : Multiplicative (ULift.{0} (Fin 2) → ℤ) := .ofAdd (Pi.single ⟨0⟩ 1)

/-- The class `X₂` of the cocharacter `t ↦ diag(1, t)` of `GL₂`. -/
@[expose] def x₂ : Multiplicative (ULift.{0} (Fin 2) → ℤ) := .ofAdd (Pi.single ⟨1⟩ 1)

theorem x₁_ne_x₂ : x₁ ≠ x₂ := fun h ↦ by
  simpa [x₁, x₂] using congrFun (Multiplicative.ofAdd.injective h) ⟨0⟩

/-- The reflection of `GL₂`. -/
noncomputable abbrev s : (diagonalRootDatum.{0} 2).weylGroup :=
  weylGroup.ofIdx _ (diagonalSimpleRootIndex 1 0)

theorem weylCoweightAction_s_x₁ : (diagonalRootDatum.{0} 2).weylCoweightAction s x₁ = x₂ := by
  rw [weylCoweightAction_ofIdx, x₂]
  congr 1
  ext a
  rw [diagonalRootDatum_coreflection_apply]
  obtain ⟨a⟩ := a
  fin_cases a <;> simp [x₁]

theorem weylCoweightAction_s_x₂ : (diagonalRootDatum.{0} 2).weylCoweightAction s x₂ = x₁ := by
  rw [weylCoweightAction_ofIdx, x₁]
  congr 1
  ext a
  rw [diagonalRootDatum_coreflection_apply]
  obtain ⟨a⟩ := a
  fin_cases a <;> simp [x₂]

theorem weylTwist_s_x₁ [CommMonoid k] (q : kˣ) :
    (diagonalRootDatum.{0} 2).weylTwist (diagonalRootBase 1) q s x₁ = q⁻¹ := by
  rw [weylTwist_ofIdx _ _ _ (by simp), cocharacterHom_apply]
  simp [x₁, SplitTorus.dotPairing_apply, Finsupp.sum_fintype, Pi.single_apply]

theorem weylTwist_s_x₂ [CommMonoid k] (q : kˣ) :
    (diagonalRootDatum.{0} 2).weylTwist (diagonalRootBase 1) q s x₂ = q := by
  rw [weylTwist_ofIdx _ _ _ (by simp), cocharacterHom_apply]
  simp [x₂, SplitTorus.dotPairing_apply, Finsupp.sum_fintype, Pi.single_apply]

variable [CommSemiring k] (q : kˣ)

/-- The twisted action of the reflection is `X₁ ↦ q⁻¹ X₂`. -/
theorem action_x₁ (r : k) :
    ((diagonalRootDatum.{0} 2).weylTwist (diagonalRootBase 1) q).monoidAlgebraAction s
      (.single x₁ r) = .single x₂ (↑q⁻¹ * r) := by
  rw [CrossedCocycle.monoidAlgebraAction_single, weylCoweightAction_s_x₁, weylTwist_s_x₂]

/-- The twisted action of the reflection is `X₂ ↦ q X₁`. -/
theorem action_x₂ (r : k) :
    ((diagonalRootDatum.{0} 2).weylTwist (diagonalRootBase 1) q).monoidAlgebraAction s
      (.single x₂ r) = .single x₁ (q * r) := by
  rw [CrossedCocycle.monoidAlgebraAction_single, weylCoweightAction_s_x₂, weylTwist_s_x₁, inv_inv]

/-- **The function `q X₁ + X₂` is invariant** under the twisted Weyl action of `GL₂`. -/
theorem mem_invariants : .single x₁ (q : k) + .single x₂ 1 ∈
    ((diagonalRootDatum.{0} 2).weylTwist (diagonalRootBase 1) q).monoidAlgebraInvariants := by
  refine (mem_monoidAlgebraInvariants_weylTwist_iff_ofIdx _ _ _).mpr fun i hi ↦ ?_
  obtain ⟨i, rfl⟩ := (mem_diagonalRootBase_support 1 i).mp hi
  rw [Subsingleton.elim i 0, map_add, action_x₁, action_x₂, Units.inv_mul, mul_one, add_comm]

/-- **The function `q X₁ + X₂` is not invariant under the opposite twist**, that of `q⁻¹`, unless
`q² = 1`. -/
theorem notMem_invariants (hq : q ^ 2 ≠ 1) : .single x₁ (q : k) + .single x₂ 1 ∉
    ((diagonalRootDatum.{0} 2).weylTwist (diagonalRootBase 1) q⁻¹).monoidAlgebraInvariants := by
  intro h
  have h := congr(($(CrossedCocycle.mem_monoidAlgebraInvariants.mp h s)).coeff x₂)
  rw [map_add, action_x₁, action_x₂, inv_inv] at h
  refine hq (Units.ext ?_)
  simpa [x₁_ne_x₂, x₁_ne_x₂.symm, sq] using h

end TauCeti.Examples.WeylTwist
