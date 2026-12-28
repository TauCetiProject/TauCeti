/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.LinearAlgebra.RootSystem.HodgeInvariants
public import TauCeti.LinearAlgebra.RootSystem.NewtonOrbit
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.RationalWeylGroup

/-!
# Checks for the dominance order on Newton orbits

* For the split group `GL₂`, the Newton orbit of slopes `(1/2, 1/2)` lies strictly below that of
  slopes `(1, 0)`, and both have total slope `1`.
* For a torus, dominance is equality.
* For `𝔾ₘ`, the slopes `0` and `1` are incomparable, although `0 ≤ 1` as rational numbers.
-/

public section

open RootPairing Representation TauCeti TauCeti.GeneralLinear TensorProduct

namespace TauCeti.Examples.NewtonOrbit

section GL2

variable {Γ : Type*} [Monoid Γ]

/-- The slopes `(1/2, 1/2)`, as a rational cocharacter of the diagonal torus of `GL₂`. -/
noncomputable abbrev halfHalf : ℚ ⊗[ℤ] (ULift.{0} (Fin 2) → ℤ) := (1 / 2 : ℚ) ⊗ₜ 1

/-- The slopes `(1, 0)`, as a rational cocharacter of the diagonal torus of `GL₂`. -/
noncomputable abbrev oneZero : ℚ ⊗[ℤ] (ULift.{0} (Fin 2) → ℤ) :=
  1 ⊗ₜ HodgeInvariants.glTwoCocharacter

/-- `(1/2, 1/2)` is dominant. -/
theorem halfHalf_mem_dominantChamber : halfHalf ∈ dominantChamber
    ((diagonalRootDatum.{0} 2).flip.baseChange ℚ) ((diagonalRootBase.{0} 1).flip.baseChange ℚ) :=
  (tmul_mem_dominantChamber_baseChange_iff _ _ (by norm_num) _).mpr <|
    mem_dominantChamber_of_forall_coroot'_eq_zero _ _ fun i _ ↦
      mem_corootKer.mp (mem_corootKer_flip_diagonalRootDatum_iff.mpr fun _ _ ↦ rfl) i

/-- `(1, 0)` is dominant. -/
theorem oneZero_mem_dominantChamber : oneZero ∈ dominantChamber
    ((diagonalRootDatum.{0} 2).flip.baseChange ℚ) ((diagonalRootBase.{0} 1).flip.baseChange ℚ) :=
  (tmul_mem_dominantChamber_baseChange_iff _ _ one_pos _).mpr
    HodgeInvariants.glTwoCocharacter_mem_dominantChamber

/-- `(1, 0) = (1/2) • (2, 0)`. -/
theorem oneZero_eq : oneZero = (1 / 2 : ℚ) ⊗ₜ ((2 : ℤ) • HodgeInvariants.glTwoCocharacter) := by
  rw [← smul_tmul]
  norm_num

/-- **`(1/2, 1/2) ≤ (1, 0)`**: the difference is half the simple coroot `(1, -1)`. -/
theorem ofTrivialAction_halfHalf_le :
    (.ofTrivialAction halfHalf : RootPairing.NewtonOrbit (1 : Γ →* (diagonalRootDatum.{0} 2).Aut)) ≤
      .ofTrivialAction oneZero := by
  refine (NewtonOrbit.le_iff_exists_nonneg (diagonalRootBase.{0} 1)).mpr
    ⟨fun _ ↦ 1 / 2, fun _ _ ↦ by norm_num, ?_⟩
  have hsupp : (diagonalRootBase.{0} 1).support = {diagonalSimpleRootIndex 1 0} := by
    simpa only [rationalRootBase, Base.support_baseChange] using support_rationalRootBase_one.{0}
  rw [NewtonOrbit.ofTrivialAction_eq_ofCocharacter, NewtonOrbit.ofTrivialAction_eq_ofCocharacter,
    NewtonOrbit.dominant_ofCocharacter_eq_self _ _ halfHalf_mem_dominantChamber,
    NewtonOrbit.dominant_ofCocharacter_eq_self _ _ oneZero_mem_dominantChamber, hsupp,
    Finset.sum_singleton, oneZero_eq, ← tmul_sub]
  refine congrArg _ (funext fun ⟨j⟩ ↦ ?_)
  refine .trans ?_ (diagonalRootDatum_coroot_diagonalSimpleRootIndex_apply 1 0 j).symm
  fin_cases j <;> simp [HodgeInvariants.glTwoCocharacter]

/-- The comparison is strict: `(1/2, 1/2)` and `(1, 0)` are different dominant cocharacters. -/
example :
    (.ofTrivialAction halfHalf : RootPairing.NewtonOrbit (1 : Γ →* (diagonalRootDatum.{0} 2).Aut)) <
      .ofTrivialAction oneZero := by
  refine lt_of_le_of_ne ofTrivialAction_halfHalf_le fun h ↦ ?_
  have h' := congr(NewtonOrbit.dominant (diagonalRootBase.{0} 1) $h)
  rw [NewtonOrbit.ofTrivialAction_eq_ofCocharacter, NewtonOrbit.ofTrivialAction_eq_ofCocharacter,
    NewtonOrbit.dominant_ofCocharacter_eq_self _ _ halfHalf_mem_dominantChamber,
    NewtonOrbit.dominant_ofCocharacter_eq_self _ _ oneZero_mem_dominantChamber] at h'
  have h₁ := congr(TensorProduct.rid ℤ ℚ ((LinearMap.proj (R := ℤ) (φ := fun _ ↦ ℤ)
    (⟨1⟩ : ULift.{0} (Fin 2))).baseChange ℚ $h'))
  simp [HodgeInvariants.glTwoCocharacter] at h₁

/-- The total slope of a rational cocharacter of the diagonal torus of `GL₂`. -/
noncomputable abbrev totalSlope : ℚ ⊗[ℤ] (ULift.{0} (Fin 2) → ℤ) →ₗ[ℚ] ℚ ⊗[ℤ] ℤ :=
  (LinearMap.proj ⟨0⟩ + LinearMap.proj ⟨1⟩ : (ULift.{0} (Fin 2) → ℤ) →ₗ[ℤ] ℤ).baseChange ℚ

/-- Both `(1/2, 1/2)` and `(1, 0)` have total slope `1`. -/
example : totalSlope halfHalf = 1 ⊗ₜ 1 ∧ totalSlope oneZero = 1 ⊗ₜ 1 := by
  refine ⟨(TensorProduct.rid ℤ ℚ).injective ?_, (TensorProduct.rid ℤ ℚ).injective ?_⟩ <;>
    norm_num [HodgeInvariants.glTwoCocharacter]

end GL2

section Torus

variable {ι M N Γ : Type*} [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ M] [Module.Finite ℤ M]
  [Monoid Γ] {P : RootPairing ι ℤ M N} {μ : Γ →* P.Aut} [IsEmpty ι]

/-- For a torus, dominance is equality. -/
example (ν ν' : RootPairing.NewtonOrbit μ) : ν ≤ ν' ↔ ν = ν' :=
  NewtonOrbit.le_iff_eq_of_isEmpty

/-- The slopes `0` and `1` of the split torus `𝔾ₘ` are incomparable. -/
example {P : RootPairing ι ℤ ℤ ℤ} :
    let ν₀ : RootPairing.NewtonOrbit (1 : Γ →* P.Aut) := .ofTrivialAction 0
    let ν₁ : RootPairing.NewtonOrbit (1 : Γ →* P.Aut) := .ofTrivialAction (1 ⊗ₜ 1)
    ¬ ν₀ ≤ ν₁ ∧ ¬ ν₁ ≤ ν₀ := by
  have hne : (1 : ℚ) ⊗ₜ[ℤ] (1 : ℤ) ≠ 0 := fun h ↦ by
    simpa using congr(TensorProduct.rid ℤ ℚ $h)
  simp only [NewtonOrbit.ofTrivialAction_eq_ofCocharacter,
    NewtonOrbit.ofCocharacter_le_iff_eq_of_isEmpty]
  exact ⟨hne.symm, hne⟩

end Torus

end TauCeti.Examples.NewtonOrbit
