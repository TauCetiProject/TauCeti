/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.LinearAlgebra.RootSystem.HodgeInvariants
public import TauCeti.LinearAlgebra.RootSystem.NewtonOrbit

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

/-- For a split group, every rational cocharacter has a Newton orbit. -/
noncomputable abbrev glTwoNewtonOrbit (x : ℚ ⊗[ℤ] (ULift.{0} (Fin 2) → ℤ)) :
    RootPairing.NewtonOrbit (1 : Γ →* (diagonalRootDatum.{0} 2).Aut) :=
  .ofCocharacter x fun σ ↦ ⟨1, by
    rw [Representation.baseChange_apply, isTrivial_def]
    simp⟩

/-- The slopes `(1/2, 1/2)`, as a rational cocharacter of the diagonal torus of `GL₂`. -/
noncomputable abbrev halfHalf : ℚ ⊗[ℤ] (ULift.{0} (Fin 2) → ℤ) := (1 / 2 : ℚ) ⊗ₜ 1

/-- The slopes `(1, 0)`, as a rational cocharacter of the diagonal torus of `GL₂`. -/
noncomputable abbrev oneZero : ℚ ⊗[ℤ] (ULift.{0} (Fin 2) → ℤ) :=
  1 ⊗ₜ HodgeInvariants.glTwoCocharacter

/-- `(1/2, 1/2)` is dominant. -/
theorem halfHalf_mem_dominantChamber : halfHalf ∈ dominantChamber
    ((diagonalRootDatum.{0} 2).flip.baseChange ℚ) ((diagonalRootBase.{0} 1).flip.baseChange ℚ) := by
  refine (tmul_mem_dominantChamber_baseChange_iff _ _ (by norm_num) _).mpr ?_
  refine (mem_dominantChamber _ _ _).mpr fun p hp ↦ ?_
  rw [Base.flip_support, mem_diagonalRootBase_support] at hp
  obtain ⟨i, rfl⟩ := hp
  simp only [coroot', flip_toLinearMap, LinearMap.flip_flip, flip_coroot]
  rw [← root', diagonalRootDatum_root'_apply]
  simp

/-- `(1, 0)` is dominant. -/
theorem oneZero_mem_dominantChamber : oneZero ∈ dominantChamber
    ((diagonalRootDatum.{0} 2).flip.baseChange ℚ) ((diagonalRootBase.{0} 1).flip.baseChange ℚ) :=
  (tmul_mem_dominantChamber_baseChange_iff _ _ one_pos _).mpr
    HodgeInvariants.glTwoCocharacter_mem_dominantChamber

/-- The dominant representative of the orbit of a dominant cocharacter is that cocharacter. -/
theorem dominant_glTwoNewtonOrbit {x : ℚ ⊗[ℤ] (ULift.{0} (Fin 2) → ℤ)}
    (hx : x ∈ dominantChamber ((diagonalRootDatum.{0} 2).flip.baseChange ℚ)
      ((diagonalRootBase.{0} 1).flip.baseChange ℚ)) :
    (glTwoNewtonOrbit x : RootPairing.NewtonOrbit (1 : Γ →* _)).dominant (diagonalRootBase.{0} 1) =
      x :=
  (NewtonOrbit.dominant_ofCocharacter _ _).trans (dominantRepresentative_eq_self_iff.mpr hx)

/-- The only simple root of `GL₂` is `e₀ - e₁`. -/
theorem support_diagonalRootBase_one :
    (diagonalRootBase.{0} 1).support = {diagonalSimpleRootIndex 1 0} := by
  ext p
  rw [mem_diagonalRootBase_support, Finset.mem_singleton]
  exact ⟨fun ⟨i, hi⟩ ↦ by rw [← hi, Subsingleton.elim i 0], fun hp ↦ ⟨0, hp.symm⟩⟩

/-- `(1, 0) = (1/2) • (2, 0)`. -/
theorem oneZero_eq : oneZero = (1 / 2 : ℚ) ⊗ₜ ((2 : ℤ) • HodgeInvariants.glTwoCocharacter) := by
  rw [← smul_tmul]
  norm_num

/-- **`(1/2, 1/2) ≤ (1, 0)`**: the difference is half the simple coroot `(1, -1)`. -/
theorem glTwoNewtonOrbit_halfHalf_le :
    (glTwoNewtonOrbit halfHalf : RootPairing.NewtonOrbit (1 : Γ →* _)) ≤
      glTwoNewtonOrbit oneZero := by
  refine (NewtonOrbit.le_iff_exists_nonneg (diagonalRootBase.{0} 1)).mpr
    ⟨fun _ ↦ 1 / 2, fun _ _ ↦ by norm_num, ?_⟩
  rw [dominant_glTwoNewtonOrbit halfHalf_mem_dominantChamber,
    dominant_glTwoNewtonOrbit oneZero_mem_dominantChamber, support_diagonalRootBase_one,
    Finset.sum_singleton, oneZero_eq, ← tmul_sub]
  refine congrArg _ (funext fun ⟨j⟩ ↦ ?_)
  refine .trans ?_ (diagonalRootDatum_coroot_diagonalSimpleRootIndex_apply 1 0 j).symm
  fin_cases j <;> simp [HodgeInvariants.glTwoCocharacter]

/-- The comparison is strict: `(1/2, 1/2)` and `(1, 0)` are different dominant cocharacters. -/
example : (glTwoNewtonOrbit halfHalf : RootPairing.NewtonOrbit (1 : Γ →* _)) <
    glTwoNewtonOrbit oneZero := by
  refine lt_of_le_of_ne glTwoNewtonOrbit_halfHalf_le fun h ↦ ?_
  have h' := congr(NewtonOrbit.dominant (diagonalRootBase.{0} 1) $h)
  rw [dominant_glTwoNewtonOrbit halfHalf_mem_dominantChamber,
    dominant_glTwoNewtonOrbit oneZero_mem_dominantChamber] at h'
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
example {P : RootPairing ι ℤ ℤ ℤ} (h₀ h₁) :
    let ν₀ : RootPairing.NewtonOrbit (1 : Γ →* P.Aut) := .ofCocharacter 0 h₀
    let ν₁ : RootPairing.NewtonOrbit (1 : Γ →* P.Aut) := .ofCocharacter (1 ⊗ₜ 1) h₁
    ¬ ν₀ ≤ ν₁ ∧ ¬ ν₁ ≤ ν₀ := by
  have hne : (1 : ℚ) ⊗ₜ[ℤ] (1 : ℤ) ≠ 0 := fun h ↦ by
    simpa using congr(TensorProduct.rid ℤ ℚ $h)
  simp only [NewtonOrbit.ofCocharacter_le_iff_eq_of_isEmpty]
  exact ⟨hne.symm, hne⟩

end Torus

end TauCeti.Examples.NewtonOrbit
