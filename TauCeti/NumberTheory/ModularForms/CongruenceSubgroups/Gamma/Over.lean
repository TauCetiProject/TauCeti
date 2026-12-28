/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Diagonal.Basic
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# The principal congruence subgroup of `SL₂` over a commutative ring

For a commutative ring `R` and a natural number `N`, let `Γ_N(R)` be the kernel of
`SL₂(R) → SL₂(R/N)` (`TauCeti.GammaOver`), so that `Γ_N(ℤ) = Γ(N)`. The map `ℤ → R` induces a
homomorphism `Γ(N) → Γ_N(R)`, which is injective when `R` has characteristic zero. As `Γ_N(R)` is
the kernel of a reduction map, conjugation by the matrix `diag(1, u)`, for a unit `u` of `R`,
preserves it.

## Main definitions

* `TauCeti.GammaOver N R`: the principal congruence subgroup `Γ_N(R)` of `SL₂(R)`.
* `TauCeti.GammaOver.ofGamma`: the homomorphism `Γ(N) → Γ_N(R)`.
* `TauCeti.GammaOver.conjDiagonal`: conjugation by `diag(1, u)` on `Γ_N(R)`.

## Main results

* `TauCeti.mem_gammaOver_iff`: `Γ_N(R)` consists of the matrices congruent to the identity
  modulo `N`.
* `TauCeti.gammaOver_int`: `Γ_N(ℤ) = Γ(N)`.
* `TauCeti.finiteIndex_gammaOver`: `Γ_N(R)` has finite index in `SL₂(R)` if `R` has finite
  quotients and `N ≠ 0` in `R`.
* `TauCeti.GammaOver.ofGamma_injective`: `Γ(N) → Γ_N(R)` is injective in characteristic zero.
* `TauCeti.GammaOver.map_intCastRingHom_mem_gammaOver`,
  `TauCeti.GammaOver.conjDiagonal_mem_gammaOver_iff`: the inclusion of `SL₂(ℤ)` and conjugation by
  `diag(1, u)` respect the congruence levels.
-/

public section

open Matrix CongruenceSubgroup
open scoped MatrixGroups

namespace TauCeti

variable (N : ℕ) (R : Type*) [CommRing R]

/-- The **principal congruence subgroup** `Γ_N(R)` of level `N` in `SL₂(R)`: the kernel of
reduction modulo `N`. -/
def GammaOver : Subgroup SL(2, R) :=
  (SpecialLinearGroup.map (Ideal.Quotient.mk (Ideal.span {(N : R)}))).ker

variable {N R}

/-- `Γ_N(R)` is the kernel of reduction modulo `N`. -/
theorem gammaOver_eq_ker : GammaOver N R =
    (SpecialLinearGroup.map (Ideal.Quotient.mk (Ideal.span {(N : R)}))).ker :=
  (rfl)

/-- A matrix lies in `Γ_N(R)` exactly when it is congruent to the identity modulo `N`. -/
theorem mem_gammaOver_iff {g : SL(2, R)} :
    g ∈ GammaOver N R ↔ ∀ i j, (N : R) ∣ g i j - (1 : Matrix (Fin 2) (Fin 2) R) i j := by
  rw [GammaOver, SpecialLinearGroup.mem_ker_map_quotientMk_iff]
  simp_rw [Ideal.mem_span_singleton]

/-- `Γ_N(ℤ)` is `Γ(N)`. -/
theorem gammaOver_int : GammaOver N ℤ = Gamma N := by
  ext g
  simp [mem_gammaOver_iff, Fin.forall_fin_two, ← ZMod.intCast_zmod_eq_zero_iff_dvd, sub_eq_zero,
    and_assoc]

/-- If `N` is not zero in `R` and `R` has finite quotients, then `Γ_N(R)` has finite index in
`SL₂(R)`. -/
theorem finiteIndex_gammaOver [Ring.HasFiniteQuotients R] (hN : (N : R) ≠ 0) :
    (GammaOver N R).FiniteIndex := by
  have := Ring.HasFiniteQuotients.finiteQuotient (I := Ideal.span {(N : R)}) (by simpa using hN)
  exact Subgroup.finiteIndex_ker _

/-- The map `SL₂(ℤ) → SL₂(R)` carries `Γ(N)` into `Γ_N(R)`. -/
theorem GammaOver.map_intCastRingHom_mem_gammaOver {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma N) :
    SpecialLinearGroup.map (Int.castRingHom R) γ ∈ GammaOver N R := by
  refine mem_gammaOver_iff.2 fun i j => ?_
  rw [← gammaOver_int] at hγ
  have h := Int.cast_dvd_cast (α := R) _ _ (mem_gammaOver_iff.1 hγ i j)
  simpa [Matrix.one_apply, apply_ite (Int.cast : ℤ → R)] using h

variable (N R) in
/-- The homomorphism `Γ(N) → Γ_N(R)` induced by `ℤ → R`. -/
def GammaOver.ofGamma : Gamma N →* GammaOver N R :=
  ((SpecialLinearGroup.map (Int.castRingHom R)).comp (Gamma N).subtype).codRestrict _ fun γ =>
    map_intCastRingHom_mem_gammaOver γ.property

@[simp]
theorem GammaOver.coe_ofGamma (γ : Gamma N) :
    (ofGamma N R γ : SL(2, R)) = SpecialLinearGroup.map (Int.castRingHom R) (γ : SL(2, ℤ)) :=
  (rfl)

/-- Over a ring of characteristic zero, `Γ(N) → Γ_N(R)` is injective. -/
theorem GammaOver.ofGamma_injective [CharZero R] : Function.Injective (ofGamma N R) :=
  fun γ γ' h => Subtype.ext <| SpecialLinearGroup.ext _ _ fun i j => by
    simpa using congrArg (fun g : GammaOver N R => (g : SL(2, R)) i j) h

/-- Conjugation by `diag(1, u)`, for a unit `u` of `R`, preserves the congruence levels. -/
@[simp]
theorem GammaOver.conjDiagonal_mem_gammaOver_iff (u : Rˣ) {g : SL(2, R)} :
    SpecialLinearGroup.conjDiagonal u g ∈ GammaOver N R ↔ g ∈ GammaOver N R := by
  have key (v : Rˣ) {g : SL(2, R)} (hg : g ∈ GammaOver N R) :
      SpecialLinearGroup.conjDiagonal v g ∈ GammaOver N R := by
    rw [gammaOver_eq_ker, MonoidHom.mem_ker] at hg ⊢
    rw [SpecialLinearGroup.map_conjDiagonal, hg, map_one]
  exact ⟨fun h => by simpa using key u⁻¹ h, key u⟩

/-- Conjugation `g ↦ diag(1, u) g diag(1, u)⁻¹` by a unit `u` of `R`, as an endomorphism of
`Γ_N(R)`. -/
def GammaOver.conjDiagonal (u : Rˣ) : GammaOver N R →* GammaOver N R :=
  ((SpecialLinearGroup.conjDiagonal u).comp (GammaOver N R).subtype).codRestrict _ fun g =>
    (conjDiagonal_mem_gammaOver_iff u).2 g.property

@[simp]
theorem GammaOver.coe_conjDiagonal (u : Rˣ) (g : GammaOver N R) :
    (conjDiagonal u g : SL(2, R)) = SpecialLinearGroup.conjDiagonal u g :=
  (rfl)

@[simp]
theorem GammaOver.conjDiagonal_conjDiagonal_inv (u : Rˣ) (g : GammaOver N R) :
    conjDiagonal u (conjDiagonal u⁻¹ g) = g :=
  Subtype.ext (SpecialLinearGroup.conjDiagonal_conjDiagonal_inv u _)

@[simp]
theorem GammaOver.conjDiagonal_inv_conjDiagonal (u : Rˣ) (g : GammaOver N R) :
    conjDiagonal u⁻¹ (conjDiagonal u g) = g :=
  Subtype.ext (SpecialLinearGroup.conjDiagonal_inv_conjDiagonal u _)

end TauCeti
