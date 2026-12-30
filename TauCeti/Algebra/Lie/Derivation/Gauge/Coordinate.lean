/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Derivation.Gauge.Pullback
public import TauCeti.RingTheory.LaurentSeries.Substitution.Form

/-!
# Changes of coordinate for connections on the punctured disc

Let `𝔤` be a Lie algebra over a commutative ring `K` which is the direct sum of the eigenspaces
`𝔤_j` of `ad ρ` at the integers `j`, for an element `ρ` of `𝔤`. Let `R` be a commutative
`K`-algebra such that `R⸨X⸩` is flat over `K`, which is automatic if `K` is a field. A formal
coordinate `φ` over `R` pulls back a connection `d/dX + A` on the punctured disc over `R`, with
`A ∈ R⸨X⸩ ⊗ 𝔤`. Rescaled by the grading, the pullback is `d/dX + A^φ`, where

`A^φ = φ' (φ')^ρ (A(φ)) - (φ'' / φ') ρ`.

This is `TauCeti.connectionPullback` for the substitution of `φ`. Its linear part is `φ' T_φ`, where
`T_φ` is the automorphism `f ⊗ x ↦ f(φ) (φ')^j ⊗ x`, for `x ∈ 𝔤_j`, of the Lie algebra `R⸨X⸩ ⊗ 𝔤`.
This file records both as actions of the group of formal coordinates. Like the pullbacks of
differential forms, they compose contravariantly: `A^(φ ∘ ψ) = (A^φ)^ψ`.

## Main definitions

* `TauCeti.gradedCoordChange hρ φ`: the Lie automorphism `T_φ` of `R⸨X⸩ ⊗ 𝔤`.
* `TauCeti.connectionCoordChange hρ φ`: the permutation `A ↦ A^φ` of `R⸨X⸩ ⊗ 𝔤`.

## Main results

* `TauCeti.gradedCoordChange_mul`, `TauCeti.connectionCoordChange_mul`: the composition laws.
* `TauCeti.map_connectionCoordChange`: naturality in `R`.
* `TauCeti.ofDerivation_gradedCoordChange_add_lie`: compatibility with covariant derivatives.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. **103** (2007),
  §4.2.3, equation (4.2-3).
-/

public section

noncomputable section

open HahnSeries LieAlgebra
open scoped LaurentSeries TensorProduct

-- The coefficientwise `K`-algebra structure on Laurent series, as in `CommAlgCat.laurentSeries`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti

variable {K 𝔤 R : Type*} [CommRing K] [LieRing 𝔤] [LieAlgebra K 𝔤] [CommRing R] [Algebra K R]
  [Module.Flat K R⸨X⸩] {ρ : 𝔤}
  (hρ : DirectSum.IsInternal fun j : ℤ ↦ (ad K 𝔤 ρ).eigenspace (j : K))

/-! ### The action on currents -/

omit [Module.Flat K R⸨X⸩] in
/-- The substitution of the coordinate `X` is the identity of `R⸨X⸩ ⊗ 𝔤`. -/
theorem map_substAlgEquivRestrictScalars_one (z : R⸨X⸩ ⊗[K] 𝔤) :
    ExtendScalars.map
      (LaurentSeries.substAlgEquivRestrictScalars K (1 : FormalCoordinate R)).toAlgHom
        LieHom.id z = z := by
  induction z with
  | add y z hy hz => rw [map_add, hy, hz]
  | tmul u x => simp

/-- The graded pullback along the substitution of `φ`, as a homomorphism. -/
private def gradedSubst (φ : FormalCoordinate R) : R⸨X⸩ ⊗[K] 𝔤 →ₗ⁅K⁆ R⸨X⸩ ⊗[K] 𝔤 :=
  gradedPullback hρ (LaurentSeries.substAlgEquivRestrictScalars K φ).toAlgHom φ.derivativeUnit

private theorem gradedSubst_one (z : R⸨X⸩ ⊗[K] 𝔤) :
    gradedSubst hρ (1 : FormalCoordinate R) z = z := by
  rw [gradedSubst, FormalCoordinate.derivativeUnit_one, gradedPullback_one_right,
    map_substAlgEquivRestrictScalars_one]

private theorem gradedSubst_mul (φ ψ : FormalCoordinate R) (z : R⸨X⸩ ⊗[K] 𝔤) :
    gradedSubst hρ (φ * ψ) z = gradedSubst hρ ψ (gradedSubst hρ φ z) := by
  simp only [gradedSubst, gradedPullback_gradedPullback,
    FormalCoordinate.derivativeUnit_mul, LaurentSeries.substAlgEquivRestrictScalars_comp]
  congr 2
  ext1
  simp

/-- **The graded action of a formal coordinate on currents**: the Lie automorphism `T_φ` of
`R⸨X⸩ ⊗ 𝔤` with `f ⊗ x ↦ f(φ) (φ')^j ⊗ x` for `x` in the `j`-eigenspace of `ad ρ`
(`TauCeti.gradedCoordChange_tmul_of_mem`). It is `TauCeti.gradedPullback` for the substitution of
`φ`, and its inverse is the action of the compositional inverse of `φ`. -/
def gradedCoordChange (φ : FormalCoordinate R) : R⸨X⸩ ⊗[K] 𝔤 ≃ₗ⁅K⁆ R⸨X⸩ ⊗[K] 𝔤 where
  __ := gradedSubst hρ φ
  invFun := gradedSubst hρ φ⁻¹
  left_inv z := (gradedSubst_mul hρ φ φ⁻¹ z).symm.trans (by rw [mul_inv_cancel, gradedSubst_one])
  right_inv z := (gradedSubst_mul hρ φ⁻¹ φ z).symm.trans (by rw [inv_mul_cancel, gradedSubst_one])

/-- The graded action of `φ` is the graded pullback along the substitution of `φ`. -/
theorem gradedCoordChange_apply (φ : FormalCoordinate R) (z : R⸨X⸩ ⊗[K] 𝔤) :
    gradedCoordChange hρ φ z =
      gradedPullback hρ (LaurentSeries.substAlgEquivRestrictScalars K φ).toAlgHom
        φ.derivativeUnit z :=
  (rfl)

/-- On `R⸨X⸩ ⊗ 𝔤_j` the graded action is the pullback of differentials of degree `j`. -/
theorem gradedCoordChange_tmul_of_mem (φ : FormalCoordinate R) {j : ℤ} {x : 𝔤}
    (hx : x ∈ (ad K 𝔤 ρ).eigenspace (j : K)) (u : R⸨X⸩) :
    gradedCoordChange hρ φ (u ⊗ₜ x) = LaurentSeries.substFormEquiv j φ u ⊗ₜ x := by
  rw [gradedCoordChange_apply, gradedPullback_tmul_of_mem hρ _ _ hx,
    LaurentSeries.substFormEquiv_apply, mul_comm]
  simp

@[simp]
theorem gradedCoordChange_one : gradedCoordChange hρ (1 : FormalCoordinate R) = .refl :=
  LieEquiv.ext <| gradedSubst_one hρ

/-- **The graded actions compose contravariantly**: `T_(φ ∘ ψ)` is `T_φ` followed by `T_ψ`. -/
@[simp]
theorem gradedCoordChange_mul (φ ψ : FormalCoordinate R) :
    gradedCoordChange (𝔤 := 𝔤) hρ (φ * ψ) =
      (gradedCoordChange hρ φ).trans (gradedCoordChange hρ ψ) :=
  LieEquiv.ext <| gradedSubst_mul hρ φ ψ

@[simp]
theorem gradedCoordChange_symm (φ : FormalCoordinate R) :
    (gradedCoordChange (𝔤 := 𝔤) hρ φ).symm = gradedCoordChange hρ φ⁻¹ :=
  LieEquiv.ext fun _ ↦ (rfl)

@[simp]
theorem gradedCoordChange_inv_apply_self (φ : FormalCoordinate R) (z : R⸨X⸩ ⊗[K] 𝔤) :
    gradedCoordChange hρ φ⁻¹ (gradedCoordChange hρ φ z) = z := by
  rw [← gradedCoordChange_symm, LieEquiv.symm_apply_apply]

@[simp]
theorem gradedCoordChange_apply_inv_self (φ : FormalCoordinate R) (z : R⸨X⸩ ⊗[K] 𝔤) :
    gradedCoordChange hρ φ (gradedCoordChange hρ φ⁻¹ z) = z := by
  rw [← gradedCoordChange_symm, LieEquiv.apply_symm_apply]

/-! ### The action on connections -/

/-- The rescaled pullback of connections along the substitution of `φ`, as a function. -/
private def connectionSubst (φ : FormalCoordinate R) (A : R⸨X⸩ ⊗[K] 𝔤) : R⸨X⸩ ⊗[K] 𝔤 :=
  connectionPullback hρ (LaurentSeries.substAlgEquivRestrictScalars K φ).toAlgHom φ.derivativeUnit
    (relativeLaurentSeriesDerivation K R) A

private theorem connectionSubst_one (A : R⸨X⸩ ⊗[K] 𝔤) :
    connectionSubst hρ (1 : FormalCoordinate R) A = A := by
  rw [connectionSubst, FormalCoordinate.derivativeUnit_one, connectionPullback_one_right,
    map_substAlgEquivRestrictScalars_one]

private theorem connectionSubst_mul (φ ψ : FormalCoordinate R) (A : R⸨X⸩ ⊗[K] 𝔤) :
    connectionSubst hρ (φ * ψ) A = connectionSubst hρ ψ (connectionSubst hρ φ A) := by
  rw [connectionSubst, connectionSubst, connectionSubst,
    connectionPullback_connectionPullback hρ _ _
      (by simpa using ψ.relativeLaurentSeriesDerivation_substAlgEquivRestrictScalars K),
    FormalCoordinate.derivativeUnit_mul, LaurentSeries.substAlgEquivRestrictScalars_comp]
  congr 2
  ext1
  simp

/-- **The change of coordinate of a connection**, `A ↦ A^φ = φ' (φ')^ρ (A(φ)) - (φ'' / φ') ρ`: the
pullback of `d/dX + A` along the formal coordinate `φ`, rescaled by `(φ')^ρ`. It is
`TauCeti.connectionPullback` for the substitution of `φ`, and its inverse is the change of
coordinate along the compositional inverse of `φ`. -/
def connectionCoordChange (φ : FormalCoordinate R) : Equiv.Perm (R⸨X⸩ ⊗[K] 𝔤) where
  toFun := connectionSubst hρ φ
  invFun := connectionSubst hρ φ⁻¹
  left_inv A := by rw [← connectionSubst_mul, mul_inv_cancel, connectionSubst_one]
  right_inv A := by rw [← connectionSubst_mul, inv_mul_cancel, connectionSubst_one]

/-- The change of coordinate is the rescaled pullback along the substitution of `φ`. -/
theorem connectionCoordChange_apply (φ : FormalCoordinate R) (A : R⸨X⸩ ⊗[K] 𝔤) :
    connectionCoordChange hρ φ A =
      connectionPullback hρ (LaurentSeries.substAlgEquivRestrictScalars K φ).toAlgHom
        φ.derivativeUnit (relativeLaurentSeriesDerivation K R) A :=
  (rfl)

/-- The change of coordinate of a connection is affine, with linear part `φ' T_φ`. -/
theorem connectionCoordChange_eq_sub (φ : FormalCoordinate R) (A : R⸨X⸩ ⊗[K] 𝔤) :
    connectionCoordChange hρ φ A = (φ.derivativeUnit : R⸨X⸩) • gradedCoordChange hρ φ A -
      (relativeLaurentSeriesDerivation K R).logDeriv (.ofMul φ.derivativeUnit) • 1 ⊗ₜ ρ := by
  rw [connectionCoordChange_apply, connectionPullback_def, gradedCoordChange_apply]

@[simp]
theorem connectionCoordChange_one : connectionCoordChange hρ (1 : FormalCoordinate R) = .refl _ :=
  Equiv.ext <| connectionSubst_one hρ

/-- **Changes of coordinate of connections compose contravariantly**: `A^(φ ∘ ψ) = (A^φ)^ψ`. -/
@[simp]
theorem connectionCoordChange_mul (φ ψ : FormalCoordinate R) :
    connectionCoordChange hρ (φ * ψ) =
      (connectionCoordChange hρ φ).trans (connectionCoordChange hρ ψ) :=
  Equiv.ext <| connectionSubst_mul hρ φ ψ

@[simp]
theorem connectionCoordChange_symm (φ : FormalCoordinate R) :
    (connectionCoordChange hρ φ).symm = connectionCoordChange hρ φ⁻¹ :=
  Equiv.ext fun _ ↦ (rfl)

@[simp]
theorem connectionCoordChange_inv_apply_self (φ : FormalCoordinate R) (A : R⸨X⸩ ⊗[K] 𝔤) :
    connectionCoordChange hρ φ⁻¹ (connectionCoordChange hρ φ A) = A := by
  rw [← connectionCoordChange_symm, Equiv.symm_apply_apply]

@[simp]
theorem connectionCoordChange_apply_inv_self (φ : FormalCoordinate R) (A : R⸨X⸩ ⊗[K] 𝔤) :
    connectionCoordChange hρ φ (connectionCoordChange hρ φ⁻¹ A) = A := by
  rw [← connectionCoordChange_symm, Equiv.apply_symm_apply]

/-- **Naturality of the change of coordinate of a connection in the coefficient ring.** -/
theorem map_connectionCoordChange {S : Type*} [CommRing S] [Algebra K S] [Module.Flat K S⸨X⸩]
    (g : R →ₐ[K] S) (φ : FormalCoordinate R) (A : R⸨X⸩ ⊗[K] 𝔤) :
    ExtendScalars.map (HahnSeries.mapAlgHom g) LieHom.id (connectionCoordChange hρ φ A) =
      connectionCoordChange hρ (FormalCoordinate.map (g : R →+* S) φ)
        (ExtendScalars.map (HahnSeries.mapAlgHom g) LieHom.id A) := by
  rw [connectionCoordChange_apply, connectionCoordChange_apply,
    map_connectionPullback hρ (LaurentSeries.mapAlgHom_comp_substAlgEquivRestrictScalars g φ) _
      (relativeLaurentSeriesDerivation_mapAlgHom g), ← FormalCoordinate.map_derivativeUnit]
  congr 1
  ext1
  simp [← coe_mapAlgHom]

/-- **Changes of coordinate intertwine covariant derivatives**: the covariant derivative
`d/dX + [A^φ, ·]`, applied to `T_φ z`, is `φ' T_φ (z' + [A, z])`. -/
theorem ofDerivation_gradedCoordChange_add_lie (φ : FormalCoordinate R) (A z : R⸨X⸩ ⊗[K] 𝔤) :
    Lie.Derivation.ofDerivation 𝔤 (relativeLaurentSeriesDerivation K R) (gradedCoordChange hρ φ z) +
        ⁅connectionCoordChange hρ φ A, gradedCoordChange hρ φ z⁆ =
      (φ.derivativeUnit : R⸨X⸩) • gradedCoordChange hρ φ
        (Lie.Derivation.ofDerivation 𝔤 (relativeLaurentSeriesDerivation K R) z + ⁅A, z⁆) := by
  simp only [connectionCoordChange_apply, gradedCoordChange_apply]
  exact ofDerivation_gradedPullback_add_connectionPullback_lie hρ
    (by simpa using φ.relativeLaurentSeriesDerivation_substAlgEquivRestrictScalars K) A z

end TauCeti
