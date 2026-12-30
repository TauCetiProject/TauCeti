/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Oper.Coordinate
public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Oper.Scalar.Basic
public import TauCeti.RingTheory.Derivation.ScalarOperator.ChangeOfVariables

/-!
# Changes of coordinate for `PGLₙ`-opers as scalar operators

Let `n = m + 1`. By `TauCeti.ProjectiveGeneralLinear.IsOper.existsUnique_operatorCompanion` a
`PGLₙ`-oper on the trivial torsor is given by one monic differential operator
`L = Xⁿ + lₙ₋₂ Xⁿ⁻² + ⋯ + l₀`. This file describes how `L` depends on the coordinate.

The connection `d + A dX` on the punctured formal disc pulls back along a formal coordinate `φ` to
`d + φ' A(φ) dX`. If `L` is the operator of the first connection, that of the second is

`L^φ = (φ')^((n + 1) / 2) L₀ (φ')^((n - 1) / 2)`,

where `L₀` is `L` in the new variable: its coefficients are composed with `φ`, and `X`, which stands
for `d/dX`, is replaced by `(φ')⁻¹ X`. So `L` transforms as an operator
`ω^((1 - n) / 2) → ω^((1 + n) / 2)` between powers of the line bundle `ω` of differentials. For even
`n` these are powers of a square root of `ω`. The operator `L^φ` is the same for each square root of
`φ'`, and it is defined, by `Derivation.OperatorRing.densityPullback`, also if there is none.

## Main definitions

* `TauCeti.ProjectiveGeneralLinear.operatorCoordChange m φ`: the change of coordinate `L ↦ L^φ`, an
  additive automorphism of the ring of differential operators over `R⸨X⸩`.

## Main results

* `TauCeti.ProjectiveGeneralLinear.exists_pointGauge_smul_map_eq_operatorCompanion`: elimination
  is compatible with changes of variables over any ring with a derivation, and
  `TauCeti.ProjectiveGeneralLinear.exists_pointGauge_eq_operatorCompanion_operatorCoordChange` is
  the case of formal coordinates.
* `TauCeti.ProjectiveGeneralLinear.operatorCoordChange_mul`: `L^(φ ∘ ψ) = (L^φ)^ψ`.
* `TauCeti.ProjectiveGeneralLinear.operatorCoordChange_normalized_iff`: changes of coordinate
  preserve the monic operators of degree `n` without a term of degree `n - 1`.
* `TauCeti.ProjectiveGeneralLinear.operatorCoordChange_eq_of_sq_eq`: the formula for `L^φ` with a
  square root of `φ'`.
* `TauCeti.ProjectiveGeneralLinear.operatorCoordChange_X_sq_sub_C`: for `n = 2`, the coordinate
  `q` of `L = X² - q` becomes `(φ')² q(φ) - (1/2) {φ, X}`.
* `TauCeti.ProjectiveGeneralLinear.coeff_operatorCoordChange_mem_range_iff`: changes of coordinate
  preserve the operators without a pole.
* `TauCeti.ProjectiveGeneralLinear.map_operatorCoordChange`: naturality in the coefficient ring.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §3.5.7 and §4.2.5.
-/

public section

open scoped LaurentSeries PowerSeries
open Matrix WithConv TauCeti.OreExtension Derivation.OperatorRing

namespace TauCeti.ProjectiveGeneralLinear

/-- **Elimination of `PGLₙ`-opers commutes with changes of variables.** Let `σ : B →+* B'` satisfy
the chain rule `D' (σ b) = v * σ (D b)` for a unit `v`. If an upper triangular gauge transformation
brings the connection `D + A` to the companion form of a monic operator `L` of degree `n = m + 1`,
then one brings its pullback `D' + v σ(A)` to the companion form of the transform of `L` as an
operator between densities, `Derivation.OperatorRing.densityPullback m hσ L`. -/
theorem exists_pointGauge_smul_map_eq_operatorCompanion {R B R' B' : Type*} [CommRing R]
    [CommRing B] [Algebra R B] [CommRing R'] [CommRing B'] [Algebra R' B'] {m : ℕ}
    [Invertible ((m + 1 : ℕ) : B')] {D : Derivation R B B} {D' : Derivation R' B' B'}
    {σ : B →+* B'} {v : B'ˣ} (hσ : ∀ b, D' (σ b) = v * σ (D b))
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) B} {L : D.OperatorRing} (hdeg : L.natDegree ≤ m + 1)
    (hL : coeff L (m + 1) = 1)
    (hA : ∃ g ∈ upperTriangularGroup (Fin (m + 1)) B,
      D.pointGauge (pointOfMatrix (m + 1) g) (tangentOfMatrix (m + 1) A) =
        tangentOfMatrix (R := R) (m + 1) (D.operatorCompanion m L)) :
    ∃ g ∈ upperTriangularGroup (Fin (m + 1)) B',
      D'.pointGauge (pointOfMatrix (m + 1) g) (tangentOfMatrix (m + 1) ((v : B') • A.map σ)) =
        tangentOfMatrix (R := R') (m + 1) (D'.operatorCompanion m (densityPullback m hσ L)) := by
  obtain ⟨g, hg, h⟩ := hA
  rw [pointGauge_pointOfMatrix_tangentOfMatrix, tangentOfMatrix_eq_iff] at h
  obtain ⟨c, hc⟩ := h
  have hH := D.isUnitUpperHessenberg_operatorCompanion m L
  -- the diagonal gauge transformation, and the unitriangular one to the companion form
  obtain ⟨u, ⟨hu, huA⟩, -⟩ := D'.existsUnique_matrixGauge_eq_operatorCompanion
    (Derivation.isUnitUpperHessenberg_matrixGauge_diagonal_smul_map (D' := D') (σ := σ) (v := v)
      (D'.densityShift m v) hH)
  rw [Derivation.scalarOperator_matrixGauge_diagonal_densityShift hσ,
    D.scalarOperator_operatorCompanion hdeg hL] at huA
  refine ⟨u * GeneralLinearGroup.diagonal (fun i ↦ v ^ (i.rev : ℕ)) * g.map σ,
    mul_mem (mul_mem (UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup hu)
      (diagGL_mem_upperTriangularGroup _)) ?_, ?_⟩
  · rw [UpperTriangularGroup.mem_iff, GeneralLinearGroup.val_map_apply]
    exact (UpperTriangularGroup.mem_iff.1 hg).map σ
  · -- modulo scalars, the correction by `densityShift m v` is trivial
    have hs : tangentOfMatrix (R := R') (m + 1) ((v : B') • (D.matrixGauge g A).map σ) =
        tangentOfMatrix (m + 1) ((v : B') • (D.operatorCompanion m L).map σ +
          scalar _ (D'.densityShift m v)) := by
      rw [tangentOfMatrix_eq_iff, hc]
      refine ⟨v * σ c - D'.densityShift m v, ?_⟩
      ext i j
      by_cases hij : i = j <;> simp [hij, mul_add]
    rw [map_mul, map_mul, Derivation.pointGauge_mul, Derivation.pointGauge_mul,
      pointGauge_pointOfMatrix_tangentOfMatrix, D.matrixGauge_smul_map D' hσ, hs,
      pointGauge_pointOfMatrix_tangentOfMatrix, pointGauge_pointOfMatrix_tangentOfMatrix, huA]

/-! ### Formal coordinates -/

variable {R : Type*} [CommRing R] (m : ℕ)

/-- The chain rule `(f (φ))' = φ' f'(φ)`, for the substitution as a ring homomorphism. -/
private theorem derivation_substAlgEquiv (φ : FormalCoordinate R) (f : R⸨X⸩) :
    laurentSeriesAlgebraDerivation R ((LaurentSeries.substAlgEquiv φ : R⸨X⸩ →+* R⸨X⸩) f) =
      φ.derivativeUnit * (LaurentSeries.substAlgEquiv φ : R⸨X⸩ →+* R⸨X⸩)
        (laurentSeriesAlgebraDerivation R f) := by
  rw [RingHom.coe_coe, φ.laurentSeriesAlgebraDerivation_substAlgEquiv]

section Action

variable [Invertible ((m + 1 : ℕ) : R⸨X⸩)]

private theorem densityPullback_coordinate_eq_self {φ : FormalCoordinate R} (hφ : φ = 1)
    (L : (laurentSeriesAlgebraDerivation R).OperatorRing) :
    densityPullback m (derivation_substAlgEquiv φ) L = L := by
  subst hφ
  have hσ : (LaurentSeries.substAlgEquiv (1 : FormalCoordinate R) : R⸨X⸩ →+* R⸨X⸩) =
      RingHom.id R⸨X⸩ := RingHom.ext fun f ↦ by simp
  rw [densityPullback_congr m _ hσ FormalCoordinate.derivativeUnit_one (by simp),
    densityPullback_one, Derivation.OperatorRing.map_id, RingHom.id_apply]

private theorem densityPullback_mul_coordinate (φ ψ : FormalCoordinate R)
    (L : (laurentSeriesAlgebraDerivation R).OperatorRing) :
    densityPullback m (derivation_substAlgEquiv (φ * ψ)) L =
      densityPullback m (derivation_substAlgEquiv ψ)
        (densityPullback m (derivation_substAlgEquiv φ) L) := by
  rw [densityPullback_densityPullback]
  refine DFunLike.congr_fun (densityPullback_congr m _ (RingHom.ext fun f ↦ by simp) ?_ _) L
  rw [FormalCoordinate.derivativeUnit_mul, mul_comm]
  congr 1

/-- **The change of coordinate `L ↦ L^φ` of scalar differential operators** of order `n = m + 1`,
as operators `ω^((1 - n) / 2) → ω^((1 + n) / 2)`. The operator `L^φ` is obtained from `L` by
substituting `φ` in the coefficients and `(φ')⁻¹ (X + (m / 2) φ'' / φ')` for `X`, and multiplying by
`(φ')ⁿ` (`TauCeti.ProjectiveGeneralLinear.operatorCoordChange_eq_densityPullback`). The inverse is
the change of coordinate along the compositional inverse of `φ`
(`TauCeti.ProjectiveGeneralLinear.operatorCoordChange_symm`). -/
noncomputable def operatorCoordChange (φ : FormalCoordinate R) :
    (laurentSeriesAlgebraDerivation R).OperatorRing ≃+
      (laurentSeriesAlgebraDerivation R).OperatorRing :=
  { densityPullback m (derivation_substAlgEquiv φ) with
    invFun := densityPullback m (derivation_substAlgEquiv φ⁻¹)
    left_inv := fun L ↦ (densityPullback_mul_coordinate m φ φ⁻¹ L).symm.trans
      (densityPullback_coordinate_eq_self m (mul_inv_cancel φ) L)
    right_inv := fun L ↦ (densityPullback_mul_coordinate m φ⁻¹ φ L).symm.trans
      (densityPullback_coordinate_eq_self m (inv_mul_cancel φ) L) }

/-- The change of coordinate is the change of variables along the substitution `f ↦ f (φ)`, which
satisfies the chain rule for the unit `φ'`. -/
theorem operatorCoordChange_eq_densityPullback (φ : FormalCoordinate R)
    (L : (laurentSeriesAlgebraDerivation R).OperatorRing) :
    operatorCoordChange m φ L =
      densityPullback m (σ := (LaurentSeries.substAlgEquiv φ : R⸨X⸩ →+* R⸨X⸩))
        (v := φ.derivativeUnit)
        (fun f ↦ by rw [RingHom.coe_coe, φ.laurentSeriesAlgebraDerivation_substAlgEquiv]) L :=
  (rfl)

@[simp]
theorem operatorCoordChange_one :
    operatorCoordChange m (1 : FormalCoordinate R) = .refl _ :=
  AddEquiv.ext (densityPullback_coordinate_eq_self m rfl)

/-- **Changes of coordinate compose contravariantly**: `L^(φ ∘ ψ) = (L^φ)^ψ`. -/
@[simp]
theorem operatorCoordChange_mul (φ ψ : FormalCoordinate R) :
    operatorCoordChange m (φ * ψ) = (operatorCoordChange m φ).trans (operatorCoordChange m ψ) :=
  AddEquiv.ext (densityPullback_mul_coordinate m φ ψ)

@[simp]
theorem operatorCoordChange_symm (φ : FormalCoordinate R) :
    (operatorCoordChange m φ).symm = operatorCoordChange m φ⁻¹ :=
  AddEquiv.ext fun _ ↦ (rfl)

/-- Changes of coordinate are semilinear over the substitution: `(f L)^φ = f(φ) L^φ`. -/
theorem operatorCoordChange_C_mul (φ : FormalCoordinate R) (f : R⸨X⸩)
    (L : (laurentSeriesAlgebraDerivation R).OperatorRing) :
    operatorCoordChange m φ (C f * L) =
      C (LaurentSeries.substAlgEquiv φ f) * operatorCoordChange m φ L := by
  simp only [operatorCoordChange_eq_densityPullback, densityPullback_C_mul, RingHom.coe_coe]

/-- **The change of coordinate in terms of a square root.** If `φ' = r²`, then
`L^φ = rᵐ⁺² L₀ rᵐ`, where `L₀` is `L` in the new variable. The left side does not involve `r`, so
all square roots of `φ'` give the same operator. -/
theorem operatorCoordChange_eq_of_sq_eq {φ : FormalCoordinate R} {r : R⸨X⸩ˣ}
    (hr : r ^ 2 = φ.derivativeUnit) (L : (laurentSeriesAlgebraDerivation R).OperatorRing) :
    operatorCoordChange m φ L =
      C ((r : R⸨X⸩) ^ (m + 2)) *
        pullback (σ := (LaurentSeries.substAlgEquiv φ : R⸨X⸩ →+* R⸨X⸩)) (v := φ.derivativeUnit)
          (fun f ↦ by rw [RingHom.coe_coe, φ.laurentSeriesAlgebraDerivation_substAlgEquiv]) 0 L *
        C ((r : R⸨X⸩) ^ m) :=
  densityPullback_eq_of_sq_eq m (derivation_substAlgEquiv φ) hr L

/-- If `φ' = r²`, the operator `L^φ` carries `r⁻ᵐ f(φ)` to `rᵐ⁺² (L f)(φ)`. In particular, if `f`
is a solution of `L f = 0`, then `r⁻ᵐ f(φ)` is a solution of the equation in the new coordinate. -/
theorem operatorCoordChange_smul_of_sq_eq {φ : FormalCoordinate R} {r : R⸨X⸩ˣ}
    (hr : r ^ 2 = φ.derivativeUnit) (L : (laurentSeriesAlgebraDerivation R).OperatorRing)
    (f : R⸨X⸩) :
    operatorCoordChange m φ L • ((↑(r ^ m)⁻¹ : R⸨X⸩) * LaurentSeries.substAlgEquiv φ f) =
      (r : R⸨X⸩) ^ (m + 2) * LaurentSeries.substAlgEquiv φ (L • f) :=
  densityPullback_smul_of_sq_eq m (derivation_substAlgEquiv φ) hr L f

variable {m}

private theorem operatorCoordChange_normalized (φ : FormalCoordinate R)
    {L : (laurentSeriesAlgebraDerivation R).OperatorRing}
    (h : L.natDegree ≤ m + 1 ∧ coeff L (m + 1) = 1 ∧ coeff L m = 0) :
    (operatorCoordChange m φ L).natDegree ≤ m + 1 ∧
      coeff (operatorCoordChange m φ L) (m + 1) = 1 ∧ coeff (operatorCoordChange m φ L) m = 0 :=
  ⟨natDegree_densityPullback_le _ h.1,
    (coeff_densityPullback_succ (derivation_substAlgEquiv φ) h.1).trans <| by rw [h.2.1, map_one],
    (coeff_densityPullback (derivation_substAlgEquiv φ) h.1).trans <| by
      rw [h.2.2, map_zero, mul_zero]⟩

/-- **Changes of coordinate preserve the operators of `PGLₙ`-opers**: `L^φ` is monic of degree
`n = m + 1` without a term of degree `n - 1` exactly when `L` is. -/
theorem operatorCoordChange_normalized_iff {φ : FormalCoordinate R}
    {L : (laurentSeriesAlgebraDerivation R).OperatorRing} :
    ((operatorCoordChange m φ L).natDegree ≤ m + 1 ∧
      coeff (operatorCoordChange m φ L) (m + 1) = 1 ∧ coeff (operatorCoordChange m φ L) m = 0) ↔
      L.natDegree ≤ m + 1 ∧ coeff L (m + 1) = 1 ∧ coeff L m = 0 := by
  refine ⟨fun h ↦ ?_, operatorCoordChange_normalized φ⟩
  simpa [← operatorCoordChange_symm] using operatorCoordChange_normalized φ⁻¹ h

/-- **The scalar operator of the pullback of an oper.** If an upper triangular gauge transformation
brings the connection `d + A dX` to the companion form of a monic operator `L` of degree
`n = m + 1`, then one brings its pullback `d + φ' A(φ) dX` along the coordinate `φ` to the companion
form of `L^φ`. If `L` has no term of degree `n - 1`, neither has `L^φ`
(`TauCeti.ProjectiveGeneralLinear.operatorCoordChange_normalized_iff`), and by
`TauCeti.ProjectiveGeneralLinear.IsOper.existsUnique_operatorCompanion` it is the only such operator
with this property. -/
theorem exists_pointGauge_eq_operatorCompanion_operatorCoordChange (φ : FormalCoordinate R)
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) R⸨X⸩}
    {L : (laurentSeriesAlgebraDerivation R).OperatorRing} (hdeg : L.natDegree ≤ m + 1)
    (hL : coeff L (m + 1) = 1)
    (hA : ∃ g ∈ upperTriangularGroup (Fin (m + 1)) R⸨X⸩,
      (laurentSeriesAlgebraDerivation R).pointGauge (pointOfMatrix (m + 1) g)
        (tangentOfMatrix (m + 1) A) =
          tangentOfMatrix (m + 1) ((laurentSeriesAlgebraDerivation R).operatorCompanion m L)) :
    ∃ g ∈ upperTriangularGroup (Fin (m + 1)) R⸨X⸩,
      (laurentSeriesAlgebraDerivation R).pointGauge (pointOfMatrix (m + 1) g)
        (tangentOfMatrix (m + 1)
          ((φ.derivativeUnit : R⸨X⸩) • A.map (LaurentSeries.substAlgEquiv φ))) =
          tangentOfMatrix (m + 1) ((laurentSeriesAlgebraDerivation R).operatorCompanion m
            (operatorCoordChange m φ L)) :=
  exists_pointGauge_smul_map_eq_operatorCompanion (derivation_substAlgEquiv φ) hdeg hL hA

end Action

/-- **The case `n = 2`.** The operator `X² - q` becomes `X² - q^φ`, where
`q^φ = (φ')² q(φ) - (1/2) {φ, X}` is the change of coordinate of `PGL₂`-opers in canonical form,
`TauCeti.ProjectiveGeneralLinear.operCoordChange`. -/
theorem operatorCoordChange_X_sq_sub_C [Invertible (2 : R)] [Invertible ((1 + 1 : ℕ) : R⸨X⸩)]
    (φ : FormalCoordinate R) (q : R⸨X⸩) :
    operatorCoordChange 1 φ (OreExtension.X ^ 2 - C q) =
      OreExtension.X ^ 2 - C (operCoordChange φ q) := by
  -- the inverse of `1 + 1` in the definition of `operatorCoordChange`, and the inverse of `2` in
  -- that of the Schwarzian of `φ`
  obtain rfl : ‹Invertible ((1 + 1 : ℕ) : R⸨X⸩)› = HahnSeries.invertibleOfNat 2 :=
    Subsingleton.elim _ _
  refine (densityPullback_X_sq_sub_C (derivation_substAlgEquiv φ) q).trans ?_
  rw [operCoordChange_apply, LaurentSeries.substFormEquiv_apply, FormalCoordinate.schwarzian_def,
    HahnSeries.invOf_ofNat, zpow_ofNat, Units.val_pow_eq_pow_val, mul_comm (_ ^ 2),
    RingHom.coe_coe]

section Naturality

variable [Invertible ((m + 1 : ℕ) : R⸨X⸩)]

/-- **The change of coordinate is natural in the coefficient ring.** A ring homomorphism
`ρ : R →+* S` acts on the operators over `R⸨X⸩` through their coefficients, since it commutes with
`d/dX`. -/
theorem map_operatorCoordChange {S : Type*} [CommRing S] [Invertible ((m + 1 : ℕ) : S⸨X⸩)]
    (ρ : R →+* S) (φ : FormalCoordinate R)
    (L : (laurentSeriesAlgebraDerivation R).OperatorRing) :
    have hρ (f : R⸨X⸩) : HahnSeries.mapRingHom ρ (laurentSeriesAlgebraDerivation R f) =
        laurentSeriesAlgebraDerivation S (HahnSeries.mapRingHom ρ f) := by
      simp only [laurentSeriesAlgebraDerivation_apply, _root_.LaurentSeries.derivative_mapRingHom]
    Derivation.OperatorRing.map (HahnSeries.mapRingHom ρ) hρ (operatorCoordChange m φ L) =
      operatorCoordChange m (FormalCoordinate.map ρ φ)
        (Derivation.OperatorRing.map (HahnSeries.mapRingHom ρ) hρ L) :=
  map_densityPullback m (derivation_substAlgEquiv φ) (derivation_substAlgEquiv _) _ _
    (RingHom.ext fun f ↦ LaurentSeries.mapRingHom_substAlgEquiv ρ φ f)
    (FormalCoordinate.map_derivativeUnit ρ φ) L

variable {m}

private theorem coeff_operatorCoordChange_mem_range (φ : FormalCoordinate R)
    {L : (laurentSeriesAlgebraDerivation R).OperatorRing}
    (hL : ∀ k, coeff L k ∈ (HahnSeries.ofPowerSeries ℤ R).range) (k : ℕ) :
    coeff (operatorCoordChange m φ L) k ∈ (HahnSeries.ofPowerSeries ℤ R).range := by
  -- the constant coefficient of the inverse of `m + 1` is an inverse in `R`
  have hm : ((m + 1 : ℕ) : R) * HahnSeries.coeff ⅟((m + 1 : ℕ) : R⸨X⸩) 0 = 1 := by
    rw [← nsmul_eq_mul, ← HahnSeries.coeff_smul, nsmul_eq_mul, mul_invOf_self]
    simp
  let : Invertible ((m + 1 : ℕ) : R) := invertibleOfRightInverse _ _ hm
  let : Invertible ((m + 1 : ℕ) : R⟦X⟧) :=
    (Invertible.map (PowerSeries.C : R →+* R⟦X⟧) _).copy _ (map_natCast _ _).symm
  have hd (f : R⟦X⟧) : HahnSeries.ofPowerSeries ℤ R (d⁄dX f) =
      laurentSeriesAlgebraDerivation R (HahnSeries.ofPowerSeries ℤ R f) := by
    rw [laurentSeriesAlgebraDerivation_apply, PowerSeries.coe_derivative]
  obtain ⟨P, rfl⟩ := (mem_range_map _ hd).2 hL
  have hσ (f : R⟦X⟧) : d⁄dX ((φ.substAlgEquiv : R⟦X⟧ →+* R⟦X⟧) f) =
      φ.isUnit_derivative_toPowerSeries.unit * (φ.substAlgEquiv : R⟦X⟧ →+* R⟦X⟧) (d⁄dX f) := by
    simp [PowerSeries.derivative_subst φ.hasSubst, mul_comm]
  have h := map_densityPullback m hσ (derivation_substAlgEquiv φ) hd hd
    (RingHom.ext fun f ↦ (LaurentSeries.substAlgEquiv_coe φ f).symm)
    (Units.ext <| by simp [PowerSeries.coe_derivative]) P
  exact (mem_range_map _ hd).1 ⟨_, h⟩ k

/-- **Changes of coordinate preserve regular operators**: the coefficients of `L^φ` are power series
exactly when those of `L` are. -/
theorem coeff_operatorCoordChange_mem_range_iff {φ : FormalCoordinate R}
    {L : (laurentSeriesAlgebraDerivation R).OperatorRing} :
    (∀ k, coeff (operatorCoordChange m φ L) k ∈ (HahnSeries.ofPowerSeries ℤ R).range) ↔
      ∀ k, coeff L k ∈ (HahnSeries.ofPowerSeries ℤ R).range := by
  refine ⟨fun h ↦ ?_, coeff_operatorCoordChange_mem_range φ⟩
  simpa [← operatorCoordChange_symm] using coeff_operatorCoordChange_mem_range (m := m) φ⁻¹ h

end Naturality

end TauCeti.ProjectiveGeneralLinear
