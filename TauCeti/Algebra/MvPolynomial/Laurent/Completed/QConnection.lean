/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MvPolynomial.Laurent.Completed.Scale
public import TauCeti.Algebra.MvPolynomial.Laurent.KaehlerDifferential
public import TauCeti.Algebra.MvPolynomial.Laurent.ModifiedQConnection.Basic
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Module
public import TauCeti.RingTheory.QCalculus.Framing.Connection
public import TauCeti.RingTheory.QCalculus.Framing.Etale
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import TauCeti.RingTheory.PowerSeries.Adic.Module

/-!
# Flat `q`-connections on the completed torus

Let `S = A[x_i^{±1} : i ∈ K]` be a Laurent ring, `h` a formal parameter and `q = 1 + h`. The
coordinates `x_i` and the `q`-shifts `σ_i : x_i ↦ q x_i` of the power series ring `S⟦h⟧` form a
`q`-framing over `A⟦h⟧` (`TauCeti.LaurentRing.completedFraming`), with `q`-derivatives
`∇_i f = (σ_i f - f) / (h x_i)`; on monomials `∇_i x^m = [m_i]_q x^(m - e_i)`, where
`[n]_q = (q ^ n - 1) / h` also for negative `n`.

On a derived `h`-complete `S⟦h⟧`-module `M` (`TauCeti.IsDerivedComplete`) on which `h` is regular, a
flat `q`-connection is the same as a commuting family of `σ_i`-semilinear automorphisms `Γ_i` with
`(Γ_i - id) M ⊆ h M`, through `Γ_i = id + h x_i ∇_i`
(`TauCeti.LaurentRing.completedConnectionEquiv`). An `h`-adically complete module is derived
`h`-complete (`TauCeti.IsDerivedComplete.of_isAdicComplete`), and finite projective modules satisfy
both hypotheses (`PowerSeries.isAdicComplete_span_X_of_finite_projective`,
`PowerSeries.isSMulRegular_X_of_flat`). The congruence is needed: over `ℚ` in one coordinate,
`Γ = 2 σ` is an invertible semilinear operator on `S⟦h⟧` that does not come from a `q`-connection,
since `Γ 1 - 1 = 1` is not divisible by `h`.

Over the Laurent ring `A⟦h⟧[x_i^{±1}]` the operators `Γ_i` form a modified `q`-connection
(`TauCeti.LaurentRing.toModifiedQConnection`), whose modified derivatives `x_i⁻¹ (Γ_i - id)` are
`h ∇_i`.

## Main definitions

* `TauCeti.LaurentRing.completedFraming A K`: the `q`-framing of `S⟦h⟧` by the coordinates `x_i`,
  at `q = 1 + h`.
* `TauCeti.LaurentRing.completedConnectionEquiv`: flat `q`-connections as families of semilinear
  automorphisms congruent to the identity modulo `h`.
* `TauCeti.LaurentRing.toModifiedQConnection`: the modified `q`-connection over the Laurent ring
  `A⟦h⟧[x_i^{±1}]` underlying a flat `q`-connection.

## Main results

* `TauCeti.LaurentRing.X_smul_qDeriv_C_single`: `h ∇_i x^m = (q ^ m_i - 1) x^(m - e_i)`.
* `TauCeti.LaurentRing.completedFraming_qDeriv_C_single_eq_iff`: this equation characterizes
  `∇_i x^m`.
* `TauCeti.LaurentRing.completedFraming_eq_ofFormallyEtale`: it is the `q`-framing attached to
  formally étale coordinates.
* `TauCeti.LaurentRing.completedFraming_shift_apply`: `Γ_i m = m + h x_i ∇_i m`.
* `TauCeti.LaurentRing.isCongruentShift_completedFraming_iff`: congruence modulo `h x_i` is
  congruence modulo `h`.
* `TauCeti.LaurentRing.toModifiedQConnection_nabla`: `x_i⁻¹ (Γ_i - id) = h ∇_i`.

## References

* P. Scholze, *Canonical q-deformations in arithmetic geometry*, Ann. Fac. Sci. Toulouse Math.
  (6) 26 (2017), no. 5, Definition 7.3 and Remark 7.4.
-/

public section

noncomputable section

open AddMonoidAlgebra
open scoped PowerSeries nonZeroDivisors

namespace TauCeti

namespace LaurentRing

variable {A K : Type*} [CommRing A]

variable (A) in
/-- The parameter `q = 1 + h` of the completed torus, as a unit of `A⟦h⟧`. -/
def completedParam : A⟦X⟧ˣ :=
  (PowerSeries.isUnit_iff_constantCoeff.2 (by simp) : IsUnit (1 + PowerSeries.X : A⟦X⟧)).unit

@[simp]
theorem val_completedParam : (completedParam A : A⟦X⟧) = 1 + PowerSeries.X :=
  IsUnit.unit_spec _

/-- `h x_i` is the variable `h` times the constant series `x_i`. -/
private theorem smul_C_X (i : K) :
    ((1 + PowerSeries.X : A⟦X⟧) - 1) • PowerSeries.C (X i : LaurentRing A K) =
      PowerSeries.X * PowerSeries.C (X i) := by
  rw [add_sub_cancel_left, PowerSeries.X_smul_eq_X_mul]

variable [DecidableEq K]

variable (A K) in
/-- The **`q`-framing of the completed torus** at `q = 1 + h`: the power series ring in `h` over the
Laurent ring `A[x_i^{±1}]`, with the coordinates `x_i` and the `q`-shifts `x_i ↦ q x_i`. -/
def completedFraming : QFraming K (LaurentRing A K)⟦X⟧ (1 + PowerSeries.X : A⟦X⟧) where
  coord i := PowerSeries.C (X i)
  gamma i := completedScale (Pi.mulSingle i (completedParam A))
  gamma_comm i j f := by
    rw [← AlgEquiv.mul_apply, ← map_mul, mul_comm, map_mul, AlgEquiv.mul_apply]
  gamma_coord_self i := by simp
  gamma_coord_of_ne h := by simp [h]
  smul_coord_mem_nonZeroDivisors i := by
    rw [smul_C_X, mul_mem_nonZeroDivisors, ← val_completedUnitX]
    exact ⟨MvPowerSeries.X_mem_nonZeroDivisors, (completedUnitX i).isUnit.mem_nonZeroDivisors⟩
  smul_coord_dvd i f := by
    -- `x_i` is a unit, and `σ_i` is the identity modulo `h` because `q` is `1` modulo `h`.
    have h : (fun j ↦ Units.map ((PowerSeries.constantCoeff : A⟦X⟧ →+* A) : A⟦X⟧ →* A)
        ((Pi.mulSingle i (completedParam A) : K → A⟦X⟧ˣ) j)) = 1 :=
      funext fun j ↦ Units.ext <| by obtain rfl | hj := eq_or_ne j i <;> simp [*]
    rw [smul_C_X, ← val_completedUnitX, Units.mul_right_dvd, PowerSeries.X_dvd_iff]
    simp [h]

@[simp]
theorem completedFraming_coord (i : K) :
    (completedFraming A K).coord i = PowerSeries.C (X i) :=
  (rfl)

/-- The coordinates of the framing are units. -/
theorem isUnit_completedFraming_coord (i : K) : IsUnit ((completedFraming A K).coord i) :=
  (isUnit_X i).map _

/-- The automorphisms of the framing are the `q`-shifts of the coordinates at `q = 1 + h`. -/
theorem completedFraming_gamma (i : K) :
    (completedFraming A K).gamma i = completedScale (Pi.mulSingle i (completedParam A)) :=
  (rfl)

/-- The automorphism `γ_i` of the framing multiplies `x_i` by `q = 1 + h` and fixes the other
coordinates. -/
@[simp]
theorem completedFraming_gamma_C_X (i j : K) :
    (completedFraming A K).gamma i (PowerSeries.C (X j)) =
      if i = j then (1 + PowerSeries.X : A⟦X⟧) • PowerSeries.C (X j) else PowerSeries.C (X j) := by
  split_ifs with h
  · exact h ▸ (completedFraming A K).gamma_coord_self i
  · exact (completedFraming A K).gamma_coord_of_ne (Ne.symm h)

/-- The automorphisms of the framing extend the `q`-shifts of the Laurent ring over `A⟦h⟧` at
`q = 1 + h`. -/
@[simp]
theorem completedFraming_gamma_toCompleted (i : K) (f : LaurentRing A⟦X⟧ K) :
    (completedFraming A K).gamma i (toCompleted A K f) =
      toCompleted A K (qShift (completedParam A) i f) := by
  have h : (Pi.mulSingle i (completedParam A) : K → A⟦X⟧ˣ) =
      fun j ↦ completedParam A ^ (Pi.single i 1 : K → ℤ) j :=
    funext fun j ↦ by obtain rfl | hj := eq_or_ne j i <;> simp [*]
  rw [completedFraming_gamma, completedScale_toCompleted, qShift_apply, torusScale_def, h]

/-- The `q`-shift of the `i`-th coordinate multiplies `x^m` by `q ^ m_i`. -/
@[simp]
theorem completedFraming_gamma_C_single (i : K) (m : K →₀ ℤ) (r : A) :
    (completedFraming A K).gamma i (PowerSeries.C (single m r)) =
      ((completedParam A ^ m i : A⟦X⟧ˣ) : A⟦X⟧) • PowerSeries.C (single m r) := by
  rw [← toCompleted_mapRingHom_C, completedFraming_gamma_toCompleted, mapRingHom_single,
    qShift_single, toCompleted_single, toCompleted_single, mul_smul]

/-- `∇_i x_j` is `1` for `i = j` and `0` otherwise. -/
@[simp]
theorem completedFraming_qDeriv_C_X (i j : K) :
    (completedFraming A K).qDeriv i (PowerSeries.C (X j)) = if i = j then 1 else 0 := by
  split_ifs with h
  · exact h ▸ (completedFraming A K).qDeriv_coord_self i
  · exact (completedFraming A K).qDeriv_coord_of_ne (Ne.symm h)

/-- `∇_i (x_i ^ n) = [n]_q x_i ^ (n - 1)`, where `[n]_q = 1 + q + ⋯ + q ^ (n - 1)` and
`q = 1 + h`. -/
@[simp]
theorem completedFraming_qDeriv_C_X_pow (i : K) (n : ℕ) :
    (completedFraming A K).qDeriv i (PowerSeries.C (X i) ^ n) =
      (∑ k ∈ Finset.range n, (1 + PowerSeries.X : A⟦X⟧) ^ k) • PowerSeries.C (X i) ^ (n - 1) :=
  (completedFraming A K).qDeriv_coord_pow i n

/-- The `q`-derivatives of monomials: `h ∇_i x^m = (q ^ m_i - 1) x^(m - e_i)`, for every integer
exponent `m`. -/
theorem X_smul_qDeriv_C_single (i : K) (m : K →₀ ℤ) (r : A) :
    (PowerSeries.X : A⟦X⟧) • (completedFraming A K).qDeriv i (PowerSeries.C (single m r)) =
      (((completedParam A ^ m i : A⟦X⟧ˣ) : A⟦X⟧) - 1) •
        PowerSeries.C (single (m - Finsupp.single i 1) r) := by
  have hx : PowerSeries.C (X i) * PowerSeries.C (single (m - Finsupp.single i 1) r) =
      (PowerSeries.C (single m r) : (LaurentRing A K)⟦X⟧) := by
    rw [← map_mul, X_def, single_mul_single, one_mul, add_sub_cancel]
  have h := (completedFraming A K).smul_coord_mul_qDeriv i (PowerSeries.C (single m r))
  rw [completedFraming_gamma_C_single, completedFraming_coord, add_sub_cancel_left] at h
  apply (completedUnitX i).isUnit.mul_right_injective
  dsimp only
  rw [val_completedUnitX, mul_smul_comm, ← smul_mul_assoc, h, mul_smul_comm, hx, sub_smul, one_smul]

/-- The `q`-derivative of a monomial is characterized by
`h ∇_i x^m = (q ^ m_i - 1) x^(m - e_i)`: since `h` is regular, `∇_i x^m = [m_i]_q x^(m - e_i)` for
every integer exponent `m`, where `[n]_q = (q ^ n - 1) / h`. -/
theorem completedFraming_qDeriv_C_single_eq_iff {i : K} {m : K →₀ ℤ} {r : A}
    {f : (LaurentRing A K)⟦X⟧} :
    (completedFraming A K).qDeriv i (PowerSeries.C (single m r)) = f ↔
      (PowerSeries.X : A⟦X⟧) • f = (((completedParam A ^ m i : A⟦X⟧ˣ) : A⟦X⟧) - 1) •
        PowerSeries.C (single (m - Finsupp.single i 1) r) := by
  rw [← X_smul_qDeriv_C_single, eq_comm,
    (PowerSeries.isSMulRegular_X_of_flat A (LaurentRing A K) _).eq_iff]

/-- The `q`-framing of the completed torus is the one attached to the formally étale coordinates
`x_i` of the Laurent ring. -/
theorem completedFraming_eq_ofFormallyEtale :
    completedFraming A K = QFraming.ofFormallyEtale formallyEtale_aeval_X
      fun i ↦ (isUnit_X i).mem_nonZeroDivisors :=
  QFraming.eq_ofFormallyEtale _ _ completedFraming_coord

/-! ### Flat `q`-connections and semilinear operators -/

variable {M : Type*} [AddCommGroup M] [Module A⟦X⟧ M] [Module (LaurentRing A K)⟦X⟧ M]
  [IsScalarTower A⟦X⟧ (LaurentRing A K)⟦X⟧ M]

/-- Multiplication by `(q - 1) x_i` on a module is multiplication by `x_i` followed by `h`. -/
theorem completedFraming_smul_coord_smul (i : K) (m : M) :
    (((1 + PowerSeries.X : A⟦X⟧) - 1) • (completedFraming A K).coord i) • m =
      (PowerSeries.X : A⟦X⟧) • (completedUnitX i : (LaurentRing A K)⟦X⟧ˣ) • m := by
  rw [add_sub_cancel_left, smul_assoc, completedFraming_coord, ← val_completedUnitX,
    Units.smul_def]

/-- The shift operators of a flat `q`-connection on the completed torus are
`Γ_i m = m + h x_i ∇_i m`. -/
theorem completedFraming_shift_apply (C : QConnection (completedFraming A K) M) (i : K) (m : M) :
    C.shift i m =
      m + (PowerSeries.X : A⟦X⟧) • (completedUnitX i : (LaurentRing A K)⟦X⟧ˣ) • C.nabla i m := by
  rw [C.shift_apply, completedFraming_smul_coord_smul]

/-- If `h` is regular on a module, then so is every `(q - 1) x_i`, since `x_i` is a unit. -/
theorem isSMulRegular_smul_completedFraming_coord
    (hM : IsSMulRegular M (PowerSeries.X : A⟦X⟧)) (i : K) :
    IsSMulRegular M
      (((1 + PowerSeries.X : A⟦X⟧) - 1) • (completedFraming A K).coord i) := by
  rw [add_sub_cancel_left]
  exact hM.smul ((isUnit_completedFraming_coord i).isSMulRegular M)

/-- For the completed torus, a family of semilinear automorphisms is a congruent family of shifts if
the operators commute and are congruent to the identity modulo `h`. -/
theorem isCongruentShift_completedFraming_iff
    {Γ : ∀ i, M ≃ₛₗ[((completedFraming A K).gamma i :
        (LaurentRing A K)⟦X⟧ →+* (LaurentRing A K)⟦X⟧)] M} :
    (completedFraming A K).IsCongruentShift Γ ↔
      (∀ i j m, Γ i (Γ j m) = Γ j (Γ i m)) ∧
        ∀ i m, ∃ n : M, (PowerSeries.X : A⟦X⟧) • n = Γ i m - m := by
  simpa only [add_sub_cancel_left] using
    (completedFraming A K).isCongruentShift_iff_of_isUnit isUnit_completedFraming_coord

omit [IsScalarTower A⟦X⟧ (LaurentRing A K)⟦X⟧ M] [Module (LaurentRing A K)⟦X⟧ M] in
/-- Since `q - 1 = h`, a derived `h`-complete module is derived `(q - 1)`-complete. -/
private theorem isDerivedComplete_span_sub_one
    (hc : IsDerivedComplete (Ideal.span {(PowerSeries.X : A⟦X⟧)}) M) :
    IsDerivedComplete (Ideal.span {(1 + PowerSeries.X : A⟦X⟧) - 1}) M := by
  rwa [add_sub_cancel_left]

/-- **Flat `q`-connections on the completed torus.** On a derived `h`-complete module over the
power series ring `A[x_i^{±1}]⟦h⟧`, for instance an `h`-adically complete one, on which `h` is
regular, a flat `q`-connection for `q = 1 + h` is the same as a commuting family of automorphisms
`Γ_i`, semilinear over the `q`-shifts `x_i ↦ q x_i` and congruent to the identity modulo `h`,
through `Γ_i = id + h x_i ∇_i`. -/
def completedConnectionEquiv (hM : IsSMulRegular M (PowerSeries.X : A⟦X⟧))
    (hc : IsDerivedComplete (Ideal.span {(PowerSeries.X : A⟦X⟧)}) M) :
    QConnection (completedFraming A K) M ≃
      {Γ : ∀ i, M ≃ₛₗ[((completedFraming A K).gamma i :
        (LaurentRing A K)⟦X⟧ →+* (LaurentRing A K)⟦X⟧)] M //
        (∀ i j m, Γ i (Γ j m) = Γ j (Γ i m)) ∧
          ∀ i m, ∃ n : M, (PowerSeries.X : A⟦X⟧) • n = Γ i m - m} :=
  (QConnection.equivShift (isSMulRegular_smul_completedFraming_coord hM)
    (isDerivedComplete_span_sub_one hc)).trans
    (Equiv.subtypeEquivRight fun _ ↦ isCongruentShift_completedFraming_iff)

section

variable (hM : IsSMulRegular M (PowerSeries.X : A⟦X⟧))
  (hc : IsDerivedComplete (Ideal.span {(PowerSeries.X : A⟦X⟧)}) M)

/-- The operators attached to a flat `q`-connection are its shift operators
`Γ_i = id + h x_i ∇_i`. -/
@[simp]
theorem coe_completedConnectionEquiv_apply (C : QConnection (completedFraming A K) M) (i : K)
    (m : M) : (completedConnectionEquiv hM hc C).val i m = C.shift i m := by
  simp [completedConnectionEquiv]

/-- The flat `q`-connection attached to a family of operators has these as its shift operators. -/
@[simp]
theorem completedConnectionEquiv_symm_shift
    (Γ : {Γ : ∀ i, M ≃ₛₗ[((completedFraming A K).gamma i :
        (LaurentRing A K)⟦X⟧ →+* (LaurentRing A K)⟦X⟧)] M //
        (∀ i j m, Γ i (Γ j m) = Γ j (Γ i m)) ∧
          ∀ i m, ∃ n : M, (PowerSeries.X : A⟦X⟧) • n = Γ i m - m}) (i : K) (m : M) :
    ((completedConnectionEquiv hM hc).symm Γ).shift i m = Γ.val i m := by
  rw [← coe_completedConnectionEquiv_apply hM hc, Equiv.apply_symm_apply]

end

/-! ### The underlying modified `q`-connection -/

section Modified

variable (hc : IsDerivedComplete (Ideal.span {(PowerSeries.X : A⟦X⟧)}) M)
  [Module (LaurentRing A⟦X⟧ K) M]
  (hL : ∀ (f : LaurentRing A⟦X⟧ K) (m : M), f • m = toCompleted A K f • m)

/-- The shift operator `Γ_i`, as a semilinear automorphism over the Laurent ring over `A⟦h⟧`. -/
private def laurentShiftEquiv (C : QConnection (completedFraming A K) M) (i : K) :
    M ≃ₛₗ[(qShift (completedParam A) i : LaurentRing A⟦X⟧ K →+* LaurentRing A⟦X⟧ K)] M :=
  { (C.shiftEquiv (isDerivedComplete_span_sub_one hc) i).toAddEquiv with
    map_smul' f m := by
      rw [hL, hL]
      simp }

private theorem laurentShiftEquiv_apply (C : QConnection (completedFraming A K) M) (i : K) (m : M) :
    laurentShiftEquiv hc hL C i m = C.shift i m :=
  C.shiftEquiv_apply (isDerivedComplete_span_sub_one hc) i m

/-- The **modified `q`-connection** underlying a flat `q`-connection on a derived `h`-complete
module over the completed torus: over the Laurent ring `A⟦h⟧[x_i^{±1}]`, which acts through
`TauCeti.LaurentRing.toCompleted`, the operators `Γ_i = id + h x_i ∇_i` are commuting invertible
semilinear operators over the `q`-shifts. -/
def toModifiedQConnection (C : QConnection (completedFraming A K) M) :
    ModifiedQConnection K (completedParam A) M where
  gamma := laurentShiftEquiv hc hL C
  gamma_comm i j m := by simp only [laurentShiftEquiv_apply, C.shift_comm i j]

@[simp]
theorem toModifiedQConnection_gamma (C : QConnection (completedFraming A K) M) (i : K) (m : M) :
    (toModifiedQConnection hc hL C).gamma i m = C.shift i m :=
  laurentShiftEquiv_apply hc hL C i m

/-- The modified derivatives `x_i⁻¹ (Γ_i - id)` of a flat `q`-connection on the completed torus are
`h ∇_i`. -/
@[simp]
theorem toModifiedQConnection_nabla [IsScalarTower A⟦X⟧ (LaurentRing A⟦X⟧ K) M]
    (C : QConnection (completedFraming A K) M) (i : K) (m : M) :
    (toModifiedQConnection hc hL C).nabla i m = (PowerSeries.X : A⟦X⟧) • C.nabla i m := by
  have h := C.inv_smul_shift_sub (s := i) (completedUnitX i) (by simp) m
  rw [add_sub_cancel_left, inv_smul_eq_iff, Units.smul_def, val_completedUnitX] at h
  rw [ModifiedQConnection.nabla_eq_iff, toModifiedQConnection_gamma, hL, toCompleted_X, h]

end Modified

/-! ### Checks -/

/-- The `q`-derivative at a negative exponent: `∇_i x_i⁻¹ = -q⁻¹ x_i⁻²`. -/
example (i : K) :
    (completedFraming A K).qDeriv i (PowerSeries.C (single (-Finsupp.single i 1) 1)) =
      -(((completedParam A)⁻¹ : A⟦X⟧ˣ) : A⟦X⟧) •
        PowerSeries.C (single (-Finsupp.single i 2) 1) := by
  have h : (((completedParam A)⁻¹ : A⟦X⟧ˣ) : A⟦X⟧) - 1 =
      PowerSeries.X * -(((completedParam A)⁻¹ : A⟦X⟧ˣ) : A⟦X⟧) := by
    linear_combination (completedParam A).mul_inv -
      (((completedParam A)⁻¹ : A⟦X⟧ˣ) : A⟦X⟧) * val_completedParam (A := A)
  rw [completedFraming_qDeriv_C_single_eq_iff, smul_smul, ← h, ← neg_add', ← Finsupp.single_add]
  simp

/-- The congruence modulo `h` is a condition: over `ℚ` in one coordinate, `Γ = 2 σ` is an invertible
semilinear operator, but it does not come from a flat `q`-connection, since `Γ 1 - 1 = 1` is not
divisible by `h`. -/
example : ∃ Γ : ∀ i, (LaurentRing ℚ Unit)⟦X⟧ ≃ₛₗ[((completedFraming ℚ Unit).gamma i :
      (LaurentRing ℚ Unit)⟦X⟧ →+* (LaurentRing ℚ Unit)⟦X⟧)] (LaurentRing ℚ Unit)⟦X⟧,
    (∀ i f, Γ i f = 2 * (completedFraming ℚ Unit).gamma i f) ∧
      ¬ (completedFraming ℚ Unit).IsCongruentShift Γ := by
  have h2 : IsUnit (2 : (LaurentRing ℚ Unit)⟦X⟧) := by
    rw [← map_ofNat (algebraMap ℚ (LaurentRing ℚ Unit)⟦X⟧) 2]
    exact (IsUnit.mk0 (2 : ℚ) two_ne_zero).map _
  refine ⟨fun i ↦ ((completedFraming ℚ Unit).gamma i :
    (LaurentRing ℚ Unit)⟦X⟧ ≃+* _).toSemilinearEquiv.trans (LinearEquiv.smulOfUnit h2.unit),
    fun i f ↦ rfl, fun h ↦ ?_⟩
  obtain ⟨n, hn⟩ := (isCongruentShift_completedFraming_iff.1 h).2 () 1
  -- `hn : h • n = 2 σ 1 - 1`, whose constant coefficients are `0` and `1`.
  replace hn : PowerSeries.X * n = 2 * (completedFraming ℚ Unit).gamma () 1 - 1 := by
    rwa [PowerSeries.X_smul_eq_X_mul] at hn
  have h0 := congrArg PowerSeries.constantCoeff hn
  norm_num at h0

end LaurentRing

end TauCeti
