/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.WeightedAdjointPairing.Algebra

/-!
# Concomitant continuation and low-order formulas

The exact concomitant of a monic changing-weight Serre operator is constant on connected
solution domains. Its invariant matrix identifies the adjoint continuation, with explicit
orders zero, one and two included.
-/

public section

open Complex UpperHalfPlane Derivative Filter
open scoped Manifold Matrix MatrixGroups Topology

namespace ModularForm

open scoped UpperHalfPlane

noncomputable section

local notation:max "𝒟" => (fun (k : ℂ) (r : ℕ) (f : ℍ → ℂ) =>
  Nat.rec (motive := fun _ => ℍ → ℂ) f
    (fun n g => serreDerivative (k + 2 * (n : ℂ)) g) r)

/-- Continuation of two indexed families by matrices `A` and `B`, together with invariance of a
bilinear pairing, gives the exact matrix identity `Aᵀ P B = P`. -/
theorem _root_.LinearMap.BilinForm.transpose_mul_basisPairingMatrix_mul_eq {s : ℕ}
    (β : LinearMap.BilinForm ℂ (Fin s → ℂ))
    (u v : Fin s → (Fin s → ℂ)) (A B : Matrix (Fin s) (Fin s) ℂ)
    (hInv : ∀ i j,
      β (∑ a, A a i • u a) (∑ b, B b j • v b) = β (u i) (v j)) :
    Aᵀ * LinearMap.toMatrix₂Aux ℂ u v β * B = LinearMap.toMatrix₂Aux ℂ u v β := by
  rw [Matrix.mul_assoc]
  ext i j
  have h := hInv i j
  simp only [map_sum, LinearMap.map_smulₛₗ, RingHom.id_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at h
  simp_rw [Finset.mul_sum] at h
  rw [Finset.sum_comm] at h
  simpa only [Matrix.mul_apply, Matrix.transpose_apply,
    LinearMap.toMatrix₂Aux_apply, Finset.mul_sum, mul_assoc,
    mul_left_comm, mul_comm] using h

/-- An invariant nonsingular constant pairing matrix identifies the partner continuation matrix
with the precise contragredient of the original continuation matrix, conjugated by the pairing.
This is the basis-dependent matrix form of the contragredient representation. -/
theorem contragredientMatrix_eq_of_pairing_invariant {s : ℕ}
    (A B P : Matrix (Fin s) (Fin s) ℂ)
    (hA : A.det ≠ 0) (hP : P.det ≠ 0)
    (hInv : Aᵀ * P * B = P) :
    B = P⁻¹ * (A⁻¹)ᵀ * P := by
  have hAunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have hATunit : IsUnit Aᵀ.det := by
    simpa using hAunit
  have hPunit : IsUnit P.det := isUnit_iff_ne_zero.mpr hP
  calc
    B = P⁻¹ * (P * B) := by
      symm
      exact P.nonsing_inv_mul_cancel_left B hPunit
    _ = P⁻¹ * (Aᵀ⁻¹ * (Aᵀ * (P * B))) := by
      rw [Aᵀ.nonsing_inv_mul_cancel_left (P * B) hATunit]
    _ = P⁻¹ * (Aᵀ⁻¹ * P) := by
      rw [show Aᵀ * (P * B) = P by rw [← Matrix.mul_assoc, hInv]]
    _ = P⁻¹ * (A⁻¹)ᵀ * P := by
      rw [← Matrix.transpose_nonsing_inv]
      simp only [Matrix.mul_assoc]

/-- The operator concomitant is holomorphic when the coefficients and both entries are. -/
theorem ChangingSerreOperator.concomitant_mdifferentiable {s : ℕ}
    (L : (Fin (s + 1) → ℍ → ℂ)) (k : ℂ) {y z : ℍ → ℂ}
    (hL : ∀ l, MDiff (L l)) (hy : MDiff y) (hz : MDiff z) :
    MDiff (ChangingSerreOperator.concomitant L k y z) := by
  rw [ChangingSerreOperator.concomitant]
  exact MDifferentiable.sum fun l _ ↦
    serreLagrangeConcomitant_mdifferentiable k ((l : ℕ) + 1) ((hL (Fin.succ l)).mul hz) hy

/-- Termwise Green identity for the complete operator concomitant. -/
theorem ChangingSerreOperator.serreDerivative_concomitant_eq_sum {s : ℕ}
    (L : (Fin (s + 1) → ℍ → ℂ)) (k : ℂ) {y z : ℍ → ℂ}
    (hL : ∀ l, MDiff (L l)) (hy : MDiff y) (hz : MDiff z) :
    serreDerivative 0 (ChangingSerreOperator.concomitant L k y z) =
      ∑ l : Fin s, (
        (L (Fin.succ l) * z) * 𝒟 k ((l : ℕ) + 1) y -
          (-1 : ℂ) ^ ((l : ℕ) + 1) •
            (𝒟 (2 - k - 2 * (((l : ℕ) + 1 : ℕ) : ℂ)) ((l : ℕ) + 1)
              (L (Fin.succ l) * z) * y)) := by
  rw [ChangingSerreOperator.concomitant, serreDerivative_finsetSum Finset.univ]
  · apply Finset.sum_congr rfl
    intro l _
    exact serreDerivative_serreLagrangeConcomitant k ((l : ℕ) + 1)
      ((hL (Fin.succ l)).mul hz) hy
  · intro l _
    exact serreLagrangeConcomitant_mdifferentiable k ((l : ℕ) + 1)
      ((hL (Fin.succ l)).mul hz) hy

/-- Exact weighted Lagrange identity for a changing-weight Serre operator. -/
theorem ChangingSerreOperator.serreDerivative_concomitant {s : ℕ}
    (L : (Fin (s + 1) → ℍ → ℂ)) (k : ℂ) {y z : ℍ → ℂ}
    (hL : ∀ l, MDiff (L l)) (hy : MDiff y) (hz : MDiff z) :
    serreDerivative 0 (ChangingSerreOperator.concomitant L k y z) =
      z * (∑ l : Fin (s + 1), L l * 𝒟 k l y) -
        y * ChangingSerreOperator.weightedAdjoint L k z := by
  rw [ChangingSerreOperator.serreDerivative_concomitant_eq_sum L k hL hy hz]
  rw [ChangingSerreOperator.weightedAdjoint]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.sum_sub_distrib]
  push_cast
  calc
    _ = (∑ l : Fin s, (L (Fin.succ l) * z) * 𝒟 k ((l : ℕ) + 1) y) -
        ∑ l : Fin s, (-1 : ℂ) ^ ((l : ℕ) + 1) •
          (𝒟 (2 - k - 2 * ((l : ℕ) + 1)) ((l : ℕ) + 1)
            (L (Fin.succ l) * z) * y) := rfl
    _ = z * (∑ l : Fin s, L (Fin.succ l) * 𝒟 k ((l : ℕ) + 1) y) -
        y * (∑ l : Fin s, (-1 : ℂ) ^ ((l : ℕ) + 1) •
          𝒟 (2 - k - 2 * ((l : ℕ) + 1)) ((l : ℕ) + 1)
            (L (Fin.succ l) * z)) := by
      congr 1
      · rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro l _
        ext x
        simp only [Pi.mul_apply]
        ring
      · rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro l _
        ext x
        simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
        ring
    _ = _ := by
      simp only [Nat.rec_zero, Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero,
        pow_zero, one_smul]
      let AL := ∑ l : Fin s, L (Fin.succ l) *
        serreDerivative (k + 2 * (l : ℕ)) (𝒟 k l y)
      let AR := ∑ l : Fin s, L (Fin.succ l) * 𝒟 k ((l : ℕ) + 1) y
      let BL := ∑ l : Fin s, (-1 : ℂ) ^ ((l : ℕ) + 1) •
        serreDerivative (2 - k - 2 * ((l : ℕ) + 1) + 2 * (l : ℕ))
          (𝒟 (2 - k - 2 * ((l : ℕ) + 1)) l (L (Fin.succ l) * z))
      let BR := ∑ l : Fin s, (-1 : ℂ) ^ ((l : ℕ) + 1) •
        𝒟 (2 - k - 2 * ((l : ℕ) + 1)) ((l : ℕ) + 1) (L (Fin.succ l) * z)
      have hA : AL = AR := rfl
      have hB : BL = BR := rfl
      simp only [Fin.val_succ]
      push_cast
      change z * AL - y * BL = z * (L 0 * y + AR) - y * (L 0 * z + BR)
      rw [hA, hB]
      ring

/-- The Lagrange identity written with the normalized derivative `D`. -/
theorem ChangingSerreOperator.normalizedDeriv_concomitant {s : ℕ}
    (L : (Fin (s + 1) → ℍ → ℂ)) (k : ℂ) {y z : ℍ → ℂ}
    (hL : ∀ l, MDiff (L l)) (hy : MDiff y) (hz : MDiff z) :
    D (ChangingSerreOperator.concomitant L k y z) =
      z * (∑ l : Fin (s + 1), L l * 𝒟 k l y) -
        y * ChangingSerreOperator.weightedAdjoint L k z := by
  rw [← ChangingSerreOperator.serreDerivative_concomitant L k hL hy hz]
  rw [serreDerivative_eq]
  ext x
  simp

/-- A solution and an adjoint solution have a concomitant with zero normalized derivative. -/
theorem ChangingSerreOperator.normalizedDeriv_concomitant_eq_zero {s : ℕ}
    (L : (Fin (s + 1) → ℍ → ℂ)) (k : ℂ) {y z : ℍ → ℂ}
    (hL : ∀ l, MDiff (L l)) (hy : MDiff y) (hz : MDiff z)
    (hySol : (∑ l : Fin (s + 1), L l * 𝒟 k l y) = 0)
    (hzSol : ChangingSerreOperator.weightedAdjoint L k z = 0) :
    D (ChangingSerreOperator.concomitant L k y z) = 0 := by
  rw [ChangingSerreOperator.normalizedDeriv_concomitant L k hL hy hz, hySol, hzSol]
  simp

/-- On a connected regular domain, a solution and an adjoint solution have constant
concomitant. -/
theorem ChangingSerreOperator.concomitant_eq_on_connected {s : ℕ}
    (L : (Fin (s + 1) → ℍ → ℂ)) (k : ℂ) {y z : ℍ → ℂ} {V : Set ℂ}
    (hVopen : IsOpen V) (hVconn : IsPreconnected V)
    (hVsub : V ⊆ upperHalfPlaneSet)
    (hL : ∀ l, MDiff (L l)) (hy : MDiff y) (hz : MDiff z)
    (hySol : (∑ l : Fin (s + 1), L l * 𝒟 k l y) = 0)
    (hzSol : ChangingSerreOperator.weightedAdjoint L k z = 0)
    {x w : ℂ} (hx : x ∈ V) (hw : w ∈ V) :
    (ChangingSerreOperator.concomitant L k y z ∘ ofComplex) x =
      (ChangingSerreOperator.concomitant L k y z ∘ ofComplex) w := by
  apply hVopen.is_const_of_deriv_eq_zero hVconn
      ((UpperHalfPlane.mdifferentiable_iff.mp
        (ChangingSerreOperator.concomitant_mdifferentiable L k hL hy hz)).mono hVsub)
  · intro u hu
    have hupos : 0 < u.im := hVsub hu
    have hD := congrFun
      (ChangingSerreOperator.normalizedDeriv_concomitant_eq_zero L k hL hy hz hySol hzSol)
        ⟨u, hupos⟩
    rw [normalizedDerivOfComplex] at hD
    exact (mul_eq_zero.mp hD).resolve_left (inv_ne_zero Complex.two_pi_I_ne_zero)
  · exact hx
  · exact hw

/-- For actual scalar solutions, covariance and constancy derive preservation of the
concomitant under simultaneous `Γ` continuation.  In particular, pairing preservation is a
consequence of the differential equation and the slash laws, rather than an extra hypothesis. -/
theorem ChangingSerreOperator.concomitant_slash_eq_of_solutions {s : ℕ}
    (L : (Fin (s + 1) → ℍ → ℂ)) (k : ℤ) {y z : ℍ → ℂ}
    (hL : ∀ l, MDiff (L l)) (hy : MDiff y) (hz : MDiff z)
    (hySol : (∑ l : Fin (s + 1), L l * 𝒟 k l y) = 0)
    (hzSol : ChangingSerreOperator.weightedAdjoint L k z = 0)
    {γ : SL(2, ℤ)}
    (hLInv : ∀ l : Fin (s + 1),
      L l ∣[((2 * (s - (l : ℕ)) : ℕ) : ℤ)] γ = L l) (x : ℍ) :
    ChangingSerreOperator.concomitant L (k : ℂ) (y ∣[k] γ) (z ∣[2 - k - 2 * s] γ) x =
      ChangingSerreOperator.concomitant L (k : ℂ) y z x := by
  have hcov := congrFun (ChangingSerreOperator.concomitant_slash_equivariant L k hL hy hz hLInv) x
  rw [_root_.ModularForm.SL_slash_apply] at hcov
  simp only [neg_zero, zpow_zero, mul_one] at hcov
  have hconst := ChangingSerreOperator.concomitant_eq_on_connected L (k : ℂ)
    isOpen_upperHalfPlaneSet (convex_halfSpace_im_gt 0).isPreconnected subset_rfl
    hL hy hz hySol hzSol
    (x := ((γ • x : ℍ) : ℂ)) (w := (x : ℂ)) (γ • x).im_pos x.im_pos
  simp only [Function.comp_apply, ofComplex_apply] at hconst
  exact hcov.symm.trans hconst

@[simp]
theorem ChangingSerreOperator.concomitant_zero (L : (Fin (0 + 1) → ℍ → ℂ)) (k : ℂ)
    (y z : ℍ → ℂ) : ChangingSerreOperator.concomitant L k y z = 0 := by
  simp [ChangingSerreOperator.concomitant]

@[simp]
theorem ChangingSerreOperator.concomitant_one (L : (Fin (1 + 1) → ℍ → ℂ)) (k : ℂ)
    (y z : ℍ → ℂ) : ChangingSerreOperator.concomitant L k y z = L 1 * z * y := by
  simp [ChangingSerreOperator.concomitant, serreLagrangeConcomitant]

/-- For a first-order operator with top coefficient one, the concomitant is `z y`. -/
theorem ChangingSerreOperator.concomitant_one_of_top_eq_one
    (L : (Fin (1 + 1) → ℍ → ℂ)) (k : ℂ) (y z : ℍ → ℂ) (hL : L 1 = 1) :
    ChangingSerreOperator.concomitant L k y z = z * y := by
  rw [ChangingSerreOperator.concomitant_one]
  rw [hL]
  ext x
  simp [mul_comm]

@[simp]
theorem ChangingSerreOperator.weightedAdjoint_zero (L : (Fin (0 + 1) → ℍ → ℂ)) (k : ℂ)
    (z : ℍ → ℂ) : ChangingSerreOperator.weightedAdjoint L k z = L 0 * z := by
  simp [ChangingSerreOperator.weightedAdjoint]

/-- The first-order weighted adjoint has the expected minus sign and partner weight `-k`. -/
theorem ChangingSerreOperator.weightedAdjoint_one (L : (Fin (1 + 1) → ℍ → ℂ)) (k : ℂ)
    (z : ℍ → ℂ) :
    ChangingSerreOperator.weightedAdjoint L k z = L 0 * z - serreDerivative (-k) (L 1 * z) := by
  simp [ChangingSerreOperator.weightedAdjoint, Fin.sum_univ_succ]
  ring

/-- For a monic first-order operator, the adjoint is `L₀ z - ∂₋ₖ z`. -/
theorem ChangingSerreOperator.weightedAdjoint_one_of_monic
    (L : (Fin (1 + 1) → ℍ → ℂ)) (k : ℂ) (z : ℍ → ℂ)
    (hL : L ⟨1, Nat.lt_add_one 1⟩ = 1) :
    ChangingSerreOperator.weightedAdjoint L k z = L 0 * z - serreDerivative (-k) z := by
  rw [ChangingSerreOperator.weightedAdjoint_one L k z]
  have htop : L 1 = 1 := by
    simpa using hL
  rw [htop]
  simp

/-- The second-order weighted adjoint, retaining the nonconstant middle coefficient inside the
Serre derivative. -/
theorem ChangingSerreOperator.weightedAdjoint_two (L : (Fin (2 + 1) → ℍ → ℂ)) (k : ℂ)
    (z : ℍ → ℂ) :
    ChangingSerreOperator.weightedAdjoint L k z =
      L 0 * z - serreDerivative (-k) (L 1 * z) +
        𝒟 (-2 - k) 2 (L 2 * z) := by
  rw [ChangingSerreOperator.weightedAdjoint_eq_lower_add_top L k z, Fin.sum_univ_two]
  simp only [Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero, pow_zero, one_smul,
    Fin.val_one, Nat.cast_one, mul_one, pow_one, neg_one_smul]
  norm_num [Nat.rec]
  rw [show (2 : ℂ) - k - 4 = -2 - k by ring]
  ring

/-- The monic second-order weighted adjoint has top term `∂₋₂₋ₖ² z`. -/
theorem ChangingSerreOperator.weightedAdjoint_two_of_monic
    (L : (Fin (2 + 1) → ℍ → ℂ)) (k : ℂ) (z : ℍ → ℂ)
    (hL : L ⟨2, Nat.lt_add_one 2⟩ = 1) :
    ChangingSerreOperator.weightedAdjoint L k z =
      L 0 * z - serreDerivative (-k) (L 1 * z) +
        𝒟 (-2 - k) 2 z := by
  rw [ChangingSerreOperator.weightedAdjoint_two L k z]
  have htop : L 2 = 1 := by
    simpa using hL
  rw [htop]
  simp

end

end ModularForm
