/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Cartan.Exponents
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Sharp precision for the Cartan exponents

Let `g` be invertible over the fraction field of a discrete valuation ring with
uniformizer `π`. Perturb its entries by elements of the fractional ideal `π ^ m R`.
Every perturbation is invertible exactly when every Cartan exponent is strictly
less than `m`. At this precision the entire tuple of exponents is unchanged.

This allows poles in both the matrix and its inverse. For example, the exponents
`(-3, 2)` require precision 3 even though their sum is negative. At precision 2 one can
cancel the second diagonal entry in an adapted basis, or raise its exponent
to 3 to get another invertible lift with a different Smith type.
-/

public section

namespace Matrix.GeneralLinearGroup

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K] {n : ℕ} {ϖ : R} {π : Kˣ}
  (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) (g : GL (Fin n) K) {m : ℤ}

include hϖ hπ

/-- An upper bound for the Cartan exponents is a denominator bound for the inverse. -/
theorem forall_cartanExponents_le_iff :
    (∀ i, g.cartanExponents R i ≤ m) ↔
      ∀ i j, (π : K) ^ m * (g⁻¹).val i j ∈ Set.range (algebraMap R K) := by
  have he := cartanExponents_nonneg_iff (R := R) (scalar (Fin n) (π ^ m) * g⁻¹)
  simp only [cartanExponents_scalar_zpow_mul hϖ hπ, cartanExponents_inv, Units.val_mul,
    coe_scalar, Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul, Matrix.smul_apply,
    smul_eq_mul, Units.val_zpow_eq_zpow_val] at he
  rw [← he]
  simp only [neg_add_eq_sub, sub_nonneg]
  exact Fin.rev_surjective.forall

/-- A perturbation above all Cartan exponents is a regular change of frame on the right. -/
theorem exists_add_zpow_smul_eq_mul_map (hm : ∀ i, g.cartanExponents R i < m)
    (C : Matrix (Fin n) (Fin n) R) :
    ∃ u : GL (Fin n) R, g.val + (π : K) ^ m • C.map (algebraMap R K) =
      (g * map (algebraMap R K) u).val := by
  have he := (forall_cartanExponents_le_iff hϖ hπ g (m := m - 1)).mp
    (fun i ↦ Int.le_sub_one_of_lt (hm i))
  choose d hd using he
  let D := Matrix.of d
  have hD : D.map (algebraMap R K) = (π : K) ^ (m - 1) • (g⁻¹).val := by
    ext i j
    exact hd i j
  have hJ : ϖ ∈ Ring.jacobson R := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal, IsLocalRing.mem_maximalIdeal]
    exact hϖ.not_isUnit
  refine ⟨mk'' _ (isUnit_det_one_add_smul hJ (D * C)), ?_⟩
  rw [Units.val_mul, val_map_apply, val_mk'', Matrix.map_add _ (map_add _),
    Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.map_smulₛₗ _ (algebraMap R K) ϖ (fun a ↦ map_mul _ _ a),
    Matrix.map_mul, hD, hπ, mul_add, mul_one, mul_smul_comm, ← Matrix.mul_assoc,
    mul_smul_comm, ← Units.val_mul, mul_inv_cancel, Units.val_one, smul_mul_assoc, one_mul,
    smul_smul, mul_comm (π : K), ← zpow_add_one₀ π.ne_zero, sub_add_cancel]

/-- Scale the diagonal entries invisible at precision `m` by an integral factor. -/
private theorem exists_add_zpow_smul_eq_diagonal (m : ℤ) (r : R) :
    ∃ (C : Matrix (Fin n) (Fin n) R) (x y : GL (Fin n) R),
      g.val + (π : K) ^ m • C.map (algebraMap R K) =
        x.val.map (algebraMap R K) * Matrix.diagonal (fun i ↦
          if m ≤ g.cartanExponents R i then
            (π : K) ^ g.cartanExponents R i * algebraMap R K r
          else (π : K) ^ g.cartanExponents R i) * y.val.map (algebraMap R K) := by
  obtain ⟨x, y, hg⟩ := g.exists_eq_map_mul_diagGL_zpow_cartanExponents_mul_map hϖ hπ
  let a := g.cartanExponents R
  let d (i : Fin n) := if m ≤ a i then ϖ ^ (a i - m).toNat * (r - 1) else 0
  refine ⟨x.val * Matrix.diagonal d * y.val, x, y, ?_⟩
  have he := congrArg Units.val hg
  simp only [Units.val_mul, val_map_apply, coe_diagonal_apply, Units.val_zpow_eq_zpow_val] at he
  rw [he, Matrix.map_mul, Matrix.map_mul, ← smul_mul_assoc, ← mul_smul_comm,
    ← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_map (map_zero _),
    ← Matrix.diagonal_smul, Matrix.diagonal_add]
  congr 3
  funext i
  by_cases hi : m ≤ a i
  · simp only [Pi.smul_apply, d, a, ite_eq_left (show m ≤ g.cartanExponents R i from hi),
      map_mul, map_pow, hπ, map_sub, map_one, smul_eq_mul, ← mul_assoc, ← zpow_natCast,
      ← zpow_add₀ π.ne_zero]
    rw [show m + ((g.cartanExponents R i - m).toNat : ℤ) = g.cartanExponents R i by
      unfold a at hi; omega, mul_sub, mul_one, add_sub_cancel]
  · simp [d, a, show ¬m ≤ g.cartanExponents R i from hi]

/-- If the precision does not exceed an exponent, some allowed perturbation is singular.
In diagonal coordinates one can cancel the corresponding entry. -/
theorem exists_det_add_zpow_smul_eq_zero (i : Fin n) (hi : m ≤ g.cartanExponents R i) :
    ∃ C : Matrix (Fin n) (Fin n) R,
      (g.val + (π : K) ^ m • C.map (algebraMap R K)).det = 0 := by
  obtain ⟨C, x, y, he⟩ := g.exists_add_zpow_smul_eq_diagonal hϖ hπ m 0
  refine ⟨C, ?_⟩
  rw [he, det_mul, det_mul, det_diagonal, Finset.prod_eq_zero (Finset.mem_univ i), mul_zero,
    zero_mul]
  simp [hi]

/-- Sharp precision criterion for invertibility, allowing arbitrary integer exponents. -/
theorem forall_isUnit_add_zpow_smul_iff :
    (∀ C : Matrix (Fin n) (Fin n) R, IsUnit (g.val + (π : K) ^ m • C.map (algebraMap R K))) ↔
      ∀ i, g.cartanExponents R i < m := by
  constructor
  · intro h i
    by_contra! hi
    obtain ⟨C, hC⟩ := g.exists_det_add_zpow_smul_eq_zero hϖ hπ i hi
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (h C)).ne_zero hC
  · intro hm C
    obtain ⟨u, hu⟩ := g.exists_add_zpow_smul_eq_mul_map hϖ hπ hm C
    rw [hu]
    exact Units.isUnit _

/-- All invertible lifts of the given entries have the same ordered Cartan exponents
once the precision strictly exceeds every exponent. -/
theorem cartanExponents_eq_of_sub_eq_zpow_smul (hm : ∀ i, g.cartanExponents R i < m)
    {g' : GL (Fin n) K} {C : Matrix (Fin n) (Fin n) R}
    (h : g'.val - g.val = (π : K) ^ m • C.map (algebraMap R K)) :
    g'.cartanExponents R = g.cartanExponents R := by
  obtain ⟨u, hu⟩ := g.exists_add_zpow_smul_eq_mul_map hϖ hπ hm C
  rw [← h, add_sub_cancel] at hu
  rw [Units.ext hu, cartanExponents_mul_map_right]

/-- The same threshold is necessary even if all competing lifts must be invertible.
Multiplying the invisible diagonal entries by a uniformizer raises their exponents. -/
theorem forall_cartanExponents_eq_iff_forall_lt :
    (∀ (g' : GL (Fin n) K) (C : Matrix (Fin n) (Fin n) R),
      g'.val - g.val = (π : K) ^ m • C.map (algebraMap R K) →
        g'.cartanExponents R = g.cartanExponents R) ↔
      ∀ i, g.cartanExponents R i < m := by
  refine ⟨fun h i ↦ ?_, fun hm _ _ he ↦ g.cartanExponents_eq_of_sub_eq_zpow_smul hϖ hπ hm he⟩
  obtain ⟨C, x, y, he⟩ := g.exists_add_zpow_smul_eq_diagonal hϖ hπ m ϖ
  let b (j : Fin n) := if m ≤ g.cartanExponents R j then g.cartanExponents R j + 1
    else g.cartanExponents R j
  have hb : Monotone b := by
    intro j k hjk
    have := g.monotone_cartanExponents (R := R) hjk
    unfold b
    split_ifs <;> omega
  let g' := map (algebraMap R K) x * GeneralLinearGroup.diagonal (fun j ↦ π ^ b j) *
    map (algebraMap R K) y
  have he' : g'.val - g.val = (π : K) ^ m • C.map (algebraMap R K) := by
    rw [sub_eq_iff_eq_add', he]
    simp only [g', Units.val_mul, val_map_apply, coe_diagonal_apply, Units.val_zpow_eq_zpow_val]
    congr 3
    funext j
    simp only [b, hπ]
    split <;> simp [zpow_add_one₀ π.ne_zero]
  have htype := h g' C he'
  unfold g' at htype
  rw [cartanExponents_mul_map_right, cartanExponents_mul_map_left,
    cartanExponents_diagGL_zpow hϖ hπ hb] at htype
  have := congrFun htype i
  unfold b at this
  split at this <;> omega

end Matrix.GeneralLinearGroup
