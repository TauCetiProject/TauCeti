/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Meromorphic.LaurentSeries.Matrix
public import TauCeti.Analysis.Meromorphic.Rescale
public import TauCeti.LinearAlgebra.Matrix.Resonance
import TauCeti.Analysis.Normed.Field.ZPowers

/-!
# Horizontal maps of constant difference systems

A meromorphic germ matrix `H` from the constant system `A` to the constant system `B` is
horizontal when `H(qz) A = B H(z)`. Its Laurent coefficient in degree `k` intertwines
`q ^ k • A` and `B`. Over an algebraically closed field, if `q` has infinite multiplicative order
and `A` is invertible, there are only finitely many resonant degrees. Taking Laurent coefficients
gives a linear equivalence between horizontal germs and finite Laurent sums that satisfy the
degreewise intertwining equations, including for rectangular morphisms and Jordan blocks.
Degreewise intertwiners are closed under Laurent convolution and Laurent Kronecker products.

## References

* J. Sauloy, *Galois theory of fuchsian q-difference equations*, Ann. Sci. Éc. Norm. Sup.
  **36** (2003), 925–968, Lemma 2.1.3.2.
-/

public noncomputable section

open scoped Kronecker
open TauCeti meromorphicGerms

open Matrix (meromorphicLaurentCoeff meromorphicLaurentCoeff_apply
  meromorphicLaurentCoeff_injective)

namespace TauCeti.meromorphicGerms

variable {K m n : Type*} [NontriviallyNormedField K] [Fintype m] [Fintype n]

/-- Horizontality between constant matrices is equivalent to the twisted intertwining equation
in each Laurent degree. -/
theorem horizontal_iff_forall_meromorphicLaurentCoeff (q : Kˣ) (A : Matrix n n K)
    (B : Matrix m m K) (H : Matrix m n (meromorphicGerms K 0)) :
    H.map (rescale q) * A.map (algebraMap K _) = B.map (algebraMap K _) * H ↔
      ∀ k : ℤ, (q : K) ^ k • (H.meromorphicLaurentCoeff k * A) =
        B * H.meromorphicLaurentCoeff k := by
  rw [← meromorphicLaurentCoeff_injective.eq_iff, funext_iff]
  apply forall_congr'
  intro k
  rw [← Matrix.ext_iff, ← Matrix.ext_iff]
  simp only [meromorphicLaurentCoeff_apply, Matrix.mul_apply,
    Matrix.map_apply, Matrix.smul_apply, map_sum, map_mul, HahnSeries.coeff_sum,
    AlgHom.commutes, LaurentSeries.algebraMap_apply, HahnSeries.C_apply,
    HahnSeries.coeff_mul_single_zero, HahnSeries.single_zero_mul_eq_smul, HahnSeries.coeff_smul,
    laurentSeries_rescale, LaurentSeries.coeff_rescale, Units.val_zpow_eq_zpow_val, smul_eq_mul,
    Finset.mul_sum, mul_assoc]

/-- The submodule of horizontal germ matrices from the constant system `A` to `B`. -/
def horizontalSubmodule (q : Kˣ) (A : Matrix n n K) (B : Matrix m m K) :
    Submodule K (Matrix m n (meromorphicGerms K 0)) where
  carrier := {H | H.map (rescale q) * A.map (algebraMap K _) = B.map (algebraMap K _) * H}
  zero_mem' := by simp [Matrix.map_zero _ (map_zero _)]
  add_mem' {H G} hH hG := by
    simp only [Set.mem_ofPred_eq] at hH hG ⊢
    rw [Matrix.map_add _ (map_add _), Matrix.add_mul, Matrix.mul_add, hH, hG]
  smul_mem' c H hH := by
    simp only [Set.mem_ofPred_eq] at hH ⊢
    rw [Matrix.map_smul (rescale q) c (map_smul (rescale q) c),
      Matrix.smul_mul, Matrix.mul_smul, hH]

/-- Membership in the horizontal submodule is the constant-system morphism equation. -/
@[simp] theorem mem_horizontalSubmodule (q : Kˣ) (A : Matrix n n K) (B : Matrix m m K)
    (H : Matrix m n (meromorphicGerms K 0)) :
    H ∈ horizontalSubmodule q A B ↔
      H.map (rescale q) * A.map (algebraMap K _) = B.map (algebraMap K _) * H := (Iff.rfl)

/-- The submodule of finitely supported coefficients that intertwine the constant systems
`A` and `B` in each degree. -/
def horizontalLaurentSubmodule (q : Kˣ) (A : Matrix n n K) (B : Matrix m m K) :
    Submodule K (ℤ →₀ Matrix m n K) where
  carrier := {F | ∀ k : ℤ, (q : K) ^ k • (F k * A) = B * F k}
  zero_mem' := by simp
  add_mem' {F G} hF hG k := by
    simp only [Finsupp.add_apply, Matrix.add_mul, Matrix.mul_add, smul_add, hF k, hG k]
  smul_mem' c F hF k := by
    simp only [Finsupp.smul_apply, Matrix.smul_mul, Matrix.mul_smul,
      smul_comm ((q : K) ^ k) c, hF k]

/-- Membership in the Laurent submodule is the intertwining equation in every degree. -/
@[simp] theorem mem_horizontalLaurentSubmodule (q : Kˣ) (A : Matrix n n K) (B : Matrix m m K)
    (F : ℤ →₀ Matrix m n K) :
    F ∈ horizontalLaurentSubmodule q A B ↔
      ∀ k : ℤ, (q : K) ^ k • (F k * A) = B * F k := (Iff.rfl)

/-- In the degree-`k` coefficient of a Laurent convolution, `q ^ k` splits into the factors `q ^ i`
and `q ^ (k - i)` acting on the degrees `i` and `k - i` of the two factors. -/
private theorem zpow_smul_eq_zpow_smul_zpow_sub_smul {V : Type*} [AddCommMonoid V] [Module K V]
    (q : Kˣ) (k i : ℤ) (v : V) : (q : K) ^ k • v = (q : K) ^ i • (q : K) ^ (k - i) • v := by
  rw [← mul_smul, ← zpow_add₀ (Units.ne_zero q), add_sub_cancel]

/-- The Laurent convolution of two degreewise intertwiners of constant systems is a degreewise
intertwiner of the outer systems. -/
theorem laurentMul_mem_horizontalLaurentSubmodule {q : Kˣ} {l : Type*} [Fintype l]
    {A : Matrix l l K} {B : Matrix n n K} {C : Matrix m m K}
    {F : ℤ →₀ Matrix m n K} {G : ℤ →₀ Matrix n l K}
    (hF : F ∈ horizontalLaurentSubmodule q B C) (hG : G ∈ horizontalLaurentSubmodule q A B) :
    F.laurentMul G ∈ horizontalLaurentSubmodule q A C := by
  rw [mem_horizontalLaurentSubmodule] at hF hG ⊢
  intro k
  rw [Finsupp.laurentMul_apply, Matrix.sum_mul, Finset.smul_sum, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [zpow_smul_eq_zpow_smul_zpow_sub_smul q k i, Matrix.mul_assoc, ← Matrix.mul_smul, hG,
    ← Matrix.mul_assoc, ← Matrix.smul_mul, hF, Matrix.mul_assoc]

/-- The Laurent Kronecker product of two degreewise intertwiners of constant systems is a
degreewise intertwiner of the Kronecker product systems. -/
theorem laurentKronecker_mem_horizontalLaurentSubmodule {q : Kˣ} {m' n' : Type*}
    [Fintype m'] [Fintype n']
    {A₁ : Matrix n n K} {B₁ : Matrix m m K} {A₂ : Matrix n' n' K} {B₂ : Matrix m' m' K}
    {F : ℤ →₀ Matrix m n K} {G : ℤ →₀ Matrix m' n' K}
    (hF : F ∈ horizontalLaurentSubmodule q A₁ B₁)
    (hG : G ∈ horizontalLaurentSubmodule q A₂ B₂) :
    F.laurentKronecker G ∈ horizontalLaurentSubmodule q (A₁ ⊗ₖ A₂) (B₁ ⊗ₖ B₂) := by
  rw [mem_horizontalLaurentSubmodule] at hF hG ⊢
  intro k
  rw [Finsupp.laurentKronecker_apply, Matrix.sum_mul, Finset.smul_sum, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [zpow_smul_eq_zpow_smul_zpow_sub_smul q k i, ← Matrix.mul_kronecker_mul,
    ← Matrix.kronecker_smul, ← Matrix.smul_kronecker, hF, hG, Matrix.mul_kronecker_mul]

variable [DecidableEq m] [DecidableEq n] [IsAlgClosed K]

/-- If a horizontal matrix has a nonzero coefficient at a given degree, that degree is resonant. -/
theorem exists_mul_mem_spectrum_of_meromorphicLaurentCoeff_ne_zero {q : Kˣ} {A : Matrix n n K}
    {B : Matrix m m K} {H : Matrix m n (meromorphicGerms K 0)}
    (h : H.map (rescale q) * A.map (algebraMap K _) = B.map (algebraMap K _) * H)
    {k : ℤ} (hk : meromorphicLaurentCoeff H k ≠ 0) :
    ∃ a ∈ spectrum K A, (q : K) ^ k * a ∈ spectrum K B := by
  have hcoeff := (horizontal_iff_forall_meromorphicLaurentCoeff q A B H).mp h k
  rw [← Units.val_zpow_eq_zpow_val] at hcoeff ⊢
  exact (Matrix.exists_ne_zero_smul_mul_eq_mul_iff (q ^ k) A B).mp
    ⟨meromorphicLaurentCoeff H k, hk, hcoeff⟩

/-- **Laurent classification of horizontal maps.** Over an algebraically closed field, for an
infinite-order dilation and an invertible constant source matrix, taking Laurent coefficients
gives a linear equivalence between horizontal meromorphic germ matrices and finitely supported
families satisfying the intertwining equation in each degree. The inverse evaluates a finite
Laurent sum. -/
def horizontalLaurentEquiv (q : Kˣ) (hq : ¬ IsOfFinOrder q) (A : Matrix n n K)
    (hA : IsUnit A) (B : Matrix m m K) :
    horizontalSubmodule q A B ≃ₗ[K] horizontalLaurentSubmodule q A B where
  toFun H := ⟨Finsupp.ofSupportFinite (meromorphicLaurentCoeff H.val)
      ((Matrix.finite_resonantExponents q hq A hA B).subset fun _ hk ↦
        exists_mul_mem_spectrum_of_meromorphicLaurentCoeff_ne_zero H.property hk),
      (horizontal_iff_forall_meromorphicLaurentCoeff q A B H.val).mp H.property⟩
  invFun F := ⟨matrixOfLaurentCoeffs F.val,
    (horizontal_iff_forall_meromorphicLaurentCoeff q A B _).mpr (by
      simpa only [meromorphicLaurentCoeff_matrixOfLaurentCoeffs] using
        (mem_horizontalLaurentSubmodule q A B F.val).mp F.property)⟩
  left_inv H := by
    apply Subtype.ext
    apply meromorphicLaurentCoeff_injective
    funext k
    exact meromorphicLaurentCoeff_matrixOfLaurentCoeffs _ k
  right_inv F :=
    Subtype.ext (Finsupp.ext (meromorphicLaurentCoeff_matrixOfLaurentCoeffs F.val))
  map_add' H G := Subtype.ext (Finsupp.ext fun k ↦ Matrix.meromorphicLaurentCoeff_add H.val G.val k)
  map_smul' c H := Subtype.ext (Finsupp.ext fun k ↦ Matrix.meromorphicLaurentCoeff_smul c H.val k)

/-- The forward horizontal equivalence takes the Laurent coefficient in the specified degree. -/
@[simp] theorem horizontalLaurentEquiv_apply (q : Kˣ) (hq : ¬ IsOfFinOrder q) (A : Matrix n n K)
    (hA : IsUnit A) (B : Matrix m m K) (H) (k : ℤ) :
    (horizontalLaurentEquiv q hq A hA B H).val k = meromorphicLaurentCoeff H.val k := (rfl)

/-- The inverse horizontal equivalence evaluates the Laurent sum of the coefficient matrices. -/
@[simp] theorem horizontalLaurentEquiv_symm_val (q : Kˣ) (hq : ¬ IsOfFinOrder q)
    (A : Matrix n n K) (hA : IsUnit A) (B : Matrix m m K) (F) :
    ((horizontalLaurentEquiv q hq A hA B).symm F).val = matrixOfLaurentCoeffs F.val := (rfl)

/-- Over an algebraically closed field, if both constant spectra lie in the fundamental annulus
`‖q‖ < ‖a‖ ≤ 1`, every horizontal germ matrix is the scalar extension of a unique constant
intertwiner. -/
theorem horizontal_iff_existsUnique_constantMatrix (q : Kˣ) (hq : ‖(q : K)‖ < 1)
    (A : Matrix n n K) (B : Matrix m m K)
    (hA : ∀ a ∈ spectrum K A, ‖(q : K)‖ < ‖a‖ ∧ ‖a‖ ≤ 1)
    (hB : ∀ b ∈ spectrum K B, ‖(q : K)‖ < ‖b‖ ∧ ‖b‖ ≤ 1)
    (H : Matrix m n (meromorphicGerms K 0)) :
    H.map (rescale q) * A.map (algebraMap K _) = B.map (algebraMap K _) * H ↔
      ∃! X : Matrix m n K, X * A = B * X ∧ H = X.map (algebraMap K _) := by
  constructor
  · intro h
    let X := meromorphicLaurentCoeff H 0
    have hX : X * A = B * X := by
      simpa using (horizontal_iff_forall_meromorphicLaurentCoeff q A B H).mp h 0
    have hvanish (k : ℤ) (hk : k ≠ 0) : meromorphicLaurentCoeff H k = 0 := by
      by_contra hne
      obtain ⟨a, ha, hb⟩ := exists_mul_mem_spectrum_of_meromorphicLaurentCoeff_ne_zero h hne
      have ha' := hA a ha
      have ha₀ : a ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt ((norm_nonneg _).trans_lt ha'.1))
      -- Both degree k and degree zero put a in the same fundamental annulus.
      obtain ⟨d, -, hd⟩ := existsUnique_norm_zpow_mul_mem_Ioc q (Units.mk0 a ha₀) hq
      have hk' : k = d := hd k (by simpa only [Units.val_mul, Units.val_zpow_eq_zpow_val,
        Units.val_mk0] using (hB _ hb))
      have hzero : (0 : ℤ) = d := hd 0 (by simpa using ha')
      exact hk (hk'.trans hzero.symm)
    have hEval : H = X.map (algebraMap K _) := by
      apply meromorphicLaurentCoeff_injective
      funext k
      rw [Matrix.meromorphicLaurentCoeff_map_algebraMap]
      rcases eq_or_ne k 0 with rfl | hk
      · simp [X]
      · simp [hvanish k hk, hk]
    refine ⟨X, ⟨hX, hEval⟩, fun Y hY ↦ ?_⟩
    exact Matrix.map_injective (algebraMap K (meromorphicGerms K 0)).injective
      (hY.2.symm.trans hEval)
  · rintro ⟨X, ⟨hX, rfl⟩, _⟩
    have hres : (X.map (algebraMap K _)).map (rescale q) = X.map (algebraMap K _) :=
      Matrix.ext fun i j ↦ (rescale q).commutes (X i j)
    rw [hres, ← Matrix.map_mul, ← Matrix.map_mul, hX]

end TauCeti.meromorphicGerms
