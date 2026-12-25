/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import TauCeti.Analysis.ODE.Complex.IrregularSingularity.BlockSplitting
import TauCeti.Analysis.ODE.Complex.IrregularSingularity.LaurentClassification
import TauCeti.LinearAlgebra.Matrix.Charpoly.Sylvester
import TauCeti.RingTheory.PowerSeries.DifferentialEquation
import TauCeti.RingTheory.PowerSeries.Matrix.Basic

/-!
# The formal normal form of a system at an irregular singular point

Let `X^(r+1) Y′ = A Y` be a linear system of Poincaré rank `r ≥ 1` over a commutative `ℚ`-algebra
`R`, whose leading term `A(0)` is diagonal with differences of diagonal entries that are units of
`R`; for `R = ℂ` this says that the leading eigenvalues are distinct. This file proves that there is
exactly one formal gauge transformation `T` with `T(0) = 1` carrying a diagonal system
`diag(Λ₁, …, Λₙ)` with polynomial entries `Λⱼ` of degree at most `r` to the system `A`
(`TauCeti.existsUnique_formalNormalForm`), and that then `Λⱼ(0) = A(0)ⱼⱼ`. The normal form `Λ`
carries the formal invariants of the system: its exponential part and its exponent of formal
monodromy, which `TauCeti.formallyEquivalent_iff` compares; the gauge `T` is the formal series
which sectorial solutions realize asymptotically.

Existence: the formal block splitting for the partition of the indices into singletons
(`TauCeti.existsUnique_formalBlockSplitting`) gives a gauge to a diagonal system
`diag(b₁, …, bₙ)` of power series. Writing `bⱼ = Λⱼ + X^(r+1) eⱼ` with `Λⱼ` the truncation of `bⱼ`
at degree `r`, the diagonal gauge `diag(t₁, …, tₙ)` with `tⱼ′ = eⱼ tⱼ`, `tⱼ(0) = 1`, which needs
division by integers, carries `diag(Λ)` to `diag(b)`.

Uniqueness: for two solutions `(T, Λ)` and `(T', Λ')`, the matrix `M = T⁻¹ T'` is a gauge
transformation from `diag(Λ')` to `diag(Λ)` with `M(0) = 1`, that is
`X^(r+1) Mᵢⱼ′ = (Λᵢ - Λ'ⱼ) Mᵢⱼ` entrywise. On the diagonal, the coefficients of `Λᵢ - Λ'ᵢ` of
order at most `r` vanish one after another
(`TauCeti.eq_zero_of_X_pow_mul_derivative_eq_coe_mul`), so `Λ = Λ'`. Then `M` is a self-gauge of
the normal form, hence constant diagonal by its isotropy over the Laurent series
(`TauCeti.laurentNormalForm_isotropy_iff`, which needs `r ≥ 1` and the differences `Λᵢ(0) - Λⱼ(0)`
to be regular), and `M(0) = 1` gives `M = 1`.

## Main definitions

* `TauCeti.normalFormMatrix Λ`: the diagonal matrix `diag(Λ₁, …, Λₙ)` of power series.

## Main results

* `TauCeti.eq_zero_of_X_pow_mul_derivative_eq_coe_mul`: a scalar equation `X^(r+1) t′ = c t` with
  `deg c ≤ r` and `t(0)` regular forces `c = 0`.
* `TauCeti.isFormalGauge_diagonal_iff`: the gauge equation between diagonal systems is entrywise.
* `TauCeti.eq_of_isFormalGauge_normalFormMatrix`: two normal forms of degree at most `r` related by
  a gauge transformation with regular diagonal constant terms are equal.
* `TauCeti.eq_one_of_isFormalGauge_normalFormMatrix`: a self-gauge `M` of a normal form with
  `M(0) = 1` is the identity, when `r ≥ 1` and the differences `Λᵢ(0) - Λⱼ(0)` are regular.
* `TauCeti.IsFormalGauge.coeff_zero_eq`: a normal form reached by a gauge with `T(0) = 1` has
  `Λᵢ(0) = A(0)ᵢᵢ`.
* `TauCeti.existsUnique_formalNormalForm`: the formal normal form and its gauge exist and are
  unique.
* `TauCeti.existsUnique_formalNormalForm_of_conj`: the case of a leading term that is
  diagonalized by a constant invertible matrix `P`; the gauge then has constant term `P`.
* `TauCeti.not_exists_formalNormalForm_dualNumber`: over the dual numbers, a leading difference
  that is nonzero but not a unit admits no normal form.

## References

* M. Loday-Richaud, *Divergent Series, Summability and Resurgence II: Simple and Multiple
  Summability*, Lecture Notes in Mathematics 2154, Springer, 2016, Theorem 3.3.1, p. 72, and the
  homological system (3.8), p. 76, in the unramified case with distinct leading eigenvalues; the
  coefficients in a `ℚ`-algebra are an adaptation, with the same proof.
* W. Wasow, *Linear Turning Point Theory*, Applied Mathematical Sciences 54, Springer, 1985, §2.3:
  the formal block diagonalization on which the existence rests.
-/

public section

open Finset Matrix PowerSeries
open scoped LaurentSeries Polynomial

namespace TauCeti

variable {R ι : Type*}

/-! ### Scalar equations -/

section Scalar

variable [CommSemiring R]

/-- If `X^(r+1) t′ = c t` for a polynomial `c` of degree at most `r` and a power series `t` whose
constant coefficient is not a zero divisor, then `c = 0`. -/
theorem eq_zero_of_X_pow_mul_derivative_eq_coe_mul {r : ℕ} {c : R[X]} (hc : c.natDegree ≤ r)
    {t : R⟦X⟧} (ht : IsLeftRegular (constantCoeff t)) (h : X ^ (r + 1) * d⁄dX t = (c : R⟦X⟧) * t) :
    c = 0 := by
  ext k
  rw [Polynomial.coeff_zero]
  rcases lt_or_ge r k with hk | hk
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (hc.trans_lt hk)
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have hk' := congrArg (coeff k) h
    simp only [coeff_X_pow_mul', show ¬r + 1 ≤ k by omega, ↓reduceIte] at hk'
    rw [coeff_mul, sum_eq_single (k, 0)] at hk'
    · rw [Polynomial.coeff_coe, coeff_zero_eq_constantCoeff_apply, mul_comm] at hk'
      exact ht (hk'.symm.trans (mul_zero _).symm)
    · rintro ⟨i, j⟩ hij hne
      rw [HasAntidiagonal.mem_antidiagonal] at hij
      have hi : i < k := by
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · exact absurd (by rw [Prod.mk.injEq]; omega) hne
        · omega
      rw [Polynomial.coeff_coe, ih i hi (by omega), zero_mul]
    · simp

end Scalar

variable [CommRing R] {r : ℕ}

/-- **The gauge equation between diagonal systems is entrywise.** The equation
`X^(r+1) T′ = diag(a) T - T diag(b)` consists of the scalar equations
`X^(r+1) Tᵢⱼ′ = (aᵢ - bⱼ) Tᵢⱼ`. -/
theorem isFormalGauge_diagonal_iff [Fintype ι] [DecidableEq ι] {a b : ι → R⟦X⟧}
    {T : Matrix ι ι R⟦X⟧} :
    IsFormalGauge r (diagonal a) (diagonal b) T ↔
      ∀ i j, X ^ (r + 1) * d⁄dX (T i j) = (a i - b j) * T i j := by
  simp only [isFormalGauge_iff, ← Matrix.ext_iff, Matrix.smul_apply, Matrix.map_apply,
    Matrix.sub_apply, diagonal_mul, mul_diagonal, smul_eq_mul, sub_mul, mul_comm (T _ _)]

/-! ### Normal forms -/

variable [DecidableEq ι]

/-- The diagonal normal form `diag(Λ₁, …, Λₙ)`, with polynomial entries, as a matrix of power
series. -/
noncomputable def normalFormMatrix (Λ : ι → R[X]) : Matrix ι ι R⟦X⟧ :=
  diagonal fun i ↦ (Λ i : R⟦X⟧)

/-- The normal form `normalFormMatrix Λ` is the diagonal matrix of the power series `Λᵢ`. -/
theorem normalFormMatrix_def (Λ : ι → R[X]) :
    normalFormMatrix Λ = diagonal fun i ↦ (Λ i : R⟦X⟧) := (rfl)

/-- The diagonal entries of `normalFormMatrix Λ` are the `Λᵢ`. -/
@[simp]
theorem normalFormMatrix_apply_eq (Λ : ι → R[X]) (i : ι) :
    normalFormMatrix Λ i i = (Λ i : R⟦X⟧) := by
  rw [normalFormMatrix_def, diagonal_apply_eq]

/-- The off-diagonal entries of `normalFormMatrix Λ` vanish. -/
@[simp]
theorem normalFormMatrix_apply_ne (Λ : ι → R[X]) {i j : ι} (h : i ≠ j) :
    normalFormMatrix Λ i j = 0 := by
  rw [normalFormMatrix_def, diagonal_apply_ne _ h]

/-- The constant term of `normalFormMatrix Λ` is the diagonal matrix of the constant coefficients
of the `Λᵢ`. -/
@[simp]
theorem map_constantCoeff_normalFormMatrix (Λ : ι → R[X]) :
    (normalFormMatrix Λ).map constantCoeff = diagonal fun i ↦ (Λ i).coeff 0 := by
  rw [normalFormMatrix_def, diagonal_map (map_zero _)]
  simp only [Polynomial.constantCoeff_coe]

variable [Fintype ι]

/-- **Uniqueness of the normal form.** If a gauge transformation `M` carries the normal form
`diag(Λ')` to the normal form `diag(Λ)`, both with entries of degree at most `r`, and the constant
coefficients of the diagonal entries of `M` are not zero divisors (for instance `M(0) = 1`), then
`Λ = Λ'`. -/
theorem eq_of_isFormalGauge_normalFormMatrix {Λ Λ' : ι → R[X]} (hΛ : ∀ i, (Λ i).natDegree ≤ r)
    (hΛ' : ∀ i, (Λ' i).natDegree ≤ r) {M : Matrix ι ι R⟦X⟧}
    (hM : ∀ i, IsLeftRegular (constantCoeff (M i i)))
    (h : IsFormalGauge r (normalFormMatrix Λ) (normalFormMatrix Λ') M) : Λ = Λ' := by
  rw [normalFormMatrix_def, normalFormMatrix_def, isFormalGauge_diagonal_iff] at h
  funext i
  refine sub_eq_zero.1 (eq_zero_of_X_pow_mul_derivative_eq_coe_mul
    ((Polynomial.natDegree_sub_le _ _).trans (max_le (hΛ i) (hΛ' i))) (hM i) ?_)
  rw [h i i, Polynomial.coe_sub]

/-- **Rigidity of the normal form.** For `r ≥ 1`, over a ring with unique division by positive
integers (for instance a `ℚ`-algebra), let the differences `Λᵢ(0) - Λⱼ(0)`, `i ≠ j`, of the
constant coefficients of a normal form `diag(Λ)` be no zero divisors. Then the only gauge
transformation `M` from `diag(Λ)` to itself with `M(0) = 1` is the identity. -/
theorem eq_one_of_isFormalGauge_normalFormMatrix [HasUniqueDiv R] (hr : r ≠ 0) {Λ : ι → R[X]}
    (hΛ : Pairwise fun i j ↦ IsLeftRegular ((Λ i).coeff 0 - (Λ j).coeff 0))
    {M : Matrix ι ι R⟦X⟧} (hM : M.map constantCoeff = 1)
    (h : IsFormalGauge r (normalFormMatrix Λ) (normalFormMatrix Λ) M) : M = 1 := by
  rw [normalFormMatrix_def, isFormalGauge_diagonal_iff] at h
  -- Over the Laurent series, `M` is constant diagonal by the isotropy of the normal form.
  have hL : ∀ i j, HahnSeries.single (1 : ℤ) (1 : R) ^ (r + 1) *
      LaurentSeries.derivative R ((M i j : R⟦X⟧) : R⸨X⸩) =
        (((Λ i - Λ j : R[X]) : R⟦X⟧) : R⸨X⸩) * (M i j : R⸨X⸩) := fun i j ↦ by
    rw [← PowerSeries.coe_derivative, ← HahnSeries.ofPowerSeries_X, ← map_pow, ← map_mul, h,
      map_mul, Polynomial.coe_sub]
  obtain ⟨d, hd⟩ := (laurentNormalForm_isotropy_iff hr hΛ
    (M.map (HahnSeries.ofPowerSeries ℤ R))).1 ((laurentNormalForm_gauge_iff Λ Λ _).2 hL)
  have hMd : M = diagonal fun i ↦ C (d i) := Matrix.ext fun i j ↦
    HahnSeries.ofPowerSeries_injective <| by
      rw [← map_apply (f := HahnSeries.ofPowerSeries ℤ R), hd]
      rcases eq_or_ne i j with rfl | hij
      · simp [HahnSeries.ofPowerSeries_C]
      · simp [hij]
  have h1 (i : ι) : d i = 1 := by
    simpa [hMd] using congrFun₂ hM i i
  simp [hMd, h1]

/-! ### Existence and uniqueness of the normal form -/

/-- A gauge transformation `T` with `T(0) = 1` from a normal form `diag(Λ)` to `A` has
`Λᵢ(0) = A(0)ᵢᵢ`. -/
theorem IsFormalGauge.coeff_zero_eq {A T : Matrix ι ι R⟦X⟧} {Λ : ι → R[X]}
    (h : IsFormalGauge r A (normalFormMatrix Λ) T) (hT : T.map constantCoeff = 1) (i : ι) :
    (Λ i).coeff 0 = constantCoeff (A i i) := by
  simpa using congrFun₂ (h.map_constantCoeff_eq hT) i i

/-- Existence of the formal normal form: the block splitting for the partition into singletons,
followed by a diagonal gauge transformation. -/
private theorem exists_formalNormalForm [Algebra ℚ R] (hr : r ≠ 0) (A : Matrix ι ι R⟦X⟧)
    (hdiag : ∀ i j, i ≠ j → constantCoeff (A i j) = 0)
    (hunit : Pairwise fun i j ↦ IsUnit (constantCoeff (A i i) - constantCoeff (A j j))) :
    ∃ TΛ : Matrix ι ι R⟦X⟧ × (ι → R[X]),
      TΛ.1.map constantCoeff = 1 ∧ (∀ i, (TΛ.2 i).natDegree ≤ r) ∧
      IsFormalGauge r A (normalFormMatrix TΛ.2) TΛ.1 := by
  obtain ⟨⟨T₁, b⟩, hT₁, -, hb, hg⟩ := (existsUnique_formalBlockSplitting hr A id hdiag
    fun i j hij ↦ by
      simp only [charpoly_toSquareBlock_id, map_apply]
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (hunit hij)).exists
  have hb' : b = diagonal fun i ↦ b i i := by
    refine Matrix.ext fun i j ↦ ?_
    rcases eq_or_ne i j with rfl | hij
    · rw [diagonal_apply_eq]
    · rw [diagonal_apply_ne _ hij]
      exact hb i j hij
  -- `bᵢ = Λᵢ + X^(r+1) eᵢ` with `Λᵢ` the truncation of `bᵢ` at degree `r`.
  set Λ : ι → R[X] := fun i ↦ trunc (r + 1) (b i i)
  have hdvd : ∀ i, X ^ (r + 1) ∣ b i i - (Λ i : R⟦X⟧) := fun i ↦ X_pow_dvd_iff.2 fun m hm ↦ by
    simp [Λ, Polynomial.coeff_coe, coeff_trunc, hm]
  choose e he using hdvd
  -- The diagonal gauge `diag(t)` with `tᵢ′ = eᵢ tᵢ` and `tᵢ(0) = 1`.
  choose t ht using fun i ↦ (⟨_, derivative_eq_mul_iff.2 rfl⟩ :
    ∃ t : R⟦X⟧, d⁄dX t = e i * t ∧ constantCoeff t = 1)
  have hD : IsFormalGauge r (diagonal fun i ↦ b i i) (normalFormMatrix Λ) (diagonal t) := by
    rw [normalFormMatrix_def, isFormalGauge_diagonal_iff]
    intro i j
    rcases eq_or_ne i j with rfl | hij
    · rw [diagonal_apply_eq, (ht i).1, ← mul_assoc, ← he]
    · rw [diagonal_apply_ne _ hij, map_zero, mul_zero, mul_zero]
  refine ⟨(T₁ * diagonal t, Λ), ?_, fun i ↦ Nat.lt_succ_iff.1 (natDegree_trunc_lt _ _),
    (hb' ▸ hg).mul hD⟩
  rw [Matrix.map_mul, hT₁, diagonal_map (map_zero _), Matrix.one_mul]
  simp [fun i ↦ (ht i).2]

/-- **Formal normal form.** Over a commutative `ℚ`-algebra `R` (for instance a commutative
`ℂ`-algebra), let `r ≥ 1` and let `A` be a square matrix of power series whose constant term `A(0)`
is diagonal, with differences `A(0)ᵢᵢ - A(0)ⱼⱼ`, `i ≠ j`, that are units of `R`; for `R = ℂ` this
says that the leading eigenvalues are distinct. Then there is exactly one pair `(T, Λ)` of a matrix
`T` of power series with `T(0) = 1` and a family `Λ` of polynomials of degree at most `r` with
`X^(r+1) T′ = A T - T diag(Λ)`. Its normal form has `Λᵢ(0) = A(0)ᵢᵢ`
(`TauCeti.IsFormalGauge.coeff_zero_eq`). -/
theorem existsUnique_formalNormalForm [Algebra ℚ R] (hr : r ≠ 0) (A : Matrix ι ι R⟦X⟧)
    (hdiag : ∀ i j, i ≠ j → constantCoeff (A i j) = 0)
    (hunit : Pairwise fun i j ↦ IsUnit (constantCoeff (A i i) - constantCoeff (A j j))) :
    ∃! TΛ : Matrix ι ι R⟦X⟧ × (ι → R[X]),
      TΛ.1.map constantCoeff = 1 ∧ (∀ i, (TΛ.2 i).natDegree ≤ r) ∧
      IsFormalGauge r A (normalFormMatrix TΛ.2) TΛ.1 := by
  refine existsUnique_of_exists_of_unique (exists_formalNormalForm hr A hdiag hunit) ?_
  -- Uniqueness: `T⁻¹ T'` is a self-gauge of the normal form with constant term `1`.
  rintro ⟨T, Λ⟩ ⟨T', Λ'⟩ ⟨hT, hΛ, h⟩ ⟨hT', hΛ', h'⟩
  dsimp only at hT hΛ h hT' hΛ' h'
  have := HasUniqueDiv.of_module_rat R
  set g := glOfMapConstantCoeff T (hT ▸ isUnit_one)
  have hgT : (g : Matrix ι ι R⟦X⟧) = T := coe_glOfMapConstantCoeff _ _
  set M : Matrix ι ι R⟦X⟧ := ((g⁻¹ : GL ι R⟦X⟧) : Matrix ι ι R⟦X⟧) * T'
  have hM : IsFormalGauge r (normalFormMatrix Λ) (normalFormMatrix Λ') M :=
    (hgT ▸ h).inv.mul h'
  have hM₀ : M.map constantCoeff = 1 := by
    have hg := congrArg (Matrix.map · constantCoeff) (congrArg Units.val (inv_mul_cancel g))
    simp only [Units.val_mul, Units.val_one, Matrix.map_mul, hgT, hT, Matrix.mul_one,
      Matrix.map_one _ (map_zero _) (map_one _)] at hg
    rw [Matrix.map_mul, hg, hT', Matrix.mul_one]
  obtain rfl : Λ = Λ' := eq_of_isFormalGauge_normalFormMatrix hΛ hΛ' (fun i ↦ by
    rw [← map_apply (f := constantCoeff), hM₀, one_apply_eq]
    exact isRegular_one.left) hM
  have hΛ₀ : Pairwise fun i j ↦ IsLeftRegular ((Λ i).coeff 0 - (Λ j).coeff 0) := fun i j hij ↦ by
    dsimp only
    rw [h.coeff_zero_eq hT, h.coeff_zero_eq hT]
    exact (hunit hij).isRegular.left
  have h1 : M = 1 := eq_one_of_isFormalGauge_normalFormMatrix hr hΛ₀ hM₀ hM
  rw [Prod.mk.injEq, and_iff_left rfl, ← hgT, ← Matrix.mul_one (g : Matrix ι ι R⟦X⟧), ← h1,
    ← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]

/-- **Formal normal form for a diagonalizable leading term.** Over a commutative `ℚ`-algebra `R`,
let `r ≥ 1` and let `A` be a square matrix of power series whose constant term is `A(0) = P D P⁻¹`
for a constant invertible matrix `P` and a diagonal matrix `D` whose differences of diagonal entries
are units of `R`. Then there is exactly one pair `(T, Λ)` of a matrix `T` of power series with
`T(0) = P` and a family `Λ` of polynomials of degree at most `r` with
`X^(r+1) T′ = A T - T diag(Λ)`. -/
theorem existsUnique_formalNormalForm_of_conj [Algebra ℚ R] (hr : r ≠ 0) (A : Matrix ι ι R⟦X⟧)
    (P : GL ι R) (D : ι → R)
    (hA : A.map constantCoeff = (P : Matrix ι ι R) * diagonal D * ((P⁻¹ : GL ι R) : Matrix ι ι R))
    (hD : Pairwise fun i j ↦ IsUnit (D i - D j)) :
    ∃! TΛ : Matrix ι ι R⟦X⟧ × (ι → R[X]),
      TΛ.1.map constantCoeff = P ∧ (∀ i, (TΛ.2 i).natDegree ≤ r) ∧
      IsFormalGauge r A (normalFormMatrix TΛ.2) TΛ.1 := by
  -- Conjugate by the constant gauge transformation `Q = P`.
  set Q : GL ι R⟦X⟧ := Units.map (RingHom.mapMatrix (C (R := R))).toMonoidHom P
  have hC (N : Matrix ι ι R) : (N.map C).map constantCoeff = N := by
    ext
    simp
  have hQ₀ : (Q : Matrix ι ι R⟦X⟧).map constantCoeff = P := hC _
  have hQ₀' : ((Q⁻¹ : GL ι R⟦X⟧) : Matrix ι ι R⟦X⟧).map constantCoeff = ↑P⁻¹ := hC _
  set A' : Matrix ι ι R⟦X⟧ := ((Q⁻¹ : GL ι R⟦X⟧) : Matrix ι ι R⟦X⟧) * A * Q
  have hgauge : IsFormalGauge r A A' Q := by
    have hd : (Q : Matrix ι ι R⟦X⟧).map d⁄dX = 0 := by
      ext
      simp [Q]
    rw [isFormalGauge_iff, hd, smul_zero, eq_comm, sub_eq_zero]
    simp only [A', ← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.one_mul]
  have hA' : A'.map constantCoeff = diagonal D := by
    simp only [A', Matrix.map_mul, hQ₀, hQ₀', hA, ← Matrix.mul_assoc, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, Matrix.one_mul]
    rw [Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one]
  have hiff (T : Matrix ι ι R⟦X⟧) (B : Matrix ι ι R⟦X⟧) :
      IsFormalGauge r A B (Q * T) ↔ IsFormalGauge r A' B T := by
    refine ⟨fun h ↦ ?_, hgauge.mul⟩
    have := hgauge.inv.mul h
    rwa [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.one_mul] at this
  have hA'ij (i j : ι) : constantCoeff (A' i j) = diagonal D i j := congrFun₂ hA' i j
  obtain ⟨⟨T₀, Λ⟩, ⟨hT₀, hΛ, h⟩, huniq⟩ := existsUnique_formalNormalForm hr A'
    (fun i j hij ↦ by rw [hA'ij, diagonal_apply_ne _ hij])
    (fun i j hij ↦ by simpa only [hA'ij, diagonal_apply_eq] using hD hij)
  refine ⟨(Q * T₀, Λ), ⟨by rw [Matrix.map_mul, hQ₀, hT₀, Matrix.mul_one], hΛ, (hiff _ _).2 h⟩, ?_⟩
  rintro ⟨T, Λ'⟩ ⟨hT, hΛ', h'⟩
  dsimp only at hT hΛ' h'
  -- `Q⁻¹ T` is a normal-form gauge of `A'`.
  have hQT : T = Q * (((Q⁻¹ : GL ι R⟦X⟧) : Matrix ι ι R⟦X⟧) * T) := by
    rw [← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
  have := huniq (((Q⁻¹ : GL ι R⟦X⟧) : Matrix ι ι R⟦X⟧) * T, Λ') ⟨by
    rw [Matrix.map_mul, hQ₀', hT, ← Units.val_mul, inv_mul_cancel, Units.val_one], hΛ',
    (hiff _ _).1 (by rwa [← hQT])⟩
  rw [Prod.mk.injEq] at this ⊢
  exact ⟨by rw [hQT, this.1], this.2⟩

/-- **The unit hypothesis is needed.** Over the dual numbers `R[ε]` of a nontrivial commutative ring
`R`, the system `[[ε, X], [0, 0]]` of Poincaré rank `1`, whose leading term `diag(ε, 0)` is
diagonal with the difference `ε` nonzero but not a unit, has no gauge transformation `T` with
`T(0) = 1` to any diagonal system `diag(Λ)` with polynomial entries: the equation of order `1` of
the entry `(0, 1)` reads `ε t₁ + 1 = 0` for the coefficient `t₁` of `X` in `T₀₁`, which is
impossible since `ε² = 0`. -/
theorem not_exists_formalNormalForm_dualNumber [Nontrivial R] :
    ¬∃ TΛ : Matrix (Fin 2) (Fin 2) (DualNumber R)⟦X⟧ × (Fin 2 → (DualNumber R)[X]),
      TΛ.1.map constantCoeff = 1 ∧
        IsFormalGauge 1 !![C DualNumber.eps, X; 0, 0] (normalFormMatrix TΛ.2) TΛ.1 := by
  rintro ⟨⟨T, Λ⟩, hT₀, h⟩
  dsimp only at hT₀ h
  have hT (i j : Fin 2) : constantCoeff (T i j) = if i = j then 1 else 0 := by
    have := congrFun₂ hT₀ i j
    rwa [Matrix.map_apply, Matrix.one_apply] at this
  have hΛ₁ : (Λ 1).coeff 0 = 0 := by
    simpa using h.coeff_zero_eq hT₀ 1
  -- The equation of order `1` of the entry `(0, 1)`; multiplying it by `ε` gives `0 = ε`.
  have h₁ : 0 = DualNumber.eps * coeff 1 (T 0 1) + 1 := by
    simpa [Finset.Nat.antidiagonal_succ, Matrix.mul_apply, Fin.sum_univ_two, hT, hΛ₁,
      normalFormMatrix_def] using congrFun₂ (isFormalGauge_iff_coeff.1 h 1) 0 1
  have h₂ := congrArg (DualNumber.eps * ·) h₁
  simp only [mul_zero, mul_add, ← mul_assoc, DualNumber.eps_mul_eps, zero_mul, zero_add,
    mul_one] at h₂
  simpa using congrArg TrivSqZeroExt.snd h₂

end TauCeti
