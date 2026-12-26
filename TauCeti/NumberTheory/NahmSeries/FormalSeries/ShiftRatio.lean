/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NahmSeries.DeformedSolution
public import TauCeti.NumberTheory.NahmSeries.FormalSeries.Basic
public import TauCeti.RingTheory.MvPowerSeries.Log
public import TauCeti.RingTheory.Polynomial.GaussianBinomial.Cyclotomic
public import Mathlib.RingTheory.MvPowerSeries.Expand
import TauCeti.Algebra.Group.FreeAbelianCharacter
import TauCeti.Algebra.Group.Pow
import TauCeti.Algebra.Group.Units.Basic
import TauCeti.Algebra.Polynomial.Laurent.FractionRing
import TauCeti.Data.Nat.Choose.Basic
import TauCeti.RingTheory.MvPowerSeries.Basic
import TauCeti.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Shift ratios of the formal Nahm series and their values at roots of unity

Let `F_A(t, q)` be the formal Nahm series of a symmetric integral matrix `A`, and let `σ^a` be the
`q`-shift `t i ↦ q ^ a i * t i` of an integer vector `a`. The coefficients of `F_A` have the
denominators `(q; q)_n`, so `F_A` cannot be evaluated at a root of unity `q`. Its *shift ratios*

`R_a(t, q) = σ^a F_A / F_A`

can: their coefficients are Laurent polynomials in `q` with integer coefficients, for negative
entries of `a` too. This file constructs `R_a` over every commutative ring and at every unit `q`,
and computes the orbit products `∏ s < m, σ_j ^ s R_{e_j} = R_{m e_j}` at every root `ζ` of the
cyclotomic polynomial `Φ_m`. In a domain these include the primitive `m`-th roots of unity
(`IsPrimitiveRoot.isRoot_cyclotomic`). Here `e_j` is the unit vector of `j`, and `σ_j` is the shift
by `e_j`.

The `q`-difference system of `F_A` gives the equations

* `R_{a + b} = R_a * σ^a R_b` and `R_0 = 1`,
* `1 - R_{e_j} = (-q) ^ A j j * t j * R_{A_{*, j}}`, with the `j`-th column of `A`.

They determine the family `R` over every commutative ring, and they show by induction on the degree
that its coefficients lie in `ℤ[q, q⁻¹]`.

For the values at a root `ζ` of `Φ_m` let `m > 0`. At `q = ζ` the iterated equation loses all its
middle terms, since the Gaussian binomials `[m k]_ζ` with `0 < k < m` vanish, and the same
uniqueness gives `R_{m a}(t, ζ) = R_a(t ^ m, 1)`. The units `U_j = R_{m e_j}(t, ζ)` solve the signed
Nahm equations with deformation parameters `t j ^ m`. So `U_j = z_j(t ^ m)` for the deformed Nahm
solution `z` (`TauCeti.deformedNahmSolution`).

## Main definitions

* `Matrix.IsSymm.nahmShiftRatio hA q a`: the shift ratio `R_a(t, q)`.
* `Matrix.IsSymm.nahmShiftRatioUnit hA q a`: the shift ratio as a unit of the power series ring.

## Main results

* `Matrix.IsSymm.nahmShiftRatio_mul_formalNahmSeries`: `R_a * F_A = σ^a F_A`, when every `1 - q ^ n`
  with `n > 0` is a unit.
* `Matrix.IsSymm.logOf_nahmShiftRatio`: the logarithmic form `log R_a = σ^a log F_A - log F_A` of
  this equation.
* `Matrix.IsSymm.eq_nahmShiftRatio_iff`: the characterization by the equations above.
* `Matrix.IsSymm.coeff_nahmShiftRatio_mem`, `Matrix.IsSymm.map_nahmShiftRatio`,
  `Matrix.IsSymm.map_nahmShiftRatioUnit`: integrality, and specialization along ring
  homomorphisms.
* `Matrix.IsSymm.nahmShiftRatio_nsmul`: the orbit product telescopes.
* `Matrix.IsSymm.sum_gaussianBinomial_mul_nahmShiftRatio`: the iterated `q`-difference equation.
* `Matrix.IsSymm.nahmShiftRatio_nsmul_eq_expand`: `R_{m a}(t, ζ) = R_a(t ^ m, 1)` at a root `ζ` of
  `Φ_m`, for `m > 0`.
* `Matrix.IsSymm.coeff_logOf_nahmShiftRatio_of_dvd`: the coefficients of `log R_{e_j}(t, ζ)` at the
  exponents `n` with `m ∣ n j`.
* `Matrix.IsSymm.one_sub_nahmShiftRatio_nsmul_single_eq_prod`: at a root of `Φ_m` the orbit
  products solve the deformed signed Nahm equations.
* `Matrix.IsSymm.nahmShiftRatio_one_left_single`,
  `Matrix.IsSymm.nahmShiftRatio_nsmul_single_eq_expand_deformedNahmSolution`: the orbit products are
  the deformed Nahm solution at `t ^ m`.

## References

* S. Garoufalidis, P. Scholze, C. Wheeler and D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241, §2.4, proof of Theorem 6, (83)–(89).
-/

public section

open Matrix MvPowerSeries TauCeti
open scoped LaurentPolynomial

namespace Matrix.IsSymm

variable {ι R S : Type*} [CommRing R] [CommRing S]

/-! ### Existence -/

/-- If `G` is the inverse of the formal Nahm series, the quotients `σ^a F_A * G` satisfy the
equations that characterize the shift ratios. -/
private theorem quotient_system [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℤ} (hA : A.IsSymm)
    {q : Rˣ} (hq : ∀ n, IsUnit (1 - (q : R) ^ (n + 1))) {G : MvPowerSeries ι R}
    (hG : formalNahmSeries A q * G = 1) :
    (∀ a b, torusScale q (a + b) (formalNahmSeries A q) * G =
      torusScale q a (formalNahmSeries A q) * G *
        torusScale q a (torusScale q b (formalNahmSeries A q) * G)) ∧
    torusScale q 0 (formalNahmSeries A q) * G = 1 ∧
    ∀ j, 1 - torusScale q (Pi.single j 1) (formalNahmSeries A q) * G =
      C (((-q) ^ A j j : Rˣ) : R) * X j *
        (torusScale q (A.col j) (formalNahmSeries A q) * G) := by
  refine ⟨fun a b ↦ ?_, by simpa using hG, fun j ↦ ?_⟩
  · have h := congrArg (torusScale q a) hG
    rw [map_mul, map_one] at h
    rw [map_mul, torusScale_torusScale]
    linear_combination (-torusScale q (a + b) (formalNahmSeries A q) * G) * h
  · linear_combination G * formalNahmSeries_qDifference hA hq j - hG

/-- The shift ratios exist over `ℤ[T;T⁻¹]`, at the unit `T`. -/
private theorem exists_shiftRatio [Finite ι] {A : Matrix ι ι ℤ} (hA : A.IsSymm) :
    ∃ U : (ι → ℤ) → MvPowerSeries ι ℤ[T;T⁻¹],
      (∀ a b, U (a + b) = U a * torusScale (LaurentPolynomial.genericUnit ℤ) a (U b)) ∧ U 0 = 1 ∧
      ∀ [DecidableEq ι] (j : ι), 1 - U (Pi.single j 1) =
        C (((-LaurentPolynomial.genericUnit ℤ) ^ A j j : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) *
          X j * U (A.col j) := by
  classical
  cases nonempty_fintype ι
  let K := FractionRing ℤ[T;T⁻¹]
  let φ : ℤ[T;T⁻¹] →+* K := algebraMap _ _
  let q : Kˣ := LaurentPolynomial.fractionGenericUnit
  have hq : φ (LaurentPolynomial.genericUnit ℤ : ℤ[T;T⁻¹]) = q :=
    LaurentPolynomial.val_fractionGenericUnit.symm
  have hqmap : Units.map (φ : ℤ[T;T⁻¹] →* K) (LaurentPolynomial.genericUnit ℤ) = q :=
    Units.map_eq_of_val_eq hq
  have hneg (k : ℤ) : φ (((-LaurentPolynomial.genericUnit ℤ) ^ k : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) =
      (((-q) ^ k : Kˣ) : K) :=
    Units.map_val_zpow (by rw [Units.val_neg, map_neg, hq, Units.val_neg]) k
  have hφ : Function.Injective (MvPowerSeries.map (σ := ι) φ) :=
    MvPowerSeries.map_injective φ (IsFractionRing.injective ℤ[T;T⁻¹] K)
  obtain ⟨h₁, h₂, h₃⟩ := quotient_system hA (q := q)
    (fun n ↦ LaurentPolynomial.isUnit_one_sub_fractionGenericUnit_pow n.succ_ne_zero)
    (mul_invOfUnit (formalNahmSeries A q) 1 (by simp))
  have hq' : ((q⁻¹ : Kˣ) : K) ∈ φ.range :=
    RingHom.mem_range.2 ⟨_, by simpa only [_root_.zpow_neg_one] using Units.map_val_zpow hq (-1)⟩
  -- The quotients over the fraction field have coefficients in `ℤ[T;T⁻¹]`.
  have hex (a : ι → ℤ) : ∃ f : MvPowerSeries ι ℤ[T;T⁻¹], MvPowerSeries.map φ f =
      torusScale q a (formalNahmSeries A q) * invOfUnit (formalNahmSeries A q) 1 := by
    have hmem := coeff_mem_of_torusScale_cocycle (S := φ.range) (RingHom.mem_range.2 ⟨_, hq⟩) hq'
      (s := fun j ↦ C (((-q) ^ A j j : Kˣ) : K) * X j) (v := A.col)
      (F := fun a ↦ torusScale q a (formalNahmSeries A q) * invOfUnit (formalNahmSeries A q) 1)
      (by simp) (fun j n ↦ by
        rw [coeff_C_mul, coeff_X, ← hneg]
        exact mul_mem (RingHom.mem_range_self _ _) (by split_ifs <;> simp)) h₁ h₂ h₃ a
    exact mem_range_map_iff.2 fun n ↦ RingHom.mem_range.1 (hmem n)
  choose U hU using hex
  refine ⟨U, fun a b ↦ hφ ?_, hφ ?_, fun {inst} j ↦ hφ ?_⟩
  · rw [map_mul, map_torusScale, hqmap, hU, hU, hU, h₁]
  · rw [hU, h₂, map_one]
  · rw [Subsingleton.elim inst (Classical.decEq ι), map_sub, map_one, map_mul, map_mul, hU, hU, h₃,
      map_C, map_X, hneg]

/-! ### The shift ratios and their equations -/

/-- The *shift ratio* `R_a(t, q)` of the formal Nahm series `F_A` of a symmetric integral matrix
`A`, for an integer vector `a` and any unit `q` of a commutative ring. It is the specialization at
`q` of a power series over `ℤ[T;T⁻¹]`, and equals `σ^a F_A / F_A` when every `1 - q ^ n` with
`n > 0` is a unit (`nahmShiftRatio_mul_formalNahmSeries`). At roots of unity the denominators
`(q; q)_n` of `F_A` are not invertible, but `R_a` is still defined. It is characterized by
`eq_nahmShiftRatio_iff`. -/
noncomputable def nahmShiftRatio [Finite ι] {A : Matrix ι ι ℤ} (hA : A.IsSymm) (q : Rˣ)
    (a : ι → ℤ) : MvPowerSeries ι R :=
  MvPowerSeries.map (LaurentPolynomial.eval₂ (Int.castRingHom R) q)
    ((exists_shiftRatio hA).choose a)

section Finite

variable [Finite ι] {A : Matrix ι ι ℤ} (hA : A.IsSymm) (q : Rˣ)

/-- The cocycle law `R_{a + b} = R_a * σ^a R_b` of the shift ratios. -/
theorem nahmShiftRatio_add (a b : ι → ℤ) :
    hA.nahmShiftRatio q (a + b) =
      hA.nahmShiftRatio q a * torusScale q a (hA.nahmShiftRatio q b) := by
  simp only [nahmShiftRatio]
  rw [(exists_shiftRatio hA).choose_spec.1, map_mul, map_torusScale,
    LaurentPolynomial.units_map_eval₂_genericUnit]

/-- The shift ratio at the zero vector is `1`. -/
@[simp]
theorem nahmShiftRatio_zero : hA.nahmShiftRatio q 0 = 1 := by
  rw [nahmShiftRatio, (exists_shiftRatio hA).choose_spec.2.1, map_one]

/-- The `q`-difference system for the shift ratios at the unit vectors:
`1 - R_{e_j} = (-q) ^ A j j * t j * R_{A_{*, j}}`, with the whole `j`-th column of `A`. -/
theorem one_sub_nahmShiftRatio_single [DecidableEq ι] (j : ι) :
    1 - hA.nahmShiftRatio q (Pi.single j 1) =
      C (((-q) ^ A j j : Rˣ) : R) * X j * hA.nahmShiftRatio q (A.col j) := by
  have h := congrArg (MvPowerSeries.map (LaurentPolynomial.eval₂ (Int.castRingHom R) q))
    ((exists_shiftRatio hA).choose_spec.2.2 j)
  rwa [map_sub, map_one, map_mul, map_mul, map_C, map_X, Units.map_val_zpow (v := -q)
    (by simp [LaurentPolynomial.eval₂_T])] at h

variable {q} in
/-- **Characterization of the shift ratios.** Over every commutative ring and at every unit `q`, the
shift ratios are the only family of power series that satisfies the cocycle law, has value `1` at
the zero vector, and satisfies the `q`-difference system at the unit vectors. -/
theorem eq_nahmShiftRatio_iff [DecidableEq ι] {G : (ι → ℤ) → MvPowerSeries ι R} :
    G = hA.nahmShiftRatio q ↔ (∀ a b, G (a + b) = G a * torusScale q a (G b)) ∧ G 0 = 1 ∧
      ∀ j, 1 - G (Pi.single j 1) =
        C (((-q) ^ A j j : Rˣ) : R) * X j * G (A.col j) := by
  refine ⟨?_, fun h ↦ eq_of_torusScale_cocycle (by simp) h.1 h.2.1 h.2.2
    (nahmShiftRatio_add hA q) (nahmShiftRatio_zero hA q) (one_sub_nahmShiftRatio_single hA q)⟩
  rintro rfl
  exact ⟨nahmShiftRatio_add hA q, nahmShiftRatio_zero hA q, one_sub_nahmShiftRatio_single hA q⟩

/-- The shift ratios commute with ring homomorphisms. With `q` the variable of `ℤ[T;T⁻¹]` this
specializes the shift ratios to every unit of every commutative ring. -/
@[simp]
theorem map_nahmShiftRatio (φ : R →+* S) (a : ι → ℤ) :
    MvPowerSeries.map φ (hA.nahmShiftRatio q a) =
      hA.nahmShiftRatio (Units.map (φ : R →* S) q) a := by
  ext n
  simp only [nahmShiftRatio, coeff_map, LaurentPolynomial.hom_eval₂,
    RingHom.eq_intCast' (φ.comp (Int.castRingHom R))]

/-- The shift ratios have constant coefficient `1`. -/
@[simp]
theorem constantCoeff_nahmShiftRatio (a : ι → ℤ) :
    constantCoeff (hA.nahmShiftRatio q a) = 1 := by
  classical
  refine constantCoeff_eq_one_of_torusScale_cocycle (nahmShiftRatio_add hA q)
    (nahmShiftRatio_zero hA q) (fun j ↦ ?_) a
  have h := congrArg constantCoeff (one_sub_nahmShiftRatio_single hA q j)
  exact (sub_eq_zero.1 (by simpa using h)).symm

/-- **Integrality of the shift ratios.** The coefficients of every `R_a`, including negative `a`,
lie in every subring that contains `q` and `q⁻¹`. In `ℚ(q)` the smallest one is `ℤ[q, q⁻¹]`. -/
theorem coeff_nahmShiftRatio_mem {S : Subring R} (hq : (q : R) ∈ S)
    (hq' : ((q⁻¹ : Rˣ) : R) ∈ S) (a : ι → ℤ) (n : ι →₀ ℕ) :
    coeff n (hA.nahmShiftRatio q a) ∈ S := by
  let u : Sˣ := S.toSubmonoid.unitsEquivUnitsType
    ⟨q, S.toSubmonoid.mem_units_of_val_mem_inv_val_mem hq hq'⟩
  have hu : Units.map (S.subtype : S →* R) u = q := Units.map_eq_of_val_eq (by
    rw [S.subtype_apply, Submonoid.val_unitsEquivUnitsType_apply_coe,
      Units.coeHom_apply])
  rw [← hu, ← map_nahmShiftRatio, coeff_map, S.subtype_apply]
  exact Subtype.coe_prop _

/-- The recursion of the shift ratios in the direction of a unit vector:
`R_{a + e_j} = R_a - (-q) ^ A j j * q ^ a j * t j * R_{a + A_{*, j}}`. -/
theorem nahmShiftRatio_add_single [DecidableEq ι] (a : ι → ℤ) (j : ι) :
    hA.nahmShiftRatio q (a + Pi.single j 1) = hA.nahmShiftRatio q a -
      C (((-q) ^ A j j * q ^ a j : Rˣ) : R) * X j *
        hA.nahmShiftRatio q (a + A.col j) := by
  -- Apply `σ^a` to the equation of `R_{e_j}` and multiply by `R_a`.
  have h := congrArg (torusScale q a) (one_sub_nahmShiftRatio_single hA q j)
  simp only [map_sub, map_one, map_mul, torusScale_C, torusScale_X] at h
  rw [nahmShiftRatio_add, nahmShiftRatio_add, Units.val_mul, map_mul]
  linear_combination -hA.nahmShiftRatio q a * h

/-- The inverse of `R_a` is `σ^a R_{-a}`. -/
theorem nahmShiftRatio_mul_torusScale_neg (a : ι → ℤ) :
    hA.nahmShiftRatio q a * torusScale q a (hA.nahmShiftRatio q (-a)) = 1 := by
  rw [← nahmShiftRatio_add, add_neg_cancel, nahmShiftRatio_zero]

/-- The product of `R_a` over the shifts by `0, a, …, (m - 1) a` telescopes to `R_{m a}`. For a unit
vector `a = e_j` this is the product of an orbit of length `m` of the shift `σ_j`. -/
theorem nahmShiftRatio_nsmul (a : ι → ℤ) (m : ℕ) :
    hA.nahmShiftRatio q (m • a) =
      ∏ s ∈ Finset.range m, torusScale q (s • a) (hA.nahmShiftRatio q a) := by
  induction m with
  | zero => simp
  | succ m ih => rw [succ_nsmul, nahmShiftRatio_add, ih, Finset.prod_range_succ]

/-- Inversion of `q` exchanges the matrices `A` and `1 - A` and reverses the shift. -/
theorem nahmShiftRatio_inv_left [DecidableEq ι] (a : ι → ℤ) :
    hA.nahmShiftRatio q⁻¹ a = (isSymm_one.sub hA).nahmShiftRatio q (-a) := by
  have hB : (1 - A).IsSymm := isSymm_one.sub hA
  refine (congrFun ((eq_nahmShiftRatio_iff hA (G := fun a ↦ hB.nahmShiftRatio q (-a))).2
    ⟨fun a b ↦ ?_, ?_, fun j ↦ ?_⟩) a).symm
  · rw [neg_add, nahmShiftRatio_add, torusScale_inv_left]
  · simp
  · have hcol : -Pi.single j 1 + (1 - A).col j = -A.col j := by
      ext i
      simp [Matrix.one_apply, Pi.single_apply, ← add_sub_assoc]
    have hu (k : ℤ) : (-q⁻¹) ^ k = -((-q) ^ (1 - k) * q⁻¹) := by
      rw [← mul_neg, ← inv_neg, ← _root_.zpow_sub_one, _root_.inv_zpow', sub_sub_cancel_left]
    have h := nahmShiftRatio_add_single hB q (-Pi.single j 1) j
    simp only [neg_add_cancel, nahmShiftRatio_zero, hcol, Matrix.sub_apply, Matrix.one_apply_eq,
      Pi.neg_apply, Pi.single_eq_same, _root_.zpow_neg_one] at h
    rw [h, hu, Units.val_neg, map_neg]
    ring

/-! ### Root orbits -/

/-- The first order recursion at the vectors `(m - k) e_j + k A_{*, j}`. -/
private theorem nahmShiftRatio_nsmul_single_add_nsmul_col [DecidableEq ι] (j : ι) {k m : ℕ}
    (hk : k ≤ m) :
    hA.nahmShiftRatio q ((m - k) • Pi.single j 1 + k • A.col j) =
      hA.nahmShiftRatio q ((m + 1 - k) • Pi.single j 1 + k • A.col j) +
        C ((q : R) ^ (m - k) * (((-q) ^ A j j * (q ^ A j j) ^ k : Rˣ) : R)) * X j *
          hA.nahmShiftRatio q ((m - k) • Pi.single j 1 + (k + 1) • A.col j) := by
  have hfst : ((m + 1 - k) • Pi.single j 1 + k • A.col j : ι → ℤ) =
      (m - k) • Pi.single j 1 + k • A.col j + Pi.single j 1 := by
    rw [Nat.sub_add_comm hk, succ_nsmul, add_right_comm]
  have hsnd : ((m - k) • Pi.single j 1 + (k + 1) • A.col j : ι → ℤ) =
      (m - k) • Pi.single j 1 + k • A.col j + A.col j := by
    rw [succ_nsmul, add_assoc]
  have hj : q ^ ((m - k) • Pi.single j 1 + k • A.col j : ι → ℤ) j =
      q ^ (m - k) * (q ^ A j j) ^ k := by
    rw [show ((m - k) • Pi.single j 1 + k • A.col j : ι → ℤ) j = (m - k : ℕ) + A j j * k by
      simp [mul_comm], _root_.zpow_add, _root_.zpow_mul, zpow_natCast, zpow_natCast]
  rw [hfst, hsnd, nahmShiftRatio_add_single, hj]
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, map_mul]
  ring

/-- The `m`-fold iterate of the `q`-difference equation of the variable `t j`: at every unit `q`,
the sum over `k ≤ m` of
`[m k]_q ((-q) ^ A j j) ^ k (q ^ A j j) ^ (k choose 2) t j ^ k R_{(m - k) e_j + k A_{*, j}}`
is `1`. Where every `1 - q ^ n` with `n > 0` is a unit, this is the expansion of
`(σ_j + M) ^ m F_A = F_A` divided by `F_A`, with `M = (-q) ^ A j j * t j * σ^{A_{*, j}}`. -/
theorem sum_gaussianBinomial_mul_nahmShiftRatio [DecidableEq ι] (j : ι) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), C (gaussianBinomial (q : R) m k *
        (((-q) ^ A j j) ^ k * (q ^ A j j) ^ k.choose 2 : Rˣ)) * X j ^ k *
          hA.nahmShiftRatio q ((m - k) • Pi.single j 1 + k • A.col j) = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    -- The first halves, reindexed; the new last term vanishes.
    have hfst : ∑ k ∈ Finset.range (m + 1), C (gaussianBinomial (q : R) m k *
          (((-q) ^ A j j) ^ k * (q ^ A j j) ^ k.choose 2 : Rˣ)) * X j ^ k *
            hA.nahmShiftRatio q ((m + 1 - k) • Pi.single j 1 + k • A.col j) =
        ∑ k ∈ Finset.range (m + 1), C (gaussianBinomial (q : R) m (k + 1) *
          (((-q) ^ A j j) ^ (k + 1) * (q ^ A j j) ^ (k + 1).choose 2 : Rˣ)) *
            X j ^ (k + 1) *
              hA.nahmShiftRatio q ((m - k) • Pi.single j 1 + (k + 1) • A.col j) +
          hA.nahmShiftRatio q ((m + 1) • Pi.single j 1) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ _ m,
        gaussianBinomial_eq_zero_of_lt _ m.lt_succ_self]
      simp
    rw [Finset.sum_congr rfl fun k hk ↦ by
      rw [nahmShiftRatio_nsmul_single_add_nsmul_col hA q j (Finset.mem_range_succ_iff.1 hk),
        mul_add], Finset.sum_add_distrib, hfst, add_right_comm, ← Finset.sum_add_distrib] at ih
    rw [← ih, Finset.sum_range_succ' _ (m + 1)]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.add_sub_add_right, gaussianBinomial_succ_succ', Nat.succ_choose_two]
      simp only [map_mul, map_add, map_pow, Units.val_mul, pow_succ, pow_add]
      ring
    · simp

variable {q} in
/-- If `q ^ m = 1`, then `a ↦ R_{m a}` is multiplicative. -/
theorem nahmShiftRatio_nsmul_add {m : ℕ} (hq : q ^ m = 1) (a b : ι → ℤ) :
    hA.nahmShiftRatio q (m • (a + b)) =
      hA.nahmShiftRatio q (m • a) * hA.nahmShiftRatio q (m • b) := by
  rw [nsmul_add, nahmShiftRatio_add, torusScale_eq_id fun i ↦ ?_, RingHom.id_apply]
  rw [Pi.smul_apply, nsmul_eq_mul, _root_.zpow_mul, zpow_natCast, hq, _root_.one_zpow]

variable {q} in
/-- At a root `q` of the cyclotomic polynomial `Φ_m`, for instance at a primitive `m`-th root of
unity in a domain, the shift ratios at `m` times the unit vectors satisfy the equations
`1 - R_{m e_j} = (-1) ^ A j j * t j ^ m * R_{m A_{*, j}}`. -/
theorem one_sub_nahmShiftRatio_nsmul_single [DecidableEq ι] {m : ℕ}
    (hq : (Polynomial.cyclotomic m R).IsRoot (q : R)) (j : ι) :
    1 - hA.nahmShiftRatio q (m • Pi.single j 1) =
      C (((-1) ^ A j j : Rˣ) : R) * X j ^ m * hA.nahmShiftRatio q (m • A.col j) := by
  have hqm : q ^ m = 1 := Units.ext (by
    simpa using Polynomial.pow_eq_one_of_isRoot_cyclotomic hq)
  have hchoose : q ^ m.choose 2 = (-1) ^ (m + 1) := Units.ext (by
    simpa using Polynomial.pow_choose_two_eq_neg_one_pow_of_isRoot_cyclotomic hq)
  have hbase : (-q) ^ m * q ^ m.choose 2 = -1 := by
    rw [hchoose, neg_pow, hqm, mul_one, ← pow_add, Odd.neg_one_pow ⟨m, by ring⟩]
  have hsign : ((-q) ^ A j j) ^ m * (q ^ A j j) ^ m.choose 2 = (-1) ^ A j j := by
    rw [zpow_pow_eq_of_pow_eq rfl, zpow_pow_eq_of_pow_eq rfl, ← _root_.mul_zpow, hbase]
  obtain _ | m := m
  · -- `Φ_0 = 1` has a root only in the zero ring.
    have : Subsingleton R := subsingleton_of_zero_eq_one (by simpa using hq.symm)
    exact MvPowerSeries.ext fun _ ↦ Subsingleton.elim _ _
  -- At a root of `Φ_m` only the first and the last term of the sum survive.
  have h := sum_gaussianBinomial_mul_nahmShiftRatio hA q j (m + 1)
  rw [Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_eq_zero fun k hk ↦ by
    rw [gaussianBinomial_eq_zero_of_isRoot_cyclotomic hq dvd_rfl
        (Nat.not_dvd_of_pos_of_lt k.succ_pos (by simpa using hk)),
      zero_mul, map_zero, zero_mul, zero_mul], hsign, gaussianBinomial_self] at h
  rw [← h]
  simp

variable {q} in
/-- **Root orbits.** At a root `ζ` of the cyclotomic polynomial `Φ_m` with `m > 0`, for instance at
a primitive `m`-th root of unity in a domain, `R_{m a}(t, ζ) = R_a(t ^ m, 1)`, where `t ^ m`
replaces every variable by its `m`-th power. -/
theorem nahmShiftRatio_nsmul_eq_expand {m : ℕ} (hq : (Polynomial.cyclotomic m R).IsRoot (q : R))
    (hm : m ≠ 0) (a : ι → ℤ) :
    hA.nahmShiftRatio q (m • a) = expand m hm (hA.nahmShiftRatio (1 : Rˣ) a) := by
  classical
  have hqm : q ^ m = 1 := Units.ext (by
    simpa using Polynomial.pow_eq_one_of_isRoot_cyclotomic hq)
  refine congrFun (eq_of_torusScale_cocycle (q := (1 : Rˣ))
    (s := fun j ↦ C (((-1) ^ A j j : Rˣ) : R) * X j ^ m) (v := A.col)
    (F := fun a ↦ hA.nahmShiftRatio q (m • a))
    (G := fun a ↦ expand m hm (hA.nahmShiftRatio (1 : Rˣ) a)) (by simp [hm]) (fun a b ↦ ?_)
    (by simp) (one_sub_nahmShiftRatio_nsmul_single hA hq) (fun a b ↦ ?_) (by simp)
    fun j ↦ ?_) a
  · rw [torusScale_one_left, RingHom.id_apply, nahmShiftRatio_nsmul_add hA hqm]
  · rw [nahmShiftRatio_add, torusScale_one_left, RingHom.id_apply, map_mul, RingHom.id_apply]
  · rw [← map_one (expand m hm), ← map_sub, one_sub_nahmShiftRatio_single, map_mul, map_mul,
      expand_C, expand_X]

variable {q} in
/-- **The logarithm of the root orbit.** Let `ζ` be a root of the cyclotomic polynomial `Φ_m` with
`m > 0`, for instance a primitive `m`-th root of unity in a domain. If `m` divides `n j`, then
`log R_{e_j}(t, ζ)` and `log R_{e_j}(t ^ m, 1) / m` have the same coefficient at `t ^ n`. -/
theorem coeff_logOf_nahmShiftRatio_of_dvd [Algebra ℚ R] [DecidableEq ι] {m : ℕ}
    (hq : (Polynomial.cyclotomic m R).IsRoot (q : R)) (hm : m ≠ 0) {j : ι} {n : ι →₀ ℕ}
    (hn : m ∣ n j) :
    coeff n (logOf (hA.nahmShiftRatio q (Pi.single j 1))) =
      (m : ℚ)⁻¹ • coeff n (expand m hm (logOf (hA.nahmShiftRatio (1 : Rˣ) (Pi.single j 1)))) := by
  have h1 (q : Rˣ) := constantCoeff_nahmShiftRatio hA q (Pi.single j 1)
  have hqn : (q : R) ^ n j = 1 := orderOf_dvd_iff_pow_eq_one.1
    ((orderOf_dvd_of_pow_eq_one (Polynomial.pow_eq_one_of_isRoot_cyclotomic hq)).trans hn)
  -- The shifts by `s e_j` multiply the coefficient of `t ^ n` by `ζ ^ (s n_j) = 1`.
  have hshift (s : ℕ) (f : MvPowerSeries ι R) :
      coeff n (torusScale q (s • Pi.single j 1) f) = coeff n f := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [succ_nsmul', ← torusScale_torusScale, coeff_torusScale_single, hqn,
        one_mul, ih]
  rw [← logOf_expand _ _ (h1 1), ← nahmShiftRatio_nsmul_eq_expand hA hq hm, nahmShiftRatio_nsmul,
    logOf_prod fun s _ ↦ by rw [constantCoeff_torusScale, h1], map_sum,
    Finset.sum_congr rfl fun s _ ↦ by
      rw [torusScale_def, logOf_rescale _ (h1 q), ← torusScale_def, hshift],
    Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℚ,
    inv_smul_smul₀ (Nat.cast_ne_zero.2 hm)]

/-! ### The signed Nahm equations -/

/-- The shift ratio `R_a` as a unit of the power series ring, with inverse `σ^a R_{-a}`. -/
noncomputable def nahmShiftRatioUnit (a : ι → ℤ) : (MvPowerSeries ι R)ˣ :=
  Units.mkOfMulEqOne _ _ (nahmShiftRatio_mul_torusScale_neg hA q a)

/-- The underlying power series of `nahmShiftRatioUnit`. -/
@[simp]
theorem val_nahmShiftRatioUnit (a : ι → ℤ) :
    (hA.nahmShiftRatioUnit q a : MvPowerSeries ι R) = hA.nahmShiftRatio q a :=
  (rfl)

/-- The underlying power series of the inverse of `nahmShiftRatioUnit`. -/
@[simp]
theorem val_inv_nahmShiftRatioUnit (a : ι → ℤ) :
    ((hA.nahmShiftRatioUnit q a)⁻¹ : (MvPowerSeries ι R)ˣ) =
      torusScale q a (hA.nahmShiftRatio q (-a)) :=
  (rfl)

/-- The units given by the shift ratios commute with ring homomorphisms. -/
@[simp]
theorem map_nahmShiftRatioUnit (φ : R →+* S) (a : ι → ℤ) :
    Units.map (MvPowerSeries.map (σ := ι) φ : MvPowerSeries ι R →* MvPowerSeries ι S)
        (hA.nahmShiftRatioUnit q a) =
      hA.nahmShiftRatioUnit (Units.map (φ : R →* S) q) a :=
  Units.ext (by simp)

variable {q} in
/-- If `q ^ m = 1`, then `a ↦ R_{m a}` is multiplicative with values in the units. -/
theorem nahmShiftRatioUnit_nsmul_add {m : ℕ} (hq : q ^ m = 1) (a b : ι → ℤ) :
    hA.nahmShiftRatioUnit q (m • (a + b)) =
      hA.nahmShiftRatioUnit q (m • a) * hA.nahmShiftRatioUnit q (m • b) :=
  Units.ext (by
    simpa only [Units.val_mul, val_nahmShiftRatioUnit] using nahmShiftRatio_nsmul_add hA hq a b)

end Finite

section Fintype

variable [Fintype ι] {A : Matrix ι ι ℤ} (hA : A.IsSymm) {q : Rˣ}

/-- The shift ratio is the quotient `σ^a F_A / F_A` if every `1 - q ^ n` with `n > 0` is a unit. -/
theorem nahmShiftRatio_mul_formalNahmSeries (hq : ∀ n, IsUnit (1 - (q : R) ^ (n + 1)))
    (a : ι → ℤ) :
    hA.nahmShiftRatio q a * formalNahmSeries A q = torusScale q a (formalNahmSeries A q) := by
  classical
  have hG := mul_invOfUnit (formalNahmSeries A q) 1 (by simp)
  have h := congrFun ((eq_nahmShiftRatio_iff hA (G := fun a ↦
    torusScale q a (formalNahmSeries A q) * invOfUnit (formalNahmSeries A q) 1)).2
      (quotient_system hA hq hG)) a
  rw [← h, mul_assoc, mul_comm _ (formalNahmSeries A q), hG, mul_one]

/-- **The logarithmic form of the `q`-difference equation** `σ^a F_A = R_a F_A`: the logarithm of
`R_a` is `σ^a log F_A - log F_A`. -/
theorem logOf_nahmShiftRatio [Algebra ℚ R] (hq : ∀ n, IsUnit (1 - (q : R) ^ (n + 1)))
    (a : ι → ℤ) :
    logOf (hA.nahmShiftRatio q a) =
      torusScale q a (logOf (formalNahmSeries A q)) - logOf (formalNahmSeries A q) := by
  have hF := constantCoeff_formalNahmSeries A q
  rw [eq_sub_iff_add_eq, ← logOf_mul (constantCoeff_nahmShiftRatio hA q a) hF,
    nahmShiftRatio_mul_formalNahmSeries hA hq, torusScale_def, logOf_rescale _ hF]

/-- If `q ^ m = 1`, then `R_{m a}` is the product of the integer powers `R_{m e_i} ^ a i`. -/
theorem nahmShiftRatioUnit_nsmul_eq_prod [DecidableEq ι] {m : ℕ} (hq : q ^ m = 1) (a : ι → ℤ) :
    hA.nahmShiftRatioUnit q (m • a) =
      ∏ i, hA.nahmShiftRatioUnit q (m • Pi.single i 1) ^ a i := by
  -- A character of `ι → ℤ` is the product of the powers of its values at the unit vectors.
  let χ : Multiplicative (ι → ℤ) →* (MvPowerSeries ι R)ˣ := MonoidHom.mk'
    (fun a ↦ hA.nahmShiftRatioUnit q (m • a.toAdd)) fun a b ↦ by
      rw [toAdd_mul, nahmShiftRatioUnit_nsmul_add hA hq]
  have h := DFunLike.congr_fun (freeAbelianPiCharEquiv.symm_apply_apply χ) (.ofAdd a)
  rw [freeAbelianPiCharEquiv_symm_apply_ofAdd] at h
  simpa [χ] using h.symm

/-- **The orbit products solve the deformed signed Nahm equations.** At a root `q` of the
cyclotomic polynomial `Φ_m`, for instance at a primitive `m`-th root of unity in a domain, the units
`U_i = R_{m e_i}` satisfy `1 - U_j = (-1) ^ A j j * t j ^ m * ∏ i, U_i ^ A j i`. For `m = 1` and
`q = 1` the variables themselves are the deformation parameters. -/
theorem one_sub_nahmShiftRatio_nsmul_single_eq_prod [DecidableEq ι] {m : ℕ}
    (hq : (Polynomial.cyclotomic m R).IsRoot (q : R)) (j : ι) :
    1 - hA.nahmShiftRatio q (m • Pi.single j 1) =
      ((nahmSign A j : ℤ) : MvPowerSeries ι R) * (X j ^ m *
        ((∏ i, hA.nahmShiftRatioUnit q (m • Pi.single i 1) ^ A j i : (MvPowerSeries ι R)ˣ) :
          MvPowerSeries ι R)) := by
  have hs : C (((-1) ^ A j j : Rˣ) : R) = ((nahmSign A j : ℤ) : MvPowerSeries ι R) := by
    rw [nahmSign_apply]
    rcases (A j j).even_or_odd with h | h <;> simp [h.neg_one_zpow]
  have hqm : q ^ m = 1 := Units.ext (by
    simpa using Polynomial.pow_eq_one_of_isRoot_cyclotomic hq)
  rw [one_sub_nahmShiftRatio_nsmul_single hA hq, hs, mul_assoc, ← val_nahmShiftRatioUnit,
    nahmShiftRatioUnit_nsmul_eq_prod hA hqm]
  simp only [col_apply, hA.apply]

variable (R) in
/-- At `q = 1` the shift ratios at the unit vectors are the deformed Nahm solution. -/
theorem nahmShiftRatio_one_left_single [DecidableEq ι] (j : ι) :
    hA.nahmShiftRatio (1 : Rˣ) (Pi.single j 1) = deformedNahmSolution R A j := by
  have h := one_sub_nahmShiftRatio_nsmul_single_eq_prod hA (q := (1 : Rˣ)) (m := 1) (by simp)
  simp only [one_smul, pow_one, ← mul_assoc, ← val_nahmShiftRatioUnit] at h
  rw [← eq_deformedNahmSolution_iff.2 h, val_nahmShiftRatioUnit]

/-- **The orbit products are the deformed Nahm solution at `t ^ m`.** At a root `ζ` of the
cyclotomic polynomial `Φ_m` with `m > 0`, for instance at a primitive `m`-th root of unity in a
domain, `R_{m e_j}(t, ζ) = z_j(t ^ m)`. -/
theorem nahmShiftRatio_nsmul_single_eq_expand_deformedNahmSolution [DecidableEq ι] {m : ℕ}
    (hq : (Polynomial.cyclotomic m R).IsRoot (q : R)) (hm : m ≠ 0) (j : ι) :
    hA.nahmShiftRatio q (m • Pi.single j 1) =
      expand m hm (deformedNahmSolution R A j : MvPowerSeries ι R) := by
  rw [nahmShiftRatio_nsmul_eq_expand hA hq hm, nahmShiftRatio_one_left_single]

end Fintype

end Matrix.IsSymm
