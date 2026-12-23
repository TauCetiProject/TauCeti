/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NahmSeries.Equations
public import TauCeti.NumberTheory.NahmSeries.FormalSeries.Basic
public import TauCeti.RingTheory.Polynomial.GaussianBinomial.Basic
public import Mathlib.RingTheory.MvPowerSeries.Expand
import TauCeti.Algebra.Polynomial.Laurent.Basic
import TauCeti.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Shift ratios of the formal Nahm series and their values at roots of unity

Let `F_A(t, q)` be the formal Nahm series of a symmetric integral matrix `A`, and let `σ^a` be the
`q`-shift `t i ↦ q ^ a i * t i` of an integer vector `a`. The coefficients of `F_A` have the
denominators `(q; q)_n`, so `F_A` cannot be evaluated at a root of unity `q`. Its *shift ratios*

`R_a(t, q) = σ^a F_A / F_A`

can: their coefficients are Laurent polynomials in `q` with integer coefficients, for negative
entries of `a` too. This file constructs `R_a` over every commutative ring and at every unit `q`,
and computes the orbit products `∏ s < m, σ_j ^ s R_{e_j} = R_{m e_j}` at a primitive `m`-th root of
unity `ζ`. Here `e_j` is the unit vector of `j`, and `σ_j` is the shift by `e_j`.

The `q`-difference system of `F_A` gives the equations

* `R_{a + b} = R_a * σ^a R_b` and `R_0 = 1`,
* `1 - R_{e_j} = (-q) ^ A j j * t j * R_{A_{*, j}}`, with the `j`-th column of `A`.

They determine the family `R` over every commutative ring, and they show by induction on the degree
that its coefficients lie in `ℤ[q, q⁻¹]`. At `q = ζ` the iterated equation loses all its middle
terms, since the Gaussian binomials `[m k]_ζ` with `0 < k < m` vanish, and the same uniqueness gives
`R_{m a}(t, ζ) = R_a(t ^ m, 1)`. The units `U_j = R_{m e_j}(t, ζ)` solve the signed Nahm equations
with deformation parameters `t j ^ m`.

## Main definitions

* `TauCeti.nahmShiftRatio hA q a`: the shift ratio `R_a(t, q)`.
* `TauCeti.nahmShiftRatioUnit hA q a`: the shift ratio as a unit of the power series ring.

## Main results

* `TauCeti.nahmShiftRatio_mul_formalNahmSeries`: `R_a * F_A = σ^a F_A`, when every `1 - q ^ n` with
  `n > 0` is a unit.
* `TauCeti.eq_nahmShiftRatio_iff`: the characterization by the equations above.
* `TauCeti.coeff_nahmShiftRatio_mem`, `TauCeti.map_nahmShiftRatio`: integrality, and specialization
  along ring homomorphisms.
* `TauCeti.nahmShiftRatio_nsmul`: the orbit product telescopes.
* `TauCeti.sum_gaussianBinomial_mul_nahmShiftRatio`: the iterated `q`-difference equation.
* `TauCeti.nahmShiftRatio_nsmul_eq_expand`: `R_{m a}(t, ζ) = R_a(t ^ m, 1)`.
* `TauCeti.one_sub_nahmShiftRatio_nsmul_single_eq_prod`: the orbit products solve the deformed
  signed Nahm equations.

## References

* S. Garoufalidis, P. Scholze, C. Wheeler and D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241, §2.4, proof of Theorem 6, (83)–(89).
-/

public section

open Matrix MvPowerSeries
open scoped LaurentPolynomial

namespace TauCeti

variable {ι R S : Type*} [DecidableEq ι] [CommRing R] [CommRing S]

/-! ### Existence -/

/-- If `G` is the inverse of the formal Nahm series, the quotients `σ^a F_A * G` satisfy the
equations that characterize the shift ratios. -/
private theorem quotient_system [Fintype ι] {A : Matrix ι ι ℤ} (hA : A.IsSymm) {q : Rˣ}
    (hq : ∀ n, IsUnit (1 - (q : R) ^ (n + 1))) {G : MvPowerSeries ι R}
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

/-- A ring homomorphism maps the powers of `-q` to the powers of minus the image of `q`. -/
private theorem map_neg_zpow (φ : R →+* S) (q : Rˣ) (k : ℤ) :
    φ (((-q) ^ k : Rˣ) : R) = (((-Units.map (φ : R →* S) q) ^ k : Sˣ) : S) := by
  rw [show -Units.map (φ : R →* S) q = Units.map (φ : R →* S) (-q) by ext; simp, ← map_zpow]
  exact (Units.coe_map (φ : R →* S) _).symm

/-- In the fraction field of `ℤ[T;T⁻¹]` every `1 - T ^ n` with `n > 0` is a unit. -/
private theorem isUnit_one_sub_genericUnit_pow (n : ℕ) :
    IsUnit (1 - ((Units.map (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) : _ →* _)
      (LaurentPolynomial.genericUnit ℤ) : (FractionRing ℤ[T;T⁻¹])ˣ) :
        FractionRing ℤ[T;T⁻¹]) ^ (n + 1)) := by
  rw [isUnit_iff_ne_zero, Units.coe_map, MonoidHom.coe_ofClass, ← map_pow,
    ← map_one (algebraMap ℤ[T;T⁻¹] _), ← map_sub, map_ne_zero_iff _
      (IsFractionRing.injective ℤ[T;T⁻¹] _), ← Units.val_pow_eq_pow_val, ← zpow_natCast,
    LaurentPolynomial.genericUnit_zpow_val, ← LaurentPolynomial.T_zero]
  exact LaurentPolynomial.T_sub_T_ne_zero (by omega)

/-- The shift ratios exist over `ℤ[T;T⁻¹]`, at the unit `T`. -/
private theorem exists_shiftRatio [Finite ι] {A : Matrix ι ι ℤ} (hA : A.IsSymm) :
    ∃ U : (ι → ℤ) → MvPowerSeries ι ℤ[T;T⁻¹],
      (∀ a b, U (a + b) = U a * torusScale (LaurentPolynomial.genericUnit ℤ) a (U b)) ∧ U 0 = 1 ∧
      ∀ j, 1 - U (Pi.single j 1) =
        C (((-LaurentPolynomial.genericUnit ℤ) ^ A j j : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) *
          X j * U (A.col j) := by
  cases nonempty_fintype ι
  let K := FractionRing ℤ[T;T⁻¹]
  let φ : ℤ[T;T⁻¹] →+* K := algebraMap _ _
  let q : Kˣ := Units.map (φ : _ →* K) (LaurentPolynomial.genericUnit ℤ)
  have hφ : Function.Injective (map (σ := ι) φ) := fun f g h ↦ MvPowerSeries.ext fun n ↦
    IsFractionRing.injective ℤ[T;T⁻¹] K (by simpa only [coeff_map] using congrArg (coeff n) h)
  obtain ⟨h₁, h₂, h₃⟩ := quotient_system hA (q := q) isUnit_one_sub_genericUnit_pow
    (mul_invOfUnit (formalNahmSeries A q) 1 (by simp))
  have hS (u : ℤ[T;T⁻¹]ˣ) : ((Units.map (φ : _ →* K) u : Kˣ) : K) ∈ φ.range := ⟨u, rfl⟩
  have hex (a : ι → ℤ) : ∃ f : MvPowerSeries ι ℤ[T;T⁻¹], map φ f =
      torusScale q a (formalNahmSeries A q) * invOfUnit (formalNahmSeries A q) 1 := by
    choose u hu using coeff_mem_of_torusScale_cocycle (S := φ.range) (q := q) (hS _)
      (by rw [← map_inv]; exact hS _) (s := fun j ↦ C (((-q) ^ A j j : Kˣ) : K) * X j)
      (v := A.col) (F := fun a ↦ torusScale q a (formalNahmSeries A q) *
        invOfUnit (formalNahmSeries A q) 1) (by simp) (fun j n ↦ by
          rw [coeff_C_mul, coeff_X, ← map_neg_zpow]
          exact mul_mem ⟨_, rfl⟩ (by split_ifs <;> simp)) h₁ h₂ h₃ a
    exact ⟨u, MvPowerSeries.ext hu⟩
  choose U hU using hex
  refine ⟨U, fun a b ↦ hφ ?_, hφ ?_, fun j ↦ hφ ?_⟩
  · rw [map_mul, map_torusScale, hU, hU, hU, h₁]
  · rw [hU, h₂, map_one]
  · rw [map_sub, map_one, map_mul, map_mul, hU, hU, h₃, map_C, map_X, map_neg_zpow φ]

/-! ### The shift ratios and their equations -/

/-- The *shift ratio* `R_a(t, q)` of the formal Nahm series `F_A` of a symmetric integral matrix
`A`, for an integer vector `a` and any unit `q` of a commutative ring. It is the specialization at
`q` of a power series over `ℤ[T;T⁻¹]`, and equals `σ^a F_A / F_A` wherever `F_A` satisfies its
`q`-difference system (`nahmShiftRatio_mul_formalNahmSeries`). At roots of unity, where `F_A` has
poles, `R_a` is still defined. It is characterized by `eq_nahmShiftRatio_iff`. -/
noncomputable def nahmShiftRatio [Finite ι] {A : Matrix ι ι ℤ} (hA : A.IsSymm) (q : Rˣ)
    (a : ι → ℤ) : MvPowerSeries ι R :=
  map (LaurentPolynomial.eval₂ (Int.castRingHom R) q)
    ((exists_shiftRatio hA).choose a)

section Finite

variable [Finite ι] {A : Matrix ι ι ℤ} (hA : A.IsSymm) (q : Rˣ)

/-- The cocycle law `R_{a + b} = R_a * σ^a R_b` of the shift ratios. -/
theorem nahmShiftRatio_add (a b : ι → ℤ) :
    nahmShiftRatio hA q (a + b) =
      nahmShiftRatio hA q a * torusScale q a (nahmShiftRatio hA q b) := by
  simp only [nahmShiftRatio]
  rw [(exists_shiftRatio hA).choose_spec.1, map_mul, map_torusScale,
    LaurentPolynomial.units_map_eval₂_genericUnit]

/-- The shift ratio at the zero vector is `1`. -/
@[simp]
theorem nahmShiftRatio_zero : nahmShiftRatio hA q 0 = 1 := by
  rw [nahmShiftRatio, (exists_shiftRatio hA).choose_spec.2.1, map_one]

/-- The `q`-difference system for the shift ratios at the unit vectors:
`1 - R_{e_j} = (-q) ^ A j j * t j * R_{A_{*, j}}`, with the whole `j`-th column of `A`. -/
theorem one_sub_nahmShiftRatio_single (j : ι) :
    1 - nahmShiftRatio hA q (Pi.single j 1) =
      C (((-q) ^ A j j : Rˣ) : R) * X j * nahmShiftRatio hA q (A.col j) := by
  have h := congrArg (map (LaurentPolynomial.eval₂ (Int.castRingHom R) q))
    ((exists_shiftRatio hA).choose_spec.2.2 j)
  rwa [map_sub, map_one, map_mul, map_mul, map_C, map_X, map_neg_zpow,
    LaurentPolynomial.units_map_eval₂_genericUnit] at h

variable {q} in
/-- **Characterization of the shift ratios.** Over every commutative ring and at every unit `q`, the
shift ratios are the only family of power series that satisfies the cocycle law, has value `1` at
the zero vector, and satisfies the `q`-difference system at the unit vectors. -/
theorem eq_nahmShiftRatio_iff {G : (ι → ℤ) → MvPowerSeries ι R} :
    G = nahmShiftRatio hA q ↔ (∀ a b, G (a + b) = G a * torusScale q a (G b)) ∧ G 0 = 1 ∧
      ∀ j, 1 - G (Pi.single j 1) =
        C (((-q) ^ A j j : Rˣ) : R) * X j * G (A.col j) := by
  refine ⟨?_, fun h ↦ eq_of_torusScale_cocycle (by simp) h.1 h.2.1 h.2.2
    (nahmShiftRatio_add hA q) (nahmShiftRatio_zero hA q) (one_sub_nahmShiftRatio_single hA q)⟩
  rintro rfl
  exact ⟨nahmShiftRatio_add hA q, nahmShiftRatio_zero hA q, one_sub_nahmShiftRatio_single hA q⟩

/-- The shift ratios commute with ring homomorphisms. With `q` the variable of `ℤ[T;T⁻¹]` this
specializes the shift ratios to every unit of every commutative ring. -/
theorem map_nahmShiftRatio (φ : R →+* S) (a : ι → ℤ) :
    map φ (nahmShiftRatio hA q a) =
      nahmShiftRatio hA (Units.map (φ : R →* S) q) a := by
  refine congrFun ((eq_nahmShiftRatio_iff hA (G := fun a ↦ map φ (nahmShiftRatio hA q a))).2
    ⟨fun a b ↦ ?_, ?_, fun j ↦ ?_⟩) a
  · rw [nahmShiftRatio_add, map_mul, map_torusScale]
  · rw [nahmShiftRatio_zero, map_one]
  · rw [← map_one (map φ), ← map_sub, one_sub_nahmShiftRatio_single, map_mul, map_mul, map_C,
      map_X, map_neg_zpow]

/-- The shift ratios have constant coefficient `1`. -/
@[simp]
theorem constantCoeff_nahmShiftRatio (a : ι → ℤ) :
    constantCoeff (nahmShiftRatio hA q a) = 1 := by
  refine constantCoeff_eq_one_of_torusScale_cocycle (nahmShiftRatio_add hA q)
    (nahmShiftRatio_zero hA q) (fun j ↦ ?_) a
  have h := congrArg constantCoeff (one_sub_nahmShiftRatio_single hA q j)
  exact (sub_eq_zero.1 (by simpa using h)).symm

/-- **Integrality of the shift ratios.** The coefficients of every `R_a`, including negative `a`,
lie in every subring that contains `q` and `q⁻¹`. In `ℚ(q)` the smallest one is `ℤ[q, q⁻¹]`. -/
theorem coeff_nahmShiftRatio_mem {S : Subring R} (hq : (q : R) ∈ S)
    (hq' : ((q⁻¹ : Rˣ) : R) ∈ S) (a : ι → ℤ) (n : ι →₀ ℕ) :
    coeff n (nahmShiftRatio hA q a) ∈ S := by
  let u : Sˣ := ⟨⟨q, hq⟩, ⟨_, hq'⟩, Subtype.ext q.mul_inv, Subtype.ext q.inv_mul⟩
  rw [show q = Units.map (S.subtype : S →* R) u by ext; rfl, ← map_nahmShiftRatio, coeff_map]
  exact Subtype.coe_prop _

/-- The recursion of the shift ratios in the direction of a unit vector:
`R_{a + e_j} = R_a - (-q) ^ A j j * q ^ a j * t j * R_{a + A_{*, j}}`. -/
theorem nahmShiftRatio_add_single (a : ι → ℤ) (j : ι) :
    nahmShiftRatio hA q (a + Pi.single j 1) = nahmShiftRatio hA q a -
      C (((-q) ^ A j j * q ^ a j : Rˣ) : R) * X j *
        nahmShiftRatio hA q (a + A.col j) := by
  rw [nahmShiftRatio_add, nahmShiftRatio_add, ← sub_sub_cancel 1 (nahmShiftRatio hA q
    (Pi.single j 1)), one_sub_nahmShiftRatio_single, map_sub, map_one, map_mul, map_mul,
    torusScale_C, torusScale_X, Units.val_mul, map_mul]
  ring

/-- The inverse of `R_a` is `σ^a R_{-a}`. -/
theorem nahmShiftRatio_mul_neg (a : ι → ℤ) :
    nahmShiftRatio hA q a * torusScale q a (nahmShiftRatio hA q (-a)) = 1 := by
  rw [← nahmShiftRatio_add, add_neg_cancel, nahmShiftRatio_zero]

/-- The product of `R_a` over the shifts by `0, a, …, (m - 1) a` telescopes to `R_{m a}`. For a unit
vector `a = e_j` this is the product of an orbit of length `m` of the shift `σ_j`. -/
theorem nahmShiftRatio_nsmul (a : ι → ℤ) (m : ℕ) :
    nahmShiftRatio hA q (m • a) =
      ∏ s ∈ Finset.range m, torusScale q (s • a) (nahmShiftRatio hA q a) := by
  induction m with
  | zero => simp
  | succ m ih => rw [succ_nsmul, nahmShiftRatio_add, ih, Finset.prod_range_succ]

/-- Inversion of `q` exchanges the matrices `A` and `1 - A` and reverses the shift. -/
theorem nahmShiftRatio_inv (a : ι → ℤ) :
    nahmShiftRatio hA q⁻¹ a = nahmShiftRatio (isSymm_one.sub hA) q (-a) := by
  have hB : (1 - A).IsSymm := isSymm_one.sub hA
  refine (congrFun ((eq_nahmShiftRatio_iff hA (G := fun a ↦ nahmShiftRatio hB q (-a))).2
    ⟨fun a b ↦ ?_, ?_, fun j ↦ ?_⟩) a).symm
  · rw [neg_add, nahmShiftRatio_add, torusScale_inv_left]
  · simp
  · have h := nahmShiftRatio_add_single hB q (-Pi.single j 1) j
    have hcol : -Pi.single j 1 + (1 - A).col j = -A.col j := by
      ext i
      simp only [Pi.add_apply, Pi.neg_apply, Pi.single_apply, col_apply, Matrix.sub_apply,
        Matrix.one_apply]
      ring
    have hu : (-q⁻¹) ^ A j j = -((-q) ^ (1 - A) j j * q ^ (-Pi.single j 1 : ι → ℤ) j) := by
      rw [← inv_neg, _root_.inv_zpow', Matrix.sub_apply, Matrix.one_apply_eq, _root_.zpow_sub,
        zpow_one, Pi.neg_apply, Pi.single_eq_same, _root_.zpow_neg_one, _root_.zpow_neg]
      ext
      simp [mul_comm, mul_left_comm]
    rw [neg_add_cancel, nahmShiftRatio_zero, hcol] at h
    rw [hu, h, Units.val_neg, map_neg]
    ring

/-! ### Root orbits -/

/-- The first order recursion at the vectors `(m - k) e_j + k A_{*, j}`. -/
private theorem nahmShiftRatio_nsmul_single_add_nsmul_col (j : ι) {k m : ℕ} (hk : k ≤ m) :
    nahmShiftRatio hA q ((m - k) • Pi.single j 1 + k • A.col j) =
      nahmShiftRatio hA q ((m + 1 - k) • Pi.single j 1 + k • A.col j) +
        C ((q : R) ^ (m - k) * (((-q) ^ A j j * (q ^ A j j) ^ k : Rˣ) : R)) * X j *
          nahmShiftRatio hA q ((m - k) • Pi.single j 1 + (k + 1) • A.col j) := by
  have h := nahmShiftRatio_add_single hA q ((m - k) • Pi.single j 1 + k • A.col j) j
  have ha : (((m - k) • Pi.single j 1 + k • A.col j : ι → ℤ)) j = (m - k : ℕ) + A j j * k := by
    simp [mul_comm]
  rw [ha, _root_.zpow_add, zpow_natCast, _root_.zpow_mul, zpow_natCast] at h
  rw [Nat.sub_add_comm hk, succ_nsmul _ (m - k), succ_nsmul _ k, add_right_comm, h,
    add_assoc _ (k • _), ← Units.val_pow_eq_pow_val, ← Units.val_mul, mul_left_comm]
  ring

/-- The `m`-fold iterate of the `q`-difference equation of the variable `t j`. The equation says
that `F_A` is fixed by `σ_j + M`, where `M = (-q) ^ A j j * t j * σ^{A_{*, j}}`, and the two
operators satisfy `σ_j M = q M σ_j`. So `F_A` is fixed by
`(σ_j + M) ^ m = ∑ k ≤ m, [m k]_q M ^ k σ_j ^ (m - k)`, and dividing by `F_A` gives this sum. It
holds at every unit `q`. -/
theorem sum_gaussianBinomial_mul_nahmShiftRatio (j : ι) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), C (gaussianBinomial (q : R) m k *
        (((-q) ^ A j j) ^ k * (q ^ A j j) ^ k.choose 2 : Rˣ)) * X j ^ k *
          nahmShiftRatio hA q ((m - k) • Pi.single j 1 + k • A.col j) = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    -- The first halves, reindexed; the new last term vanishes.
    have hfst : ∑ k ∈ Finset.range (m + 1), C (gaussianBinomial (q : R) m k *
          (((-q) ^ A j j) ^ k * (q ^ A j j) ^ k.choose 2 : Rˣ)) * X j ^ k *
            nahmShiftRatio hA q ((m + 1 - k) • Pi.single j 1 + k • A.col j) =
        ∑ k ∈ Finset.range (m + 1), C (gaussianBinomial (q : R) m (k + 1) *
          (((-q) ^ A j j) ^ (k + 1) * (q ^ A j j) ^ (k + 1).choose 2 : Rˣ)) *
            X j ^ (k + 1) *
              nahmShiftRatio hA q ((m - k) • Pi.single j 1 + (k + 1) • A.col j) +
          nahmShiftRatio hA q ((m + 1) • Pi.single j 1) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ _ m,
        gaussianBinomial_eq_zero_of_lt _ m.lt_succ_self]
      simp
    rw [Finset.sum_congr rfl fun k hk ↦ by
      rw [nahmShiftRatio_nsmul_single_add_nsmul_col hA q j (Finset.mem_range_succ_iff.1 hk),
        mul_add], Finset.sum_add_distrib, hfst, add_right_comm, ← Finset.sum_add_distrib] at ih
    rw [← ih, Finset.sum_range_succ' _ (m + 1)]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hc : (k + 1).choose 2 = k.choose 2 + k := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
      rw [Nat.add_sub_add_right, gaussianBinomial_succ_succ', hc]
      simp only [map_mul, map_add, map_pow, Units.val_mul, pow_succ, pow_add]
      ring
    · simp

variable {q} in
/-- If `q ^ m = 1`, then `a ↦ R_{m a}` is multiplicative. -/
theorem nahmShiftRatio_nsmul_add {m : ℕ} (hq : q ^ m = 1) (a b : ι → ℤ) :
    nahmShiftRatio hA q (m • (a + b)) =
      nahmShiftRatio hA q (m • a) * nahmShiftRatio hA q (m • b) := by
  rw [nsmul_add, nahmShiftRatio_add, torusScale_eq_id fun i ↦ ?_, RingHom.id_apply]
  rw [Pi.smul_apply, nsmul_eq_mul, _root_.zpow_mul, zpow_natCast, hq, _root_.one_zpow]

variable {q} in
/-- At a primitive `m`-th root of unity `q` in a ring without zero divisors, the shift ratios at `m`
times the unit vectors satisfy the equations
`1 - R_{m e_j} = (-1) ^ A j j * t j ^ m * R_{m A_{*, j}}`. -/
theorem one_sub_nahmShiftRatio_nsmul_single [NoZeroDivisors R] {m : ℕ} (hq : IsPrimitiveRoot q m)
    (hm : m ≠ 0) (j : ι) :
    1 - nahmShiftRatio hA q (m • Pi.single j 1) =
      C (((-1) ^ A j j : Rˣ) : R) * X j ^ m * nahmShiftRatio hA q (m • A.col j) := by
  cases subsingleton_or_nontrivial R
  · exact MvPowerSeries.ext fun _ ↦ Subsingleton.elim _ _
  have := NoZeroDivisors.to_isDomain R
  have hq' : IsPrimitiveRoot (q : R) m := IsPrimitiveRoot.coe_units_iff.2 hq
  have hchoose : q ^ m.choose 2 = (-1) ^ (m + 1) := by
    ext
    have := hq'.prod_range_pow_eq_neg_one_pow (Nat.pos_of_ne_zero hm)
    rw [Finset.prod_pow_eq_pow_sum, Finset.sum_range_id, ← Nat.choose_two_right] at this
    simpa using this
  have hsign : ((-q) ^ A j j) ^ m * (q ^ A j j) ^ m.choose 2 = (-1) ^ A j j := by
    have hcomm (u : Rˣ) (k : ℤ) (n : ℕ) : (u ^ k) ^ n = (u ^ n) ^ k := by
      simpa only [zpow_natCast] using _root_.zpow_comm u k n
    rw [hcomm, hcomm, ← _root_.mul_zpow, hchoose, neg_pow, hq.pow_eq_one, mul_one,
      ← pow_add, Odd.neg_one_pow ⟨m, by ring⟩]
  -- At a primitive `m`-th root of unity only the first and the last term of the sum survive.
  have h := sum_gaussianBinomial_mul_nahmShiftRatio hA q j m
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  rw [Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_eq_zero fun k hk ↦ by
    rw [hq'.gaussianBinomial_eq_zero k.succ_ne_zero (by simpa using hk), zero_mul, map_zero,
      zero_mul, zero_mul], hsign, gaussianBinomial_self] at h
  rw [← h]
  simp

variable {q} in
/-- **Root orbits.** At a primitive `m`-th root of unity `ζ` in a ring without zero divisors,
`R_{m a}(t, ζ) = R_a(t ^ m, 1)`, where `t ^ m` replaces every variable by its `m`-th power. -/
theorem nahmShiftRatio_nsmul_eq_expand [NoZeroDivisors R] {m : ℕ} (hq : IsPrimitiveRoot q m)
    (hm : m ≠ 0) (a : ι → ℤ) :
    nahmShiftRatio hA q (m • a) = expand m hm (nahmShiftRatio hA (1 : Rˣ) a) := by
  refine congrFun (eq_of_torusScale_cocycle (q := (1 : Rˣ))
    (s := fun j ↦ C (((-1) ^ A j j : Rˣ) : R) * X j ^ m) (v := A.col)
    (F := fun a ↦ nahmShiftRatio hA q (m • a))
    (G := fun a ↦ expand m hm (nahmShiftRatio hA (1 : Rˣ) a)) (by simp [hm]) (fun a b ↦ ?_)
    (by simp) (one_sub_nahmShiftRatio_nsmul_single hA hq hm) (fun a b ↦ ?_) (by simp)
    fun j ↦ ?_) a
  · rw [torusScale_one_left, RingHom.id_apply, nahmShiftRatio_nsmul_add hA hq.pow_eq_one]
  · rw [nahmShiftRatio_add, torusScale_one_left, RingHom.id_apply, map_mul, RingHom.id_apply]
  · rw [← map_one (expand m hm), ← map_sub, one_sub_nahmShiftRatio_single, map_mul, map_mul,
      expand_C, expand_X]

/-! ### The signed Nahm equations -/

/-- The shift ratio `R_a` as a unit of the power series ring, with inverse `σ^a R_{-a}`. -/
noncomputable def nahmShiftRatioUnit (a : ι → ℤ) : (MvPowerSeries ι R)ˣ :=
  Units.mkOfMulEqOne _ _ (nahmShiftRatio_mul_neg hA q a)

/-- The underlying power series of `nahmShiftRatioUnit`. -/
@[simp]
theorem val_nahmShiftRatioUnit (a : ι → ℤ) :
    (nahmShiftRatioUnit hA q a : MvPowerSeries ι R) = nahmShiftRatio hA q a :=
  (rfl)

/-- The underlying power series of the inverse of `nahmShiftRatioUnit`. -/
@[simp]
theorem val_inv_nahmShiftRatioUnit (a : ι → ℤ) :
    ((nahmShiftRatioUnit hA q a)⁻¹ : (MvPowerSeries ι R)ˣ) =
      torusScale q a (nahmShiftRatio hA q (-a)) :=
  (rfl)

end Finite

section Fintype

variable [Fintype ι] {A : Matrix ι ι ℤ} (hA : A.IsSymm) {q : Rˣ}

/-- The shift ratio is the quotient `σ^a F_A / F_A` if every `1 - q ^ n` with `n > 0` is a unit. -/
theorem nahmShiftRatio_mul_formalNahmSeries (hq : ∀ n, IsUnit (1 - (q : R) ^ (n + 1)))
    (a : ι → ℤ) :
    nahmShiftRatio hA q a * formalNahmSeries A q = torusScale q a (formalNahmSeries A q) := by
  have hG := mul_invOfUnit (formalNahmSeries A q) 1 (by simp)
  have h := congrFun ((eq_nahmShiftRatio_iff hA (G := fun a ↦
    torusScale q a (formalNahmSeries A q) * invOfUnit (formalNahmSeries A q) 1)).2
      (quotient_system hA hq hG)) a
  rw [← h, mul_assoc, mul_comm _ (formalNahmSeries A q), hG, mul_one]

/-- If `q ^ m = 1`, then `R_{m a}` is the product of the integer powers `R_{m e_i} ^ a i`. -/
theorem nahmShiftRatioUnit_nsmul_eq_prod {m : ℕ} (hq : q ^ m = 1) (a : ι → ℤ) :
    nahmShiftRatioUnit hA q (m • a) =
      ∏ i, nahmShiftRatioUnit hA q (m • Pi.single i 1) ^ a i := by
  let f : (ι → ℤ) →+ Additive (MvPowerSeries ι R)ˣ := AddMonoidHom.mk'
    (fun a ↦ Additive.ofMul (nahmShiftRatioUnit hA q (m • a)))
    fun a b ↦ congrArg Additive.ofMul (Units.ext (nahmShiftRatio_nsmul_add hA hq a b))
  have h : f a = ∑ i, a i • f (Pi.single i 1) := by
    simp_rw [← map_zsmul, ← map_sum, ← Pi.single_smul, zsmul_one, Int.cast_id,
      Finset.univ_sum_single]
  simpa [f, toMul_sum, toMul_zsmul] using congrArg Additive.toMul h

/-- **The orbit products solve the deformed signed Nahm equations.** At a primitive `m`-th root of
unity `q` in a ring without zero divisors the units `U_i = R_{m e_i}` satisfy
`1 - U_j = (-1) ^ A j j * t j ^ m * ∏ i, U_i ^ A j i`. For `m = 1` and `q = 1` the variables
themselves are the deformation parameters. -/
theorem one_sub_nahmShiftRatio_nsmul_single_eq_prod [NoZeroDivisors R] {m : ℕ}
    (hq : IsPrimitiveRoot q m) (hm : m ≠ 0) (j : ι) :
    1 - nahmShiftRatio hA q (m • Pi.single j 1) =
      ((nahmSign A j : ℤ) : MvPowerSeries ι R) * (X j ^ m *
        ((∏ i, nahmShiftRatioUnit hA q (m • Pi.single i 1) ^ A j i : (MvPowerSeries ι R)ˣ) :
          MvPowerSeries ι R)) := by
  have hs : C (((-1) ^ A j j : Rˣ) : R) = ((nahmSign A j : ℤ) : MvPowerSeries ι R) := by
    rw [nahmSign_apply]
    rcases (A j j).even_or_odd with h | h <;> simp [h.neg_one_zpow]
  rw [one_sub_nahmShiftRatio_nsmul_single hA hq hm, hs, mul_assoc, ← val_nahmShiftRatioUnit,
    nahmShiftRatioUnit_nsmul_eq_prod hA hq.pow_eq_one]
  simp only [col_apply, hA.apply]

end Fintype

end TauCeti
