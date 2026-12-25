/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import TauCeti.Analysis.Calculus.IteratedDeriv.Wronskian
public import TauCeti.Analysis.ODE.Complex.Wronskian
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Wronskians of complex powers and power-times-regular families

This file computes the Wronskian `TauCeti.derivWronskian` of complex power functions `z ↦ z ^ ρᵢ`
on `Complex.slitPlane`, and determines the leading asymptotic behavior as `z → 0` in
`Complex.slitPlane` of the Wronskian of power-times-regular families `z ↦ z ^ ρᵢ * hᵢ z` with each
`hᵢ` of class `C^(n - 1)` (in particular holomorphic) at `0`.

## Main results

* `TauCeti.derivWronskian_eq_det_transpose`: the Wronskian `det (fᵢ⁽ʲ⁾(x))` equals the transposed
  determinant `det (fⱼ⁽ⁱ⁾(x))`.
* `TauCeti.det_descPochhammer_eq_det_vandermonde`, `TauCeti.det_descPochhammer`: the determinant
  of `((descPochhammer R j).eval (v i))_{i, j < n}` equals the Vandermonde determinant
  `∏ i, ∏ j ∈ Finset.Ioi i, (v j - v i)` over any commutative ring.
* `TauCeti.iteratedDeriv_cpow_const`: on `Complex.slitPlane`,
  `iteratedDeriv k (fun w ↦ w ^ ρ) z = (descPochhammer ℂ k).eval ρ * z ^ (ρ - k)`.
* `TauCeti.derivWronskian_cpow`: on `Complex.slitPlane`,
  `W(z^{ρ₀}, …, z^{ρ_{n-1}}) = (∏_{i < j} (ρⱼ - ρᵢ)) * z^{∑ ρᵢ - n(n - 1)/2}`.
* `TauCeti.derivWronskian_cpow_ne_zero_iff`: on `Complex.slitPlane`, this Wronskian is nonzero if
  and only if the exponents `ρ` are pairwise distinct.
* `TauCeti.derivWronskian_cpow_mul`: exact factorization of the Wronskian of `wᵢ(z) = z^{ρᵢ} hᵢ(z)`
  at any point of `Complex.slitPlane` where each `hᵢ` is `C^(n - 1)`.
* `TauCeti.tendsto_derivWronskian_cpow_mul`, `TauCeti.tendsto_derivWronskian_cpow_mul_of_eq_one`:
  as `z → 0` within `Complex.slitPlane`,
  `W(w)(z) * z^{-∑ ρᵢ + n(n - 1)/2} → (∏ i, h i 0) * ∏_{i < j} (ρⱼ - ρᵢ)`.
* `TauCeti.eventually_derivWronskian_cpow_mul_ne_zero`,
  `TauCeti.exists_mem_derivWronskian_cpow_mul_ne_zero`: when the exponents are pairwise distinct
  and every `hᵢ(0) ≠ 0`, the Wronskian is eventually nonzero near `0` in `Complex.slitPlane`.
* `TauCeti.LinearEquation.derivWronskian_cpow_mul_ne_zero`,
  `TauCeti.LinearEquation.existsUnique_eqOn_sum_smul_cpow_mul`: combining this with Abel's
  identity and the spanning criterion of `TauCeti.Analysis.ODE.Complex.Wronskian`, a family of
  `n + 1` Frobenius-type solutions `z ↦ z ^ ρᵢ * hᵢ z` with distinct exponents and `hᵢ(0) ≠ 0`
  has nowhere-vanishing Wronskian and forms a basis of solutions on every preconnected open domain
  `U ∈ nhdsWithin 0 Complex.slitPlane`.

## References

* NIST Digital Library of Mathematical Functions, Section 16.8, <https://dlmf.nist.gov/16.8>.
* E. A. Coddington and N. Levinson, *Theory of Ordinary Differential Equations*, McGraw-Hill, 1955,
  Chapter 4.
-/

public section

noncomputable section

open Complex Filter Finset Matrix Topology TopologicalSpace

namespace TauCeti

/-! ### Transpose bridge and descending-Pochhammer determinant -/

/-- The Wronskian `det (iteratedDeriv j (f i) x)` equals the transposed determinant
`det (iteratedDeriv i (f j) x)`. -/
theorem derivWronskian_eq_det_transpose {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : ℕ}
    (f : Fin n → 𝕜 → 𝕜) (x : 𝕜) :
    derivWronskian f x = (of fun i j : Fin n ↦ iteratedDeriv i (f j) x).det := by
  rw [derivWronskian_apply, ← det_transpose, transpose_of]

private theorem descPochhammer_natDegree_le {R : Type*} [CommRing R] (k : ℕ) :
    (descPochhammer R k).natDegree ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [descPochhammer_succ_right, ← Polynomial.C_eq_natCast]
    refine Polynomial.natDegree_mul_le.trans ?_
    have hdeg : (Polynomial.X - Polynomial.C (k : R)).natDegree ≤ 1 :=
      Polynomial.natDegree_X_sub_C_le (k : R)
    omega

private theorem descPochhammer_coeff_self {R : Type*} [CommRing R] (k : ℕ) :
    (descPochhammer R k).coeff k = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [descPochhammer_succ_right, ← Polynomial.C_eq_natCast, mul_sub, Polynomial.coeff_sub,
      Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, ih]
    have h0 : (descPochhammer R k).coeff (k + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt
        ((descPochhammer_natDegree_le k).trans_lt k.lt_succ_self)
    simp [h0]

/-- Over any commutative ring, replacing the columns `v i ^ j` of the Vandermonde matrix by the
descending Pochhammer polynomials `(descPochhammer R j).eval (v i)` leaves the determinant
unchanged, because each `descPochhammer R j` is monic of degree `j`. -/
theorem det_descPochhammer_eq_det_vandermonde {R : Type*} [CommRing R] {n : ℕ} (v : Fin n → R) :
    (of fun i j : Fin n ↦ (descPochhammer R j).eval (v i)).det = (vandermonde v).det := by
  let U : Matrix (Fin n) (Fin n) R := of fun k j ↦ (descPochhammer R j).coeff k
  have hU : U.IsUpperTriangular := fun k j hjk ↦ by
    simp only [U, of_apply]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt
      ((descPochhammer_natDegree_le j).trans_lt hjk)
  have hmat : (of fun i j : Fin n ↦ (descPochhammer R j).eval (v i)) = vandermonde v * U := by
    ext i j
    simp only [of_apply, Matrix.mul_apply, vandermonde_apply, U]
    rw [Polynomial.eval_eq_sum_range' ((descPochhammer_natDegree_le j).trans_lt j.isLt),
      Fin.sum_univ_eq_sum_range fun k ↦ v i ^ k * (descPochhammer R j).coeff k]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [hmat, det_mul, det_of_isUpperTriangular hU]
  have hdiag : ∏ j : Fin n, U j j = 1 := Finset.prod_eq_one fun j _ ↦ descPochhammer_coeff_self j
  rw [hdiag, mul_one]

/-- The determinant of `((descPochhammer R j).eval (v i))_{i, j < n}` equals
`∏ i, ∏ j ∈ Finset.Ioi i, (v j - v i)`. -/
theorem det_descPochhammer {R : Type*} [CommRing R] {n : ℕ} (v : Fin n → R) :
    (of fun i j : Fin n ↦ (descPochhammer R j).eval (v i)).det =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (v j - v i) := by
  rw [det_descPochhammer_eq_det_vandermonde, det_vandermonde]

/-! ### Iterated derivatives of complex powers on the slit plane -/

/-- On `Complex.slitPlane`, the `k`-th iterated derivative of `w ↦ w ^ ρ` is
`(descPochhammer ℂ k).eval ρ * z ^ (ρ - k)`. -/
theorem iteratedDeriv_cpow_const (ρ : ℂ) (k : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    iteratedDeriv k (fun w : ℂ ↦ w ^ ρ) z = (descPochhammer ℂ k).eval ρ * z ^ (ρ - k) := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    have hev : iteratedDeriv k (fun w : ℂ ↦ w ^ ρ) =ᶠ[𝓝 z]
        fun w : ℂ ↦ (descPochhammer ℂ k).eval ρ * w ^ (ρ - k) := by
      filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw
      exact ih hw
    have hd : HasDerivAt (fun w : ℂ ↦ (descPochhammer ℂ k).eval ρ * w ^ (ρ - k))
        ((descPochhammer ℂ k).eval ρ * ((ρ - k) * z ^ (ρ - k - 1))) z := by
      simpa [mul_one] using
        ((hasDerivAt_id z).cpow_const (mem_slitPlane_iff.mp hz)).const_mul
          ((descPochhammer ℂ k).eval ρ)
    rw [iteratedDeriv_succ, hev.deriv_eq, hd.deriv, descPochhammer_succ_right,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast]
    push_cast
    ring_nf

/-! ### Exact Wronskian of complex powers and power-times-regular families -/

private theorem prod_cpow_eq_cpow_sum {n : ℕ} {z : ℂ} (hz0 : z ≠ 0) (a : Fin n → ℂ) :
    ∏ i : Fin n, z ^ a i = z ^ (∑ i : Fin n, a i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc, ih, ← cpow_add _ _ hz0]

private theorem sum_fin_natCast_eq (n : ℕ) :
    ∑ j : Fin n, (j : ℂ) = (n : ℂ) * ((n : ℂ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_succ]
    rw [ih]
    ring

private theorem det_cpow_scale {n : ℕ} (ρ : Fin n → ℂ) {z : ℂ} (hz0 : z ≠ 0)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    (of fun i j : Fin n ↦ z ^ ρ i * A i j * z ^ (-(j : ℂ))).det =
      A.det * z ^ (∑ i, ρ i - (n : ℂ) * ((n : ℂ) - 1) / 2) := by
  have hmat : (of fun i j : Fin n ↦ z ^ ρ i * A i j * z ^ (-(j : ℂ))) =
      diagonal (fun i : Fin n ↦ z ^ ρ i) * A * diagonal (fun j : Fin n ↦ z ^ (-(j : ℂ))) := by
    ext i j
    simp [mul_diagonal, diagonal_mul]
  rw [hmat, det_mul, det_mul, det_diagonal, det_diagonal, prod_cpow_eq_cpow_sum hz0,
    prod_cpow_eq_cpow_sum hz0, mul_right_comm, ← cpow_add _ _ hz0, Finset.sum_neg_distrib,
    sum_fin_natCast_eq, ← sub_eq_add_neg, mul_comm]

private theorem contDiffAt_cpow_const {ρ z : ℂ} (hz : z ∈ slitPlane) (m : ℕ) :
    ContDiffAt ℂ m (fun w : ℂ ↦ w ^ ρ) z :=
  (analyticAt_id.cpow analyticAt_const hz).contDiffAt

/-- Exact factorization of the Wronskian of `wᵢ(z) = z ^ ρᵢ * hᵢ(z)` at a point `z ∈ slitPlane`
where every `hᵢ` is `C^(n - 1)`: factoring `z ^ ρᵢ` from row `i` and `z ^ (-j)` from column `j`
leaves a matrix whose entries are polynomial combinations of `z ^ (j - k) * hᵢ^{(j - k)}(z)`. -/
theorem derivWronskian_cpow_mul {n : ℕ} (ρ : Fin n → ℂ) {h : Fin n → ℂ → ℂ} {z : ℂ}
    (hz : z ∈ slitPlane) (hh : ∀ i, ContDiffAt ℂ (n - 1 : ℕ) (h i) z) :
    derivWronskian (fun i w ↦ w ^ ρ i * h i w) z =
      (of fun i j : Fin n ↦
        ∑ k ∈ Finset.range (j + 1),
          ((j : ℕ).choose k : ℂ) * (descPochhammer ℂ k).eval (ρ i) *
            z ^ ((j : ℕ) - k) * iteratedDeriv ((j : ℕ) - k) (h i) z).det *
        z ^ (∑ i, ρ i - (n : ℂ) * ((n : ℂ) - 1) / 2) := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  rw [derivWronskian_apply, ← det_cpow_scale ρ hz0]
  congr 1
  ext i j
  simp only [of_apply]
  have hjle : (j : ℕ) ≤ n - 1 := by omega
  have hmul : (fun w : ℂ ↦ w ^ ρ i * h i w) = (fun w : ℂ ↦ w ^ ρ i) * h i := rfl
  rw [hmul, iteratedDeriv_mul (contDiffAt_cpow_const hz j) ((hh i).of_le (by exact_mod_cast hjle)),
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [iteratedDeriv_cpow_const (ρ i) k hz]
  have hpow : z ^ (ρ i - (k : ℂ)) = z ^ ρ i * z ^ ((j : ℕ) - k) * z ^ (-(j : ℂ)) := by
    rw [← cpow_natCast z ((j : ℕ) - k), ← cpow_add _ _ hz0, ← cpow_add _ _ hz0]
    congr 1
    rw [Nat.cast_sub hkj]
    ring
  rw [hpow]
  ring

/-- **The Wronskian of complex powers.** On `Complex.slitPlane`,
`W(z^{ρ₀}, …, z^{ρ_{n-1}}) = (∏_{i < j} (ρⱼ - ρᵢ)) * z^{∑ ρᵢ - n(n - 1)/2}`. -/
theorem derivWronskian_cpow {n : ℕ} (ρ : Fin n → ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    derivWronskian (fun i w ↦ w ^ ρ i) z =
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (ρ j - ρ i)) *
        z ^ (∑ i, ρ i - (n : ℂ) * ((n : ℂ) - 1) / 2) := by
  have h1 : (fun i (w : ℂ) ↦ w ^ ρ i) =
      fun i w ↦ w ^ ρ i * (fun (_ : Fin n) (_ : ℂ) ↦ (1 : ℂ)) i w := by
    ext i w; simp
  rw [h1, derivWronskian_cpow_mul ρ hz (fun _ ↦ contDiffAt_const), ← det_descPochhammer ρ]
  congr 2
  ext i j
  simp only [of_apply]
  rw [Finset.sum_range_succ, Finset.sum_eq_zero]
  · simp [Nat.choose_self]
  · intro k hk
    have hne : (j : ℕ) - k ≠ 0 := by
      have := Finset.mem_range.mp hk
      omega
    simp [iteratedDeriv_const, hne]

private theorem prod_sub_ne_zero_iff_injective {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    {v : Fin n → R} :
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (v j - v i)) ≠ 0 ↔ Function.Injective v := by
  simp only [Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies, Finset.mem_Ioi, sub_ne_zero]
  constructor
  · intro h i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact (h i j hlt hij.symm).elim
    · rfl
    · exact (h j i hgt hij).elim
  · intro hinj i j hlt hEq
    exact hlt.ne (hinj hEq).symm

/-- On `Complex.slitPlane`, the Wronskian of `z ↦ z ^ ρᵢ` is nonzero if and only if the exponents
`ρ` are pairwise distinct. -/
theorem derivWronskian_cpow_ne_zero_iff {n : ℕ} {ρ : Fin n → ℂ} {z : ℂ} (hz : z ∈ slitPlane) :
    derivWronskian (fun i w ↦ w ^ ρ i) z ≠ 0 ↔ Function.Injective ρ := by
  have hzpow : z ^ (∑ i, ρ i - (n : ℂ) * ((n : ℂ) - 1) / 2) ≠ 0 := by
    rw [cpow_def_of_ne_zero (slitPlane_ne_zero hz)]
    exact exp_ne_zero _
  rw [derivWronskian_cpow ρ hz, mul_ne_zero_iff, and_iff_left hzpow,
    prod_sub_ne_zero_iff_injective]

/-! ### Asymptotic limit as `z → 0` in the slit plane -/

private theorem tendsto_cpow_mul_entry {n : ℕ} (ρ : Fin n → ℂ) {h : Fin n → ℂ → ℂ}
    (hh : ∀ i, ContDiffAt ℂ (n - 1 : ℕ) (h i) 0) (i j : Fin n) :
    Tendsto
      (fun z : ℂ ↦ ∑ k ∈ Finset.range (j + 1),
        ((j : ℕ).choose k : ℂ) * (descPochhammer ℂ k).eval (ρ i) *
          z ^ ((j : ℕ) - k) * iteratedDeriv ((j : ℕ) - k) (h i) z)
      (𝓝 0) (𝓝 (h i 0 * (descPochhammer ℂ j).eval (ρ i))) := by
  have htail : Tendsto
      (fun z : ℂ ↦ ∑ k ∈ Finset.range j,
        ((j : ℕ).choose k : ℂ) * (descPochhammer ℂ k).eval (ρ i) *
          z ^ ((j : ℕ) - k) * iteratedDeriv ((j : ℕ) - k) (h i) z)
      (𝓝 0) (𝓝 0) := by
    have h0 : (0 : ℂ) = ∑ _k ∈ Finset.range j, (0 : ℂ) := by simp
    rw [h0]
    refine tendsto_finsetSum (Finset.range j) fun k hk ↦ ?_
    have hlt : k < j := Finset.mem_range.mp hk
    have hle : (j : ℕ) - k ≤ n - 1 := by omega
    have hcont : ContinuousAt (iteratedDeriv ((j : ℕ) - k) (h i)) 0 := by
      have hf := (hh i).continuousAt_iteratedFDeriv (k := (j : ℕ) - k) (by exact_mod_cast hle)
      exact (ContinuousMultilinearMap.apply ℂ (fun _ : Fin ((j : ℕ) - k) ↦ ℂ) ℂ
        (fun _ ↦ 1)).continuous.continuousAt.comp hf
    have hpow : Tendsto (fun z : ℂ ↦ z ^ ((j : ℕ) - k)) (𝓝 0) (𝓝 0) := by
      simpa [zero_pow (by omega : (j : ℕ) - k ≠ 0)] using
        (continuous_pow ((j : ℕ) - k)).continuousAt.tendsto (x := (0 : ℂ))
    have hprod := (hpow.const_mul (((j : ℕ).choose k : ℂ) *
      (descPochhammer ℂ k).eval (ρ i))).mul hcont.tendsto
    simpa [mul_zero, zero_mul] using hprod
  have hmain : Tendsto
      (fun z : ℂ ↦ ((j : ℕ).choose j : ℂ) * (descPochhammer ℂ j).eval (ρ i) *
        z ^ ((j : ℕ) - j) * iteratedDeriv ((j : ℕ) - j) (h i) z)
      (𝓝 0) (𝓝 (h i 0 * (descPochhammer ℂ j).eval (ρ i))) := by
    have hcont : ContinuousAt (h i) 0 := (hh i).continuousAt
    have hmul := hcont.tendsto.const_mul ((descPochhammer ℂ j).eval (ρ i))
    simpa [Nat.choose_self, mul_comm] using hmul
  simpa only [Finset.sum_range_succ, zero_add] using htail.add hmain

private theorem det_mul_descPochhammer {n : ℕ} (a ρ : Fin n → ℂ) :
    (of fun i j : Fin n ↦ a i * (descPochhammer ℂ j).eval (ρ i)).det =
      (∏ i : Fin n, a i) * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (ρ j - ρ i) := by
  have hmat : (of fun i j : Fin n ↦ a i * (descPochhammer ℂ j).eval (ρ i)) =
      diagonal a * of fun i j : Fin n ↦ (descPochhammer ℂ j).eval (ρ i) := by
    ext i j
    simp [diagonal_mul]
  rw [hmat, det_mul, det_diagonal, det_descPochhammer]

private theorem tendsto_det_of_tendsto_entry {n : ℕ} {α : Type*} {l : Filter α}
    {M : α → Matrix (Fin n) (Fin n) ℂ} {L : Matrix (Fin n) (Fin n) ℂ}
    (hM : ∀ i j, Tendsto (fun a ↦ M a i j) l (𝓝 (L i j))) :
    Tendsto (fun a ↦ (M a).det) l (𝓝 L.det) := by
  simp only [det_apply]
  refine tendsto_finsetSum Finset.univ fun σ _ ↦ ?_
  refine Tendsto.smul tendsto_const_nhds ?_
  exact tendsto_finsetProd Finset.univ fun i _ ↦ hM (σ i) i

/-- **Asymptotic Wronskian of power-times-regular families at `0`.** If `h₀, …, h_{n-1}` are
`C^(n - 1)` at `0` (in particular holomorphic at `0`), then as `z → 0` within `Complex.slitPlane`,
`W(z^{ρ₀} h₀, …, z^{ρ_{n-1}} h_{n-1})(z) * z^{-∑ ρᵢ + n(n - 1)/2}` converges to
`(∏ i, h i 0) * ∏_{i < j} (ρⱼ - ρᵢ)`. -/
theorem tendsto_derivWronskian_cpow_mul {n : ℕ} (ρ : Fin n → ℂ) {h : Fin n → ℂ → ℂ}
    (hh : ∀ i, ContDiffAt ℂ (n - 1 : ℕ) (h i) 0) :
    Tendsto
      (fun z : ℂ ↦ derivWronskian (fun i w ↦ w ^ ρ i * h i w) z *
        z ^ (-(∑ i, ρ i) + (n : ℂ) * ((n : ℂ) - 1) / 2))
      (𝓝[slitPlane] 0)
      (𝓝 ((∏ i : Fin n, h i 0) * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (ρ j - ρ i))) := by
  let M : ℂ → Matrix (Fin n) (Fin n) ℂ := fun z ↦ of fun i j ↦
    ∑ k ∈ Finset.range (j + 1),
      ((j : ℕ).choose k : ℂ) * (descPochhammer ℂ k).eval (ρ i) *
        z ^ ((j : ℕ) - k) * iteratedDeriv ((j : ℕ) - k) (h i) z
  have hlim : Tendsto (fun z ↦ (M z).det) (𝓝[slitPlane] 0)
      (𝓝 ((∏ i : Fin n, h i 0) * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (ρ j - ρ i))) := by
    rw [← det_mul_descPochhammer (fun i ↦ h i 0) ρ]
    exact (tendsto_det_of_tendsto_entry (fun i j ↦ tendsto_cpow_mul_entry ρ hh i j)).mono_left
      nhdsWithin_le_nhds
  refine hlim.congr' ?_
  have hev : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ i : Fin n, ContDiffAt ℂ (n - 1 : ℕ) (h i) z :=
    Filter.eventually_all.mpr fun i ↦ (hh i).eventually (by simp)
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hev, self_mem_nhdsWithin] with z hhz hz
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  rw [derivWronskian_cpow_mul ρ hz hhz, mul_assoc, ← cpow_add _ _ hz0]
  have hexp : ∑ i, ρ i - (n : ℂ) * ((n : ℂ) - 1) / 2 +
      (-(∑ i, ρ i) + (n : ℂ) * ((n : ℂ) - 1) / 2) = 0 := by ring
  rw [hexp, cpow_zero, mul_one]

/-- Normalized form of `TauCeti.tendsto_derivWronskian_cpow_mul`: when `hᵢ(0) = 1` for every `i`,
the scaled Wronskian converges to `∏_{i < j} (ρⱼ - ρᵢ)` as `z → 0` within `Complex.slitPlane`. -/
theorem tendsto_derivWronskian_cpow_mul_of_eq_one {n : ℕ} (ρ : Fin n → ℂ) {h : Fin n → ℂ → ℂ}
    (hh : ∀ i, ContDiffAt ℂ (n - 1 : ℕ) (h i) 0) (h0 : ∀ i, h i 0 = 1) :
    Tendsto
      (fun z : ℂ ↦ derivWronskian (fun i w ↦ w ^ ρ i * h i w) z *
        z ^ (-(∑ i, ρ i) + (n : ℂ) * ((n : ℂ) - 1) / 2))
      (𝓝[slitPlane] 0)
      (𝓝 (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (ρ j - ρ i))) := by
  simpa [h0] using tendsto_derivWronskian_cpow_mul ρ hh

private theorem nhdsWithin_zero_slitPlane_neBot : (𝓝[slitPlane] (0 : ℂ)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
  intro ε hε
  refine ⟨((ε / 2 : ℝ) : ℂ), ofReal_mem_slitPlane.mpr (half_pos hε), ?_⟩
  rw [dist_zero_left, norm_real, Real.norm_of_nonneg (half_pos hε).le]
  linarith

/-- If `ρ` is injective and `h₀, …, h_{n-1}` are `C^(n - 1)` at `0` with `hᵢ(0) ≠ 0`, then the
Wronskian of `z ↦ z ^ ρᵢ * hᵢ(z)` is eventually nonzero as `z → 0` within `Complex.slitPlane`. -/
theorem eventually_derivWronskian_cpow_mul_ne_zero {n : ℕ} {ρ : Fin n → ℂ}
    (hρ : Function.Injective ρ) {h : Fin n → ℂ → ℂ}
    (hh : ∀ i, ContDiffAt ℂ (n - 1 : ℕ) (h i) 0) (h0 : ∀ i, h i 0 ≠ 0) :
    ∀ᶠ z in 𝓝[slitPlane] (0 : ℂ), derivWronskian (fun i w ↦ w ^ ρ i * h i w) z ≠ 0 := by
  have hne : (∏ i : Fin n, h i 0) * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (ρ j - ρ i) ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ h0 i)
      (prod_sub_ne_zero_iff_injective.mpr hρ)
  filter_upwards [(tendsto_derivWronskian_cpow_mul ρ hh).eventually_ne hne] with z hz
  exact left_ne_zero_of_mul hz

/-- Every set `U ∈ 𝓝[slitPlane] 0` contains a point where the Wronskian of `z ↦ z ^ ρᵢ * hᵢ(z)`
is nonzero, provided `ρ` is injective and each `hᵢ` is `C^(n - 1)` at `0` with `hᵢ(0) ≠ 0`. -/
theorem exists_mem_derivWronskian_cpow_mul_ne_zero {n : ℕ} {U : Set ℂ}
    (hU : U ∈ 𝓝[slitPlane] (0 : ℂ)) {ρ : Fin n → ℂ} (hρ : Function.Injective ρ)
    {h : Fin n → ℂ → ℂ} (hh : ∀ i, ContDiffAt ℂ (n - 1 : ℕ) (h i) 0) (h0 : ∀ i, h i 0 ≠ 0) :
    ∃ z ∈ U, derivWronskian (fun i w ↦ w ^ ρ i * h i w) z ≠ 0 := by
  have : (𝓝[slitPlane] (0 : ℂ)).NeBot := nhdsWithin_zero_slitPlane_neBot
  exact (Filter.Eventually.and hU (eventually_derivWronskian_cpow_mul_ne_zero hρ hh h0)).exists

/-! ### Fundamental sets of Frobenius-type solutions on slit domains -/

namespace LinearEquation

/-- On a preconnected open domain `U ∈ 𝓝[slitPlane] 0`, a family of `n + 1` solutions
`z ↦ z ^ ρᵢ * hᵢ(z)` of an order-`(n + 1)` monic linear equation with pairwise distinct exponents
`ρ` and `hᵢ` of class `Cⁿ` at `0` with `hᵢ(0) ≠ 0` has nowhere-vanishing Wronskian on `U`. -/
theorem derivWronskian_cpow_mul_ne_zero {U : Opens ℂ} {n : ℕ} {E : LinearEquation U (n + 1)}
    (hUc : IsPreconnected (U : Set ℂ)) (hU0 : (U : Set ℂ) ∈ 𝓝[slitPlane] (0 : ℂ))
    {ρ : Fin (n + 1) → ℂ} (hρ : Function.Injective ρ) {h : Fin (n + 1) → ℂ → ℂ}
    (hh : ∀ i, ContDiffAt ℂ n (h i) 0) (h0 : ∀ i, h i 0 ≠ 0)
    (hw : ∀ i, E.IsSolution (fun z ↦ z ^ ρ i * h i z)) {z : ℂ} (hz : z ∈ U) :
    derivWronskian (fun i w ↦ w ^ ρ i * h i w) z ≠ 0 := by
  obtain ⟨a, haU, haW⟩ := exists_mem_derivWronskian_cpow_mul_ne_zero hU0 hρ hh h0
  exact E.derivWronskian_ne_zero hUc hw haU haW hz

/-- **Spanning criterion for Frobenius-type solutions.** On a preconnected open domain
`U ∈ 𝓝[slitPlane] 0`, if `wᵢ(z) = z ^ ρᵢ * hᵢ(z)` (`i : Fin (n + 1)`) solve `E` on `U` with
pairwise distinct exponents `ρ` and each `hᵢ` of class `Cⁿ` at `0` with `hᵢ(0) ≠ 0`, then every
solution of `E` on `U` is a linear combination of the `wᵢ` with unique constant coefficients. -/
theorem existsUnique_eqOn_sum_smul_cpow_mul {U : Opens ℂ} {n : ℕ} {E : LinearEquation U (n + 1)}
    (hUc : IsPreconnected (U : Set ℂ)) (hU0 : (U : Set ℂ) ∈ 𝓝[slitPlane] (0 : ℂ))
    {ρ : Fin (n + 1) → ℂ} (hρ : Function.Injective ρ) {h : Fin (n + 1) → ℂ → ℂ}
    (hh : ∀ i, ContDiffAt ℂ n (h i) 0) (h0 : ∀ i, h i 0 ≠ 0)
    (hw : ∀ i, E.IsSolution (fun z ↦ z ^ ρ i * h i z)) {y : ℂ → ℂ} (hy : E.IsSolution y) :
    ∃! c : Fin (n + 1) → ℂ, Set.EqOn y (∑ i, c i • fun z ↦ z ^ ρ i * h i z) U := by
  obtain ⟨a, haU, haW⟩ := exists_mem_derivWronskian_cpow_mul_ne_zero hU0 hρ hh h0
  exact E.existsUnique_eqOn_sum_smul_of_derivWronskian_ne_zero hUc hw haU haW hy

end LinearEquation

/-! ### Concrete checks and sharpness counterexamples -/

/-- Exact evaluation for `n = 2`, `ρ = ![1, 3]`, `z = 2`: `(3 - 1) * 2 ^ (1 + 3 - 1) = 16`. -/
example : derivWronskian (fun i : Fin 2 ↦ fun w : ℂ ↦ w ^ (![(1 : ℂ), 3] i)) 2 = 16 := by
  have hz : (2 : ℂ) ∈ slitPlane := by norm_num [mem_slitPlane_iff]
  have h0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
  have h1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
  rw [derivWronskian_cpow _ hz]
  simp only [Fin.prod_univ_two, Fin.sum_univ_two, h0, h1]
  norm_num

/-- Exact evaluation for `n = 3`, `ρ = ![0, 1, 2]`, `z = 2`:
`(1 - 0)(2 - 0)(2 - 1) * 2 ^ (3 - 3) = 2`. -/
example : derivWronskian (fun i : Fin 3 ↦ fun w : ℂ ↦ w ^ (![(0 : ℂ), 1, 2] i)) 2 = 2 := by
  have hz : (2 : ℂ) ∈ slitPlane := by norm_num [mem_slitPlane_iff]
  have h0 : Finset.Ioi (0 : Fin 3) = {1, 2} := by decide
  have h1 : Finset.Ioi (1 : Fin 3) = {2} := by decide
  have h2 : Finset.Ioi (2 : Fin 3) = ∅ := by decide
  rw [derivWronskian_cpow _ hz]
  simp only [Fin.prod_univ_three, Fin.sum_univ_three, h0, h1, h2]
  norm_num

/-- Sharpness of `Function.Injective ρ`: repeated exponents `ρ = ![1, 1]` give zero Wronskian. -/
example : derivWronskian (fun i : Fin 2 ↦ fun w : ℂ ↦ w ^ (![(1 : ℂ), 1] i)) 1 = 0 := by
  have hz : (1 : ℂ) ∈ slitPlane := by norm_num [mem_slitPlane_iff]
  have h0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
  have h1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
  rw [derivWronskian_cpow _ hz]
  simp only [Fin.prod_univ_two, h0, h1]
  norm_num

/-- Sharpness of `z ∈ Complex.slitPlane`: at `z = 0 ∉ slitPlane` with `ρ = ![-1, 2]`, the
Wronskian vanishes (`0`), while the formula `(2 - (-1)) * 0 ^ ((-1) + 2 - 1)` evaluates to `3`. -/
example :
    derivWronskian (fun i : Fin 2 ↦ fun w : ℂ ↦ w ^ (![(-1 : ℂ), 2] i)) 0 = 0 ∧
      (∏ i : Fin 2, ∏ j ∈ Finset.Ioi i, (![(-1 : ℂ), 2] j - ![(-1 : ℂ), 2] i)) *
        (0 : ℂ) ^ (∑ i : Fin 2, ![(-1 : ℂ), 2] i - (2 : ℂ) * ((2 : ℂ) - 1) / 2) = 3 := by
  constructor
  · rw [derivWronskian_fin_two]
    simp [zero_cpow (by norm_num : (-1 : ℂ) ≠ 0), zero_cpow (by norm_num : (2 : ℂ) ≠ 0)]
  · have h0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
    have h1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
    simp only [Fin.prod_univ_two, Fin.sum_univ_two, h0, h1]
    norm_num

/-- Sharpness of `∀ i, h i 0 ≠ 0`: with `ρ = ![0, 1]` (injective) and `h = ![id, 1]` (`h 0 0 = 0`),
the family `z ↦ z ^ ρᵢ * hᵢ(z)` has identically zero Wronskian on `ℂ`. -/
example (z : ℂ) :
    derivWronskian (fun i : Fin 2 ↦ fun w : ℂ ↦ w ^ (![(0 : ℂ), 1] i) * (![id, 1] i) w) z = 0 := by
  rw [derivWronskian_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, id_eq, Pi.one_apply, cpow_zero,
    cpow_one, one_mul, mul_one]
  ring

/-- Sharpness of `ContDiffAt ℂ (n - 1) (h i) 0`: with `ρ = ![0, 1]`, `h₀ = 1`, and discontinuous
`h₁(z) = if z = 0 then 1 else 2` (`h₁(0) = 1`), the scaled Wronskian is constantly `2` on
`slitPlane`, so it does not converge to `∏_{i < j} (ρⱼ - ρᵢ) = 1`. -/
example :
    ¬ Tendsto
      (fun z : ℂ ↦
        derivWronskian
          (fun i : Fin 2 ↦ fun w : ℂ ↦
            w ^ (![(0 : ℂ), 1] i) *
              (![fun _ : ℂ ↦ (1 : ℂ), fun w : ℂ ↦ if w = 0 then 1 else 2] i) w)
          z * z ^ (-(∑ i : Fin 2, ![(0 : ℂ), 1] i) + (2 : ℂ) * ((2 : ℂ) - 1) / 2))
      (𝓝[slitPlane] 0) (𝓝 1) := by
  have : (𝓝[slitPlane] (0 : ℂ)).NeBot := nhdsWithin_zero_slitPlane_neBot
  have hev : (fun z : ℂ ↦
      derivWronskian
        (fun i : Fin 2 ↦ fun w : ℂ ↦
          w ^ (![(0 : ℂ), 1] i) *
            (![fun _ : ℂ ↦ (1 : ℂ), fun w : ℂ ↦ if w = 0 then 1 else 2] i) w)
        z * z ^ (-(∑ i : Fin 2, ![(0 : ℂ), 1] i) + (2 : ℂ) * ((2 : ℂ) - 1) / 2))
      =ᶠ[𝓝[slitPlane] 0] fun _ ↦ (2 : ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz0 : z ≠ 0 := slitPlane_ne_zero hz
    have h1 : (fun w : ℂ ↦ w * if w = 0 then (1 : ℂ) else 2) =ᶠ[𝓝 z] fun w : ℂ ↦ 2 * w := by
      filter_upwards [isOpen_ne.mem_nhds hz0] with w hw
      simp [hw, mul_comm]
    rw [derivWronskian_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cpow_zero, one_mul, deriv_const',
      zero_mul, sub_zero, cpow_one, Fin.sum_univ_two]
    rw [h1.deriv_eq, ((hasDerivAt_id' z).const_mul 2).deriv]
    norm_num
  intro hlim
  have hEq : (2 : ℂ) = 1 := tendsto_nhds_unique tendsto_const_nhds (hlim.congr' hev)
  norm_num at hEq

/-- Sharpness of `ContDiffAt ℂ (n - 1) (h i) 0` beyond continuity: with `ρ = ![0, 1]`, `h₀ = 1`,
and `h₁(w) = 1 + conj w` (continuous everywhere with `h₁(0) = 1`, yet not complex differentiable
at any nonzero point), the scaled Wronskian vanishes on `slitPlane` and does not converge to `1`. -/
example :
    Continuous (fun w : ℂ ↦ 1 + starRingEnd ℂ w) ∧
      ¬ Tendsto
        (fun z : ℂ ↦
          derivWronskian
            (fun i : Fin 2 ↦ fun w : ℂ ↦
              w ^ (![(0 : ℂ), 1] i) *
                (![fun _ : ℂ ↦ (1 : ℂ), fun w : ℂ ↦ 1 + starRingEnd ℂ w] i) w)
            z * z ^ (-(∑ i : Fin 2, ![(0 : ℂ), 1] i) + (2 : ℂ) * ((2 : ℂ) - 1) / 2))
        (𝓝[slitPlane] 0) (𝓝 1) := by
  have : (𝓝[slitPlane] (0 : ℂ)).NeBot := nhdsWithin_zero_slitPlane_neBot
  refine ⟨continuous_const.add continuous_conj, fun hlim ↦ ?_⟩
  have hnot (z : ℂ) (hz0 : z ≠ 0) :
      ¬ DifferentiableAt ℂ (fun w : ℂ ↦ w * (1 + starRingEnd ℂ w)) z := by
    intro hd
    have hev : (fun w : ℂ ↦ w * (1 + starRingEnd ℂ w) / w - 1) =ᶠ[𝓝 z] starRingEnd ℂ := by
      filter_upwards [isOpen_ne.mem_nhds hz0] with w hw
      simp [mul_div_cancel_left₀ _ hw]
    have hconj : DifferentiableAt ℂ (starRingEnd ℂ) z :=
      ((hd.div differentiableAt_id hz0).sub (differentiableAt_const 1)).congr_of_eventuallyEq
        hev.symm
    have hEq := (hconj.hasFDerivAt.restrictScalars ℝ).unique (conjCLE.hasFDerivAt (x := z))
    have h1 := DFunLike.congr_fun hEq 1
    have hI := DFunLike.congr_fun hEq I
    have hlin : fderiv ℂ (starRingEnd ℂ) z I = I * fderiv ℂ (starRingEnd ℂ) z 1 := by simp
    simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearEquiv.coe_coe,
      conjCLE_apply, map_one, conj_I] at h1 hI
    rw [h1, mul_one] at hlin
    exact I_ne_zero (by linear_combination (hI - hlin) / 2)
  have hev : (fun z : ℂ ↦
      derivWronskian
        (fun i : Fin 2 ↦ fun w : ℂ ↦
          w ^ (![(0 : ℂ), 1] i) *
            (![fun _ : ℂ ↦ (1 : ℂ), fun w : ℂ ↦ 1 + starRingEnd ℂ w] i) w)
        z * z ^ (-(∑ i : Fin 2, ![(0 : ℂ), 1] i) + (2 : ℂ) * ((2 : ℂ) - 1) / 2))
      =ᶠ[𝓝[slitPlane] 0] fun _ ↦ (0 : ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [derivWronskian_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cpow_zero, one_mul, deriv_const',
      zero_mul, sub_zero, cpow_one,
      deriv_zero_of_not_differentiableAt (hnot z (slitPlane_ne_zero hz))]
  have hEq : (0 : ℂ) = 1 := tendsto_nhds_unique tendsto_const_nhds (hlim.congr' hev)
  norm_num at hEq

/-- Sharpness of `IsPreconnected U` in `LinearEquation.existsUnique_eqOn_sum_smul_cpow_mul`: on the
disconnected open set `U = (slitPlane ∩ ball 0 1) ∪ ball 3 1 ∈ 𝓝[slitPlane] 0`, the constant
function `1` solves `y' = 0` (`ρ = ![0]`, `h = ![1]`), yet the locally constant solution `y` equal
to `1` on `ball 0 1` and `0` elsewhere is not a constant multiple of `1` on `U`. -/
example :
    let U : Opens ℂ :=
      ⟨(slitPlane ∩ Metric.ball 0 1) ∪ Metric.ball 3 1,
        (isOpen_slitPlane.inter Metric.isOpen_ball).union Metric.isOpen_ball⟩
    let E : LinearEquation U 1 := ⟨one_pos, fun _ ↦ 0⟩
    let y : ℂ → ℂ := fun z ↦ if ‖z‖ < 1 then 1 else 0
    (U : Set ℂ) ∈ 𝓝[slitPlane] (0 : ℂ) ∧
      E.IsSolution (fun z ↦ z ^ (0 : ℂ) * 1) ∧ E.IsSolution y ∧
      ¬ ∃ c : Fin 1 → ℂ, Set.EqOn y (∑ i, c i • fun z ↦ z ^ (0 : ℂ) * 1) U := by
  intro U E y
  have hloc : ∀ z ∈ U, (y =ᶠ[𝓝 z] fun _ ↦ (1 : ℂ)) ∨ (y =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ)) := by
    intro z hz
    rcases hz with ⟨_, hlt⟩ | hlt
    · exact Or.inl <| Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hlt) fun w hw ↦
        by simp [y, mem_ball_zero_iff.mp hw]
    · refine Or.inr <| Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hlt) fun w hw ↦ ?_
      have hge : ¬ ‖w‖ < 1 := by
        have hdist : ‖w - 3‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
        have htri := norm_sub_norm_le (3 : ℂ) w
        rw [norm_sub_rev] at htri
        norm_num at htri
        linarith
      simp [y, hge]
  refine ⟨Filter.mem_of_superset
      (inter_mem_nhdsWithin slitPlane (Metric.ball_mem_nhds 0 one_pos))
      (fun z ⟨hzs, hzb⟩ ↦ Or.inl ⟨hzs, hzb⟩),
    (E.isSolution_iff _).mpr ⟨by simp [analyticOnNhd_const],
      fun z _ ↦ by simp [E, iteratedDeriv_one]⟩,
    (E.isSolution_iff _).mpr ⟨fun z hz ↦ (hloc z hz).elim (analyticAt_const.congr ·.symm)
        (analyticAt_const.congr ·.symm), fun z hz ↦ ?_⟩, ?_⟩
  · simp only [Fin.sum_univ_one, E, HolomorphicFunctions.extend_zero, Pi.zero_apply,
      zero_mul, add_zero, iteratedDeriv_one]
    rcases hloc z hz with hev | hev <;> rw [hev.deriv_eq, deriv_const]
  · rintro ⟨c, hc⟩
    have e1 := hc (Or.inl ⟨by norm_num [mem_slitPlane_iff], by norm_num⟩ : (1 / 2 : ℂ) ∈ U)
    have e3 := hc (Or.inr (Metric.mem_ball_self one_pos) : (3 : ℂ) ∈ U)
    simp only [y, Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul, cpow_zero, mul_one] at e1 e3
    norm_num at e1 e3
    exact one_ne_zero (e1.trans e3.symm)

/-- Sharpness of `(U : Set ℂ) ∈ 𝓝[slitPlane] 0`: on the connected open disc `U = ball 2 (1/2)`,
`h(z) = if ‖z‖ < 1 then 1 else 0` is smooth at `0` with `h 0 = 1 ≠ 0`, yet `w(z) = z ^ 0 * h z`
vanishes identically on `U`, solves `y' = 0`, and has zero Wronskian on `U`. -/
example :
    let U : Opens ℂ := ⟨Metric.ball 2 (1 / 2), Metric.isOpen_ball⟩
    let E : LinearEquation U 1 := ⟨one_pos, fun _ ↦ 0⟩
    let h : ℂ → ℂ := fun z ↦ if ‖z‖ < 1 then 1 else 0
    IsPreconnected (U : Set ℂ) ∧ ContDiffAt ℂ 0 h 0 ∧ h 0 = 1 ∧
      E.IsSolution (fun z ↦ z ^ (0 : ℂ) * h z) ∧
      derivWronskian (fun _ : Fin 1 ↦ fun z ↦ z ^ (0 : ℂ) * h z) 2 = 0 := by
  intro U E h
  have hzero : Set.EqOn (fun z : ℂ ↦ z ^ (0 : ℂ) * h z) 0 U := by
    intro z hz
    have hge : ¬ ‖z‖ < 1 := by
      have hdist : ‖z - 2‖ < 1 / 2 := by simpa [U, Metric.mem_ball, dist_eq_norm] using hz
      have htri := norm_sub_norm_le (2 : ℂ) z
      rw [norm_sub_rev] at htri
      norm_num at htri
      linarith
    simp [h, hge]
  have hcont0 : ContDiffAt ℂ 0 h 0 := by
    refine (contDiffAt_const (c := (1 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with w hw
    simp [h, mem_ball_zero_iff.mp hw]
  refine ⟨(convex_ball (2 : ℂ) (1 / 2)).isPreconnected, hcont0, by simp [h],
    E.isSolution_zero.congr hzero.symm, ?_⟩
  rw [derivWronskian_fin_one]
  exact hzero (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))

end TauCeti
