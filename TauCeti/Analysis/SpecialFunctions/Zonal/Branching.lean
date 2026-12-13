/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.SpecialFunctions.Zonal.Polynomial
public import TauCeti.RingTheory.MvPolynomial.Harmonic
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.LinearAlgebra.DFinsupp
import TauCeti.Analysis.SpecialFunctions.Zonal.Harmonic
import TauCeti.LinearAlgebra.Dimension.DirectSum

/-!
# Branching of harmonic polynomials from `ℝ^{m+1}` to `ℝᵐ`

Write `H_l(ℝⁿ)` for the harmonic homogeneous polynomials of degree `l` in `n` variables and
`x = (x', x_{m+1})` for a point of `ℝ^{m+1}`. For `k ≤ l` the **branching factor**
`branchFactor m l k` is the polynomial `|x|^{l-k} ω_{m+1+2k,l-k}(x_{m+1}/|x|)`, the
homogenization of the zonal polynomial `ω_{m+1+2k,l-k}` in the last coordinate and `|x|²`, and
the **branching map** `branchHarmonic m l k` sends a polynomial `h` on `ℝᵐ` to
`|x|^{l-k} ω_{m+1+2k,l-k}(x_{m+1}/|x|) h(x')`. For `m ≥ 1`:

* the branching map sends `H_k(ℝᵐ)` into `H_l(ℝ^{m+1})`;
* `H_l(ℝ^{m+1})` is the direct sum over `k ≤ l` of the images of `H_k(ℝᵐ)`.

This is the decomposition of `H_l(ℝ^{m+1})` under the restriction from `SO(m + 1)` to `SO(m)`;
iterating it down a chain of dimensions gives the Gel'fand–Tsetlin basis.

## Main definitions

* `TauCeti.branchFactor m l k`: the polynomial `|x|^{l-k} ω_{m+1+2k,l-k}(x_{m+1}/|x|)`.
* `TauCeti.branchHarmonic m l k`: the linear map `h ↦ branchFactor m l k · h(x')`.

## Main results

* `TauCeti.isHomogeneous_branchFactor`: the branching factor is homogeneous of degree `l - k`.
* `TauCeti.eval_branchFactor`: the branching factor evaluates to
  `|x|^{l-k} ω_{m+1+2k,l-k}(x_{m+1}/|x|)`.
* `TauCeti.branchHarmonic_mem_harmonicSubmodule`: for `m ≥ 1`, `k ≤ l` and `h ∈ H_k(ℝᵐ)`,
  `branchHarmonic m l k h ∈ H_l(ℝ^{m+1})`.
* `TauCeti.branchHarmonic_injective`: for `m ≥ 1` the branching map is injective.
* `TauCeti.iSupIndep_map_branchHarmonic`: the images of the `H_k(ℝᵐ)`, `k ≤ l`, are
  independent.
* `TauCeti.harmonicSubmodule_eq_iSup_map_branchHarmonic`: for `m ≥ 1` they span
  `H_l(ℝ^{m+1})`.

The dimension count `dim H_l(ℝ^{m+1}) = ∑_{k ≤ l} dim H_k(ℝᵐ)` that closes the decomposition is
`MvPolynomial.finrank_harmonicSubmodule_succ`.

## Implementation notes

Harmonicity is a computation: with `h` harmonic of degree `k`, the Laplacian of
`|x|^{2s} x_{m+1}^j h(x')` has the same coefficients as that of `|y|^{2s} y_b^j` in `m + 1 + 2k`
variables, transported to `ℝ^{m+1}` by `y_b ↦ x_{m+1}` and `|y|² ↦ |x|²`. Summing over the terms
of the branching factor compares the Laplacian of `branchHarmonic m l k h` with the transported
Laplacian of the zonal harmonic of `ω_{m+1+2k,l-k}`, which vanishes. As a polynomial in the last
variable the branching factor is monic of degree `l - k`, so the leading coefficient of
`branchHarmonic m l k h` is `h`; this gives injectivity and independence, and the dimension count
gives spanning.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 2,
  Kluwer (1993), §9.3.1 (1)–(5), pp. 44–46.
* A. U. Klimyk and N. Ja. Vilenkin, *Representation of Lie Groups and Special Functions*, Part II,
  Chapter 2, §2.4, (27), p. 180.

The definitions and proofs are adapted from B. Braams, `lean-SFVK`
(<https://github.com/bjbraams/lean-SFVK>), files `SFVK/Spheres/Basic/Zonal.lean` and
`SFVK/Spheres/Branching.lean`.
-/

public section

open MvPolynomial

namespace TauCeti

/-- The **branching factor** `|x|^{l-k} ω_{m+1+2k,l-k}(x_{m+1}/|x|)` on `ℝ^{m+1}`: the
parity-restricted homogenization `∑_j c_j x_{m+1}ʲ |x|^{l-k-j}` over `j ≤ l - k` with
`l - k - j` even, where `c_j` are the coefficients of `ω_{m+1+2k,l-k}`. -/
noncomputable def branchFactor (m l k : ℕ) : MvPolynomial (Fin (m + 1)) ℝ :=
  ∑ j ∈ Finset.range (l - k + 1),
    if Even (l - k - j) then
      C ((zonalPolynomial (m + 1 + 2 * k) (l - k)).coeff j) *
        X (Fin.last m) ^ j * normSq (Fin (m + 1)) ℝ ^ ((l - k - j) / 2)
    else 0

/-- The branching factor is `∑_j c_j x_{m+1}ʲ |x|^{l-k-j}` over `j ≤ l - k` with `l - k - j`
even. -/
theorem branchFactor_def (m l k : ℕ) :
    branchFactor m l k = ∑ j ∈ Finset.range (l - k + 1),
      if Even (l - k - j) then
        C ((zonalPolynomial (m + 1 + 2 * k) (l - k)).coeff j) *
          X (Fin.last m) ^ j * normSq (Fin (m + 1)) ℝ ^ ((l - k - j) / 2)
      else 0 := by
  rw [branchFactor]

/-- The **branching map** `h ↦ |x|^{l-k} ω_{m+1+2k,l-k}(x_{m+1}/|x|) h(x')` from polynomials on
`ℝᵐ` to polynomials on `ℝ^{m+1}`. -/
noncomputable def branchHarmonic (m l k : ℕ) :
    MvPolynomial (Fin m) ℝ →ₗ[ℝ] MvPolynomial (Fin (m + 1)) ℝ :=
  LinearMap.mulLeft ℝ (branchFactor m l k) ∘ₗ (rename Fin.castSucc).toLinearMap

/-- The branching map multiplies the polynomial, read in the first `m` coordinates, by the
branching factor. -/
@[simp]
theorem branchHarmonic_apply (m l k : ℕ) (h : MvPolynomial (Fin m) ℝ) :
    branchHarmonic m l k h = branchFactor m l k * rename Fin.castSucc h := by
  rw [branchHarmonic, LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply]

/-- The branching factor is homogeneous of degree `l - k`. -/
theorem isHomogeneous_branchFactor (m l k : ℕ) :
    (branchFactor m l k).IsHomogeneous (l - k) := by
  rw [branchFactor_def]
  refine IsHomogeneous.sum _ _ _ fun j hj ↦ ?_
  split_ifs with hpar
  · have hdegree : 0 + 1 * j + 2 * ((l - k - j) / 2) = l - k := by
      obtain ⟨r, hr⟩ := hpar
      have := Finset.mem_range.mp hj
      omega
    have he := ((isHomogeneous_C (Fin (m + 1))
      ((zonalPolynomial (m + 1 + 2 * k) (l - k)).coeff j)).mul
        ((isHomogeneous_X ℝ (Fin.last m)).pow j)).mul
        ((isHomogeneous_normSq (Fin (m + 1)) ℝ).pow ((l - k - j) / 2))
    rwa [hdegree] at he
  · exact isHomogeneous_zero _ _ _

/-- The branching factor evaluates to `|x|^{l-k} ω_{m+1+2k,l-k}(x_{m+1}/|x|)` for
`m + 1 + 2k ≥ 2`; at `x = 0` the quotient takes the junk value `0`, and both sides are the
constant term. -/
theorem eval_branchFactor {m l k : ℕ} (hn : 2 ≤ m + 1 + 2 * k)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    eval (fun i ↦ x i) (branchFactor m l k) =
      ‖x‖ ^ (l - k) * (zonalPolynomial (m + 1 + 2 * k) (l - k)).eval (x (Fin.last m) / ‖x‖) := by
  -- `|x| (x_{m+1} / |x|) = x_{m+1}`, also at `x = 0`, where `x_{m+1} = 0`
  have hlast : ‖x‖ * (x (Fin.last m) / ‖x‖) = x (Fin.last m) :=
    mul_div_cancel_of_imp' fun h ↦ norm_le_zero_iff.mp (h ▸ PiLp.norm_apply_le x _)
  have hp := (zonalPolynomial (m + 1 + 2 * k) (l - k)).as_sum_range_C_mul_X_pow
  rw [natDegree_zonalPolynomial hn] at hp
  conv_rhs => rw [hp]
  simp only [branchFactor_def, map_sum, apply_ite (eval _), map_zero, map_mul, map_pow, eval_C,
    eval_X, eval_normSq, ← EuclideanSpace.real_norm_sq_eq, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  by_cases hpar : Even (l - k - j)
  · rw [ite_eq_left hpar, ← pow_mul]
    -- split `|x| ^ (l - k)` as `|x| ^ (2 * ((l - k - j) / 2)) * |x| ^ j`
    obtain ⟨d, hd⟩ : ∃ d, l - k = d := ⟨_, rfl⟩
    rw [hd] at hpar hj ⊢
    have he : d = 2 * ((d - j) / 2) + j := by
      obtain ⟨t, ht⟩ := hpar
      have := Finset.mem_range.mp hj
      omega
    conv_rhs => lhs; rw [he, pow_add]
    conv_lhs => rw [← hlast]
    ring
  · rw [ite_eq_right hpar, coeff_zonalPolynomial_eq_zero_of_not_even hn hpar, zero_mul, mul_zero]

/-- The substitution `yᵢ ↦ xᵢ` for `i ≤ m + 1` and `yᵢ ↦ 0` for the last `2k` variables, from
polynomials in `m + 1 + 2k` variables to polynomials in `m + 1` variables. -/
private noncomputable def zeroExtraVars (m k : ℕ) :
    MvPolynomial (Fin (m + 1 + 2 * k)) ℝ →ₐ[ℝ] MvPolynomial (Fin (m + 1)) ℝ :=
  aeval (Fin.addCases X fun _ ↦ 0)

/-- The substitution keeps the first `m + 1` variables. -/
private theorem zeroExtraVars_X_castAdd (m k : ℕ) (i : Fin (m + 1)) :
    zeroExtraVars m k (X (Fin.castAdd (2 * k) i)) = X i := by
  rw [zeroExtraVars, aeval_X, Fin.addCases_left]

/-- The substitution sends `|y|²` to `|x|²`. -/
private theorem zeroExtraVars_normSq (m k : ℕ) :
    zeroExtraVars m k (normSq (Fin (m + 1 + 2 * k)) ℝ) = normSq (Fin (m + 1)) ℝ := by
  simp [zeroExtraVars, normSq_def, Fin.sum_univ_add]

/-- One term of the Laplacian comparison: for `h` harmonic, homogeneous of degree `k` and
independent of `x_{m+1}`, the Laplacian of `c x_{m+1}ʲ |x|^{2s} h` is the transport of the
Laplacian of `c y_bʲ |y|^{2s}` in `m + 1 + 2k` variables, multiplied by `h`. -/
private theorem laplacian_C_mul_X_pow_mul_normSq_pow_mul {m k : ℕ}
    {h : MvPolynomial (Fin (m + 1)) ℝ} (hh : h.IsHomogeneous k) (hΔ : laplacian h = 0)
    (hi : pderiv (Fin.last m) h = 0) (c : ℝ) (j s : ℕ) :
    laplacian (C c * X (Fin.last m) ^ j * normSq (Fin (m + 1)) ℝ ^ s * h) =
      zeroExtraVars m k (laplacian (C c * X (Fin.castAdd (2 * k) (Fin.last m)) ^ j *
        normSq (Fin (m + 1 + 2 * k)) ℝ ^ s)) * h := by
  have hassoc {n : ℕ} (i : Fin n) (p : MvPolynomial (Fin n) ℝ) :
      C c * X i ^ j * normSq (Fin n) ℝ ^ s * p = c • (normSq (Fin n) ℝ ^ s * X i ^ j * p) := by
    rw [smul_eq_C_mul]
    ring
  have hone := hassoc (Fin.castAdd (2 * k) (Fin.last m)) 1
  rw [mul_one] at hone
  rw [hassoc, hone, map_smul, map_smul, hh.laplacian_normSq_pow_mul_X_pow_mul hΔ hi,
    (isHomogeneous_one _ ℝ).laplacian_normSq_pow_mul_X_pow_mul (laplacian_C 1)
      (by rw [pderiv_one])]
  simp only [map_smul, map_add, map_nsmul, map_mul, map_pow, zeroExtraVars_normSq,
    zeroExtraVars_X_castAdd, Fintype.card_fin, mul_one, smul_mul_assoc, add_mul]
  -- the coefficients agree: `2(j + k) + (m + 1) = 2(j + 0) + (m + 1 + 2k)`
  congr 3
  ring

/-- **Branching harmonics are harmonic.** For `m ≥ 1`, `k ≤ l` and `h ∈ H_k(ℝᵐ)`,
`branchHarmonic m l k h ∈ H_l(ℝ^{m+1})`. -/
theorem branchHarmonic_mem_harmonicSubmodule {m l k : ℕ} (hm : 1 ≤ m) (hkl : k ≤ l)
    {h : MvPolynomial (Fin m) ℝ} (hh : h ∈ harmonicSubmodule (Fin m) ℝ k) :
    branchHarmonic m l k h ∈ harmonicSubmodule (Fin (m + 1)) ℝ l := by
  obtain ⟨hhom, hΔ⟩ := mem_harmonicSubmodule_iff.mp hh
  have hH : (rename Fin.castSucc h).IsHomogeneous k := hhom.rename_isHomogeneous
  have hHΔ : laplacian (rename Fin.castSucc h) = 0 := by
    rw [laplacian_rename (Fin.castSucc_injective m), hΔ, map_zero]
  have hHi : pderiv (Fin.last m) (rename Fin.castSucc h) = 0 :=
    pderiv_rename_eq_zero_of_notMem_range (fun ⟨i, hi⟩ ↦ Fin.castSucc_ne_last i hi) h
  rw [mem_harmonicSubmodule_iff, branchHarmonic_apply]
  refine ⟨by simpa only [Nat.sub_add_cancel hkl] using (isHomogeneous_branchFactor m l k).mul hH,
    ?_⟩
  have hZ := (mem_harmonicSubmodule_iff.mp (zonalHarmonic_mem_harmonicSubmodule
    (n := m + 1 + 2 * k) (by omega) (l - k)
    (η := EuclideanSpace.single (Fin.castAdd (2 * k) (Fin.last m)) 1) (by simp))).2
  -- the Laplacian is the transport of the Laplacian of the zonal harmonic, times `h(x')`
  have hcompare : laplacian (branchFactor m l k * rename Fin.castSucc h) =
      zeroExtraVars m k (laplacian (zonalHarmonic (m + 1 + 2 * k) (l - k)
          (EuclideanSpace.single (Fin.castAdd (2 * k) (Fin.last m)) 1))) *
        rename Fin.castSucc h := by
    rw [branchFactor_def, zonalHarmonic_def, linearForm_single, map_one, one_mul, Finset.sum_mul,
      map_sum, map_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs
    · exact laplacian_C_mul_X_pow_mul_normSq_pow_mul hH hHΔ hHi _ _ _
    · simp
  rw [hcompare, hZ, map_zero, zero_mul]

namespace Branching

open Polynomial

/-- In the last variable `T`, each nonzero term `T^j (T² + |x'|²)^((d - j)/2)` of the branching
factor of degree `d = l - k` is monic of degree `d`. -/
private theorem isMonicOfDegree_X_pow_mul_pow {m d j : ℕ} (hj : j ≤ d) (hpar : Even (d - j)) :
    IsMonicOfDegree ((Polynomial.X : (MvPolynomial (Fin m) ℝ)[X]) ^ j *
      (Polynomial.X ^ 2 + Polynomial.C (normSq (Fin m) ℝ)) ^ ((d - j) / 2)) d := by
  have he : j + 2 * ((d - j) / 2) = d := by
    obtain ⟨a, ha⟩ := hpar
    omega
  simpa only [he] using (isMonicOfDegree_X_pow _ j).mul
    (((isMonicOfDegree_X_pow _ 2).add_right (by simp)).pow ((d - j) / 2))

/-- The branching factor in the last variable `T`: `∑_j c_j T^j (T² + |x'|²)^((l - k - j)/2)`
over `j ≤ l - k` with `l - k - j` even. -/
private theorem finSuccEquiv'_last_branchFactor (m l k : ℕ) :
    MvPolynomial.finSuccEquiv' ℝ (Fin.last m) (branchFactor m l k) = ∑ j ∈ Finset.range (l - k + 1),
      if Even (l - k - j) then
        Polynomial.C (MvPolynomial.C ((zonalPolynomial (m + 1 + 2 * k) (l - k)).coeff j)) *
          (Polynomial.X ^ j * (Polynomial.X ^ 2 + Polynomial.C (normSq (Fin m) ℝ)) ^
            ((l - k - j) / 2))
      else 0 := by
  rw [branchFactor_def]
  simp only [map_sum, apply_ite (MvPolynomial.finSuccEquiv' ℝ (Fin.last m)), map_zero, map_mul,
    map_pow, finSuccEquiv'_normSq, mul_assoc, MvPolynomial.finSuccEquiv'_C,
    MvPolynomial.finSuccEquiv'_X_self]

/-- In the last variable, the branching factor has degree at most `l - k`. -/
private theorem natDegree_finSuccEquiv'_last_branchFactor_le (m l k : ℕ) :
    (MvPolynomial.finSuccEquiv' ℝ (Fin.last m) (branchFactor m l k)).natDegree ≤ l - k := by
  rw [finSuccEquiv'_last_branchFactor]
  refine natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
  split_ifs with hpar
  · exact (natDegree_C_mul_le _ _).trans
      (isMonicOfDegree_X_pow_mul_pow (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hpar
        ).natDegree_eq.le
  · simp

/-- For `m ≥ 1`, in the last variable, the branching factor is monic of degree `l - k`. -/
private theorem isMonicOfDegree_finSuccEquiv'_last_branchFactor {m : ℕ} (hm : 1 ≤ m)
    (l k : ℕ) :
    IsMonicOfDegree (MvPolynomial.finSuccEquiv' ℝ (Fin.last m) (branchFactor m l k)) (l - k) := by
  refine (isMonicOfDegree_iff _ _).mpr ⟨natDegree_finSuccEquiv'_last_branchFactor_le m l k, ?_⟩
  -- the leading coefficient is `∑_j c_j = ω(1) = 1`, since `c_j = 0` for `l - k - j` odd
  have hs : ∑ j ∈ Finset.range (l - k + 1), (zonalPolynomial (m + 1 + 2 * k) (l - k)).coeff j =
      1 := by
    rw [← zonalPolynomial_eval_one (m + 1 + 2 * k) (l - k), eval_eq_sum_range,
      natDegree_zonalPolynomial (by omega)]
    simp
  rw [finSuccEquiv'_last_branchFactor, Polynomial.finsetSum_coeff,
    ← map_one (MvPolynomial.C : ℝ →+* MvPolynomial (Fin m) ℝ), ← hs, map_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  split_ifs with hpar
  · rw [Polynomial.coeff_C_mul, ((isMonicOfDegree_iff _ _).mp (isMonicOfDegree_X_pow_mul_pow
      (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hpar)).2, mul_one]
  · rw [coeff_zero, coeff_zonalPolynomial_eq_zero_of_not_even (by omega) hpar, map_zero]

/-- The coefficient of degree `l - k` of `branchHarmonic m l k h` in the last variable is `h`. -/
private theorem coeff_finSuccEquiv'_last_branchHarmonic {m : ℕ} (hm : 1 ≤ m) (l k : ℕ)
    (h : MvPolynomial (Fin m) ℝ) :
    (MvPolynomial.finSuccEquiv' ℝ (Fin.last m) (branchHarmonic m l k h)).coeff (l - k) = h := by
  rw [branchHarmonic_apply, map_mul, ← Fin.succAbove_last,
    MvPolynomial.finSuccEquiv'_rename_succAbove, Polynomial.coeff_mul_C,
    ((isMonicOfDegree_iff _ _).mp (isMonicOfDegree_finSuccEquiv'_last_branchFactor hm l k)).2,
    one_mul]

/-- The coefficients of degree above `l - k` of `branchHarmonic m l k h` in the last variable
vanish. -/
private theorem coeff_finSuccEquiv'_last_branchHarmonic_eq_zero {m : ℕ} (l k : ℕ)
    (h : MvPolynomial (Fin m) ℝ) {j : ℕ} (hj : l - k < j) :
    (MvPolynomial.finSuccEquiv' ℝ (Fin.last m) (branchHarmonic m l k h)).coeff j = 0 := by
  rw [branchHarmonic_apply, map_mul, ← Fin.succAbove_last,
    MvPolynomial.finSuccEquiv'_rename_succAbove, Polynomial.coeff_mul_C,
    coeff_eq_zero_of_natDegree_lt
      ((natDegree_finSuccEquiv'_last_branchFactor_le m l k).trans_lt hj), zero_mul]

end Branching

open Branching in
/-- For `m ≥ 1` the branching map is injective: the leading coefficient of
`branchHarmonic m l k h` in the last variable is `h`. -/
theorem branchHarmonic_injective {m : ℕ} (hm : 1 ≤ m) (l k : ℕ) :
    Function.Injective (branchHarmonic m l k) := fun h₁ h₂ he ↦ by
  simpa only [coeff_finSuccEquiv'_last_branchHarmonic hm l k] using
    congrArg (fun f ↦ (MvPolynomial.finSuccEquiv' ℝ (Fin.last m) f).coeff (l - k)) he

open Branching in
/-- **Branching decomposition, independence.** The images of the `H_k(ℝᵐ)`, `k ≤ l`, under the
branching maps are independent. -/
theorem iSupIndep_map_branchHarmonic (m l : ℕ) :
    iSupIndep fun k : Fin (l + 1) ↦ (harmonicSubmodule (Fin m) ℝ k).map (branchHarmonic m l k) := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · -- with no variables only `H_0` is nonzero
    have hbot (j : Fin (l + 1)) (hj : j ≠ 0) :
        (harmonicSubmodule (Fin 0) ℝ j).map (branchHarmonic 0 l j) = ⊥ := by
      obtain ⟨n, hn⟩ : ∃ n, (j : ℕ) = n + 1 := ⟨j - 1, by have := Fin.pos_iff_ne_zero.mpr hj; omega⟩
      rw [hn, harmonicSubmodule_succ_eq_bot_of_isEmpty, Submodule.map_bot]
    refine iSupIndep_def.mpr fun k ↦ ?_
    by_cases hk : k = 0
    · subst hk
      rw [iSup₂_eq_bot.mpr hbot]
      exact disjoint_bot_right
    · rw [hbot k hk]
      exact disjoint_bot_left
  apply iSupIndep_of_dfinsupp_lsum_injective
  refine (injective_iff_map_eq_zero _).mpr fun v hv ↦ ?_
  by_contra hne
  have hs : v.support.Nonempty := Finset.ne_empty_iff_nonempty.mp
    fun hempty ↦ hne (DFinsupp.support_eq_empty.mp hempty)
  -- the branch of least index `k` in the support carries the top coefficient `l - k`
  set k := v.support.min' hs
  have hkv : v k ≠ 0 := DFinsupp.mem_support_iff.mp (Finset.min'_mem _ _)
  have hl := congrArg (fun f ↦ (MvPolynomial.finSuccEquiv' ℝ (Fin.last m) f).coeff (l - k)) hv
  simp only [DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply, DFinsupp.sum,
    LinearMap.toAddMonoidHom_coe, Submodule.subtype_apply, map_sum, map_zero, Polynomial.coeff_zero,
    Polynomial.finsetSum_coeff] at hl
  rw [Finset.sum_eq_single k (fun j hj hjk ↦ ?_) fun hn ↦ (hn (Finset.min'_mem _ _)).elim] at hl
  · obtain ⟨h, -, he⟩ := (v k).property
    rw [← he, coeff_finSuccEquiv'_last_branchHarmonic hm l k h] at hl
    exact hkv (Subtype.ext (by rw [← he, hl, map_zero, Submodule.coe_zero]))
  · have hlt : k < j := lt_of_le_of_ne (Finset.min'_le _ _ hj) (Ne.symm hjk)
    obtain ⟨h, -, he⟩ := (v j).property
    have : (k : ℕ) < j := hlt
    have := j.isLt
    rw [← he, coeff_finSuccEquiv'_last_branchHarmonic_eq_zero l j h (by omega)]

/-- **Branching decomposition, spanning.** For `m ≥ 1`, `H_l(ℝ^{m+1})` is the sum over `k ≤ l`
of the images of `H_k(ℝᵐ)` under the branching maps. -/
theorem harmonicSubmodule_eq_iSup_map_branchHarmonic {m : ℕ} (hm : 1 ≤ m) (l : ℕ) :
    harmonicSubmodule (Fin (m + 1)) ℝ l =
      ⨆ k : Fin (l + 1), (harmonicSubmodule (Fin m) ℝ k).map (branchHarmonic m l k) := by
  symm
  refine Submodule.eq_of_le_of_finrank_eq (iSup_le fun k _ hp ↦ ?_) ?_
  · obtain ⟨p, hp, rfl⟩ := hp
    exact branchHarmonic_mem_harmonicSubmodule hm (Nat.le_of_lt_succ k.isLt) hp
  · rw [TauCeti.finrank_iSup_eq_sum_finrank_of_iSupIndep (iSupIndep_map_branchHarmonic m l),
      finrank_harmonicSubmodule_succ hm, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ ↦
      (Submodule.equivMapOfInjective _ (branchHarmonic_injective hm l k) _).finrank_eq.symm

end TauCeti
