/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ModularForms.LevelOne.JInputs
public import TauCeti.NumberTheory.ModularForms.LevelOne.Invariant
public import TauCeti.NumberTheory.ModularForms.WeakForm.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.RingTheory.HahnSeries.Map
import TauCeti.RingTheory.LaurentSeries.PolynomialPart

/-!
# Weakly holomorphic level-one modular functions are polynomials in `j`

A *weakly holomorphic modular function* of level one is a holomorphic function `f` on the upper
half-plane, invariant under `SL₂(ℤ)`, that is meromorphic at `i∞`: its cusp function, the function
of `q = e^{2πiτ}` attached to `f`, is meromorphic at `q = 0`, so `f` has a Laurent `q`-expansion
`∑ₙ aₙ qⁿ` with finitely many negative powers of `q`. This file proves that these functions are
exactly the polynomials in the modular invariant `j`, and that the polynomial has coefficients in
a subring as soon as the *principal part and constant term* `aₙ`, `n ≤ 0`, of `f` do.

More precisely, for a commutative ring `R` with `Algebra R ℂ`, a holomorphic `SL₂(ℤ)`-invariant
function `f` meromorphic at `i∞` whose coefficients `aₙ`, `n ≤ 0`, lie in the image of `R` is
`P(j)` for a polynomial `P` over `R`, of degree at most the order of the pole of `f` at `i∞`.
Conversely every `P(j)` is such a function, and all of its Laurent `q`-coefficients lie in the
image of `R`, because the Laurent `q`-expansion of `j = q⁻¹ + 744 + 196884 q + ⋯` has integer
coefficients. When `R → ℂ` is injective the polynomial is unique, since `j` takes infinitely many
values (`TauCeti.ModularForm.infinite_range_j`). In particular, the Laurent `q`-expansion of a
weakly holomorphic modular function is integral as soon as its principal part and constant term
are: this is the integral `q`-expansion principle in level one. It is the form in which symmetric
functions of the values of `j` along finite orbits, such as the coefficients of modular
polynomials, are recognised as integral polynomials in `j`.

The Laurent expansion of `j` is `q⁻¹ + ⋯` with integer coefficients, so a polynomial `P` over `R`
can be chosen such that `P(j)` has the same principal part and constant term as `f`
(`TauCeti.LaurentSeries.exists_natDegree_le_and_coeff_aeval_single_mul_eq`). Then `f - P(j)` is a
weakly holomorphic modular function without a pole at `i∞`. Its cusp function is analytic at `0`,
so it has a limit at `i∞` and is constant
(`TauCeti.ModularForm.levelOne_eq_of_tendsto_atImInfty`), and the constant is its constant term,
which is `0`.

## Main results

* `Polynomial.laurentQExpansion_aeval_j`: the Laurent `q`-expansion of `P(j)` is `P`
  evaluated at the Laurent `q`-expansion of `j`.
* `Polynomial.laurentQExpansion_aeval_j_coeff_mem`: the Laurent `q`-coefficients of
  `P(j)` lie in the image of `R`.
* `Polynomial.isWeakForm_aeval_j`: every `P(j)` is a level-one weak form of weight zero.
* `TauCeti.ModularForm.laurentQExpansion_j_pow_coeff_of_lt`,
  `TauCeti.ModularForm.laurentQExpansion_j_pow_coeff_neg`: the Laurent `q`-expansion of `jᴺ`
  is `q⁻ᴺ + ⋯`.
* `TauCeti.ModularForm.exists_natDegree_le_and_aeval_j_eq`: a weakly holomorphic modular function
  with a pole of order at most `N` at `i∞` and principal part and constant term in the image of
  `R` is `P(j)` for some `P ∈ R[X]` of degree at most `N`.
* `TauCeti.ModularForm.exists_aeval_j_eq_iff`: a function on the upper half-plane is a polynomial
  in `j` over `R` exactly when it is a weakly holomorphic modular function whose principal part
  and constant term lie in the image of `R`.
* `TauCeti.ModularForm.laurentQExpansion_coeff_mem_of_coeff_mem`: the integral `q`-expansion
  principle.
* `TauCeti.ModularForm.aeval_j_injective`: the polynomial is unique when `R → ℂ` is injective.

## References

* J.-P. Serre, *A Course in Arithmetic*, Graduate Texts in Mathematics 7, Springer, 1973,
  §VII.3.3 (the modular invariant and the modular functions of weight zero).
* D. A. Cox, *Primes of the Form x² + ny²*, 2nd ed., Wiley, 2013, §11.A (holomorphic modular
  functions as polynomials in `j`) and §11.C (the integral version, for the modular equation).
-/

public section

open Polynomial UpperHalfPlane Filter Topology
open TauCeti.LaurentSeries
open scoped Manifold MatrixGroups

local notation "𝕢" => Function.Periodic.qParam

variable {R : Type*} [CommRing R] [Algebra R ℂ]

namespace TauCeti.ModularForm

/-- The Laurent `q`-coefficients of `j` lie in every subring of `ℂ`, as they are integers. -/
private theorem laurentQExpansion_j_mem_coeffSubring (S : Subring ℂ) :
    UpperHalfPlane.laurentQExpansion 1 j ∈ coeffSubring S :=
  mem_coeffSubring.mpr fun n ↦ by
    obtain ⟨m, hm⟩ := HahnSeries.mem_map_rangeS.mp
      (laurentQExpansion_j_mem_map_rangeS (Int.castRingHom ℂ)) n
    exact hm ▸ intCast_mem S m

/-- The Laurent `q`-coefficients of the powers of `j` are integers. -/
theorem exists_laurentQExpansion_j_pow_coeff_eq_intCast (k : ℕ) (n : ℤ) :
    ∃ m : ℤ, (UpperHalfPlane.laurentQExpansion 1 j ^ k).coeff n = m := by
  obtain ⟨m, hm⟩ := HahnSeries.mem_map_rangeS.mp
    (pow_mem (laurentQExpansion_j_mem_map_rangeS (Int.castRingHom ℂ)) k) n
  exact ⟨m, hm.symm⟩

/-- The integral lift of a Laurent coefficient of a power of `j`. -/
noncomputable def jPowerCoefficient (n : ℕ) (k : ℤ) : ℤ :=
  Classical.choose (exists_laurentQExpansion_j_pow_coeff_eq_intCast n k)

/-- The integral lift `jPowerCoefficient n k` maps to the Laurent coefficient of `jⁿ` at `qᵏ`. -/
@[simp]
theorem intCast_jPowerCoefficient (n : ℕ) (k : ℤ) :
    (jPowerCoefficient n k : ℂ) = (UpperHalfPlane.laurentQExpansion 1 j ^ n).coeff k :=
  (Classical.choose_spec (exists_laurentQExpansion_j_pow_coeff_eq_intCast n k)).symm

end TauCeti.ModularForm

/-! ### Polynomials in `j` -/

namespace Polynomial

open TauCeti TauCeti.ModularForm

/-- A polynomial in `j` is holomorphic on the upper half-plane. -/
theorem mdifferentiable_aeval_j (P : R[X]) : MDiff fun τ : ℍ ↦ aeval (j τ) P :=
  P.differentiable_aeval.mdifferentiable.comp j_mdifferentiable

/-- The cusp function of a polynomial in `j` is meromorphic at `q = 0`. -/
theorem meromorphicAt_cuspFunction_aeval_j (P : R[X]) :
    MeromorphicAt (cuspFunction 1 fun τ : ℍ ↦ aeval (j τ) P) 0 := by
  rw [← aeval_pi_apply j P]
  exact UpperHalfPlane.meromorphicAt_cuspFunction_aeval meromorphicAt_cuspFunction_j P

/-- **The Laurent `q`-expansion of a polynomial in `j`** is the polynomial evaluated at the
Laurent `q`-expansion of `j`, its coefficients being mapped to constant Laurent series. -/
theorem laurentQExpansion_aeval_j (P : R[X]) :
    UpperHalfPlane.laurentQExpansion 1 (fun τ ↦ aeval (j τ) P) =
      eval₂ (HahnSeries.C.comp (algebraMap R ℂ)) (UpperHalfPlane.laurentQExpansion 1 j) P := by
  rw [← aeval_pi_apply j P, UpperHalfPlane.laurentQExpansion_aeval meromorphicAt_cuspFunction_j,
    aeval_def, TauCeti.LaurentSeries.algebraMap_eq_C_comp]

/-- **The Laurent `q`-coefficients of a polynomial in `j` over `R` lie in the image of `R`**, as
those of `j` are integers. -/
theorem laurentQExpansion_aeval_j_coeff_mem (P : R[X]) (n : ℤ) :
    (UpperHalfPlane.laurentQExpansion 1 (fun τ ↦ aeval (j τ) P)).coeff n ∈
      (algebraMap R ℂ).range := by
  rw [laurentQExpansion_aeval_j, eval₂_eq_sum_range]
  refine mem_coeffSubring.mp (sum_mem fun k _ ↦ mul_mem ?_
    (pow_mem (laurentQExpansion_j_mem_coeffSubring _) k)) n
  exact C_mem_coeffSubring.mpr ⟨P.coeff k, rfl⟩

open scoped ModularForm in
/-- Every polynomial in `j` is a level-one weak form of weight zero. -/
theorem isWeakForm_aeval_j (P : R[X]) :
    IsWeakForm (⊤ : Subgroup (SL(2, ℤ))) 0 (fun τ : ℍ ↦ aeval (j τ) P) := by
  let f : ℍ → ℂ := fun τ ↦ aeval (j τ) P
  have hinv (γ : SL(2, ℤ)) (τ : ℍ) : f (γ • τ) = f τ := by
    simp only [f, j_smul_SL2Z]
  have hslash (γ : SL(2, ℤ)) : (f ∣[(0 : ℤ)] γ) = f := by
    ext τ
    rw [SL_slash_zero]
    exact hinv γ τ
  refine isWeakForm_iff_meromorphicAt_cuspFunction.mpr
    ⟨mdifferentiable_aeval_j P, fun γ _ ↦ hslash γ, fun g ↦ ⟨1, one_pos, ?_, ?_⟩⟩
  · rw [hslash]
    exact UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ by
      convert hinv ModularGroup.T τ using 1
      congr 1
      apply UpperHalfPlane.ext
      rw [modular_T_smul]
      norm_num
  · rw [hslash]
    convert meromorphicAt_cuspFunction_aeval_j P using 1
    norm_num [f]

end Polynomial

namespace TauCeti.ModularForm

/-! ### The leading term of `jᴺ` -/

/-- The Laurent `q`-expansion of `jᴺ` is `q⁻ᴺ` times a power series with constant term `1`. -/
theorem laurentQExpansion_j_pow_coeff (N : ℕ) (n : ℤ) :
    (UpperHalfPlane.laurentQExpansion 1 j ^ N).coeff n =
      if n + N < 0 then 0
      else ((qExpansion 1 fun τ : ℍ ↦ 𝕢 1 τ * j τ) ^ N).coeff (n + N).natAbs := by
  simp [laurentQExpansion_j, mul_pow, HahnSeries.single_pow, HahnSeries.coeff_single_mul,
    ← map_pow, PowerSeries.coeff_coe, sub_eq_add_neg]

/-- The Laurent `q`-expansion of `jᴺ` vanishes below `q⁻ᴺ`. -/
theorem laurentQExpansion_j_pow_coeff_of_lt (N : ℕ) {n : ℤ} (hn : n < -N) :
    (UpperHalfPlane.laurentQExpansion 1 j ^ N).coeff n = 0 := by
  simp [laurentQExpansion_j_pow_coeff, show n + N < 0 by omega]

/-- The leading Laurent `q`-coefficient of `jᴺ` is `1`, the coefficient of `q⁻ᴺ`. -/
theorem laurentQExpansion_j_pow_coeff_neg (N : ℕ) :
    (UpperHalfPlane.laurentQExpansion 1 j ^ N).coeff (-N) = 1 := by
  have h := qExpansion_qParam_mul_j_coeff_zero
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at h
  simp [laurentQExpansion_j_pow_coeff, PowerSeries.coeff_zero_eq_constantCoeff_apply, h]

/-! ### Weakly holomorphic modular functions -/

/-- A weakly holomorphic modular function without a pole at `i∞` is constant: its cusp function is
analytic at `0`, so it has a limit at `i∞`. -/
private theorem eq_laurentQExpansion_coeff_zero {f : ℍ → ℂ} (hf : MDiff f)
    (hinv : ∀ (γ : SL(2, ℤ)) (τ : ℍ), f (γ • τ) = f τ)
    (hmer : MeromorphicAt (cuspFunction 1 f) 0)
    (h0 : 0 ≤ meromorphicOrderAt (cuspFunction 1 f) 0) (τ : ℍ) :
    f τ = (UpperHalfPlane.laurentQExpansion 1 f).coeff 0 := by
  have han : AnalyticAt ℂ (cuspFunction 1 f) 0 := by
    simpa using UpperHalfPlane.analyticAt_cuspFunction_qParam_pow_mul hmer (k := 0)
      (by simpa using h0)
  have hper : Function.Periodic (f ∘ ofComplex) 1 :=
    UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ by
      rw [← modular_T_smul]
      exact hinv _ τ
  rw [UpperHalfPlane.laurentQExpansion_coeff_zero_of_analyticAt han]
  exact levelOne_eq_of_tendsto_atImInfty hf hinv
    ((han.continuousAt.tendsto.comp (qParam_tendsto_atImInfty one_pos)).congr
      fun τ ↦ eq_cuspFunction τ one_ne_zero hper) τ

/-- **A weakly holomorphic modular function is a polynomial in `j`.** Let `f` be a holomorphic
`SL₂(ℤ)`-invariant function on the upper half-plane whose cusp function is meromorphic at `0`
with a pole of order at most `N`, and whose Laurent `q`-coefficients `aₙ`, `n ≤ 0`, lie in the
image of `R`. Then `f = P(j)` for a polynomial `P` over `R` of degree at most `N`. -/
theorem exists_natDegree_le_and_aeval_j_eq {f : ℍ → ℂ} (hf : MDiff f)
    (hinv : ∀ (γ : SL(2, ℤ)) (τ : ℍ), f (γ • τ) = f τ)
    (hmer : MeromorphicAt (cuspFunction 1 f) 0) {N : ℕ}
    (hN : ((-N : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (cuspFunction 1 f) 0)
    (hR : ∀ n ≤ 0, (UpperHalfPlane.laurentQExpansion 1 f).coeff n ∈ (algebraMap R ℂ).range) :
    ∃ P : R[X], P.natDegree ≤ N ∧ ∀ τ, aeval (j τ) P = f τ := by
  obtain ⟨P, hPdeg, hP⟩ := exists_natDegree_le_and_coeff_aeval_single_mul_eq (R := R)
    (u := qExpansion 1 fun τ : ℍ ↦ 𝕢 1 τ * j τ)
    (fun n ↦ by
      obtain ⟨m, hm⟩ := exists_qExpansion_qParam_mul_j_coeff_eq_intCast n
      exact hm ▸ intCast_mem _ m)
    (by simpa using qExpansion_qParam_mul_j_coeff_zero)
    (fun n hn ↦ UpperHalfPlane.laurentQExpansion_coeff_eq_zero_of_lt_neg hN hn) hR
  refine ⟨P, hPdeg, fun τ ↦ ?_⟩
  -- `f - P(j)` has no pole at `i∞` and constant term `0`
  set g : ℍ → ℂ := f - fun τ ↦ aeval (j τ) P
  have hgmer : MeromorphicAt (cuspFunction 1 g) 0 :=
    UpperHalfPlane.meromorphicAt_cuspFunction_sub hmer (meromorphicAt_cuspFunction_aeval_j P)
  have hz (n : ℤ) (hn : n ≤ 0) : (UpperHalfPlane.laurentQExpansion 1 g).coeff n = 0 := by
    rw [UpperHalfPlane.laurentQExpansion_sub hmer (meromorphicAt_cuspFunction_aeval_j P),
      ← aeval_pi_apply j P, UpperHalfPlane.laurentQExpansion_aeval meromorphicAt_cuspFunction_j,
      laurentQExpansion_j, HahnSeries.coeff_sub, hP n hn, sub_self]
  have hg := eq_laurentQExpansion_coeff_zero (hf.sub (mdifferentiable_aeval_j P))
    (fun γ τ ↦ by simp only [Pi.sub_apply, hinv, j_smul_SL2Z]) hgmer (by
      rw [← UpperHalfPlane.orderTop_laurentQExpansion hgmer]
      exact HahnSeries.le_orderTop_iff_forall.mpr fun n hn ↦
        hz n (WithTop.coe_lt_coe.mp hn).le) τ
  rw [hz 0 le_rfl] at hg
  exact (sub_eq_zero.mp hg).symm

/-- **A weakly holomorphic modular function is a polynomial in `j`.** A holomorphic
`SL₂(ℤ)`-invariant function on the upper half-plane whose cusp function is meromorphic at `0`, and
whose Laurent `q`-coefficients `aₙ`, `n ≤ 0`, lie in the image of `R`, is `P(j)` for a polynomial
`P` over `R`. -/
theorem exists_aeval_j_eq {f : ℍ → ℂ} (hf : MDiff f)
    (hinv : ∀ (γ : SL(2, ℤ)) (τ : ℍ), f (γ • τ) = f τ)
    (hmer : MeromorphicAt (cuspFunction 1 f) 0)
    (hR : ∀ n ≤ 0, (UpperHalfPlane.laurentQExpansion 1 f).coeff n ∈ (algebraMap R ℂ).range) :
    ∃ P : R[X], ∀ τ, aeval (j τ) P = f τ := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ((-N : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (cuspFunction 1 f) 0 := by
    cases meromorphicOrderAt (cuspFunction 1 f) 0 using WithTop.recTopCoe with
    | top => exact ⟨0, le_top⟩
    | coe m => exact ⟨(-m).toNat, WithTop.coe_le_coe.mpr (by omega)⟩
  obtain ⟨P, -, hP⟩ := exists_natDegree_le_and_aeval_j_eq hf hinv hmer hN hR
  exact ⟨P, hP⟩

/-- **Polynomials in `j` are the weakly holomorphic modular functions.** A function on the upper
half-plane is a polynomial in `j` over `R` exactly when it is holomorphic, invariant under
`SL₂(ℤ)` and meromorphic at `i∞`, with principal part and constant term in the image of `R`. -/
theorem exists_aeval_j_eq_iff {f : ℍ → ℂ} :
    (∃ P : R[X], ∀ τ, aeval (j τ) P = f τ) ↔
      MDiff f ∧ (∀ (γ : SL(2, ℤ)) (τ : ℍ), f (γ • τ) = f τ) ∧
        MeromorphicAt (cuspFunction 1 f) 0 ∧
          ∀ n ≤ 0, (UpperHalfPlane.laurentQExpansion 1 f).coeff n ∈ (algebraMap R ℂ).range := by
  refine ⟨?_, fun ⟨hf, hinv, hmer, hR⟩ ↦ exists_aeval_j_eq hf hinv hmer hR⟩
  rintro ⟨P, hP⟩
  obtain rfl : (fun τ ↦ aeval (j τ) P) = f := funext hP
  exact ⟨mdifferentiable_aeval_j P, fun γ τ ↦ by simp only [j_smul_SL2Z],
    meromorphicAt_cuspFunction_aeval_j P, fun n _ ↦ laurentQExpansion_aeval_j_coeff_mem P n⟩

/-- **The integral `q`-expansion principle in level one.** If the principal part and the constant
term of the Laurent `q`-expansion of a weakly holomorphic modular function lie in the image of
`R`, then so does every Laurent `q`-coefficient. -/
theorem laurentQExpansion_coeff_mem_of_coeff_mem {f : ℍ → ℂ} (hf : MDiff f)
    (hinv : ∀ (γ : SL(2, ℤ)) (τ : ℍ), f (γ • τ) = f τ)
    (hmer : MeromorphicAt (cuspFunction 1 f) 0)
    (hR : ∀ n ≤ 0, (UpperHalfPlane.laurentQExpansion 1 f).coeff n ∈ (algebraMap R ℂ).range)
    (n : ℤ) : (UpperHalfPlane.laurentQExpansion 1 f).coeff n ∈ (algebraMap R ℂ).range := by
  obtain ⟨P, hP⟩ := exists_aeval_j_eq hf hinv hmer hR
  obtain rfl : (fun τ ↦ aeval (j τ) P) = f := funext hP
  exact laurentQExpansion_aeval_j_coeff_mem P n

/-! ### Uniqueness -/

/-- **Uniqueness of the polynomial in `j`.** When `R → ℂ` is injective, two polynomials over `R`
that agree after evaluation at `j` on the upper half-plane are equal. -/
theorem aeval_j_injective (hR : Function.Injective (algebraMap R ℂ)) :
    Function.Injective fun (P : R[X]) (τ : ℍ) ↦ aeval (j τ) P := by
  intro P Q hPQ
  refine map_injective _ hR (sub_eq_zero.mp (eq_zero_of_infinite_isRoot _
    (infinite_range_j.mono ?_)))
  rintro _ ⟨τ, rfl⟩
  simpa [IsRoot, eval_map_algebraMap, sub_eq_zero] using congrFun hPQ τ

end TauCeti.ModularForm
