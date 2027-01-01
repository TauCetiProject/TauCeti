/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LevelOne.SingularModuli
public import TauCeti.NumberTheory.ModularForms.SiegelFunction.FunctionField
public import TauCeti.NumberTheory.ModularForms.SiegelFunction.JInvariant
public import TauCeti.NumberTheory.ModularForms.WeakForm.Basic
public import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic
import TauCeti.LinearAlgebra.Matrix.RationalVector
import TauCeti.NumberTheory.ModularForms.WeakForm.IntegralOverJ

/-!
# Integrality of Siegel functions over `ℤ[j]`

For every level `N ≥ 1` and every integral vector `a`, the Siegel function `g_{a/N}` is integral
over `ℤ[j]` (Kubert–Lang; Shin, Proposition 2.3(vi)). More generally, if `j` is integral over a
coefficient ring `R`, then so is `g_{a/N}`, both as a function on the upper half-plane and at each
point `τ` at which `j(τ)` is integral over `R`. In particular the values of Siegel functions at
imaginary quadratic points are algebraic integers, since the singular moduli are
(`TauCeti.ModularForm.isIntegral_j_of_quadratic`). No complex multiplication hypothesis is needed
otherwise.

Write `e = 12N / gcd(6, N)`. The function `g_{a/N}^e` is invariant under `Γ(N)`
(`TauCeti.ModularForm.siegelFunction_div_pow_smul_of_mem_Gamma`), and `γ ∈ SL₂(ℤ)` sends it to
`g_{a γ/N}^e`, since the multiplier of the transformation law is a twelfth root of unity
(`TauCeti.ModularForm.siegelFunction_pow_twelve_mul_smul`). So it is a weak form of weight `0` on
`Γ(N)` whose Laurent expansion at every cusp, in `q^{1/N}`, is that of another power of a Siegel
function, with algebraic integer coefficients
(`TauCeti.ModularForm.laurentQExpansion_siegelFunction_pow_coeff_mem`). By the integral
`q`-expansion principle for such weak forms
(`TauCeti.IsWeakForm.isIntegral_of_isIntegral_laurentQExpansion_coeff`), `g_{a/N}^e`, and with it
`g_{a/N}`, is integral over every ring over which `j` is.

At level two, Weber's cubic `(g¹² + 16)³ = j g¹²` for the three level-two Siegel functions `g₀`,
`g₁`, `g₂` also gives the integrality of `2 / gᵢ`: for `y = 2 / g` it takes the reciprocal form
`(y¹² + 256)³ = j y²⁴`, a monic equation whose coefficients are integral whenever `j` is
integral. This equation also holds in the ring of functions on the upper half-plane, so the
integrality assertions apply to the functions themselves, not only to their values. In particular
the inverses of the level-two Siegel values at imaginary quadratic points are integral away from
`2`.

## Main results

* `TauCeti.ModularForm.siegelFunction_div_pow_slash`: `γ ∈ SL₂(ℤ)` sends `g_{a/N}^e` to
  `g_{a γ/N}^e`, for `e = 12N / gcd(6, N)`.
* `TauCeti.ModularForm.isWeakForm_siegelFunction_div_pow`: `g_{a/N}^e` is a weak form of weight
  `0` on `Γ(N)`.
* `TauCeti.ModularForm.isIntegral_siegelFunction_div`: `g_{a/N}` is integral over every ring
  over which `j` is integral, such as `ℤ[j]`.
* `TauCeti.ModularForm.isIntegral_siegelFunction_div_apply`: if `j(τ)` is integral over `R`, so
  is `g_{a/N}(τ)`.
* `TauCeti.ModularForm.isIntegral_siegelFunction_div_of_quadratic`: the values of `g_{a/N}` at
  imaginary quadratic points are algebraic integers.
* `TauCeti.ModularForm.isIntegral_two_div_siegelFunction_zero_half` and its companions: `2 / gᵢ`
  is integral over every ring over which `j` is integral.

## References

* D. S. Kubert, S. Lang, *Modular Units*, Grundlehren der mathematischen Wissenschaften 244,
  Chapter 2 (Siegel functions and their integrality over `ℤ[j]`).
* D. H. Shin, *Generation of class fields by Siegel–Ramachandra invariants*, Proposition 2.3(vi)
  and §5.
* D. A. Cox, *Primes of the Form x² + ny²*, §12 (Weber functions).
-/
public section

open UpperHalfPlane
open scoped Matrix MatrixGroups Manifold ModularForm

namespace TauCeti.ModularForm

private theorem isIntegral_of_reciprocal_weber_eq {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] {z y : A} (hz : IsIntegral R z)
    (hy : (y ^ 12 + 256) ^ 3 = z * y ^ 24) : IsIntegral R y :=
  isIntegral_of_pow_add_pow_eq_mul_pow hz (isIntegral_natCast 256) (n := 12) (m := 3)
    (k := 2) (by decide) (by decide) (by simpa only [← pow_mul, Nat.cast_ofNat] using hy)

private theorem reciprocal_weber_eq {z g : ℂ}
    (hg : (g ^ 12 + 16) ^ 3 = z * g ^ 12) :
    ((2 / g) ^ 12 + 256) ^ 3 = z * (2 / g) ^ 24 := by
  have hg0 : g ≠ 0 := by
    rintro rfl
    norm_num at hg
  -- Clearing denominators gives `2^24` times the original Weber relation.
  field_simp [hg0]
  linear_combination 16777216 * hg

/-! ### The functions, over any ring over which `j` is integral -/

section Functions

variable {R : Type*} [CommRing R] [Algebra R (ℍ → ℂ)]

/-- Twice the inverse of `g₀` is integral over any coefficient ring over which `j` is integral. -/
theorem isIntegral_two_div_siegelFunction_zero_half (hj : IsIntegral R j) :
    IsIntegral R (fun τ : ℍ ↦ 2 / siegelFunction ![0, 1 / 2] τ) := by
  apply isIntegral_of_reciprocal_weber_eq hj
  funext τ
  exact reciprocal_weber_eq (siegelFunction_zero_half_pow_twelve_add_sixteen_pow_three τ)

/-- Twice the inverse of `g₁` is integral over any coefficient ring over which `j` is integral. -/
theorem isIntegral_two_div_siegelFunction_half_zero (hj : IsIntegral R j) :
    IsIntegral R (fun τ : ℍ ↦ 2 / siegelFunction ![1 / 2, 0] τ) := by
  apply isIntegral_of_reciprocal_weber_eq hj
  funext τ
  exact reciprocal_weber_eq (siegelFunction_half_zero_pow_twelve_add_sixteen_pow_three τ)

/-- Twice the inverse of `g₂` is integral over any coefficient ring over which `j` is integral. -/
theorem isIntegral_two_div_siegelFunction_half_half (hj : IsIntegral R j) :
    IsIntegral R (fun τ : ℍ ↦ 2 / siegelFunction ![1 / 2, 1 / 2] τ) := by
  apply isIntegral_of_reciprocal_weber_eq hj
  funext τ
  exact reciprocal_weber_eq (siegelFunction_half_half_pow_twelve_add_sixteen_pow_three τ)

end Functions

/-! ### Algebraic-integer values -/

section Values

variable {R : Type*} [CommRing R] [Algebra R ℂ] (τ : ℍ)

/-- If `j(τ)` is integral over `R`, so is `2 / g₀(τ)`. -/
theorem isIntegral_two_div_siegelFunction_zero_half_apply (hj : IsIntegral R (j τ)) :
    IsIntegral R (2 / siegelFunction ![0, 1 / 2] τ) :=
  isIntegral_of_reciprocal_weber_eq hj
    (reciprocal_weber_eq (siegelFunction_zero_half_pow_twelve_add_sixteen_pow_three τ))

/-- If `j(τ)` is integral over `R`, so is `2 / g₁(τ)`. -/
theorem isIntegral_two_div_siegelFunction_half_zero_apply (hj : IsIntegral R (j τ)) :
    IsIntegral R (2 / siegelFunction ![1 / 2, 0] τ) :=
  isIntegral_of_reciprocal_weber_eq hj
    (reciprocal_weber_eq (siegelFunction_half_zero_pow_twelve_add_sixteen_pow_three τ))

/-- If `j(τ)` is integral over `R`, so is `2 / g₂(τ)`. -/
theorem isIntegral_two_div_siegelFunction_half_half_apply (hj : IsIntegral R (j τ)) :
    IsIntegral R (2 / siegelFunction ![1 / 2, 1 / 2] τ) :=
  isIntegral_of_reciprocal_weber_eq hj
    (reciprocal_weber_eq (siegelFunction_half_half_pow_twelve_add_sixteen_pow_three τ))

end Values

/-! ### Siegel functions of every level -/

section Level

variable {N : ℕ}

/-- `γ ∈ SL₂(ℤ)` sends `g_{a/N}^{12N / gcd(6, N)}` to `g_{a γ/N}^{12N / gcd(6, N)}`, since the
multiplier of the transformation law is a twelfth root of unity. -/
theorem siegelFunction_div_pow_slash (a : Fin 2 → ℤ) (γ : SL(2, ℤ)) :
    (fun τ : ℍ ↦ siegelFunction (fun i ↦ (a i : ℝ) / N) τ ^ (12 * N / Nat.gcd 6 N)) ∣[(0 : ℤ)] γ =
      fun τ : ℍ ↦ siegelFunction (fun i ↦ ((a ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) i : ℝ) / N) τ ^
        (12 * N / Nat.gcd 6 N) := by
  have hk := Nat.mul_div_assoc 12 (Nat.gcd_dvd_right 6 N)
  rw [SL_slash_zero]
  funext τ
  rw [hk, siegelFunction_pow_twelve_mul_smul, Matrix.vecMul_div_eq_intCast_vecMul_div]

/-- `g_{a/N}^{12N / gcd(6, N)}` is a weak form of weight `0` on `Γ(N)`: it is holomorphic,
invariant under `Γ(N)`, and at every cusp it is again a power of a Siegel function, which is
meromorphic at `∞`. For the junk level `N = 0` it is the constant `1`. -/
theorem isWeakForm_siegelFunction_div_pow (a : Fin 2 → ℤ) :
    IsWeakForm (CongruenceSubgroup.Gamma N) 0
      fun τ : ℍ ↦ siegelFunction (fun i ↦ (a i : ℝ) / N) τ ^ (12 * N / Nat.gcd 6 N) := by
  rcases eq_or_ne N 0 with rfl | hN
  · simpa using isWeakForm_const (Γ := CongruenceSubgroup.Gamma 0) 1
  have : NeZero N := ⟨hN⟩
  have hinv (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma N) :
      (fun τ : ℍ ↦ siegelFunction (fun i ↦ (a i : ℝ) / N) τ ^ (12 * N / Nat.gcd 6 N)) ∣[(0 : ℤ)]
        γ = fun τ : ℍ ↦ siegelFunction (fun i ↦ (a i : ℝ) / N) τ ^ (12 * N / Nat.gcd 6 N) := by
    rw [SL_slash_zero]
    exact funext (siegelFunction_div_pow_smul_of_mem_Gamma a hγ)
  refine isWeakForm_iff_meromorphicAt_cuspFunction.mpr
    ⟨fun τ ↦ ((mdifferentiable_siegelFunction _).pow _) τ, hinv, fun γ ↦
      ⟨N, NeZero.pos N, ?_, ?_⟩⟩
  · simpa only [CongruenceSubgroup.strictLevel_Gamma] using
      TauCeti.periodic_slash_comp_ofComplex hinv γ
  · rw [siegelFunction_div_pow_slash]
    exact meromorphicAt_cuspFunction_siegelFunction_pow _

variable [NeZero N]

/-- At every cusp, the Laurent expansion of `g_{a/N}^{12N / gcd(6, N)}` in `exp (2 π i τ / N)`
has algebraic integer coefficients. -/
private theorem isIntegral_laurentQExpansion_siegelFunction_div_pow_slash_coeff
    (a : Fin 2 → ℤ) (γ : SL(2, ℤ)) (n : ℤ) :
    IsIntegral ℤ ((UpperHalfPlane.laurentQExpansion (CongruenceSubgroup.Gamma N).strictLevel
      ((fun τ : ℍ ↦ siegelFunction (fun i ↦ (a i : ℝ) / N) τ ^ (12 * N / Nat.gcd 6 N)) ∣[(0 : ℤ)]
        γ)).coeff n) := by
  rw [CongruenceSubgroup.strictLevel_Gamma, siegelFunction_div_pow_slash]
  refine (mem_integralClosure_iff ℤ ℂ).mp (Subalgebra.mem_toSubring.mp
    (laurentQExpansion_siegelFunction_pow_coeff_mem (S := (integralClosure ℤ ℂ).toSubring)
      (fun ζ hζ ↦ ?_) _ n))
  exact Subalgebra.mem_toSubring.mpr ((mem_integralClosure_iff ℤ ℂ).mpr
    (IsIntegral.of_pow (NeZero.pos N) (hζ ▸ isIntegral_one)))

end Level

/-- A Siegel function of level `0` is the Siegel function at `0`, the zero function. -/
private theorem siegelFunction_div_zero (a : Fin 2 → ℤ) :
    (fun τ : ℍ ↦ siegelFunction (fun i ↦ (a i : ℝ) / (0 : ℕ)) τ) = 0 := by
  funext τ
  simp [siegelFunction_def]

/-- The positive exponent `12N / gcd(6, N)` for `N ≠ 0`. -/
private theorem twelve_mul_div_gcd_pos {N : ℕ} (hN : N ≠ 0) : 0 < 12 * N / Nat.gcd 6 N :=
  Nat.div_pos ((Nat.gcd_le_right _ (Nat.pos_of_ne_zero hN)).trans
    (Nat.le_mul_of_pos_left N (by norm_num))) (Nat.gcd_pos_of_pos_left N (by norm_num))

/-- **Siegel functions are integral over `ℤ[j]`** (Kubert–Lang; Shin, Proposition 2.3(vi)). For
every level `N` and every integral vector `a`, the Siegel function `g_{a/N}` is integral over
any coefficient ring `R` over which `j` is integral. Take `R = Algebra.adjoin ℤ {j}` for
integrality over `ℤ[j]`. When `a ∈ N ℤ²` the function is `0`, as it is for the junk level
`N = 0`. -/
theorem isIntegral_siegelFunction_div {N : ℕ} {R : Type*} [CommRing R] [Algebra R (ℍ → ℂ)]
    (hj : IsIntegral R j) (a : Fin 2 → ℤ) :
    IsIntegral R (fun τ : ℍ ↦ siegelFunction (fun i ↦ (a i : ℝ) / N) τ) := by
  rcases eq_or_ne N 0 with rfl | hN
  · rw [siegelFunction_div_zero]
    exact isIntegral_zero
  have : NeZero N := ⟨hN⟩
  exact IsIntegral.of_pow (twelve_mul_div_gcd_pos hN)
    ((isWeakForm_siegelFunction_div_pow a).isIntegral_of_isIntegral_laurentQExpansion_coeff
      (fun γ n ↦ (isIntegral_laurentQExpansion_siegelFunction_div_pow_slash_coeff a γ n
        ).algebraMap.tower_top) hj)

/-- **Values of Siegel functions are integral over `ℤ[j(τ)]`.** For every level `N`, every
integral vector `a` and every `τ`, if `j(τ)` is integral over `R`, so is `g_{a/N}(τ)`. -/
theorem isIntegral_siegelFunction_div_apply {N : ℕ} {R : Type*} [CommRing R] [Algebra R ℂ]
    {τ : ℍ} (hj : IsIntegral R (j τ)) (a : Fin 2 → ℤ) :
    IsIntegral R (siegelFunction (fun i ↦ (a i : ℝ) / N) τ) := by
  rcases eq_or_ne N 0 with rfl | hN
  · rw [show siegelFunction (fun i ↦ (a i : ℝ) / (0 : ℕ)) τ = 0 from
      congrFun (siegelFunction_div_zero a) τ]
    exact isIntegral_zero
  have : NeZero N := ⟨hN⟩
  exact IsIntegral.of_pow (twelve_mul_div_gcd_pos hN)
    ((isWeakForm_siegelFunction_div_pow a).isIntegral_apply_of_isIntegral_laurentQExpansion_coeff
      (fun γ n ↦ (isIntegral_laurentQExpansion_siegelFunction_div_pow_slash_coeff a γ n
        ).tower_top) hj)

/-- **Siegel values at imaginary quadratic points are algebraic integers.** If `τ` satisfies an
integral quadratic equation `A τ² + B τ + C = 0` with `A ≠ 0`, then `g_{a/N}(τ)` is an algebraic
integer for every level `N` and every integral vector `a`, since `j(τ)` is
(`TauCeti.ModularForm.isIntegral_j_of_quadratic`). -/
theorem isIntegral_siegelFunction_div_of_quadratic {N : ℕ} {τ : ℍ} {A B C : ℤ} (hA : A ≠ 0)
    (hτ : (A : ℂ) * τ ^ 2 + B * τ + C = 0) (a : Fin 2 → ℤ) :
    IsIntegral ℤ (siegelFunction (fun i ↦ (a i : ℝ) / N) τ) :=
  isIntegral_siegelFunction_div_apply (isIntegral_j_of_quadratic hA hτ) a

end TauCeti.ModularForm
