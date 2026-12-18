/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LevelOne.SingularModuli
public import TauCeti.NumberTheory.ModularForms.SiegelFunction.FunctionField
public import TauCeti.NumberTheory.ModularForms.SiegelFunction.JInvariant
public import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.RingTheory.Polynomial.IsIntegral
import TauCeti.LinearAlgebra.Matrix.RationalVector

/-!
# Integrality of Siegel functions over `ℤ[j]`

For every level `N ≥ 1` and every integral vector `a`, the Siegel function `g_{a/N}` is integral
over `ℤ[j]` (Kubert–Lang; Shin, Proposition 2.3(vi)). More generally, if `j` is integral over a
coefficient ring `R`, then so is `g_{a/N}`, both as a function on the upper half-plane and at each
point `τ` at which `j(τ)` is integral over `R`. In particular the values of Siegel functions at
imaginary quadratic points are algebraic integers, since the singular moduli are
(`TauCeti.ModularForm.isIntegral_j_of_quadratic`). No complex multiplication hypothesis is needed
otherwise.

Write `e = 12N / gcd(6, N)`. The function `g_{a/N}^e` depends only on `a` modulo `N`
(`TauCeti.ModularForm.siegelFunction_div_pow_eq_of_intCast_eq`), and `γ ∈ SL₂(ℤ)` sends it to
`g_{a γ/N}^e`, since the multiplier of the transformation law is a twelfth root of unity
(`TauCeti.ModularForm.siegelFunction_pow_twelve_mul_smul`). So `SL₂(ℤ)` permutes the roots of
the monic polynomial `∏_b (X - g_{b/N}^e)` over the residue vectors `b ∈ (ℤ/Nℤ)²`, and its
coefficients are holomorphic `SL₂(ℤ)`-invariant functions. At `∞` their Laurent expansions in
`q^{1/N}` are polynomial expressions in those of the `g_{b/N}^e`, which have algebraic integer
coefficients (`TauCeti.ModularForm.laurentQExpansion_siegelFunction_pow_coeff_mem`). By the
integral `q`-expansion principle in level one (`TauCeti.ModularForm.exists_aeval_j_eq`), each
coefficient is a polynomial in `j` with algebraic integer coefficients. Hence `g_{a/N}^e`, a root
of this polynomial, and with it `g_{a/N}`, is integral over every ring over which `j` is.

At level two there is a more explicit proof, which also gives the integrality of `2 / gᵢ` for the
three level-two Siegel functions `g₀`, `g₁`, `g₂`. It uses Weber's cubic `(g¹² + 16)³ = j g¹²`.
For `y = 2 / g`, its reciprocal form is `(y¹² + 256)³ = j y²⁴`. Both are monic equations whose
coefficients are integral whenever `j` is integral. These equations also hold in the ring of
functions on the upper half-plane, so the integrality assertions apply to the functions
themselves, not only to their values. In particular the inverses of the level-two Siegel values
at imaginary quadratic points are integral away from `2`.

## Main results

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

open UpperHalfPlane Polynomial
open scoped Matrix MatrixGroups Manifold

namespace TauCeti.ModularForm

private theorem isIntegral_of_weber_eq {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] {z g : A} (hz : IsIntegral R z)
    (hg : (g ^ 12 + 16) ^ 3 = z * g ^ 12) : IsIntegral R g :=
  isIntegral_of_pow_add_pow_eq_mul_pow hz (isIntegral_natCast 16) (n := 12) (m := 3)
    (k := 1) (by decide) (by decide) (by simpa only [pow_one, Nat.cast_ofNat] using hg)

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

/-- The level-two Siegel function `g₀` is integral over any coefficient ring over which `j`
is integral. Take `R = Algebra.adjoin ℤ {j}` for integrality over `ℤ[j]`. -/
theorem isIntegral_siegelFunction_zero_half (hj : IsIntegral R j) :
    IsIntegral R (fun τ : ℍ ↦ siegelFunction ![0, 1 / 2] τ) := by
  apply isIntegral_of_weber_eq hj
  funext τ
  exact siegelFunction_zero_half_pow_twelve_add_sixteen_pow_three τ

/-- The level-two Siegel function `g₁` is integral over any coefficient ring over which `j`
is integral. -/
theorem isIntegral_siegelFunction_half_zero (hj : IsIntegral R j) :
    IsIntegral R (fun τ : ℍ ↦ siegelFunction ![1 / 2, 0] τ) := by
  apply isIntegral_of_weber_eq hj
  funext τ
  exact siegelFunction_half_zero_pow_twelve_add_sixteen_pow_three τ

/-- The level-two Siegel function `g₂` is integral over any coefficient ring over which `j`
is integral. -/
theorem isIntegral_siegelFunction_half_half (hj : IsIntegral R j) :
    IsIntegral R (fun τ : ℍ ↦ siegelFunction ![1 / 2, 1 / 2] τ) := by
  apply isIntegral_of_weber_eq hj
  funext τ
  exact siegelFunction_half_half_pow_twelve_add_sixteen_pow_three τ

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

/-- If `j(τ)` is integral over `R`, so is `g₀(τ)`. In particular this applies with `R = ℤ`. -/
theorem isIntegral_siegelFunction_zero_half_apply (hj : IsIntegral R (j τ)) :
    IsIntegral R (siegelFunction ![0, 1 / 2] τ) :=
  isIntegral_of_weber_eq hj (siegelFunction_zero_half_pow_twelve_add_sixteen_pow_three τ)

/-- If `j(τ)` is integral over `R`, so is `g₁(τ)`. -/
theorem isIntegral_siegelFunction_half_zero_apply (hj : IsIntegral R (j τ)) :
    IsIntegral R (siegelFunction ![1 / 2, 0] τ) :=
  isIntegral_of_weber_eq hj (siegelFunction_half_zero_pow_twelve_add_sixteen_pow_three τ)

/-- If `j(τ)` is integral over `R`, so is `g₂(τ)`. -/
theorem isIntegral_siegelFunction_half_half_apply (hj : IsIntegral R (j τ)) :
    IsIntegral R (siegelFunction ![1 / 2, 1 / 2] τ) :=
  isIntegral_of_weber_eq hj (siegelFunction_half_half_pow_twelve_add_sixteen_pow_three τ)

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

variable (N) in
/-- The function `g_{b/N}^{12N / gcd(6, N)}` attached to a residue vector `b` modulo `N`, through
the representative of `b` of least absolute value; it depends only on `b`
(`TauCeti.ModularForm.siegelFunction_div_pow_eq_of_intCast_eq`). -/
private noncomputable abbrev siegelPow (b : Fin 2 → ZMod N) (τ : ℍ) : ℂ :=
  siegelFunction (fun i ↦ ((b i).valMinAbs : ℝ) / N) τ ^ (12 * N / Nat.gcd 6 N)

/-- `g_{a/N}^{12N / gcd(6, N)}` is the function of the residue of `a` modulo `N`. -/
private theorem siegelFunction_div_pow_eq_siegelPow (a : Fin 2 → ℤ) (τ : ℍ) :
    siegelFunction (fun i ↦ (a i : ℝ) / N) τ ^ (12 * N / Nat.gcd 6 N) =
      siegelPow N (fun i ↦ (a i : ZMod N)) τ :=
  siegelFunction_div_pow_eq_of_intCast_eq (fun _ ↦ (ZMod.coe_valMinAbs _).symm) τ

/-- `SL₂(ℤ)` permutes the functions `g_{b/N}^{12N / gcd(6, N)}`: `γ` sends the function of `b` to
the function of `b γ`, with `γ` reduced modulo `N`. -/
private theorem siegelPow_smul (b : Fin 2 → ZMod N) (γ : SL(2, ℤ)) (τ : ℍ) :
    siegelPow N b (γ • τ) =
      siegelPow N (b ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom (ZMod N))) τ := by
  have hk := Nat.mul_div_assoc 12 (Nat.gcd_dvd_right 6 N)
  rw [siegelPow, hk, siegelFunction_pow_twelve_mul_smul, Matrix.vecMul_div_eq_intCast_vecMul_div,
    ← hk, siegelFunction_div_pow_eq_siegelPow]
  congr 2
  funext i
  refine (RingHom.map_vecMul (Int.castRingHom (ZMod N)) _ _ i).trans ?_
  simp [Function.comp_def, ZMod.coe_valMinAbs]

section Polynomial

variable [NeZero N]

variable (N) in
/-- The polynomial `∏_b (X - g_{b/N}(τ)^{12N / gcd(6, N)})` over the residue vectors `b` modulo
`N`. -/
private noncomputable abbrev siegelPolynomial (τ : ℍ) : ℂ[X] :=
  ∏ b : Fin 2 → ZMod N, (X - C (siegelPow N b τ))

/-- The polynomial `∏_b (X - g_{b/N}^{12N / gcd(6, N)})` is invariant under `SL₂(ℤ)`, which
permutes its roots. -/
private theorem siegelPolynomial_smul (γ : SL(2, ℤ)) (τ : ℍ) :
    siegelPolynomial N (γ • τ) = siegelPolynomial N τ := by
  set γN : SL(2, ZMod N) := Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) γ
  let e : (Fin 2 → ZMod N) ≃ (Fin 2 → ZMod N) :=
    { toFun b := b ᵥ* (γN : Matrix (Fin 2) (Fin 2) (ZMod N))
      invFun b := b ᵥ* ((γN⁻¹ : SL(2, ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N))
      left_inv b := by
        dsimp only
        rw [Matrix.vecMul_vecMul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
          Matrix.SpecialLinearGroup.coe_one, Matrix.vecMul_one]
      right_inv b := by
        dsimp only
        rw [Matrix.vecMul_vecMul, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
          Matrix.SpecialLinearGroup.coe_one, Matrix.vecMul_one] }
  simp_rw [siegelPolynomial, siegelPow_smul]
  exact e.prod_comp fun b ↦ X - C (siegelPow N b τ)

/-- The coefficients of `∏_b (X - g_{b/N}^{12N / gcd(6, N)})` are polynomials in `j` with
algebraic integer coefficients. They are holomorphic `SL₂(ℤ)`-invariant functions; at period `N`
their Laurent expansions are the coefficients of the product of the `X - g_{b/N}^{12N/gcd(6,N)}`
over the Laurent series ring, which have algebraic integer coefficients, and the integral
`q`-expansion principle applies. -/
private theorem exists_aeval_j_eq_coeff_siegelPolynomial (k : ℕ) :
    ∃ P : (integralClosure ℤ ℂ)[X], ∀ τ, aeval (j τ) P = (siegelPolynomial N τ).coeff k := by
  set S := (integralClosure ℤ ℂ).toSubring
  set f : ℍ → ℂ := fun τ ↦ (siegelPolynomial N τ).coeff k
  have hS (ζ : ℂ) (hζ : ζ ^ N = 1) : ζ ∈ S := Subalgebra.mem_toSubring.mpr
    ((mem_integralClosure_iff ℤ ℂ).mpr (IsIntegral.of_pow (NeZero.pos N) (hζ ▸ isIntegral_one)))
  have hmer (b : Fin 2 → ZMod N) := meromorphicAt_cuspFunction_siegelFunction_pow (N := N)
    fun i ↦ (b i).valMinAbs
  have hf : MDiff f := TauCeti.UpperHalfPlane.mdifferentiable_coeff_prod_X_sub_C _
    (fun b _ ↦ (mdifferentiable_siegelFunction _).pow _) k
  have hinv (γ : SL(2, ℤ)) (τ : ℍ) : f (γ • τ) = f τ := by
    simp only [f, siegelPolynomial_smul]
  have hper : Function.Periodic (f ∘ ofComplex) 1 :=
    TauCeti.UpperHalfPlane.periodic_comp_ofComplex_iff.mpr fun τ ↦ by
      rw [← modular_T_smul]
      exact hinv _ τ
  have hmerN : MeromorphicAt (cuspFunction N f) 0 :=
    TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_coeff_prod_X_sub_C (fun b _ ↦ hmer b) k
  -- at period `N`, the Laurent expansion has algebraic integer coefficients
  have hN : TauCeti.UpperHalfPlane.laurentQExpansion N f ∈
      TauCeti.LaurentSeries.coeffSubring S := by
    rw [TauCeti.UpperHalfPlane.laurentQExpansion_coeff_prod_X_sub_C (fun b _ ↦ hmer b)]
    set T := TauCeti.LaurentSeries.coeffSubring S
    have hT (b : Fin 2 → ZMod N) : TauCeti.UpperHalfPlane.laurentQExpansion N
        (fun τ ↦ siegelPow N b τ) ∈ T :=
      TauCeti.LaurentSeries.mem_coeffSubring.mpr
        (laurentQExpansion_siegelFunction_pow_coeff_mem hS _)
    have hmap : (∏ b : Fin 2 → ZMod N, (X - C (⟨_, hT b⟩ : T))).map T.subtype =
        ∏ b : Fin 2 → ZMod N,
          (X - C (TauCeti.UpperHalfPlane.laurentQExpansion N fun τ ↦ siegelPow N b τ)) := by
      simp [Polynomial.map_prod]
    rw [← hmap, coeff_map]
    exact Subtype.property _
  -- descend to period `1`
  set d : ℕ+ := ⟨N, NeZero.pos N⟩
  have hd : ((d : ℕ) : ℝ) * 1 = N := by simp [d]
  have hmer1 : MeromorphicAt (cuspFunction 1 f) 0 :=
    TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_of_pnat_mul one_pos hper hf d
      (by rwa [hd])
  have hexp := TauCeti.UpperHalfPlane.laurentQExpansion_pnat_mul hper hmer1 d
  rw [hd] at hexp
  refine exists_aeval_j_eq hf hinv hmer1 fun n _ ↦ ⟨⟨_, ?_⟩, rfl⟩
  have h := TauCeti.LaurentSeries.mem_coeffSubring.mp hN ((d : ℕ) * n)
  rw [hexp, LaurentSeries.coeff_expand_mul] at h
  exact Subalgebra.mem_toSubring.mp h

end Polynomial

/-- A Siegel function of level `0` is the Siegel function at `0`, the zero function. -/
private theorem siegelFunction_div_zero (a : Fin 2 → ℤ) :
    (fun τ : ℍ ↦ siegelFunction (fun i ↦ (a i : ℝ) / (0 : ℕ)) τ) = 0 := by
  funext τ
  simp [siegelFunction_def]

/-- The common form of the two integrality statements below: for a `ℂ`-algebra map `ψ` out of
the functions on the upper half-plane, such as the identity or evaluation at a point, if `ψ j` is
integral over `R`, so is `ψ g_{a/N}`. Indeed `ψ g_{a/N}^{12N / gcd(6, N)}` is a root of the monic
polynomial `∏_b (X - ψ g_{b/N}^{12N / gcd(6, N)})`, whose coefficients are the values under `ψ`
of polynomials in `j` with algebraic integer coefficients. -/
private theorem isIntegral_map_siegelFunction_div {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [Algebra ℂ A] (ψ : (ℍ → ℂ) →ₐ[ℂ] A) (hj : IsIntegral R (ψ j))
    (a : Fin 2 → ℤ) :
    IsIntegral R (ψ fun τ ↦ siegelFunction (fun i ↦ (a i : ℝ) / N) τ) := by
  -- the degenerate cases: level `0`, where `g_{a/0} = 0`, and the zero ring
  rcases eq_or_ne N 0 with rfl | hN
  · rw [siegelFunction_div_zero, map_zero]
    exact isIntegral_zero
  have : NeZero N := ⟨hN⟩
  cases subsingleton_or_nontrivial A
  · rw [Subsingleton.elim (ψ _) 0]
    exact isIntegral_zero
  have he : 0 < 12 * N / Nat.gcd 6 N := Nat.div_pos
    ((Nat.gcd_le_right _ (NeZero.pos N)).trans (Nat.le_mul_of_pos_left N (by norm_num)))
    (Nat.gcd_pos_of_pos_left N (by norm_num))
  refine IsIntegral.of_pow he ?_
  set F : (ℍ → ℂ)[X] := ∏ b : Fin 2 → ZMod N, (X - C (siegelPow N b))
  have hcoeff (k : ℕ) (τ : ℍ) : F.coeff k τ = (siegelPolynomial N τ).coeff k := by
    rw [← Pi.evalRingHom_apply (fun _ : ℍ ↦ ℂ) τ (F.coeff k), ← coeff_map, Polynomial.map_prod]
    simp [siegelPolynomial]
  set g : ℍ → ℂ := fun τ ↦ siegelFunction (fun i ↦ (a i : ℝ) / N) τ
  have hroot : F.eval (g ^ (12 * N / Nat.gcd 6 N)) = 0 := by
    rw [eval_prod, Finset.prod_eq_zero (Finset.mem_univ fun i ↦ (a i : ZMod N))]
    funext τ
    simp [g, siegelFunction_div_pow_eq_siegelPow]
  refine IsIntegral.of_aeval_monic_of_isIntegral_coeff (p := F.map (ψ : (ℍ → ℂ) →+* A))
    ((monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _).map _) ?_ ?_ fun k ↦ ?_
  · simp [F, Polynomial.map_prod, NeZero.ne N]
  · have h := eval₂_at_apply (p := F) (ψ : (ℍ → ℂ) →+* A) (g ^ (12 * N / Nat.gcd 6 N))
    rw [RingHom.coe_coe] at h
    rw [← map_pow, eval_map, h, hroot, map_zero]
    exact isIntegral_zero
  · obtain ⟨P, hP⟩ := exists_aeval_j_eq_coeff_siegelPolynomial (N := N) k
    have hF : F.coeff k = aeval j (P.map (algebraMap (integralClosure ℤ ℂ) ℂ)) := by
      funext τ
      rw [hcoeff, ← hP, aeval_pi_apply₂, aeval_map_algebraMap]
    rw [coeff_map, hF, RingHom.coe_coe, ← aeval_algHom_apply]
    -- the coefficients of `P` are algebraic integers
    exact hj.aeval fun i ↦ by
      rw [coeff_map]
      exact (P.coeff i).property.algebraMap.tower_top

/-- **Siegel functions are integral over `ℤ[j]`** (Kubert–Lang; Shin, Proposition 2.3(vi)). For
every level `N` and every integral vector `a`, the Siegel function `g_{a/N}` is integral over
any coefficient ring `R` over which `j` is integral. Take `R = Algebra.adjoin ℤ {j}` for
integrality over `ℤ[j]`. When `a ∈ N ℤ²` the function is `0`, as it is for the junk level
`N = 0`. -/
theorem isIntegral_siegelFunction_div {R : Type*} [CommRing R] [Algebra R (ℍ → ℂ)]
    (hj : IsIntegral R j) (a : Fin 2 → ℤ) :
    IsIntegral R (fun τ : ℍ ↦ siegelFunction (fun i ↦ (a i : ℝ) / N) τ) :=
  isIntegral_map_siegelFunction_div (AlgHom.id ℂ (ℍ → ℂ)) hj a

/-- **Values of Siegel functions are integral over `ℤ[j(τ)]`.** For every level `N`, every
integral vector `a` and every `τ`, if `j(τ)` is integral over `R`, so is `g_{a/N}(τ)`. -/
theorem isIntegral_siegelFunction_div_apply {R : Type*} [CommRing R] [Algebra R ℂ] {τ : ℍ}
    (hj : IsIntegral R (j τ)) (a : Fin 2 → ℤ) :
    IsIntegral R (siegelFunction (fun i ↦ (a i : ℝ) / N) τ) :=
  isIntegral_map_siegelFunction_div (Pi.evalAlgHom ℂ (fun _ : ℍ ↦ ℂ) τ) hj a

/-- **Siegel values at imaginary quadratic points are algebraic integers.** If `τ` satisfies an
integral quadratic equation `A τ² + B τ + C = 0` with `A ≠ 0`, then `g_{a/N}(τ)` is an algebraic
integer for every level `N` and every integral vector `a`, since `j(τ)` is
(`TauCeti.ModularForm.isIntegral_j_of_quadratic`). -/
theorem isIntegral_siegelFunction_div_of_quadratic {τ : ℍ} {A B C : ℤ} (hA : A ≠ 0)
    (hτ : (A : ℂ) * τ ^ 2 + B * τ + C = 0) (a : Fin 2 → ℤ) :
    IsIntegral ℤ (siegelFunction (fun i ↦ (a i : ℝ) / N) τ) :=
  isIntegral_siegelFunction_div_apply (isIntegral_j_of_quadratic hA hτ) a

end Level

end TauCeti.ModularForm
