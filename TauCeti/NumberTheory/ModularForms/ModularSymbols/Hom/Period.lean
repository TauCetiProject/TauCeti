/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ModularSymbols.Hom.Basic
public import TauCeti.NumberTheory.ModularForms.ModularSymbols.Hom.Coefficients
public import TauCeti.NumberTheory.ModularForms.ModularSymbols.Period.Pairing
import Mathlib.Algebra.MvPolynomial.Funext
import TauCeti.NumberTheory.ModularForms.ModularSymbols.Hom.Boundary
import TauCeti.NumberTheory.ModularForms.ModularSymbols.Period.Injective

/-!
# The period symbol of a cusp form

Let `Γ ≤ SL(2, ℤ)` have finite index and let `f` be a cusp form of weight `k = w + 2` on `Γ`. Its
**period symbol** is the additive map `ψ_f : Δ₀ → V_w(ℂ)` on the integral degree-zero divisors on
the cusps with

`ψ_f({b} - {a}) = 2πi ∫_a^b f(z) (zX + Y)ʷ dz`,

the integral taken along the geodesic from `a` to `b` and improper at the cusps. Coefficientwise,
the coefficient of `Xʲ Yʷ⁻ʲ` is `(w choose j) · 2πi ∫_a^b f(z) zʲ dz`. The substitution `z ↦ γ z`
shows that `ψ_f(γ D) = ψ_f(D) ∣ γ⁻¹` for `γ ∈ Γ`, so `ψ_f` is a modular symbol in
`Symb_Γ(V_w(ℂ))` for the coefficient representation `TauCeti.ModularSymbol.vkRep`. It is the form in
which cusp forms enter the cohomology of `Γ` (its image under the connecting map is the period
class of the Eichler–Shimura isomorphism) and the starting point of the `p`-adic `L`-functions
built from modular symbols.

The construction uses the homological period pairing `TauCeti.ModularSymbols.rawPairing`. A divisor
`D` defines the functional `Λ_D : P ↦ ⟨f, D ⊗ P⟩` on the binary forms with complex coefficients,
and `ψ_f(D)` is `2πi` times the binary form attached to `Λ_D` by `TauCeti.binaryFormDual`, with
the variables rotated, `P(X, Y) ↦ P(Y, -X)`. Equivalently, the value of `ψ_f(D)` at a point
`(x, y)` is `2πi Λ_D((xX + yY)ʷ)` (`TauCeti.ModularSymbol.eval_rawPeriodSymbol_divisor`). Two
binary forms over `ℂ` agree as soon as their values do, so the equivariance of `ψ_f` reduces to the
transformation law of the period integrals
(`TauCeti.ModularSymbols.cuspIntegral_periodIntegrand_mapGL_smul_of_mem`).

## Main definitions

* `TauCeti.ModularSymbol.periodValue w f a b`: the polynomial `2πi ∫_a^b f(z) (zX + Y)ʷ dz`,
  coefficientwise.
* `TauCeti.ModularSymbol.rawPeriodSymbol f hk`: the additive map `ψ_f : Δ₀ →+ V_w(ℂ)` of a cusp
  form `f` of weight `k = w + 2`.
* `TauCeti.ModularSymbol.periodSymbol Γ hk`: the `ℂ`-linear map
  `S_k(Γ) →ₗ[ℂ] Symb_Γ(V_w(ℂ))`, `f ↦ ψ_f`.

## Main results

* `TauCeti.ModularSymbol.eval_rawPeriodSymbol_divisor`: the value of `ψ_f({b} - {a})` at `(x, y)`
  is `2πi ∫_a^b f(z) (zx + y)ʷ dz`.
* `TauCeti.ModularSymbol.coe_rawPeriodSymbol_divisor`: `ψ_f({b} - {a}) = periodValue w f a b`,
  that is, `ψ_f({b} - {a}) = ∑ⱼ (w choose j) · 2πi ∫_a^b f(z) zʲ dz · Xʲ Yʷ⁻ʲ`.
* `TauCeti.ModularSymbol.binaryFormMonomialBasis_repr_rawPeriodSymbol_divisor`: the coordinate of
  `ψ_f({b} - {a})` at `Xʲ Yʷ⁻ʲ` is `(w choose j) · 2πi ∫_a^b f(z) zʲ dz`.
* `TauCeti.ModularSymbol.binaryFormDetPairing_rawPeriodSymbol`: under the determinant pairing,
  `⟨ψ_f(D), Q⟩ = 2πi ⟨f, D ⊗ Q(-Y, X)⟩`, the homological period pairing; so `ψ_f` is the period
  pairing transported from homological to cohomological symbols.
* `TauCeti.ModularSymbol.rawPeriodSymbol_mem_symb`: `ψ_f` is a modular symbol for `Γ`.
* `TauCeti.ModularSymbol.periodSymbol_injective`: a cusp form is determined by its period symbol.

## References

* R. Pollack, *Overconvergent modular symbols*, in *Computations with modular forms*, Contrib.
  Math. Comput. Sci. **6**, Springer, 2014, §2.7 (Arizona Winter School 2011 notes).
* G. Wiese, *Computational arithmetic of modular forms*, in *Notes from the International Autumn
  School on Computational Number Theory*, Tutor. Sch. Workshops Math. Sci., Birkhäuser, 2019,
  §6.2.
* [G. Shimura, *Introduction to the arithmetic theory of automorphic functions*][shimura1971],
  §8.2.
-/

public noncomputable section

open Complex Matrix Matrix.SpecialLinearGroup MulOpposite MvPolynomial OnePoint TensorProduct
open UpperHalfPlane hiding I
open scoped MatrixGroups Real

namespace TauCeti.ModularSymbol

open ModularSymbols

/-! ### The period polynomial -/

/-- **The period polynomial** `2πi ∫_a^b f(z) (zX + Y)ʷ dz` of `f : ℍ → ℂ` between the cusps `a`
and `b`, defined coefficientwise: the coefficient of `Xʲ Yʷ⁻ʲ` is
`(w choose j) · 2πi ∫_a^b f(z) zʲ dz`, the integrals being the improper cusp integrals
`TauCeti.cuspIntegral` from `a` to `b` (`TauCeti.ModularSymbol.periodValue_def`). For a cusp form
`f` it is the value of the period symbol on `{b} - {a}`
(`TauCeti.ModularSymbol.coe_rawPeriodSymbol_divisor`). -/
def periodValue (w : ℕ) (f : ℍ → ℂ) (a b : OnePoint ℚ) : MvPolynomial (Fin 2) ℂ :=
  ∑ j ∈ Finset.range (w + 1),
    C ((w.choose j : ℂ) * (2 * π * I) * cuspIntegral (fun z ↦ f z * (z : ℂ) ^ j) a b) *
      X 0 ^ j * X 1 ^ (w - j)

/-- The period polynomial in the monomial basis: the coefficient of `Xʲ Yʷ⁻ʲ` is
`(w choose j) · 2πi ∫_a^b f(z) zʲ dz`. -/
theorem periodValue_def (w : ℕ) (f : ℍ → ℂ) (a b : OnePoint ℚ) :
    periodValue w f a b = ∑ j ∈ Finset.range (w + 1),
      C ((w.choose j : ℂ) * (2 * π * I) * cuspIntegral (fun z ↦ f z * (z : ℂ) ^ j) a b) *
        X 0 ^ j * X 1 ^ (w - j) :=
  (rfl)

/-! ### The period symbol as an additive map -/

section Raw

variable {𝒢 : Subgroup (GL (Fin 2) ℝ)} [𝒢.IsArithmetic] {k : ℤ} {w : ℕ}
variable {F : Type*} [FunLike F ℍ ℂ] [CuspFormClass F 𝒢 k]

/-- The period functional `P ↦ ∫_∞^α f(z) P(z, 1) dz` of `f` at the cusp `α`, on the binary forms
with complex coefficients. -/
private def periodAtCusp (f : F) (hk : k = w + 2) (α : OnePoint ℚ) :
    homogeneousSubmodule (Fin 2) ℂ w →ₗ[ℂ] ℂ :=
  rawPairing ℂ f hk ∘ₗ TensorProduct.mk ℂ _ _ (divisor ℂ ∞ α)

/-- The period functional `Λ_D` of an integral degree-zero divisor `D = ∑ nₐ {a}`: the
`nₐ`-weighted sum of the period functionals at the cusps `a`, that is, the restriction to `Δ₀`
(`TauCeti.ModularSymbol.restrictDivisor`) of the period functionals at the cusps. -/
private def periodFunctional (f : F) (hk : k = w + 2) :
    degreeZero ℤ →+ (homogeneousSubmodule (Fin 2) ℂ w →ₗ[ℂ] ℂ) :=
  restrictDivisor ℂ (periodAtCusp f hk)

/-- On the path from `a` to `b`, the period functional is the homological period pairing with
`({b} - {a}) ⊗ P`. -/
private theorem periodFunctional_divisor (f : F) (hk : k = w + 2) (a b : OnePoint ℚ)
    (P : homogeneousSubmodule (Fin 2) ℂ w) :
    periodFunctional f hk (divisor ℤ a b) P = rawPairing ℂ f hk (divisor ℂ a b ⊗ₜ P) := by
  have h : divisor ℂ a b = divisor ℂ ∞ b - divisor ℂ ∞ a := by
    rw [← divisor_add_divisor (R := ℂ) ∞ a b, add_sub_cancel_left]
  simp [periodFunctional, periodAtCusp, h, sub_tmul]

variable (f : F) (hk : k = w + 2)

/-- **The period symbol** `ψ_f : Δ₀ →+ V_w(ℂ)` of a cusp form `f` of weight `k = w + 2`: the
additive map on the integral degree-zero divisors on the cusps with
`ψ_f({b} - {a}) = 2πi ∫_a^b f(z) (zX + Y)ʷ dz = periodValue w f a b`
(`TauCeti.ModularSymbol.eval_rawPeriodSymbol_divisor`,
`TauCeti.ModularSymbol.coe_rawPeriodSymbol_divisor`). It is the binary form attached by
`TauCeti.binaryFormDual` to the period functional of the divisor, with the variables rotated by
`P(X, Y) ↦ P(Y, -X)`, times `2πi`. For a cusp form on `Γ ≤ SL(2, ℤ)` it is a modular symbol in
`Symb_Γ(V_w(ℂ))` (`TauCeti.ModularSymbol.rawPeriodSymbol_mem_symb`). -/
def rawPeriodSymbol : degreeZero ℤ →+ homogeneousSubmodule (Fin 2) ℂ w :=
  (((2 * π * I : ℂ) • binaryFormRep ℂ w (op !![0, 1; -1, 0])) ∘ₗ
    binaryFormDual ℂ w).toAddMonoidHom.comp (periodFunctional f hk)

/-- `ψ_f(D)` is `2πi` times the binary form attached to the period functional of `D`, with the
variables rotated by `P(X, Y) ↦ P(Y, -X)`. -/
private theorem rawPeriodSymbol_apply (D : degreeZero ℤ) :
    rawPeriodSymbol f hk D = (2 * π * I : ℂ) •
      binaryFormRep ℂ w (op !![0, 1; -1, 0]) (binaryFormDual ℂ w (periodFunctional f hk D)) :=
  rfl

/-- The value of `ψ_f(D)` at `(x, y)` is `2πi` times the period functional of `D` at
`(xX + yY)ʷ`. -/
private theorem eval_rawPeriodSymbol (D : degreeZero ℤ) (v : Fin 2 → ℂ) :
    eval v (rawPeriodSymbol f hk D : MvPolynomial (Fin 2) ℂ) =
      2 * π * I * periodFunctional f hk D (linearFormPow ℂ w (v 1) (-v 0)) := by
  simp [rawPeriodSymbol_apply, eval_linearSubst]

/-- **The values of the period symbol.** The value of `ψ_f({b} - {a})` at `(x, y)` is
`2πi ∫_a^b f(z) (zx + y)ʷ dz`. -/
@[simp]
theorem eval_rawPeriodSymbol_divisor (a b : OnePoint ℚ) (v : Fin 2 → ℂ) :
    eval v (rawPeriodSymbol f hk (divisor ℤ a b) : MvPolynomial (Fin 2) ℂ) =
      2 * π * I * cuspIntegral (fun z ↦ f z * ((z : ℂ) * v 0 + v 1) ^ w) a b := by
  rw [eval_rawPeriodSymbol, periodFunctional_divisor, rawPairing_divisor_tmul]
  congr 2
  funext z
  simp only [periodIntegrand_apply, coe_linearFormPow]
  congr 1
  simp
  ring

/-- The period symbol in the monomial basis: the coefficient of `Xʲ Yʷ⁻ʲ` in `ψ_f(D)` is
`2πi (w choose j)` times the period functional of `D` at `Xʲ Yʷ⁻ʲ`. -/
private theorem rawPeriodSymbol_eq_sum (D : degreeZero ℤ) :
    rawPeriodSymbol f hk D = ∑ j : Fin (w + 1),
      (2 * π * I * (w.choose j : ℂ) * periodFunctional f hk D (binaryFormMonomialBasis ℂ w j)) •
        binaryFormMonomialBasis ℂ w j := by
  refine Subtype.ext <| MvPolynomial.funext fun v ↦ ?_
  rw [eval_rawPeriodSymbol, linearFormPow_eq_sum, map_sum, Finset.mul_sum, Submodule.coe_sum,
    map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [_root_.map_smul, smul_eq_mul, neg_neg, Submodule.coe_smul, coe_binaryFormMonomialBasis,
    smul_eval, eval_mul, eval_pow, eval_X]
  ring

/-- **The coefficients of the period symbol, one at a time.** The coordinate of `ψ_f({b} - {a})`
at the monomial `Xʲ Yʷ⁻ʲ` is `(w choose j) · 2πi ∫_a^b f(z) zʲ dz`. -/
@[simp]
theorem binaryFormMonomialBasis_repr_rawPeriodSymbol_divisor (a b : OnePoint ℚ)
    (j : Fin (w + 1)) :
    (binaryFormMonomialBasis ℂ w).repr (rawPeriodSymbol f hk (divisor ℤ a b)) j =
      (w.choose j : ℂ) * (2 * π * I) * cuspIntegral (fun z ↦ f z * (z : ℂ) ^ (j : ℕ)) a b := by
  have hint : periodIntegrand f (binaryFormMonomialBasis ℂ w j) =
      fun z ↦ f z * (z : ℂ) ^ (j : ℕ) := by
    funext z
    simp
  simp only [rawPeriodSymbol_eq_sum, map_sum, _root_.map_smul, Module.Basis.repr_self,
    sum_apply, smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [periodFunctional_divisor, rawPairing_divisor_tmul, hint]
  ring

/-- **The coefficients of the period symbol.** `ψ_f({b} - {a})` is the period polynomial
`periodValue w f a b = ∑ⱼ (w choose j) · 2πi ∫_a^b f(z) zʲ dz · Xʲ Yʷ⁻ʲ`, the polynomial
`2πi ∫_a^b f(z) (zX + Y)ʷ dz` expanded coefficientwise. -/
theorem coe_rawPeriodSymbol_divisor (a b : OnePoint ℚ) :
    (rawPeriodSymbol f hk (divisor ℤ a b) : MvPolynomial (Fin 2) ℂ) = periodValue w f a b := by
  rw [periodValue_def, ← (binaryFormMonomialBasis ℂ w).sum_repr (rawPeriodSymbol f hk _),
    Submodule.coe_sum, ← Fin.sum_univ_eq_sum_range
    (fun j ↦ C ((w.choose j : ℂ) * (2 * π * I) * cuspIntegral (fun z ↦ f z * (z : ℂ) ^ j) a b) *
      X 0 ^ j * X 1 ^ (w - j))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [binaryFormMonomialBasis_repr_rawPeriodSymbol_divisor, Submodule.coe_smul,
    coe_binaryFormMonomialBasis, smul_eq_C_mul, ← mul_assoc]

/-- On a binary form with integral coefficients, the period functional of `D` is the homological
period pairing with `D ⊗ Q`. -/
private theorem periodFunctional_mapHomogeneousSubmodule (D : degreeZero ℤ)
    (Q : homogeneousSubmodule (Fin 2) ℤ w) :
    periodFunctional f hk D (mapHomogeneousSubmodule (algebraMap ℤ ℂ) w Q) =
      rawPairing ℤ f hk (D ⊗ₜ Q) := by
  refine DFunLike.congr_fun (addMonoidHom_ext_unimodular (V := ℂ)
    (φ := (LinearMap.applyₗ (mapHomogeneousSubmodule (algebraMap ℤ ℂ) w Q)).toAddMonoidHom.comp
      (periodFunctional f hk))
    (ψ := ((rawPairing ℤ f hk).comp ((TensorProduct.mk ℤ _ _).flip Q)).toAddMonoidHom)
    fun g ↦ ?_) D
  have hQ := periodIntegrand_mapHomogeneousSubmodule (f : ℍ → ℂ) Q
  rw [algebraMap_int_eq] at hQ
  simp [unimodularDivisor_def, periodFunctional_divisor, hQ]

/-- **The period symbol is the transported period pairing.** Under the invariant determinant
pairing of binary forms (`TauCeti.binaryFormDetPairing`), `⟨ψ_f(D), Q⟩ = 2πi ⟨f, D ⊗ Q(-Y, X)⟩`
for an integral degree-zero divisor `D` and an integral binary form `Q`, where the right side is
the homological period pairing `TauCeti.ModularSymbols.rawPairing`. -/
theorem binaryFormDetPairing_rawPeriodSymbol (h : ∀ j ≤ w, IsUnit (w.choose j : ℂ))
    (D : degreeZero ℤ) (Q : homogeneousSubmodule (Fin 2) ℤ w) :
    binaryFormDetPairing ℂ w h (rawPeriodSymbol f hk D)
        (mapHomogeneousSubmodule (algebraMap ℤ ℂ) w Q) =
      2 * π * I * rawPairing ℤ f hk (D ⊗ₜ binaryFormRep ℤ w (op !![0, -1; 1, 0]) Q) := by
  -- The rotation `P(X, Y) ↦ P(Y, -X)` is the adjugate action of `!![0, -1; 1, 0]`.
  have hJ : binaryFormRep ℂ w (op !![0, 1; -1, 0]) = binaryFormAdjugateRep ℂ w !![0, -1; 1, 0] := by
    ext P : 1
    simp [binaryFormAdjugateRep_apply, adjugate_fin_two_of]
  rw [rawPeriodSymbol_apply, hJ, _root_.map_smul, LinearMap.smul_apply,
    binaryFormDetPairing_binaryFormAdjugateRep, binaryFormDetPairing_binaryFormDual,
    ← mapHomogeneousSubmodule_binaryFormRep, periodFunctional_mapHomogeneousSubmodule, smul_eq_mul]

end Raw

/-! ### Equivariance and the period map on cusp forms -/

section Symbol

variable {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ} {w : ℕ}

/-- **The period symbol is a modular symbol.** For a cusp form `f` of weight `w + 2` on `Γ`,
`ψ_f(γ D) = ψ_f(D) ∣ γ⁻¹` for every `γ ∈ Γ`, so `ψ_f ∈ Symb_Γ(V_w(ℂ))`. -/
theorem rawPeriodSymbol_mem_symb {F : Type*} [FunLike F ℍ ℂ]
    [CuspFormClass F (Γ.map (mapGL ℝ)) k] (f : F) (hk : k = w + 2) :
    rawPeriodSymbol f hk ∈ symb (vkRep ℂ Γ w) := by
  refine mem_symb_iff_divisor.2 fun γ a b ↦ Subtype.ext <| MvPolynomial.funext fun v ↦ ?_
  rw [eval_rawPeriodSymbol, periodFunctional_divisor, rawPairing_divisor_tmul,
    cuspIntegral_periodIntegrand_mapGL_smul_of_mem f hk _ γ.property, coe_vkRep_apply,
    eval_polynomialAction, eval_rawPeriodSymbol, periodFunctional_divisor, rawPairing_divisor_tmul]
  congr 3
  -- Substituting `γ = adj (adj γ)` into `(xX + yY)ʷ` gives `(x'X + y'Y)ʷ`, `(x', y') = γᵀ (x, y)`.
  have hγ : adjugate (adjugate (γ : Matrix (Fin 2) (Fin 2) ℤ)) = γ := by
    simp [adjugate_adjugate _ (by simp : Fintype.card (Fin 2) ≠ 1)]
  have h := binaryFormRep_adjugate_linearFormPow (R := ℂ) (w := w)
    (adjugate (γ : Matrix (Fin 2) (Fin 2) ℤ)) ![v 1, -v 0]
  simp only [hγ, cons_val_zero, cons_val_one] at h
  rw [h]
  congr 1
  · simp [mulVec, dotProduct, Fin.sum_univ_two, adjugate_fin_two]
    ring
  · simp [mulVec, dotProduct, Fin.sum_univ_two, adjugate_fin_two]

variable (Γ) in
/-- **The period symbol map** `S_k(Γ) →ₗ[ℂ] Symb_Γ(V_w(ℂ))`, `f ↦ ψ_f`, for `k = w + 2`: a cusp
form on `Γ` is sent to its period symbol `ψ_f({b} - {a}) = 2πi ∫_a^b f(z) (zX + Y)ʷ dz`. -/
def periodSymbol (hk : k = w + 2) :
    CuspForm (Γ.map (mapGL ℝ)) k →ₗ[ℂ] symb (vkRep ℂ Γ w) where
  toFun f := ⟨rawPeriodSymbol f hk, rawPeriodSymbol_mem_symb f hk⟩
  map_add' f g := Subtype.ext <| addMonoidHom_ext_unimodular fun γ ↦ Subtype.ext <|
    MvPolynomial.funext fun v ↦ by
      simp only [Submodule.coe_add, add_apply, eval_add, unimodularDivisor_def,
        eval_rawPeriodSymbol, periodFunctional_divisor, rawPairing_add, LinearMap.add_apply,
        mul_add]
  map_smul' c f := Subtype.ext <| addMonoidHom_ext_unimodular fun γ ↦ Subtype.ext <|
    MvPolynomial.funext fun v ↦ by
      simp only [Submodule.coe_smul, AddMonoidHom.smul_apply, smul_eval, RingHom.id_apply,
        unimodularDivisor_def, eval_rawPeriodSymbol, periodFunctional_divisor, rawPairing_smul,
        LinearMap.smul_apply, smul_eq_mul]
      ring

@[simp]
theorem coe_periodSymbol_apply (hk : k = w + 2) (f : CuspForm (Γ.map (mapGL ℝ)) k) :
    (periodSymbol Γ hk f : degreeZero ℤ →+ homogeneousSubmodule (Fin 2) ℂ w) =
      rawPeriodSymbol f hk :=
  (rfl)

/-- **Injectivity of the period symbol.** A cusp form of weight `w + 2` on `Γ` is determined by its
period symbol. -/
theorem periodSymbol_injective (hk : k = w + 2) : Function.Injective (periodSymbol Γ hk) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf ↦ ?_
  -- Every period functional `Λ_D` of `f` vanishes on the forms `(xY - yX)ʷ`, hence vanishes.
  have hΛ (D : degreeZero ℤ) : periodFunctional f hk D = 0 := by
    have hreg : ∀ j ≤ w, IsRegular (w.choose j : ℂ) := fun j hj ↦
      IsRegular.of_ne_zero (Nat.cast_ne_zero.2 (Nat.choose_pos hj).ne')
    refine binaryFormDual_injective hreg ?_
    rw [map_zero]
    refine Subtype.ext <| MvPolynomial.funext fun u ↦ ?_
    have h := congrArg (fun φ : symb (vkRep ℂ Γ w) ↦
      eval ![-u 1, u 0] ((φ : degreeZero ℤ →+ homogeneousSubmodule (Fin 2) ℂ w) D :
        MvPolynomial (Fin 2) ℂ)) hf
    have h2πi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    simp only [coe_periodSymbol_apply, eval_rawPeriodSymbol, ZeroMemClass.coe_zero, zero_apply]
      at h
    simpa [eval_binaryFormDual] using (mul_eq_zero.1 h).resolve_left h2πi
  refine periodMap_injective (R := ℂ) hk ?_
  rw [map_zero]
  refine Representation.Coinvariants.hom_ext <| hom_ext_unimodular fun g P ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, periodMap_mk, LinearMap.zero_apply,
    ← periodFunctional_divisor, hΛ, LinearMap.zero_apply]

end Symbol

end TauCeti.ModularSymbol

end
