/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Torsion.QuotientLinearMap
import TauCeti.Algebra.Module.Torsion.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Torsion of `K ⧸ R` and duals over `R ⧸ (ϖⁿ)`

Let `R` be a commutative ring, `K` a commutative `R`-algebra into which `R` embeds, and `ϖ` an
element of `R` that becomes a unit in `K`. The typical case is a discrete valuation ring `O` with
uniformizer `ϖ` and fraction field `E`, where `E ⧸ O` is the injective hull of the residue field.
Multiplication by `ϖ⁻ⁿ` followed by reduction modulo `R` identifies `R ⧸ (ϖⁿ)` with the
`ϖⁿ`-torsion of `K ⧸ R`.

Combined with the identification of `Hom_R(R ⧸ (ϖⁿ), -)` with `ϖⁿ`-torsion
(`Ideal.quotientLinearMapEquivTorsionBySet`), this gives two dualities used for coefficients
`Aₙ = O ⧸ (ϖⁿ)`:

* the self-duality `Aₙ ≃ Hom_O(Aₙ, E ⧸ O)`, sending `a` to `b ↦ ab/ϖⁿ mod O`;
* for every `Aₙ`-module `M`, the comparison `Hom_O(M, E ⧸ O) ≃ Hom_{Aₙ}(M, Aₙ)` of the Matlis
  dual with the `Aₙ`-linear dual, natural in `M`.

Both depend on the chosen `ϖ`: replacing `ϖ` by `uϖ` for a unit `u` multiplies the division map
by `u⁻ⁿ`.
Multiplication by `ϖᵏ` from `R ⧸ (ϖᵐ)` to `R ⧸ (ϖᵐ⁺ᵏ)` corresponds to the inclusion of the
`ϖᵐ`-torsion into the `ϖᵐ⁺ᵏ`-torsion.

## Main declarations

* `TauCeti.divPow`: the map `R ⧸ (ϖⁿ) → K ⧸ R`, `x ↦ x/ϖⁿ mod R`.
* `TauCeti.divPow_injective`, `TauCeti.range_divPow`: it is injective with image the
  `ϖⁿ`-torsion of `K ⧸ R`.
* `TauCeti.quotientSpanPowEquivTorsionBySet`: the resulting `R ⧸ (ϖⁿ)`-linear equivalence.
* `TauCeti.linearMapEquivDualQuotientSpanPow`: `Hom_R(M, K ⧸ R) ≃ Hom_{R/(ϖⁿ)}(M, R ⧸ (ϖⁿ))`
  for every `R ⧸ (ϖⁿ)`-module `M`.
* `TauCeti.quotientSpanPowEquivLinearMap`: the self-duality `R ⧸ (ϖⁿ) ≃ Hom_R(R ⧸ (ϖⁿ), K ⧸ R)`.

## References

* F. Calegari and D. Geraghty, *Modularity lifting beyond the Taylor–Wiles method*,
  Invent. Math. 211 (2018), §7.2.
* The Stacks Project, Section 47.7, Matlis duality, Tag 08Z1.
-/

public section

noncomputable section

namespace TauCeti

variable {R K : Type*} [CommRing R] [CommRing K] [Algebra R K] {ϖ : R}

omit [Algebra R K] in
private theorem val_inv_pow_mul_pow {v : K} (hv : IsUnit v) (n : ℕ) :
    (↑hv.unit⁻¹ : K) ^ n * v ^ n = 1 := by
  rw [← mul_pow, IsUnit.val_inv_mul, one_pow]

/-- The map `R ⧸ (ϖⁿ) → K ⧸ R` sending the class of `x` to the class of `x/ϖⁿ`, for `ϖ`
invertible in `K`. -/
def divPow (hϖ : IsUnit (algebraMap R K ϖ)) (n : ℕ) :
    (R ⧸ Ideal.span {ϖ ^ n}) →ₗ[R] K ⧸ LinearMap.range (Algebra.linearMap R K) :=
  (Ideal.span {ϖ ^ n}).liftQ
    ((LinearMap.range (Algebra.linearMap R K)).mkQ ∘ₗ
      LinearMap.mulRight R ((↑hϖ.unit⁻¹ : K) ^ n) ∘ₗ Algebra.linearMap R K)
    fun x hx ↦ by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hx
      refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨c, ?_⟩
      simp only [Algebra.linearMap_apply, LinearMap.coe_comp, Function.comp_apply,
        LinearMap.mulRight_apply, map_mul, map_pow]
      linear_combination -algebraMap R K c * val_inv_pow_mul_pow hϖ n

/-- Division by `ϖⁿ` sends the class of `x` to the class of `x ϖ⁻ⁿ`. -/
@[simp]
theorem divPow_mk (hϖ : IsUnit (algebraMap R K ϖ)) (n : ℕ) (x : R) :
    divPow hϖ n (Ideal.Quotient.mk _ x) =
      Submodule.Quotient.mk (algebraMap R K x * (↑hϖ.unit⁻¹ : K) ^ n) :=
  (rfl)

/-- Multiplication by `ϖᵏ` from `R ⧸ (ϖᵐ)` to `R ⧸ (ϖᵐ⁺ᵏ)` is compatible with division by
powers of `ϖ`. -/
theorem divPow_add_mk_pow_mul (hϖ : IsUnit (algebraMap R K ϖ)) (m k : ℕ) (x : R) :
    divPow hϖ (m + k) (Ideal.Quotient.mk _ (ϖ ^ k * x)) =
      divPow hϖ m (Ideal.Quotient.mk _ x) := by
  rw [divPow_mk, divPow_mk, pow_add, map_mul, map_pow]
  congr 1
  linear_combination (algebraMap R K x * (↑hϖ.unit⁻¹ : K) ^ m) * val_inv_pow_mul_pow hϖ k

/-- Division by `ϖⁿ` is injective on `R ⧸ (ϖⁿ)` when `R` embeds in `K`. -/
theorem divPow_injective [FaithfulSMul R K] (hϖ : IsUnit (algebraMap R K ϖ)) (n : ℕ) :
    Function.Injective (divPow hϖ n) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro y hy
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨c, hc⟩ := (Submodule.Quotient.mk_eq_zero _).mp ((divPow_mk hϖ n x).symm.trans hy)
  refine Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton'.mpr ⟨c, ?_⟩)
  apply FaithfulSMul.algebraMap_injective R K
  rw [Algebra.linearMap_apply] at hc
  rw [map_mul, map_pow, hc]
  linear_combination algebraMap R K x * val_inv_pow_mul_pow hϖ n

/-- The image of division by `ϖⁿ` is the `ϖⁿ`-torsion of `K ⧸ R`. -/
theorem range_divPow (hϖ : IsUnit (algebraMap R K ϖ)) (n : ℕ) :
    LinearMap.range (divPow hϖ n) =
      Submodule.torsionBy R (K ⧸ LinearMap.range (Algebra.linearMap R K)) (ϖ ^ n) := by
  ext y
  rw [Submodule.mem_torsionBy_iff]
  constructor
  · rintro ⟨x, rfl⟩
    rw [← map_smul, Module.isTorsionBy_quotient_span_singleton, map_zero]
  · intro hy
    obtain ⟨e, rfl⟩ := (LinearMap.range (Algebra.linearMap R K)).mkQ_surjective y
    obtain ⟨r, hr⟩ :=
      (Submodule.Quotient.mk_eq_zero _).mp ((Submodule.Quotient.mk_smul _ _ _).symm.trans hy)
    refine ⟨Ideal.Quotient.mk _ r, ?_⟩
    rw [divPow_mk]
    congr 1
    rw [Algebra.linearMap_apply] at hr
    rw [hr]
    simp only [Algebra.smul_def, map_pow]
    linear_combination e * val_inv_pow_mul_pow hϖ n

/-- Division by `ϖⁿ` identifies `R ⧸ (ϖⁿ)` with the `ϖⁿ`-torsion of `K ⧸ R`, as modules over
`R ⧸ (ϖⁿ)`. The torsion is written as the submodule killed by the ideal `(ϖⁿ)`, which is the
submodule killed by `ϖⁿ` (`Submodule.torsionBySet_span_singleton_eq`). -/
def quotientSpanPowEquivTorsionBySet [FaithfulSMul R K] (hϖ : IsUnit (algebraMap R K ϖ))
    (n : ℕ) :
    (R ⧸ Ideal.span {ϖ ^ n}) ≃ₗ[R ⧸ Ideal.span {ϖ ^ n}]
      Submodule.torsionBySet R (K ⧸ LinearMap.range (Algebra.linearMap R K))
        (Ideal.span {ϖ ^ n}) :=
  ((LinearEquiv.ofInjective _ (divPow_injective hϖ n)).trans
    (LinearEquiv.ofEq _ _ ((range_divPow hϖ n).trans
      (Submodule.torsionBySet_span_singleton_eq _).symm))).extendScalarsOfSurjective
    Ideal.Quotient.mk_surjective

/-- The identification with the torsion of `K ⧸ R` is division by `ϖⁿ`. -/
@[simp]
theorem coe_quotientSpanPowEquivTorsionBySet_apply [FaithfulSMul R K]
    (hϖ : IsUnit (algebraMap R K ϖ)) (n : ℕ) (x : R ⧸ Ideal.span {ϖ ^ n}) :
    (quotientSpanPowEquivTorsionBySet hϖ n x : K ⧸ LinearMap.range (Algebra.linearMap R K)) =
      divPow hϖ n x :=
  (rfl)

section Dual

variable [FaithfulSMul R K] (hϖ : IsUnit (algebraMap R K ϖ)) (n : ℕ)
  (M : Type*) [AddCommMonoid M] [Module R M] [Module (R ⧸ Ideal.span {ϖ ^ n}) M]
  [IsScalarTower R (R ⧸ Ideal.span {ϖ ^ n}) M]

/-- For a module `M` over `R ⧸ (ϖⁿ)`, every `R`-linear map `M → K ⧸ R` is division by `ϖⁿ`
after a unique `R ⧸ (ϖⁿ)`-linear form on `M`. For a discrete valuation ring `O` with fraction
field `E`, this identifies the Matlis dual `Hom_O(M, E ⧸ O)` of an `O ⧸ (ϖⁿ)`-module with its
`O ⧸ (ϖⁿ)`-linear dual. -/
def linearMapEquivDualQuotientSpanPow :
    (M →ₗ[R] K ⧸ LinearMap.range (Algebra.linearMap R K)) ≃ₗ[R]
      Module.Dual (R ⧸ Ideal.span {ϖ ^ n}) M :=
  (Ideal.linearMapEquivLinearMapTorsionBySet _ M _).trans
    ((LinearEquiv.congrRight (quotientSpanPowEquivTorsionBySet hϖ n).symm).restrictScalars R)

variable {M}

/-- The form attached to `f` recovers `f` after division by `ϖⁿ`. -/
@[simp]
theorem divPow_linearMapEquivDualQuotientSpanPow_apply
    (f : M →ₗ[R] K ⧸ LinearMap.range (Algebra.linearMap R K)) (x : M) :
    divPow hϖ n (linearMapEquivDualQuotientSpanPow hϖ n M f x) = f x := by
  rw [← coe_quotientSpanPowEquivTorsionBySet_apply]
  simp [linearMapEquivDualQuotientSpanPow]

/-- A form on `M` corresponds to the map `M → K ⧸ R` obtained by dividing its values by `ϖⁿ`. -/
@[simp]
theorem linearMapEquivDualQuotientSpanPow_symm_apply
    (g : Module.Dual (R ⧸ Ideal.span {ϖ ^ n}) M) (x : M) :
    (linearMapEquivDualQuotientSpanPow hϖ n M).symm g x = divPow hϖ n (g x) := by
  simp [linearMapEquivDualQuotientSpanPow]

/-- The comparison of duals commutes with precomposition by an `R ⧸ (ϖⁿ)`-linear map. -/
theorem linearMapEquivDualQuotientSpanPow_comp {P : Type*} [AddCommMonoid P] [Module R P]
    [Module (R ⧸ Ideal.span {ϖ ^ n}) P] [IsScalarTower R (R ⧸ Ideal.span {ϖ ^ n}) P]
    (f : M →ₗ[R] K ⧸ LinearMap.range (Algebra.linearMap R K))
    (g : P →ₗ[R ⧸ Ideal.span {ϖ ^ n}] M) :
    linearMapEquivDualQuotientSpanPow hϖ n P (f ∘ₗ g.restrictScalars R) =
      linearMapEquivDualQuotientSpanPow hϖ n M f ∘ₗ g := by
  ext x
  apply divPow_injective hϖ n
  simp

end Dual

/-- The self-duality of `R ⧸ (ϖⁿ)` with values in `K ⧸ R`: the class `a` corresponds to the map
`b ↦ ab/ϖⁿ`. -/
def quotientSpanPowEquivLinearMap [FaithfulSMul R K] (hϖ : IsUnit (algebraMap R K ϖ)) (n : ℕ) :
    (R ⧸ Ideal.span {ϖ ^ n}) ≃ₗ[R]
      ((R ⧸ Ideal.span {ϖ ^ n}) →ₗ[R] K ⧸ LinearMap.range (Algebra.linearMap R K)) :=
  ((quotientSpanPowEquivTorsionBySet hϖ n).restrictScalars R).trans
    (Ideal.quotientLinearMapEquivTorsionBySet _ _).symm

@[simp]
theorem quotientSpanPowEquivLinearMap_apply [FaithfulSMul R K] (hϖ : IsUnit (algebraMap R K ϖ))
    (n : ℕ) (a b : R ⧸ Ideal.span {ϖ ^ n}) :
    quotientSpanPowEquivLinearMap hϖ n a b = divPow hϖ n (a * b) := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective b
  simp only [quotientSpanPowEquivLinearMap, LinearEquiv.trans_apply,
    Ideal.quotientLinearMapEquivTorsionBySet_symm_apply_mk, LinearEquiv.restrictScalars_apply,
    coe_quotientSpanPowEquivTorsionBySet_apply]
  rw [← map_smul, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, mul_comm]

end TauCeti
