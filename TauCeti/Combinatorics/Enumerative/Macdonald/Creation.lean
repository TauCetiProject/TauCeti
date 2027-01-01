/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Composition
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Plethysm.AddAlphabet
import TauCeti.RingTheory.GradedAlgebra.DirectSum
import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.GeneratingSeries

/-!
# The creation operators of Carlsson and Mellit

Let `R` be a `ℚ`-algebra and `q ∈ R`. The operators of Carlsson–Mellit on the ring `Λ_R` of
symmetric functions are

`B_r F = [zʳ] F[X - (q - 1)/z] Exp[-zX]`, `C_r F = -q^(1 - r) [zʳ] F[X + (q⁻¹ - 1)/z] Exp[zX]`,

where `Exp[zX] = ∑ₘ zᵐ hₘ` and `Exp[-zX] = ∑ₘ (-z)ᵐ eₘ`, and `q` must be a unit for `C_r`. The
substitution `F[X + A/z]` of the alphabet `A = -(q - 1)`, respectively `A = q⁻¹ - 1`, sends `pₖ`
to `pₖ + pₖ[A] z⁻ᵏ` (`TauCeti.SymmetricFunction.addAlphabet`, with `u = z⁻¹`). It is a polynomial
`∑ⱼ Fⱼ z⁻ʲ` in `z⁻¹`, so the coefficient of `zʳ` in its product with a power series in `z` is the
finite sum

`B_r F = ∑ⱼ (-1)^(r + j) e_(r + j) Fⱼ`, `C_r F = -q^(1 - r) ∑ⱼ h_(r + j) Fⱼ`.

These are the definitions below. For `F` of degree `n` only `j ≤ n` occurs and `Fⱼ` has degree
`n - j`, so both operators raise the degree by `r`. At `q = 1` the alphabet is empty, and
`B_r F = (-1)ʳ eᵣ F`, `C_r F = -hᵣ F`. With the alphabet `-1` in place of `q⁻¹ - 1`, the same
recipe `[zᵐ] F[X - 1/z] Exp[zX]` is Bernstein's operator `TauCeti.SymmetricFunction.bernstein`.

For a composition `α = (α₁, …, α_l)`, the operator `C_α = C_(α₁) ∘ ⋯ ∘ C_(α_l)` applies
`C_(α_l)` first. The compositional shuffle theorem identifies the image of `C_α(1)` under the
diagonal operator `∇` with the parking sum `D_α`. We check the conventions on `(1)`, on the sum
over the compositions of `2`, and on the two-part compositions `(1, 2)` and `(2, 1)` of `3`: with
`u = q⁻¹`,

`C₁(1) = -h₁`, `C₁C₁(1) + C₂(1) = e₂`,
`C₁C₂(1) = u² h₂h₁ + (u³ - u²) h₃ = u² s₂₁ + u³ s₃`,
`C₂C₁(1) = u h₂h₁ + (u² - u) h₃ = u s₂₁ + u² s₃`.

The last two distinguish the order of composition.

## Main definitions

* `TauCeti.MacdonaldParkingFunctions.creationB q r`: the operator `B_r`.
* `TauCeti.MacdonaldParkingFunctions.creationC q r`: the operator `C_r`.
* `TauCeti.MacdonaldParkingFunctions.creationCComposition q α`: the operator `C_α`.

## Main results

* `TauCeti.MacdonaldParkingFunctions.creationB_of`,
  `TauCeti.MacdonaldParkingFunctions.creationC_of`: the finite coefficient formulas on a symmetric
  function of degree `n`.
* `TauCeti.MacdonaldParkingFunctions.creationB_of_mem_summand`,
  `TauCeti.MacdonaldParkingFunctions.creationC_of_mem_summand`,
  `TauCeti.MacdonaldParkingFunctions.creationCComposition_of_mem_summand`: the degree shifts.
* `TauCeti.MacdonaldParkingFunctions.creationB_one_left`,
  `TauCeti.MacdonaldParkingFunctions.creationC_one_left`: the operators at `q = 1`.
* `TauCeti.MacdonaldParkingFunctions.map_creationB`,
  `TauCeti.MacdonaldParkingFunctions.map_creationC`: compatibility with the change of
  coefficients.
* `TauCeti.MacdonaldParkingFunctions.creationCComposition_single`,
  `TauCeti.MacdonaldParkingFunctions.creationCComposition_zero`,
  `TauCeti.MacdonaldParkingFunctions.creationCComposition_append`: `C_(r) = C_r`, `C_α` is
  the identity for the composition of `0`, and `C_(α ++ β) = C_α C_β`.
* `TauCeti.MacdonaldParkingFunctions.creationCComposition_apply_one_of_blocks_eq_one_two`,
  `TauCeti.MacdonaldParkingFunctions.creationCComposition_apply_one_of_blocks_eq_two_one`: the two
  compositions of `3` with two parts.

## References

* E. Carlsson and A. Mellit, *A proof of the shuffle conjecture*, arXiv:1508.06239v3, §§2.1, 4.1.
* J. Haglund, J. Morse and M. Zabrocki, *A compositional shuffle conjecture specifying touch
  points of the Dyck path*, arXiv:1008.0828v2, §3.
-/

public section

open DirectSum Finset Polynomial

namespace TauCeti.MacdonaldParkingFunctions

open SymmetricFunction

noncomputable section

variable {R : Type*} [CommRing R] [Algebra ℚ R]

local notation "Λ" => SymmetricFunction R

/-! ### The operator `B_r` -/

/-- The signed series `(-1)ᵐ eₘ` of `Exp[-zX]`. -/
private def seriesB (m : ℕ) : Λ := (-1 : R) ^ m • of _ m (stableEsymm R m)

/-- **The creation operator `B_r` of Carlsson–Mellit**:
`B_r F = [zʳ] F[X - (q - 1)/z] Exp[-zX] = ∑ⱼ (-1)^(r + j) e_(r + j) Fⱼ`, where `Fⱼ` is the
coefficient of `z⁻ʲ` in `F[X - (q - 1)/z]`. -/
def creationB (q : R) (r : ℕ) : Λ →ₗ[R] Λ :=
  Polynomial.coeffMulSeries R (seriesB (R := R)) r ∘ₗ
    (addAlphabet fun k => 1 - q ^ k).toLinearMap

/-- **The coefficient formula for `B_r`**: `B_r F = ∑ⱼ (-1)^(r + j) e_(r + j) Fⱼ`, summed over the
finitely many nonzero coefficients `Fⱼ` of `z⁻ʲ` in `F[X - (q - 1)/z]`. -/
theorem creationB_apply (q : R) (r : ℕ) (x : Λ) :
    creationB q r x = (addAlphabet (fun k => 1 - q ^ k) x).sum fun j y =>
      (-1 : R) ^ (r + j) • (of _ (r + j) (stableEsymm R (r + j)) * y) := by
  simp only [creationB, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    Polynomial.coeffMulSeries_apply, seriesB, smul_mul_assoc]

/-- **The finite coefficient formula for `B_r` in degree `n`**: only the coefficients of
`z⁻ʲ` with `j ≤ n` occur. -/
theorem creationB_of (q : R) (r : ℕ) {n : ℕ} (f : stableSymmetricSubmodule R n) :
    creationB q r (of _ n f) = ∑ j ∈ range (n + 1), (-1 : R) ^ (r + j) •
      (of _ (r + j) (stableEsymm R (r + j)) *
        (addAlphabet (fun k => 1 - q ^ k) (of _ n f)).coeff j) := by
  simp only [creationB, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    coeffMulSeries_addAlphabet_of, seriesB, smul_mul_assoc]

/-- **`B_r` raises the degree by `r`.** -/
theorem creationB_of_mem_summand (q : R) (r : ℕ) {n : ℕ} (f : stableSymmetricSubmodule R n) :
    creationB q r (of _ n f) ∈ summand R (fun k => stableSymmetricSubmodule R k) (n + r) :=
  coeffMulSeries_addAlphabet_of_mem_summand
    (fun _ => Submodule.smul_mem _ _ (of_mem_summand _ _)) r _ f

/-- **`B_r` on the elementary symmetric functions**:
`B_r eₙ = ∑_(i + j = n) (-1)^(r + j) eⱼ[-(q - 1)] e_(r + j) eᵢ`. -/
theorem creationB_of_stableEsymm (q : R) (r n : ℕ) :
    creationB q r (of _ n (stableEsymm R n)) = ∑ p ∈ antidiagonal n,
      (liftPsum R (fun k => 1 - q ^ (k + 1)) (of _ p.2 (stableEsymm R p.2)) *
        (-1 : R) ^ (r + p.2)) • (of _ (r + p.2) (stableEsymm R (r + p.2)) *
          of _ p.1 (stableEsymm R p.1)) := by
  simp only [creationB, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    addAlphabet_of_stableEsymm, map_sum, map_smul, Polynomial.coeffMulSeries_C_mul_X_pow, seriesB,
    smul_mul_assoc, mul_smul]

/-- **`B_r` at `1`**: `B_r(1) = (-1)ʳ eᵣ`. -/
@[simp]
theorem creationB_apply_one (q : R) (r : ℕ) :
    creationB q r 1 = (-1 : R) ^ r • of _ r (stableEsymm R r) := by
  simpa [stableEsymm_zero, of_stableSymmetricOne] using creationB_of_stableEsymm q r 0

/-- **`B_r` at `q = 1`**: the alphabet `-(q - 1)` is empty, and `B_r` is multiplication by
`(-1)ʳ eᵣ`. -/
@[simp]
theorem creationB_one_left (r : ℕ) (x : Λ) :
    creationB 1 r x = (-1 : R) ^ r • (of _ r (stableEsymm R r) * x) := by
  simp [creationB, Polynomial.coeffMulSeries_apply, seriesB]

omit [Algebra ℚ R] in
private theorem map_seriesB {S : Type*} [CommRing S] (f : R →+* S) (m : ℕ) :
    map f (seriesB (R := R) m) = seriesB m := by
  simp [seriesB, SymmetricFunction.map_smul, stableSymmetricMap_stableEsymm]

/-- **`B_r` commutes with the change of coefficients**: along a ring homomorphism `f : R →+* S`,
the parameter `q` is carried to `f q`. -/
theorem map_creationB {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (q : R) (r : ℕ)
    (x : Λ) : map f (creationB q r x) = creationB (f q) r (map f x) := by
  rw [creationB, creationB, LinearMap.comp_apply, LinearMap.comp_apply,
    Polynomial.map_coeffMulSeries S]
  simp [map_addAlphabet, map_seriesB]

/-! ### The operator `C_r` -/

/-- The series `hₘ` of `Exp[zX]`. -/
private def seriesC (m : ℕ) : Λ := of _ m (stableHsymm R m)

/-- **The creation operator `C_r` of Carlsson–Mellit**:
`C_r F = -q^(1 - r) [zʳ] F[X + (q⁻¹ - 1)/z] Exp[zX] = -q^(1 - r) ∑ⱼ h_(r + j) Fⱼ`, where `Fⱼ` is
the coefficient of `z⁻ʲ` in `F[X + (q⁻¹ - 1)/z]`. -/
def creationC (q : Rˣ) (r : ℕ) : Λ →ₗ[R] Λ :=
  (-(↑(q ^ (1 - (r : ℤ))) : R)) • (Polynomial.coeffMulSeries R (seriesC (R := R)) r ∘ₗ
    (addAlphabet fun k => (↑q⁻¹ : R) ^ k - 1).toLinearMap)

/-- **The coefficient formula for `C_r`**: `C_r F = -q^(1 - r) ∑ⱼ h_(r + j) Fⱼ`, summed over the
finitely many nonzero coefficients `Fⱼ` of `z⁻ʲ` in `F[X + (q⁻¹ - 1)/z]`. -/
theorem creationC_apply (q : Rˣ) (r : ℕ) (x : Λ) :
    creationC q r x = -(↑(q ^ (1 - (r : ℤ))) : R) •
      (addAlphabet (fun k => (↑q⁻¹ : R) ^ k - 1) x).sum fun j y =>
        of _ (r + j) (stableHsymm R (r + j)) * y := by
  simp only [creationC, LinearMap.smul_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    Polynomial.coeffMulSeries_apply, seriesC]

/-- **The finite coefficient formula for `C_r` in degree `n`**: only the coefficients of
`z⁻ʲ` with `j ≤ n` occur. -/
theorem creationC_of (q : Rˣ) (r : ℕ) {n : ℕ} (f : stableSymmetricSubmodule R n) :
    creationC q r (of _ n f) = -(↑(q ^ (1 - (r : ℤ))) : R) • ∑ j ∈ range (n + 1),
      of _ (r + j) (stableHsymm R (r + j)) *
        (addAlphabet (fun k => (↑q⁻¹ : R) ^ k - 1) (of _ n f)).coeff j := by
  simp only [creationC, LinearMap.smul_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    coeffMulSeries_addAlphabet_of, seriesC]

/-- **`C_r` raises the degree by `r`.** -/
theorem creationC_of_mem_summand (q : Rˣ) (r : ℕ) {n : ℕ} (f : stableSymmetricSubmodule R n) :
    creationC q r (of _ n f) ∈ summand R (fun k => stableSymmetricSubmodule R k) (n + r) :=
  Submodule.smul_mem _ _
    (coeffMulSeries_addAlphabet_of_mem_summand (fun _ => of_mem_summand _ _) r _ f)

/-- **`C_r` on the complete homogeneous symmetric functions**:
`C_r hₙ = -q^(1 - r) ∑_(i + j = n) hⱼ[q⁻¹ - 1] h_(r + j) hᵢ`. -/
theorem creationC_of_stableHsymm (q : Rˣ) (r n : ℕ) :
    creationC q r (of _ n (stableHsymm R n)) = -(↑(q ^ (1 - (r : ℤ))) : R) •
      ∑ p ∈ antidiagonal n,
        liftPsum R (fun k => (↑q⁻¹ : R) ^ (k + 1) - 1) (of _ p.2 (stableHsymm R p.2)) •
          (of _ (r + p.2) (stableHsymm R (r + p.2)) * of _ p.1 (stableHsymm R p.1)) := by
  simp only [creationC, LinearMap.smul_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    addAlphabet_of_stableHsymm, map_sum, map_smul, Polynomial.coeffMulSeries_C_mul_X_pow, seriesC]

/-- **`C_r` at `1`**: `C_r(1) = -q^(1 - r) hᵣ`. -/
@[simp]
theorem creationC_apply_one (q : Rˣ) (r : ℕ) :
    creationC q r 1 = -(↑(q ^ (1 - (r : ℤ))) : R) • of _ r (stableHsymm R r) := by
  simpa [stableHsymm_zero, of_stableSymmetricOne] using creationC_of_stableHsymm q r 0

/-- **`C_r` at `q = 1`**: the alphabet `q⁻¹ - 1` is empty, and `C_r` is multiplication by
`-hᵣ`. -/
@[simp]
theorem creationC_one_left (r : ℕ) (x : Λ) :
    creationC 1 r x = -(of _ r (stableHsymm R r) * x) := by
  simp [creationC, Polynomial.coeffMulSeries_apply, seriesC]

omit [Algebra ℚ R] in
private theorem map_seriesC {S : Type*} [CommRing S] (f : R →+* S) (m : ℕ) :
    map f (seriesC (R := R) m) = seriesC m := by
  simp [seriesC, stableSymmetricMap_stableHsymm]

/-- **`C_r` commutes with the change of coefficients**: along a ring homomorphism `f : R →+* S`,
the unit `q` is carried to its image `Units.map f q`. -/
theorem map_creationC {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (q : Rˣ) (r : ℕ)
    (x : Λ) : map f (creationC q r x) = creationC (Units.map (f : R →* S) q) r (map f x) := by
  rw [creationC, creationC, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, SymmetricFunction.map_smul, Polynomial.map_coeffMulSeries S]
  simp [map_addAlphabet, map_seriesC, ← map_inv, ← map_zpow]

/-! ### Compositions of creation operators -/

/-- **The operator `C_α = C_(α₁) ∘ ⋯ ∘ C_(α_l)`** of a composition `α = (α₁, …, α_l)`: the
rightmost operator `C_(α_l)` is applied first. -/
def creationCComposition (q : Rˣ) {n : ℕ} (α : Composition n) : Module.End R Λ :=
  (α.blocks.map (creationC q)).prod

/-- `C_α` for `α = (α₁, α₂, …)` applies `C_(α₁)` last. -/
theorem creationCComposition_apply (q : Rˣ) {n : ℕ} (α : Composition n) (x : Λ) :
    creationCComposition q α x = (α.blocks.map (creationC q)).prod x :=
  (rfl)

/-- **`C_α` for a single part**: `C_(r) = C_r`. -/
@[simp]
theorem creationCComposition_single (q : Rˣ) (r : ℕ) (h : 0 < r) :
    creationCComposition q (Composition.single r h) = creationC q r := by
  simp [creationCComposition]

/-- **`C_α` for the composition of `0`** is the identity. -/
@[simp]
theorem creationCComposition_zero (q : Rˣ) (α : Composition 0) :
    creationCComposition q α = 1 := by
  simp [creationCComposition, α.blocks_eq_nil.mpr rfl]

/-- **`C_α` for a concatenation**: `C_(α ++ β) = C_α C_β`, so `C_α` is determined by
`TauCeti.MacdonaldParkingFunctions.creationCComposition_single` and
`TauCeti.MacdonaldParkingFunctions.creationCComposition_zero`. -/
theorem creationCComposition_append (q : Rˣ) {m n : ℕ} (α : Composition m) (β : Composition n) :
    creationCComposition q (α.append β) = creationCComposition q α * creationCComposition q β := by
  simp [creationCComposition]

/-- The product `C_(α₁) ⋯ C_(α_l)` raises the degree by `α₁ + ⋯ + α_l`. -/
private theorem prod_map_creationC_mem_summand (q : Rˣ) (l : List ℕ) {m : ℕ} {x : Λ}
    (hx : x ∈ summand R (fun k => stableSymmetricSubmodule R k) m) :
    (l.map (creationC q)).prod x ∈
      summand R (fun k => stableSymmetricSubmodule R k) (m + l.sum) := by
  induction l with
  | nil => simpa using hx
  | cons r l ih =>
    obtain ⟨f, hf⟩ := mem_summand.mp ih
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, ← hf, List.sum_cons,
      show m + (r + l.sum) = m + l.sum + r by omega]
    exact creationC_of_mem_summand q r f

/-- **`C_α` raises the degree by `n`** for a composition `α` of `n`. -/
theorem creationCComposition_of_mem_summand (q : Rˣ) {n : ℕ} (α : Composition n) {m : ℕ}
    (f : stableSymmetricSubmodule R m) :
    creationCComposition q α (of _ m f) ∈
      summand R (fun k => stableSymmetricSubmodule R k) (m + n) := by
  simpa [creationCComposition_apply, α.blocks_sum] using
    prod_map_creationC_mem_summand q α.blocks (of_mem_summand m f)

/-! ### The compositions of size at most three -/

-- `h₁[q⁻¹ - 1] = q⁻¹ - 1`.
private theorem liftPsum_alphabetC_of_stableHsymm_one (q : Rˣ) :
    liftPsum R (fun k => (↑q⁻¹ : R) ^ (k + 1) - 1) (of _ 1 (stableHsymm R 1)) = ↑q⁻¹ - 1 := by
  rw [← stablePsum_one, liftPsum_apply_of_stablePsum (r := 0), zero_add, pow_one]

-- `h₂[q⁻¹ - 1] = q⁻² - q⁻¹`, from Newton's identity `2 h₂ = p₁² + p₂`.
private theorem liftPsum_alphabetC_of_stableHsymm_two (q : Rˣ) :
    liftPsum R (fun k => (↑q⁻¹ : R) ^ (k + 1) - 1) (of _ 2 (stableHsymm R 2)) =
      (↑q⁻¹ : R) ^ 2 - ↑q⁻¹ := by
  have h := congrArg (liftPsum R fun k => (↑q⁻¹ : R) ^ (k + 1) - 1)
    (two_mul_of_stableHsymm_two R)
  rw [map_mul, map_add, map_pow, map_ofNat, liftPsum_apply_of_stablePsum (r := 0),
    liftPsum_apply_of_stablePsum (r := 1)] at h
  have h2 : IsUnit (2 : R) := by
    rw [← map_ofNat (algebraMap ℚ R) 2]
    exact (IsUnit.mk0 (2 : ℚ) two_ne_zero).map _
  refine h2.mul_left_cancel ?_
  rw [h]
  ring

/-- **The composition `(1)`**: `C₁(1) = -h₁`. -/
theorem creationCComposition_single_one_apply_one (q : Rˣ) :
    creationCComposition q (Composition.single 1 one_pos) 1 = -of _ 1 (stableHsymm R 1) := by
  rw [creationCComposition_single, creationC_apply_one]
  simp

/-- `C₁ h₁ = -(h₁² + (q⁻¹ - 1) h₂)`. -/
private theorem creationC_one_of_stableHsymm_one (q : Rˣ) :
    creationC q 1 (of _ 1 (stableHsymm R 1)) = -(of _ 1 (stableHsymm R 1) *
      of _ 1 (stableHsymm R 1) + ((↑q⁻¹ : R) - 1) • of _ 2 (stableHsymm R 2)) := by
  rw [creationC_of_stableHsymm]
  simp [Finset.Nat.antidiagonal_succ, liftPsum_alphabetC_of_stableHsymm_one]

/-- **The compositions of `2`**: `C₁C₁(1) + C₂(1) = e₂`, the case `n = 2` of
`∑_α C_α(1) = (-1)ⁿ eₙ`. -/
theorem creationC_one_creationC_one_add_creationC_two (q : Rˣ) :
    creationC q 1 (creationC q 1 1) + creationC q 2 1 = of _ 2 (stableEsymm R 2) := by
  -- `e₂ = h₁² - h₂`, from `h₂ - h₁e₁ + e₂ = 0` and `e₁ = h₁`
  have he : (of _ 2 (stableEsymm R 2) : Λ) =
      of _ 1 (stableHsymm R 1) * of _ 1 (stableHsymm R 1) - of _ 2 (stableHsymm R 2) := by
    have h := sum_antidiagonal_of_stableHsymm_mul_neg_one_pow_mul_of_stableEsymm R 2
    simp only [Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero] at h
    linear_combination (norm := skip) h
    simp [← stablePsum_one_eq_stableEsymm, stablePsum_one]
    ring
  simp only [creationC_apply_one, creationC_one_of_stableHsymm_one, map_smul, he]
  simp [Algebra.smul_def]
  ring

/-- `C₁ h₂ = -(q⁻¹ h₂h₁ + (q⁻² - q⁻¹) h₃)`. -/
private theorem creationC_one_of_stableHsymm_two (q : Rˣ) :
    creationC q 1 (of _ 2 (stableHsymm R 2)) = -((↑q⁻¹ : R) • (of _ 2 (stableHsymm R 2) *
      of _ 1 (stableHsymm R 1)) + ((↑q⁻¹ : R) ^ 2 - ↑q⁻¹) • of _ 3 (stableHsymm R 3)) := by
  rw [creationC_of_stableHsymm]
  simp [Finset.Nat.antidiagonal_succ, liftPsum_alphabetC_of_stableHsymm_one,
    liftPsum_alphabetC_of_stableHsymm_two, Algebra.smul_def]
  ring

/-- `C₂ h₁ = -q⁻¹ (h₂h₁ + (q⁻¹ - 1) h₃)`. -/
private theorem creationC_two_of_stableHsymm_one (q : Rˣ) :
    creationC q 2 (of _ 1 (stableHsymm R 1)) = -((↑q⁻¹ : R) • (of _ 2 (stableHsymm R 2) *
      of _ 1 (stableHsymm R 1) + ((↑q⁻¹ : R) - 1) • of _ 3 (stableHsymm R 3))) := by
  rw [creationC_of_stableHsymm]
  simp [Finset.Nat.antidiagonal_succ, liftPsum_alphabetC_of_stableHsymm_one, Algebra.smul_def]
  ring

/-- **The composition `(1, 2)`**: `C₁C₂(1) = q⁻² h₂h₁ + (q⁻³ - q⁻²) h₃`, that is
`q⁻² s₂₁ + q⁻³ s₃` since `s₃ = h₃` and `s₂₁ = h₂h₁ - h₃`. -/
theorem creationCComposition_apply_one_of_blocks_eq_one_two (q : Rˣ) {α : Composition 3}
    (hα : α.blocks = [1, 2]) :
    creationCComposition q α 1 =
      (↑q⁻¹ : R) ^ 2 • (of _ 2 (stableHsymm R 2) * of _ 1 (stableHsymm R 1)) +
        ((↑q⁻¹ : R) ^ 3 - (↑q⁻¹ : R) ^ 2) • of _ 3 (stableHsymm R 3) := by
  simp only [creationCComposition_apply, hα, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, mul_apply_eq_comp, creationC_apply_one, map_smul,
    creationC_one_of_stableHsymm_two]
  simp [Algebra.smul_def]
  ring

/-- **The composition `(2, 1)`**: `C₂C₁(1) = q⁻¹ h₂h₁ + (q⁻² - q⁻¹) h₃`, that is
`q⁻¹ s₂₁ + q⁻² s₃`. Comparing with
`TauCeti.MacdonaldParkingFunctions.creationCComposition_apply_one_of_blocks_eq_one_two` shows
that the operators are composed in the stated order. -/
theorem creationCComposition_apply_one_of_blocks_eq_two_one (q : Rˣ) {α : Composition 3}
    (hα : α.blocks = [2, 1]) :
    creationCComposition q α 1 =
      (↑q⁻¹ : R) • (of _ 2 (stableHsymm R 2) * of _ 1 (stableHsymm R 1)) +
        ((↑q⁻¹ : R) ^ 2 - ↑q⁻¹) • of _ 3 (stableHsymm R 3) := by
  simp only [creationCComposition_apply, hα, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, mul_apply_eq_comp, creationC_apply_one, map_smul,
    creationC_two_of_stableHsymm_one]
  simp [Algebra.smul_def]
  ring

end

end TauCeti.MacdonaldParkingFunctions
