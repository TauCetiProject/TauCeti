/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.WellPoisedParameters
public import TauCeti.RingTheory.Etale.JacobianOpen
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.BoundedEvaluation
import TauCeti.NumberTheory.NumberField.Discriminant.RootDiscr
import TauCeti.NumberTheory.NumberField.Discriminant.ShortRelations

/-!
# Small models of number fields

A *small model* of a number field `K` (Couveignes) is a square system `E` of integer polynomials
in variables indexed by a finite type `σ`, of total degree at most `d` and with all coefficients
of absolute value at most `H`, together with a tuple `κ : σ → 𝓞 K` of algebraic integers at which
every `E i` vanishes, which generates `K` as a `ℚ`-algebra, and at which the Jacobian determinant
of `E` does not vanish. Evaluation at `κ` then induces a surjective `ℚ`-algebra map from the
Jacobian-open algebra `ℚ[X] ⧸ (E i)` localized away from the Jacobian of `E`
(`TauCeti.JacobianOpenAlgebra`) onto `K`. That algebra is étale over `ℚ`, hence a finite product of
number fields, so `K` is one of its field factors: `K` is determined, up to isomorphism, by the
bounded system `E` and a choice of factor. Counting bounded systems is how Couveignes bounds the
number of number fields of given degree and bounded discriminant.

`TauCeti.NumberField.HasBoundedModel K σ d H` records such a model together with its actual
compatible surjection from the Jacobian-open algebra (`TauCeti.NumberField.hasBoundedModel_def`).
The existence of that surjection is implied by the other conditions: it can be built as
`TauCeti.JacobianOpenAlgebra.lift` (`TauCeti.NumberField.hasBoundedModel_iff`), and it is unique by
`TauCeti.JacobianOpenAlgebra.eq_lift_iff`. The predicate is monotone in `d` and `H`
(`TauCeti.NumberField.HasBoundedModel.mono`) and invariant under `ℚ`-algebra isomorphisms
(`TauCeti.NumberField.hasBoundedModel_congr`). The field `ℚ` itself has the model `E i = X i` at
`κ = 0` (`TauCeti.NumberField.hasBoundedModel_rat`).

If `κ` is a tuple of algebraic integers of house at most `C ≥ 1` whose conjugate points are well
poised in degree `d` (values and first partial derivatives can be prescribed there by complex
polynomials of total degree at most `d`), then `κ` and the short integer equations with nonzero
Jacobian of `TauCeti.NumberField.exists_aeval_eq_zero_aeval_jacobian_ne_zero_abs_coeff_le` form a
small model with coefficients at most `√M * C ^ d`, where `M = (d + |σ| choose |σ|)`
(`TauCeti.NumberField.hasBoundedModel_of_wellPoised`).

Couveignes's explicit coefficient bound for a field of degree `n` and root discriminant `δ`, in `r`
variables and degree `d`, is
`B(n, r, d, δ) = ℓ ^ (ℓ / (2n)) * √M * (n ^ 2 * d * (r + 1)) ^ d * δ ^ (2d)` with
`ℓ = M - n` (`TauCeti.NumberField.explicitCoefficientBound`). It comes from houses at most
`n ^ 2 * (r + 1) * d * δ ^ 2`, and it is at least `√M` times the `d`-th power of that house bound
(`TauCeti.NumberField.sqrt_mul_pow_le_explicitCoefficientBound`); the factor `ℓ ^ (ℓ / (2n)) ≥ 1`
is the price of measuring relations with the Euclidean norm instead of the sup norm. Tuples with
such houses and well-poised conjugates exist as soon as a maximal minor of the universal first-jet
matrix is nonzero
(`TauCeti.NumberField.exists_bounded_firstJet_parameters_of_selectedMinor_ne_zero`), so such a
minor gives a small model of `K` within the explicit bound
(`TauCeti.NumberField.hasBoundedModel_explicitCoefficientBound_of_selectedMinor_ne_zero`).

## Main declarations

* `TauCeti.NumberField.HasBoundedModel`: `K` has a small model with `σ`-indexed variables, of
  degree at most `d` and coefficients at most `H`.
* `TauCeti.NumberField.hasBoundedModel_iff`: the existence of the compatible surjection from the
  Jacobian-open algebra is implied by the other conditions.
* `TauCeti.NumberField.hasBoundedModel_of_wellPoised`: a tuple of algebraic integers with bounded
  houses and well-poised conjugates gives a small model with coefficients at most `√M * C ^ d`.
* `TauCeti.NumberField.explicitCoefficientBound`: Couveignes's explicit coefficient bound.
* `TauCeti.NumberField.hasBoundedModel_explicitCoefficientBound_of_selectedMinor_ne_zero`: a
  nonzero maximal minor of the universal first-jet matrix at `[K : ℚ]` points gives a small model of
  `K` within the explicit coefficient bound.

## References

* J.-M. Couveignes, *Enumerating number fields*, Ann. of Math. 192 (2020), 487–497, §3,
  Proposition 2, p. 495.
-/

public section

open Module MvPolynomial NumberField

namespace TauCeti.NumberField

section HasBoundedModel

variable (K : Type*) [Field K] [NumberField K] (σ : Type*) [Fintype σ] [DecidableEq σ]

/-- A number field `K` has a *small model* with variables indexed by `σ`, of degree at most `d`
and coefficients at most `H` (Couveignes): there are a tuple `κ : σ → 𝓞 K` of algebraic integers
and a square system `E` of integer polynomials in the variables `σ`, each of total degree at most
`d` and with all coefficients of absolute value at most `H`, such that every `E i` vanishes at
`κ`, evaluation of rational polynomials at `κ` is onto `K`, the Jacobian determinant of `E` does
not vanish at `κ`, and evaluation at `κ` induces a surjective `ℚ`-algebra map from the
Jacobian-open algebra of `E` (over `ℚ`) onto `K`. That algebra is étale over `ℚ`, so `K` is one of
its field factors. The existence of the surjection is implied by the other conditions
(`hasBoundedModel_iff`). -/
def HasBoundedModel (d : ℕ) (H : ℝ) : Prop :=
  ∃ (κ : σ → 𝓞 K) (E : σ → MvPolynomial σ ℤ),
    (∀ i, (E i).totalDegree ≤ d) ∧ (∀ i s, |((E i).coeff s : ℝ)| ≤ H) ∧
    (∀ i, aeval (fun j ↦ (κ j : K)) (E i) = 0) ∧
    Function.Surjective (aeval (fun j ↦ (κ j : K)) : MvPolynomial σ ℚ →ₐ[ℚ] K) ∧
    aeval (fun j ↦ (κ j : K)) (jacobian E) ≠ 0 ∧
    ∃ φ : JacobianOpenAlgebra (fun i ↦ (E i).map (Int.castRingHom ℚ)) →ₐ[ℚ] K,
      Function.Surjective φ ∧
        φ.comp (JacobianOpenAlgebra.ofMvPolynomial _) = aeval fun j ↦ (κ j : K)

variable {K σ}

/-- Unfolding `HasBoundedModel`, including the compatible surjection from the Jacobian-open
algebra. -/
theorem hasBoundedModel_def {d : ℕ} {H : ℝ} :
    HasBoundedModel K σ d H ↔
      ∃ (κ : σ → 𝓞 K) (E : σ → MvPolynomial σ ℤ),
        (∀ i, (E i).totalDegree ≤ d) ∧ (∀ i s, |((E i).coeff s : ℝ)| ≤ H) ∧
        (∀ i, aeval (fun j ↦ (κ j : K)) (E i) = 0) ∧
        Function.Surjective (aeval (fun j ↦ (κ j : K)) : MvPolynomial σ ℚ →ₐ[ℚ] K) ∧
        aeval (fun j ↦ (κ j : K)) (jacobian E) ≠ 0 ∧
        ∃ φ : JacobianOpenAlgebra (fun i ↦ (E i).map (Int.castRingHom ℚ)) →ₐ[ℚ] K,
          Function.Surjective φ ∧
            φ.comp (JacobianOpenAlgebra.ofMvPolynomial _) = aeval fun j ↦ (κ j : K) :=
  Iff.rfl

/-- The compatible surjection from the Jacobian-open algebra in `HasBoundedModel` can be dropped:
its existence is implied by the remaining conditions, since `TauCeti.JacobianOpenAlgebra.lift` at
`κ` is one (unique by `TauCeti.JacobianOpenAlgebra.eq_lift_iff`). -/
theorem hasBoundedModel_iff {d : ℕ} {H : ℝ} :
    HasBoundedModel K σ d H ↔
      ∃ (κ : σ → 𝓞 K) (E : σ → MvPolynomial σ ℤ),
        (∀ i, (E i).totalDegree ≤ d) ∧ (∀ i s, |((E i).coeff s : ℝ)| ≤ H) ∧
        (∀ i, aeval (fun j ↦ (κ j : K)) (E i) = 0) ∧
        Function.Surjective (aeval (fun j ↦ (κ j : K)) : MvPolynomial σ ℚ →ₐ[ℚ] K) ∧
        aeval (fun j ↦ (κ j : K)) (jacobian E) ≠ 0 := by
  refine ⟨fun ⟨κ, E, hdeg, hcoeff, hzero, hsurj, hJ, _⟩ ↦ ⟨κ, E, hdeg, hcoeff, hzero, hsurj, hJ⟩,
    fun ⟨κ, E, hdeg, hcoeff, hzero, hsurj, hJ⟩ ↦ ⟨κ, E, hdeg, hcoeff, hzero, hsurj, hJ, ?_⟩⟩
  have hx (i : σ) : aeval (fun j ↦ (κ j : K)) ((E i).map (Int.castRingHom ℚ)) = 0 := by
    rw [← algebraMap_int_eq, aeval_map_algebraMap, hzero]
  have hu :
      IsUnit (aeval (fun j ↦ (κ j : K)) (jacobian fun i ↦ (E i).map (Int.castRingHom ℚ))) := by
    rw [← map_jacobian, ← algebraMap_int_eq, aeval_map_algebraMap]
    exact hJ.isUnit
  exact ⟨JacobianOpenAlgebra.lift _ hx hu, JacobianOpenAlgebra.lift_surjective _ hx hu hsurj,
    JacobianOpenAlgebra.lift_comp_ofMvPolynomial _ hx hu⟩

/-- A small model stays a small model for larger degree and coefficient bounds. -/
theorem HasBoundedModel.mono {d d' : ℕ} {H H' : ℝ} (h : HasBoundedModel K σ d H) (hd : d ≤ d')
    (hH : H ≤ H') : HasBoundedModel K σ d' H' := by
  obtain ⟨κ, E, hdeg, hcoeff, hzero, hsurj, hJ, hφ⟩ := h
  exact ⟨κ, E, fun i ↦ (hdeg i).trans hd, fun i s ↦ (hcoeff i s).trans hH, hzero, hsurj, hJ, hφ⟩

/-- Transport of a small model along a `ℚ`-algebra isomorphism. -/
private theorem HasBoundedModel.of_algEquiv {L : Type*} [Field L] [NumberField L]
    {d : ℕ} {H : ℝ} (h : HasBoundedModel K σ d H) (e : K ≃ₐ[ℚ] L) : HasBoundedModel L σ d H := by
  rw [hasBoundedModel_iff] at h ⊢
  obtain ⟨κ, E, hdeg, hcoeff, hzero, hsurj, hJ⟩ := h
  -- Transport the tuple along `e`; evaluation at it is evaluation at `κ` followed by `e`.
  have hκ : (fun j ↦ (RingOfIntegers.mapRingEquiv e.toRingEquiv (κ j) : L)) =
      fun j ↦ e (κ j : K) := by
    funext j
    simp [RingOfIntegers.mapRingEquiv_apply]
  have heval (f : MvPolynomial σ ℤ) :
      aeval (fun j ↦ e (κ j : K)) f = e (aeval (fun j ↦ (κ j : K)) f) := by
    simpa using (comp_aeval_apply (f := fun j ↦ (κ j : K))
      ((e : K →ₐ[ℚ] L).restrictScalars ℤ) f).symm
  refine ⟨fun j ↦ RingOfIntegers.mapRingEquiv e.toRingEquiv (κ j), E, hdeg, hcoeff, ?_, ?_, ?_⟩
  · intro i
    rw [hκ, heval, hzero, map_zero]
  · intro y
    obtain ⟨f, hf⟩ := hsurj (e.symm y)
    refine ⟨f, ?_⟩
    rw [hκ]
    simpa [hf] using (comp_aeval_apply (f := fun j ↦ (κ j : K)) (e : K →ₐ[ℚ] L) f).symm
  · rwa [hκ, heval, map_ne_zero_iff _ e.injective]

/-- Isomorphic number fields have the same small models. -/
theorem hasBoundedModel_congr {L : Type*} [Field L] [NumberField L] (e : K ≃ₐ[ℚ] L) {d : ℕ}
    {H : ℝ} : HasBoundedModel K σ d H ↔ HasBoundedModel L σ d H :=
  ⟨fun h ↦ h.of_algEquiv e, fun h ↦ h.of_algEquiv e.symm⟩

/-- The field `ℚ` has the small model `E i = X i` at `κ = 0`, in any number of variables, of every
positive degree and with coefficients at most `1`. -/
theorem hasBoundedModel_rat (σ : Type*) [Fintype σ] [DecidableEq σ] {d : ℕ} (hd : 1 ≤ d) :
    HasBoundedModel ℚ σ d 1 := by
  rw [hasBoundedModel_iff]
  refine ⟨0, X, fun i ↦ (totalDegree_X i).trans_le hd, fun i s ↦ ?_, fun i ↦ by simp,
    fun x ↦ ⟨C x, by simp⟩, ?_⟩
  · rw [coeff_X]
    split_ifs <;> simp
  · have h : (Matrix.of fun i j ↦ pderiv j (X i : MvPolynomial σ ℤ)) = 1 := by
      ext i j
      simp [pderiv_X, Matrix.one_apply, Pi.single_apply]
    rw [jacobian_eq_det, h, Matrix.det_one, map_one]
    exact one_ne_zero

end HasBoundedModel

variable {K : Type*} [Field K] [NumberField K] {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- **Small models from well-poised tuples** (Couveignes). Let `κ` be a tuple of algebraic
integers of house at most `C ≥ 1`, indexed by a finite type `σ`, whose conjugate points
`(τ (κ j))_j`, `τ : K →+* ℂ`, are well poised in degree `d`. Then `K` has a small model in the
variables `σ`, of degree at most `d` and with coefficients at most `√M * C ^ d`, where
`M = (d + |σ| choose |σ|)`. -/
theorem hasBoundedModel_of_wellPoised {κ : σ → 𝓞 K} {d : ℕ} {C : ℝ} (hC : 1 ≤ C)
    (hκ : ∀ j, house (κ j : K) ≤ C) (h : WellPoised (fun (τ : K →+* ℂ) j ↦ τ (κ j : K)) d) :
    HasBoundedModel K σ d (√((d + Fintype.card σ).choose (Fintype.card σ)) * C ^ d) := by
  obtain ⟨E, hdeg, hzero, hcoeff, hJ⟩ :=
    exists_aeval_eq_zero_aeval_jacobian_ne_zero_abs_coeff_le hC hκ h
  exact hasBoundedModel_iff.2 ⟨κ, E, hdeg, hcoeff, hzero,
    aeval_surjective_of_firstJetValueMap_surjective h.firstJetValueMap_surjective, hJ⟩

/-- **Couveignes's explicit coefficient bound** for a number field of degree `n` and root
discriminant `δ`, with `r` variables and degree `d`:
`ℓ ^ (ℓ / (2n)) * √M * (n ^ 2 * d * (r + 1)) ^ d * δ ^ (2d)`, where `M = (d + r choose r)` is the
number of monomials of total degree at most `d` in `r` variables and `ℓ = M - n`. The exponent
`ℓ / (2n)` is a real number; for `n = 0` it is `0`. -/
noncomputable def explicitCoefficientBound (n r d : ℕ) (δ : ℝ) : ℝ :=
  (((d + r).choose r - n : ℕ) : ℝ) ^ ((((d + r).choose r - n : ℕ) : ℝ) / (2 * n)) *
    √((d + r).choose r) * ((n : ℝ) ^ 2 * d * (r + 1)) ^ d * δ ^ (2 * d)

/-- The value of Couveignes's explicit coefficient bound. -/
theorem explicitCoefficientBound_def (n r d : ℕ) (δ : ℝ) :
    explicitCoefficientBound n r d δ =
      (((d + r).choose r - n : ℕ) : ℝ) ^ ((((d + r).choose r - n : ℕ) : ℝ) / (2 * n)) *
        √((d + r).choose r) * ((n : ℝ) ^ 2 * d * (r + 1)) ^ d * δ ^ (2 * d) :=
  (rfl)

/-- Couveignes's explicit coefficient bound is at least `√M` times the `d`-th power of the house
bound `n ^ 2 * (r + 1) * d * δ ^ 2`, where `M = (d + r choose r)`: the remaining factor
`ℓ ^ (ℓ / (2n))` is at least `1`. -/
theorem sqrt_mul_pow_le_explicitCoefficientBound (n r d : ℕ) (δ : ℝ) :
    √((d + r).choose r) * ((n : ℝ) ^ 2 * (r + 1) * d * δ ^ 2) ^ d ≤
      explicitCoefficientBound n r d δ := by
  rw [explicitCoefficientBound_def]
  generalize (d + r).choose r - n = ℓ
  have hℓ : 1 ≤ (ℓ : ℝ) ^ ((ℓ : ℝ) / (2 * n)) := by
    rcases Nat.eq_zero_or_pos ℓ with h | h
    · simp [h]
    · exact Real.one_le_rpow (by exact_mod_cast h) (by positivity)
  calc √((d + r).choose r) * ((n : ℝ) ^ 2 * (r + 1) * d * δ ^ 2) ^ d
      ≤ (ℓ : ℝ) ^ ((ℓ : ℝ) / (2 * n)) *
          (√((d + r).choose r) * ((n : ℝ) ^ 2 * (r + 1) * d * δ ^ 2) ^ d) :=
        le_mul_of_one_le_left (by positivity) hℓ
    _ = _ := by
        rw [pow_mul]
        simp only [mul_pow]
        ring

/-- Couveignes's explicit coefficient bound is positive in positive degree and for positive root
discriminant. -/
theorem explicitCoefficientBound_pos {n : ℕ} (hn : 0 < n) (r d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    0 < explicitCoefficientBound n r d δ := by
  have hM : (0 : ℝ) < (d + r).choose r := by exact_mod_cast Nat.choose_pos (by omega)
  refine lt_of_lt_of_le ?_ (sqrt_mul_pow_le_explicitCoefficientBound n r d δ)
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    exact mul_pos (Real.sqrt_pos.2 hM) (pow_pos (mul_pos (mul_pos (mul_pos (pow_pos hn' 2)
      (by positivity)) hd') (pow_pos hδ 2)) d)

/-- **Explicit small models from a nonzero first-jet minor** (Couveignes, Proposition 2). If some
maximal minor of the universal first-jet matrix in degree `d` at `[K : ℚ]` points of `ℂ^σ` is
nonzero, then `K` has a small model in the variables `σ`, of degree at most `d` and with
coefficients at most `explicitCoefficientBound [K : ℚ] |σ| d (rootDiscr K)`. -/
theorem hasBoundedModel_explicitCoefficientBound_of_selectedMinor_ne_zero
    [DecidableEq (K →+* ℂ)] {d : ℕ}
    {cols : (K →+* ℂ) × Option σ → {s : σ →₀ ℕ // s.degree ≤ d}}
    (hΔ : selectedMinor ℂ d cols ≠ 0) :
    HasBoundedModel K σ d
      (explicitCoefficientBound (finrank ℚ K) (Fintype.card σ) d (rootDiscr K)) := by
  obtain ⟨α, u, -, -, -, hhouse, -, hwp⟩ :=
    exists_bounded_firstJet_parameters_of_selectedMinor_ne_zero hΔ
  set C := (finrank ℚ K : ℝ) ^ 2 * (Fintype.card σ + 1) * d * rootDiscr K ^ 2 with hCdef
  -- The house bound `C` is at least `1` in positive degree; in degree `0` only `C ^ 0 = 1` is
  -- used, so `max 1 C` serves in every degree.
  have hpow : max 1 C ^ d = C ^ d := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · have hn : (1 : ℝ) ≤ finrank ℚ K := by exact_mod_cast (finrank_pos : 0 < finrank ℚ K)
      have hσ : (1 : ℝ) ≤ Fintype.card σ + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
      have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have hC : 1 ≤ C := by
        rw [hCdef]
        exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hn) hσ) hd')
          (one_le_pow₀ (one_le_rootDiscr K))
      rw [max_eq_right hC]
  refine (hasBoundedModel_of_wellPoised (le_max_left 1 C)
    (fun j ↦ (hhouse j).trans (le_max_right 1 C)) hwp).mono le_rfl ?_
  rw [hpow, hCdef]
  exact sqrt_mul_pow_le_explicitCoefficientBound (finrank ℚ K) (Fintype.card σ) d (rootDiscr K)

end TauCeti.NumberField
