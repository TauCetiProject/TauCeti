/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.ParameterFamily
public import TauCeti.RingTheory.MvPolynomial.JetInterpolation.UniversalMinor
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.Algebra.MvPolynomial.Funext
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.ShortBasis

/-!
# Bounded integral parameters for first-jet interpolation

A nonzero universal first-jet minor remains nonzero after substitution by a surjective
`TauCeti.NumberField.conjugateConfiguration`. Its degree does not increase under this linear
substitution, so it remains nonzero at some bounded integer parameter matrix.

`TauCeti.NumberField.exists_bounded_firstJet_parameters_of_selectedMinor_ne_zero` combines this
specialization with a short integral rational basis to bound the houses of a tuple whose
conjugates are distinct and well poised.

## References

* J.-M. Couveignes, *Enumerating number fields*, Ann. of Math. 192 (2020), 487–497, §3,
  pp. 491–492.
-/

public section

open Module MvPolynomial NumberField

namespace TauCeti.NumberField

variable {K : Type*} [Field K] [NumberField K] [DecidableEq (K →+* ℂ)]
  {ι σ : Type*} [Fintype σ] [DecidableEq σ]
  {d : ℕ} {cols : (K →+* ℂ) × Option σ → {s : σ →₀ ℕ // s.degree ≤ d}}

/-- If the complex configuration map of a family of algebraic integers is surjective and a
universal first-jet minor is nonzero, there is a tuple with distinct, well-poised conjugates
whose natural parameters are at most `[K : ℚ] * (|σ| + 1) * d` (Couveignes, §3). -/
theorem exists_bounded_parameterTuple_wellPoised_of_selectedMinor_ne_zero [Fintype ι]
    (α : ι → 𝓞 K)
    (hsurj : Function.Surjective (conjugateConfiguration (σ := σ) (fun i ↦ (α i : K))))
    (hΔ : selectedMinor ℂ d cols ≠ 0) :
    ∃ u : Matrix ι σ ℕ,
      (∀ i j, u i j ≤ finrank ℚ K * (Fintype.card σ + 1) * d) ∧
      Function.Injective (fun (τ : K →+* ℂ) j ↦ τ (parameterTuple α (u.map Nat.cast) j : K)) ∧
      WellPoised (fun (τ : K →+* ℂ) j ↦ τ (parameterTuple α (u.map Nat.cast) j : K)) d := by
  classical
  let θ (z : (K →+* ℂ) × σ) : MvPolynomial (ι × σ) ℂ :=
    ∑ i, X (i, z.2) * C (z.1 (α i : K))
  let p := aeval θ (selectedMinor ℂ d cols)
  have heval (v : Matrix ι σ ℂ) :
      eval (fun z : ι × σ ↦ v z.1 z.2) p =
        eval (fun z : (K →+* ℂ) × σ ↦ conjugateConfiguration (fun i ↦ (α i : K)) v z.1 z.2)
          (selectedMinor ℂ d cols) := by
    simpa only [p, aeval_eq_eval, θ, map_sum, map_mul, eval_X, eval_C,
      conjugateConfiguration_apply, Function.comp_apply] using
      comp_aeval_apply (aeval (fun z : ι × σ ↦ v z.1 z.2)) (f := θ) (selectedMinor ℂ d cols)
  have hp : p ≠ 0 := by
    obtain ⟨w, hw⟩ := exists_eval_ne_zero hΔ
    obtain ⟨v, hv⟩ := hsurj (fun τ j ↦ w (τ, j))
    exact fun hp ↦ hw (by simpa only [hv, hp, map_zero, Prod.eta] using (heval v).symm)
  have hθ (z) : (θ z).totalDegree ≤ 1 := by
    refine totalDegree_finsetSum_le fun i _ ↦ (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X, totalDegree_C, Nat.add_zero]
  have hdegree : p.totalDegree ≤ finrank ℚ K * (Fintype.card σ + 1) * d := by
    have h := totalDegree_aeval_le (selectedMinor ℂ d cols) (fun z _ ↦ hθ z)
    rw [Nat.mul_one] at h
    exact h.trans (by simpa only [Embeddings.card] using totalDegree_selectedMinor_le d cols)
  obtain ⟨u, hu, _, hinj, hwp⟩ :=
    exists_bounded_wellPoised_of_aeval_selectedMinor_ne_zero (RingHom.id ℂ) Function.injective_id
      (θ := θ) (B := fun _ ↦ finrank ℚ K * (Fintype.card σ + 1) * d) hp
      (fun z ↦ (degreeOf_le_totalDegree p z).trans hdegree)
  let U : Matrix ι σ ℕ := Matrix.of fun i j ↦ u (i, j)
  have hcast : (U.map (Nat.cast : ℕ → ℤ)).map (Int.cast : ℤ → ℂ) =
      Matrix.of (fun i j ↦ (u (i, j) : ℂ)) := by
    ext i j; simp only [U, Matrix.map_apply, Matrix.of_apply, Int.cast_natCast]
  have hQ : (fun τ j ↦ eval (fun s ↦ (u s : ℂ)) (θ (τ, j))) =
      fun (τ : K →+* ℂ) j ↦ τ (parameterTuple α (U.map Nat.cast) j : K) := by
    funext τ j
    rw [← conjugateConfiguration_intCast, hcast, conjugateConfiguration_apply]
    simp only [θ, map_sum, map_mul, eval_X, eval_C, Matrix.of_apply]
  refine ⟨U, fun i j ↦ hu (i, j), ?_⟩
  simpa only [RingHom.id_apply, hQ] using And.intro hinj hwp

/-- If the universal first-jet matrix has a nonzero maximal minor, there is a short integral
rational basis `α` and a bounded natural parameter matrix `u` for which the conjugates of
`parameterTuple α (u.map Nat.cast)` are distinct and well poised. The tuple has houses at most
`[K : ℚ]^2 * (|σ| + 1) * d * rootDiscr K ^ 2` (Couveignes, §3). -/
theorem exists_bounded_firstJet_parameters_of_selectedMinor_ne_zero
    (hΔ : selectedMinor ℂ d cols ≠ 0) :
    ∃ (α : Fin (finrank ℚ K) → 𝓞 K) (u : Matrix (Fin (finrank ℚ K)) σ ℕ),
      LinearIndependent ℚ (fun i ↦ (α i : K)) ∧
      (∀ i, house (α i : K) ≤ rootDiscr K ^ 2) ∧
      (∀ i j, u i j ≤ finrank ℚ K * (Fintype.card σ + 1) * d) ∧
      (∀ j, house (parameterTuple α (u.map Nat.cast) j : K) ≤
        (finrank ℚ K : ℝ) ^ 2 * (Fintype.card σ + 1) * d * rootDiscr K ^ 2) ∧
      Function.Injective (fun (τ : K →+* ℂ) j ↦ τ (parameterTuple α (u.map Nat.cast) j : K)) ∧
      WellPoised (fun (τ : K →+* ℂ) j ↦ τ (parameterTuple α (u.map Nat.cast) j : K)) d := by
  obtain ⟨b, hb, hhouse⟩ := exists_basis_isIntegral_house_le_rootDiscr_sq K
  let α (i : Fin (finrank ℚ K)) : 𝓞 K := ⟨b i, hb i⟩
  have hα : (fun i ↦ (α i : K)) = b := by
    funext i
    exact RingOfIntegers.coe_mk (hb i)
  have hsurj : Function.Surjective (conjugateConfiguration (σ := σ) (fun i ↦ (α i : K))) := by
    intro w
    obtain ⟨v, hv⟩ := (conjugateConfigurationEquiv (σ := σ) b).surjective w
    exact ⟨v, by rwa [hα, ← conjugateConfigurationEquiv_apply]⟩
  obtain ⟨u, hu, hinj, hwp⟩ :=
    exists_bounded_parameterTuple_wellPoised_of_selectedMinor_ne_zero α hsurj hΔ
  refine ⟨α, u, hα.symm ▸ b.linearIndependent, hhouse, hu, fun j ↦ ?_, hinj, hwp⟩
  have hu' (i) : |((u.map (Nat.cast : ℕ → ℤ)) i j : ℝ)| ≤
      (finrank ℚ K : ℝ) * (Fintype.card σ + 1) * d := by
    have hnonneg : (0 : ℝ) ≤ u i j := Nat.cast_nonneg _
    simpa only [Matrix.map_apply, Int.cast_natCast, abs_of_nonneg hnonneg,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one] using (Nat.cast_le (α := ℝ)).mpr (hu i j)
  have h := house_parameterTuple_le_mul α hu' hhouse
  simpa only [Fintype.card_fin, pow_two, mul_assoc] using h

end TauCeti.NumberField
