/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.NumberTheory.NumberField.AdjoinPair
import TauCeti.NumberTheory.Transcendental.SchneiderLang.Extrapolation
import TauCeti.NumberTheory.Transcendental.SchneiderLang.Parameters

/-!
# The criterion of Schneider and Lang for `ℂ^d₀ × (ℂˣ)^d₁`

Let `d₀ ≤ n < d₀ + d₁`, let `x₁, …, x_{d₁} ∈ ℂⁿ` be linearly independent over `ℚ` with algebraic
coordinates, and let `y₁, …, yₙ` be a basis of `ℂⁿ` over `ℂ`. Then one of the first `d₀`
coordinates of the `yⱼ`, or one of the numbers `exp (xᵢ · yⱼ)` with `x · y = ∑_v x_v y_v`, is
transcendental (Waldschmidt, Corollary 4.2). This is the criterion from which the theorems of
Hermite–Lindemann and Gelfond–Schneider, and Baker's theorem, are derived.

The proof is Waldschmidt's direct proof of §4.6. If all these numbers are algebraic, they lie in a
number field, and the basis `y` gives a constant `B` with `‖z‖ ≤ B ‖∑ⱼ zⱼ yⱼ‖`. Then
`TauCeti.SchneiderLang.exists_forall_false_auxiliaryExponent` provides a Liouville constant `c₁`
for which no parameters satisfy the conditions of the argument, while
`TauCeti.SchneiderLang.exists_parameters` provides such parameters.

## Main results

* `TauCeti.SchneiderLang.exists_transcendental_of_linearIndependent`: the criterion of Schneider
  and Lang for `ℂ^d₀ × (ℂˣ)^d₁`.
* `TauCeti.SchneiderLang.exists_transcendental_of_span_eq_top`: the same criterion for families
  `x` and `y` indexed by arbitrary types, `x` finite, with `y` only spanning `ℂⁿ`, which is the
  form its corollaries use.

## References

* M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*, Grundlehren der
  mathematischen Wissenschaften 326, Springer, 2000, Corollary 4.2, p. 117, and §4.6.
* S. Lang, *Introduction to Transcendental Numbers*, Addison-Wesley, 1966.
-/

public section

open Finset

namespace TauCeti.SchneiderLang

/-- **The criterion of Schneider and Lang for `ℂ^d₀ × (ℂˣ)^d₁`** (Waldschmidt, Corollary 4.2). Let
`d₀ ≤ n < d₀ + d₁`, let `x₁, …, x_{d₁} ∈ ℂⁿ` have algebraic coordinates and be linearly
independent over `ℚ`, and let `y₁, …, yₙ` be linearly independent over `ℂ`. Then one of the
coordinates `y_{j,h}` with `h < d₀`, or one of the numbers `exp (xᵢ · yⱼ)`, is transcendental. -/
theorem exists_transcendental_of_linearIndependent {d₀ d₁ n : ℕ} (hd₀ : d₀ ≤ n)
    (hn : n < d₀ + d₁) (x : Fin d₁ → Fin n → ℂ) (hx : ∀ i v, IsAlgebraic ℚ (x i v))
    (hxli : LinearIndependent ℚ x) (y : Fin n → Fin n → ℂ) (hyli : LinearIndependent ℂ y) :
    (∃ (h : Fin d₀) (j : Fin n), Transcendental ℚ (y j (Fin.castLE hd₀ h))) ∨
      ∃ (i : Fin d₁) (j : Fin n), Transcendental ℚ (Complex.exp (∑ v, x i v * y j v)) := by
  by_contra hcon
  simp only [not_or, not_exists, not_transcendental_iff] at hcon
  obtain ⟨hy, hα⟩ := hcon
  -- On `ℂ⁰` there is no nonzero vector, so `x` is not linearly independent.
  rcases n.eq_zero_or_pos with rfl | hn0
  · exact hxli.ne_zero ⟨0, by omega⟩ (Subsingleton.elim _ _)
  -- The data lie in a number field `K`, embedded in `ℂ` by `φ`.
  obtain ⟨K, _, z, hz⟩ := TauCeti.exists_numberField_comp (F := ℂ)
    (x := Sum.elim (fun p : Fin d₁ × Fin n ↦ x p.1 p.2)
      (Sum.elim (fun p : Fin n × Fin d₀ ↦ y p.1 (Fin.castLE hd₀ p.2))
        (fun p : Fin d₁ × Fin n ↦ Complex.exp (∑ v, x p.1 v * y p.2 v))))
    (by rintro ((⟨i, v⟩) | (⟨j, k⟩) | (⟨i, j⟩)) <;> simp [hx, hy, hα])
  have hzK (a) : algebraMap K ℂ (z a) = Sum.elim (fun p : Fin d₁ × Fin n ↦ x p.1 p.2)
      (Sum.elim (fun p : Fin n × Fin d₀ ↦ y p.1 (Fin.castLE hd₀ p.2))
        (fun p : Fin d₁ × Fin n ↦ Complex.exp (∑ v, x p.1 v * y p.2 v))) a :=
    congrFun hz a
  let yK : Fin n → Fin n → K := fun j v ↦
    if hv : (v : ℕ) < d₀ then z (.inr (.inl (j, ⟨v, hv⟩))) else 0
  have hyK (j : Fin n) (k : Fin d₀) :
      algebraMap K ℂ (yK j (Fin.castLE hd₀ k)) = y j (Fin.castLE hd₀ k) := by
    simp only [yK, Fin.val_castLE, k.isLt, dite_true, hzK, Sum.elim_inr, Sum.elim_inl]
  -- The conditions of the argument cannot hold, and they can be met.
  -- The basis `y` controls the coordinates: `‖z‖ ≤ B ‖∑ⱼ zⱼ yⱼ‖`.
  obtain ⟨B, -, hB'⟩ := (Fintype.linearCombination ℂ y).exists_antilipschitzWith
    (LinearMap.ker_eq_bot.2 hyli.fintypeLinearCombination_injective)
  have hB (z : Fin n → ℂ) : ‖z‖ ≤ B * ‖∑ j, z j • y j‖ := by
    simpa [Fintype.linearCombination_apply] using hB'.le_mul_norm (map_zero _) z
  obtain ⟨c₁, hc₁, hfalse⟩ := exists_forall_false_auxiliaryExponent (algebraMap K ℂ) hd₀ hxli
    (xK := fun i v ↦ z (.inl (i, v))) (fun i v ↦ by simp [hzK]) hyK
    (αK := fun i j ↦ z (.inr (.inr (i, j)))) (fun i j ↦ by simp [hzK]) hB
  obtain ⟨T₀, T₁, S₀, S₁, c₂, c₃, c₄, c₇, c₈, E, U, N, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀,
    h₁₁, h₁₂, h₁₃, h₁₄, h₁₅⟩ := exists_parameters hn0 hn (by linarith : (0 : ℝ) < c₁)
      (X := ∑ i, ∑ v, ‖x i v‖) (Y := ∑ j, ‖y j‖) (B := B) (by positivity)
  exact hfalse T₀ T₁ S₀ S₁ c₂ c₃ c₄ c₇ c₈ E U N h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄
    h₁₅

/-- **The criterion of Schneider and Lang for spanning families.** Let `d₀ ≤ n < d₀ + card ι`,
let `xᵢ ∈ ℂⁿ` (`i : ι`, `ι` finite) have algebraic coordinates and be linearly independent over
`ℚ`, and let the `yⱼ ∈ ℂⁿ` (`j : κ`) span `ℂⁿ` over `ℂ`. Then one of the coordinates `y_{j,h}`
with `h < d₀`, or one of the numbers `exp (xᵢ · yⱼ)`, is transcendental. -/
theorem exists_transcendental_of_span_eq_top {d₀ n : ℕ} {ι κ : Type*} [Fintype ι]
    (hd₀ : d₀ ≤ n) (hn : n < d₀ + Fintype.card ι) (x : ι → Fin n → ℂ)
    (hx : ∀ i v, IsAlgebraic ℚ (x i v)) (hxli : LinearIndependent ℚ x) (y : κ → Fin n → ℂ)
    (hy : Submodule.span ℂ (Set.range y) = ⊤) :
    (∃ (h : Fin d₀) (j : κ), Transcendental ℚ (y j (Fin.castLE hd₀ h))) ∨
      ∃ (i : ι) (j : κ), Transcendental ℚ (Complex.exp (∑ v, x i v * y j v)) := by
  -- Extract from `y` a basis of `ℂⁿ`, indexed by `Fin n`, and index `x` by `Fin (card ι)`.
  obtain ⟨κ', a, -, hsp, hli⟩ := exists_linearIndependent' ℂ y
  let e : κ' ≃ Fin n :=
    (Module.Basis.mk hli (by rw [hsp, hy])).indexEquiv (Pi.basisFun ℂ (Fin n))
  let eι := Fintype.equivFin ι
  rcases exists_transcendental_of_linearIndependent hd₀ hn (x ∘ eι.symm) (fun i v ↦ hx _ v)
      (hxli.comp _ eι.symm.injective) (y ∘ a ∘ e.symm) (hli.comp _ e.symm.injective) with
    ⟨h, j, hj⟩ | ⟨i, j, hij⟩
  · exact .inl ⟨h, _, hj⟩
  · exact .inr ⟨_, _, hij⟩

end TauCeti.SchneiderLang
