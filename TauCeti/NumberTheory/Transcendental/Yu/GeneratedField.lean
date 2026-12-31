/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Transcendental.Yu.Schedule

import Mathlib.Analysis.Normed.Algebra.Ultra
import TauCeti.Analysis.Normed.Ring.Basic
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.RingTheory.Adjoin.MonomialBasis

/-!
# Yu's Proposition 2.1 for the generated field

`TauCeti.Yu.rpow_neg_lt_norm_prod_zpow_sub_one_of_geometric_schedule` proves Yu's Proposition 2.1
on the geometric schedule from a family of monomials `ξ_d = δ ^ e₀ d ∏ j, β_j ^ k d j` that is a
`ℚ`-basis of the number field `E`, with exponents `k d j ≤ M` and norms `‖σ(ξ_d)‖ ≤ C`. Yu does not
assume such a family: his hypothesis (2.14) is that `E` is generated over `ℚ` by his root of unity
`α₀ = δ` and the numbers `α_j = β_j`, and he then fixes a basis of this shape (Yu 1990, (2.52)).
This file derives the basis data from (2.14):

* **The basis.** If `E = ℚ(δ, β)`, then the products of the power basis of `ℚ(δ)` with a monomial
  basis of `E` over `ℚ(δ)` are a basis of `E` over `ℚ` made of monomials `δ ^ e₀ ∏ j, β_j ^ k_j`
  with `∑ j, k_j < [E : ℚ(δ)] ≤ [E : ℚ]`
  (`TauCeti.exists_basis_eq_pow_mul_prod_pow_of_adjoin_eq_top`). So `M = [E : ℚ]`, Yu's choice.
* **The norms.** Each `σ(β_j)` has norm one, since `σ(β_j) σ(ζ) ^ r'_j` is a principal unit and
  `ζ` is a root of unity (Yu's (2.16) in the form used by Lemma 1.1). The root of unity `δ` also
  has norm one, so every basis monomial has norm one and `C = 1`.
* **The height term.** The root of unity `δ` has logarithmic height zero, so the height term of
  the arithmetic exponent reduces to `[E : ℚ] ∑ j, h(β_j)`.

## Main results

* `TauCeti.Yu.rpow_neg_lt_norm_prod_zpow_sub_one_of_adjoin_eq_top`: Yu's Proposition 2.1 on the
  geometric schedule under his hypothesis (2.14), `ℚ(α₀, α₁, …, α_n) = E`. Compared with
  `TauCeti.Yu.rpow_neg_lt_norm_prod_zpow_sub_one_of_geometric_schedule`, it does not assume the
  monomial basis, the exponent bound `M` or the norm bound `C`.

## References

* K. Yu, *Linear forms in p-adic logarithms. II*, Compositio Math. 74 (1990), 15–113, §2:
  (2.14), (2.16), Proposition 2.1 and the basis (2.52).
-/

public section

open Finset NumberField IntermediateField
open scoped Nat

namespace TauCeti.Yu

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] {K : Type*} [NormedField K]
  [NormedAlgebra ℚ_[p] K]

/-- Under Yu's (2.24) setting, every monomial `δ ^ e₀ ∏ j, β_j ^ k_j` in the root of unity `δ`
and the numbers `β_j` has norm one under `σ`: `δ` and `ζ` are roots of unity, and `σ(β_j)` has
norm one because `σ(β_j) σ(ζ) ^ r'_j` is a principal unit. -/
private theorem norm_map_pow_mul_prod_pow_eq_one {E F : Type*} [Field E] [Field F] [Algebra E F]
    (σ : F →+* K) {δ : E} (hδ : IsOfFinOrder δ) (β : Option ι → E) {ζ : F} {a G₀ e : ℕ}
    (hG₀ : 0 < G₀) (hζG : ζ ^ G₀ = algebraMap E F δ ^ a) (he : 0 < e) {r' : Option ι → ℕ}
    (hβζ : ∀ j, ‖σ (algebraMap E F (β j)) * σ ζ ^ r' j - 1‖ ≤ (p : ℝ) ^ (-(e : ℝ)⁻¹))
    (e₀ : ℕ) (k : Option ι → ℕ) :
    ‖σ (algebraMap E F (δ ^ e₀ * ∏ j, β j ^ k j))‖ = 1 := by
  obtain ⟨N, hN, hδN⟩ := hδ.exists_pow_eq_one
  have hδ' : algebraMap E F δ ^ N = 1 := by rw [← map_pow, hδN, map_one]
  have hσδ : ‖σ (algebraMap E F δ)‖ = 1 :=
    TauCeti.norm_eq_one_of_pow_eq_one (by rw [← map_pow, hδ', map_one]) hN.ne'
  have hσζ : σ ζ ^ (G₀ * N) = 1 := by
    rw [← map_pow, pow_mul, hζG, ← pow_mul, mul_comm, pow_mul, hδ', one_pow, map_one]
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  have hσβ (j) : ‖σ (algebraMap E F (β j))‖ = 1 := by
    have h := TauCeti.norm_eq_one_of_norm_one_sub_lt_one (R := K)
      (x := σ (algebraMap E F (β j)) * σ ζ ^ r' j) (by
        rw [norm_sub_rev]
        exact (hβζ j).trans_lt (Real.rpow_lt_one_of_one_lt_of_neg hp1
          (neg_lt_zero.2 (inv_pos.2 (by exact_mod_cast he)))))
    rwa [norm_mul, norm_pow, TauCeti.norm_eq_one_of_pow_eq_one hσζ
      (Nat.mul_ne_zero hG₀.ne' hN.ne'), one_pow, mul_one] at h
  simp [map_prod, norm_prod, hσδ, hσβ]

/-- **Yu's Proposition 2.1 for the generated field.** Under the hypotheses of
`TauCeti.Yu.rpow_neg_lt_norm_prod_zpow_sub_one_of_geometric_schedule`, replace the monomial basis
`ξ_d`, its exponent bound `M` and its norm bound `C` by Yu's hypothesis (2.14): the number field
`E` is generated over `ℚ` by the root of unity `δ` (Yu's `α₀`) and the `β j` (Yu's `α_j`). Let
`P = X₀ ^ (1 / (c₀ - 1))`, where

`X₀ = [E : ℚ](L₋₁ + 1)(L₀ + 1) ∏ j, (L_j + 1) Θ ^ T (e (2 + S / (L₋₁ + 1))) ^ ((L₋₁ + 1)(L₀ + 1))`
`  (1 + (n - 1) A / T) ^ T exp(∑ j, (p ^ κ S L_j + [E : ℚ]) V_j)`,

and let

`Z = [F : ℚ] log max(1, (L₋₁ + 1)! ^ (L₀ + 1) (q ^ J₀) ^ ((L₋₁ + 1)(L₀ + 1))`
`  [E : ℚ](L₋₁ + 1)(L₀ + 1) ∏ j, (L_j + 1) P (e (2 + (S + 1) / (L₋₁ + 1))) ^ ((L₋₁ + 1)(L₀ + 1))`
`  e ^ T' (1 + (n - 1) A / T') ^ T')`
`  + (S + 1 / q) p ^ κ ∑ j, L_j h(β_j) + [E : ℚ] ∑ j, h(β_j)`

with `T' = ⌊T / q⌋` and `h = Height.logHeight₁` in `F`. If

`((L₀ + 1)(L₋₁ + 1) - (1 - 1 / q)² S T)(θ + 1 / (p - 1)) log p`
`  + (q - 1)((T + 1)(log (S + 1) + (1 + 1 / (p - 1)) log p) + (T / q + J₀) log q) < -ρ Z`

and

`ρ Z + T (log ((L₋₁ + 1) Ξ (S + 1)) + log q / q) + log Ξ`
`  + (T + q ^ J₀)(S + 1)(θ + 1 / (p - 1)) log p < U log p`,

then `p ^ (-U) < ‖∏ j, σ(β_j) ^ b_j - 1‖`, that is, `ord_p Ψ < U`. -/
theorem rpow_neg_lt_norm_prod_zpow_sub_one_of_adjoin_eq_top
    [CompleteSpace K]
    {E F : Type*} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F]
    [Algebra E K] (σ : F →+* K) (hσE : ∀ z, σ (algebraMap E F z) = algebraMap E K z)
    (w : FinitePlace F) {ρ : ℝ}
    (hσ : ∀ z, w z ^ ρ ≤ ‖σ z‖) {δ : E} (hδ : IsOfFinOrder δ)
    (β : Option ι → E) (hgen : adjoin ℚ (insert δ (Set.range β)) = ⊤)
    {V : Option ι → ℝ} (hV : ∀ j, absLogHeight₁ (β j) ≤ V j)
    {ζ : F} {a G₀ G₁ q : ℕ}
    (hG₀ : 0 < G₀) (hG₁ : G₁ ∣ G₀) (hζG : ζ ^ G₀ = algebraMap E F δ ^ a)
    {e : ℕ} (he : 0 < e) {G : ℕ} (hζ : ζ ^ G = 1) (r r' : Option ι → ℕ)
    (hr : ∀ j, r j ≡ p ^ kappa p e * r' j [MOD G])
    (hβζ : ∀ j, ‖σ (algebraMap E F (β j)) * σ ζ ^ r' j - 1‖ ≤ (p : ℝ) ^ (-(e : ℝ)⁻¹))
    (hq : p.Coprime q) (hqp : q.Prime) {γ : Option ι → F} (hγ : ∀ j, ‖σ (γ j) - 1‖ < 1)
    (hγq : ∀ j, γ j ^ q = algebraMap E F (β j) ^ p ^ kappa p e * ζ ^ r j)
    {y : Option ι → F} {ε : F} (hγy : ∀ j, γ j = y j * ε ^ r j) (hG₁q : G₁.Coprime q)
    {x : Option ι → K} (hx : ∀ j, algebraMap E K (β j) = x j ^ q)
    (hy : ∀ j, σ (y j) = x j ^ p ^ kappa p e)
    {u : ℕ} {ζq : E} (hζq : IsPrimitiveRoot ζq (q ^ u)) (hu2 : q = 2 → u ≠ 1)
    {x₀ : K} {k₀ : ℕ} {d₀ : E} (hx₀ : algebraMap E K (ζq ^ k₀ * d₀ ^ q) = x₀ ^ q)
    (hdeg : Module.finrank E (adjoin E (insert x₀ (Set.range x))) =
      q ^ (Fintype.card ι + 2))
    {m : ℕ} (hε : (σ ε ^ G₁) ^ q ^ m = algebraMap E K ζq)
    {b : Option ι → ℤ} (hb : (b none : K) ≠ 0)
    (hb_le : ∀ j : ι, ‖(b (some j) : K)‖ ≤ ‖(b none : K)‖)
    (L₁ L₀ : ℕ) (L : Option ι → ℕ) {A : ℝ}
    (hA : ∀ j : ι, |(b none : ℝ)| * L (some j) + |(b (some j) : ℝ)| * L none ≤ A)
    {J₀ : ℕ} (hJ₀ : L none < q ^ J₀)
    {Ξ : ℝ} (hΞ : 1 ≤ Ξ) (hΞb : (p : ℝ) ^ (-theta p e) ≤ Ξ * ‖(b none : K)‖) (S T : ℕ)
    (hcount : ((L₁ + 1) * (L₀ + 1) : ℝ) < (1 - 1 / (q : ℝ)) * S * (T - ∑ j : ι, (L (some j) : ℝ)))
    {c₀ : ℝ} (hc₀ : 1 < c₀)
    (hdeficit : c₀ * G₀ * ((S - S / q : ℕ) : ℝ) *
      (T + (Fintype.card ι + 1)).choose (Fintype.card ι + 1) ≤
        (L₁ + 1) * (L₀ + 1) * ∏ j, ((L j + 1 - G₀ : ℕ) : ℝ))
    {Θ : ℝ} (hΘ : (Nat.lcmUpto (L₁ + 1) : ℝ) ≤ Θ) (hΘe : Real.exp 1 ≤ Θ) :
    let P := ((((Module.finrank ℚ E * ((L₁ + 1) * (L₀ + 1) * ∏ j, (L j + 1)) : ℕ) : ℝ) *
      (Θ ^ T * (Real.exp 1 * (2 + (S : ℝ) / (L₁ + 1))) ^ ((L₁ + 1) * (L₀ + 1)) *
        (1 + Fintype.card ι * A / T) ^ T)) *
      Real.exp (∑ j, ((p ^ kappa p e * S * L j + Module.finrank ℚ E : ℕ) : ℝ) * V j)) ^
        (c₀ - 1)⁻¹
    let Z : ℝ := Module.finrank ℚ F *
        Real.log (max 1 ((L₁ + 1)! ^ (L₀ + 1) * ((q : ℝ) ^ J₀) ^ ((L₁ + 1) * (L₀ + 1)) *
          ((Module.finrank ℚ E * ((L₁ + 1) * (L₀ + 1) * ∏ j, (L j + 1)) : ℕ) : ℝ) * P *
          ((Real.exp 1 * (2 + ((S : ℝ) + 1) / (L₁ + 1))) ^ ((L₁ + 1) * (L₀ + 1)) *
            (Real.exp (T / q : ℕ) * (1 + Fintype.card ι * A / (T / q : ℕ)) ^ (T / q))))) +
      (((S : ℝ) + 1 / q) * ((p ^ kappa p e : ℕ) : ℝ) * ∑ j, (L j : ℝ) *
          Height.logHeight₁ (algebraMap E F (β j)) +
        Module.finrank ℚ E * ∑ j, Height.logHeight₁ (algebraMap E F (β j)))
    ((L₀ + 1) * (L₁ + 1) * (theta p e + 1 / ((p : ℝ) - 1)) -
        (1 - 1 / (q : ℝ)) ^ 2 * (theta p e + 1 / ((p : ℝ) - 1)) * S * T) * Real.log p +
      ((q : ℝ) - 1) * ((T + 1) * (Real.log (S + 1) + (1 + 1 / ((p : ℝ) - 1)) * Real.log p) +
        (T / q + J₀) * Real.log q) <
        -(ρ * Z) →
    ∀ {U : ℝ}, ρ * Z + T * (Real.log ((L₁ + 1) * Ξ * (S + 1)) + Real.log q / q) +
        Real.log Ξ + (T + q ^ J₀) * (S + 1) * (theta p e + 1 / ((p : ℝ) - 1)) * Real.log p <
          U * Real.log p →
    (p : ℝ) ^ (-U) < ‖∏ j, σ (algebraMap E F (β j)) ^ b j - 1‖ := by
  intro P Z hfirst U hU
  obtain ⟨e₀, k, B, -, hk, hB⟩ := exists_basis_eq_pow_mul_prod_pow_of_adjoin_eq_top δ β hgen
  have hkM (d) (j) : k d j ≤ Module.finrank ℚ E := by
    have : Module.finrank ℚ⟮δ⟯ E ≤ Module.finrank ℚ E := by
      rw [← Module.finrank_mul_finrank ℚ ℚ⟮δ⟯ E]
      exact Nat.le_mul_of_pos_left _ Module.finrank_pos
    exact ((single_le_sum (fun i _ ↦ Nat.zero_le (k d i)) (mem_univ j)).trans (hk d).le).trans
      this
  -- The basis monomials stay independent in `F`.
  have hξ : LinearIndependent ℚ fun d ↦ algebraMap E F (δ ^ e₀ d * ∏ j, β j ^ k d j) := by
    have := B.linearIndependent.map' ((IsScalarTower.toAlgHom ℚ E F).toLinearMap)
      (LinearMap.ker_eq_bot.2 (algebraMap E F).injective)
    simpa [Function.comp_def, hB] using this
  have hCξ (d) : ‖σ (algebraMap E F (δ ^ e₀ d * ∏ j, β j ^ k d j))‖ ≤ 1 :=
    (norm_map_pow_mul_prod_pow_eq_one σ hδ β hG₀ hζG he hβζ _ _).le
  -- The root of unity `δ` has height zero.
  obtain ⟨N, hN, hδN⟩ := hδ.exists_pow_eq_one
  have hδ' : algebraMap E F δ ^ N = 1 := by rw [← map_pow, hδN, map_one]
  have hhδ : Height.logHeight₁ (algebraMap E F δ) = 0 := by
    have h := Height.logHeight₁_pow (algebraMap E F δ) N
    rw [hδ', Height.logHeight₁_one, eq_comm, mul_eq_zero] at h
    exact h.resolve_left (by exact_mod_cast hN.ne')
  have hZ : ∀ M₀ : ℕ, ∑ o : Option (Option ι), ((o.elim M₀ (fun _ ↦ Module.finrank ℚ E) : ℕ) : ℝ) *
      Height.logHeight₁ (o.elim (algebraMap E F δ) (algebraMap E F ∘ β)) =
        Module.finrank ℚ E * ∑ j, Height.logHeight₁ (algebraMap E F (β j)) := by
    intro M₀
    simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, Function.comp_apply, hhδ,
      mul_zero, zero_add]
    rw [mul_add, mul_sum]
  refine rpow_neg_lt_norm_prod_zpow_sub_one_of_geometric_schedule σ hσE w hσ hδ β hV e₀ k hkM
    (Fintype.card_fin _) hξ hCξ hG₀ hG₁ hζG he hζ r r' hr hβζ hq hqp hγ hγq hγy hG₁q hx hy hζq hu2
    hx₀ hdeg hε hb hb_le L₁ L₀ L hA hJ₀ hΞ hΞb S T hcount hc₀ hdeficit hΘ hΘe ?_ ?_
  · rw [Real.log_one, zero_add, hZ]
    exact hfirst
  · rw [Real.log_one, add_zero, hZ]
    exact hU

end TauCeti.Yu
