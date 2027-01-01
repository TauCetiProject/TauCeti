/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMType.Basic
public import TauCeti.NumberTheory.NumberField.Units.Log.FundamentalDomain

/-!
# The product-one torus of a CM type

Let `Φ` be a CM type of a number field `K`. The embeddings in `Φ` correspond to the infinite places
of `K`, so the logarithmic space `logSpace K` of Dirichlet's unit theorem parametrizes the torus
`{r ∈ (0, ∞)^Φ : ∏_σ r_σ = 1}`: the point `y` gives the `r` with `r_σ = exp(y_w)` for `σ` above a
place `w ≠ w₀`. A unit `u` acts on the torus by multiplying `r_σ` by `|σ(u)|²`, which is translation
of `y` by the logarithms of `u`.

## Main definitions

* `TauCeti.CMType.productOnePoint Φ y`: the point `r` of the torus with logarithmic coordinates `y`.

## Main results

* `TauCeti.CMType.prod_productOnePoint`: its coordinates have product one.
* `TauCeti.CMType.productOnePoint_logEmbedding_add`: the action of units on the torus.
* `TauCeti.CMType.exists_measurePreserving_productOnePoint_eq`: listing `Φ` as `Fin (n + 1)`
  identifies `ℝⁿ` with `logSpace K` as measure spaces, and the points of the torus with
  `exp (Fin.snoc y (-∑ⱼ yⱼ))`.
-/

public section

noncomputable section

open MeasureTheory NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem
  TauCeti.NumberField.Units

namespace TauCeti.CMType

variable {K : Type*} [Field K] [NumberField K] (Φ : CMType K)

/-- The point `r` of the torus `∏_{σ ∈ Φ} r_σ = 1` in `(0, ∞)^Φ` with logarithmic coordinates
`y ∈ logSpace K`: `r_σ = exp(y_w)` for `σ` above an infinite place `w ≠ w₀`, and the coordinate
above `w₀` is determined by the product condition. It gives the coefficients of the diagonal
Hermitian form `H_r(u, v) = ∑_σ r_σ u_σ conj v_σ` on `ℂ^Φ`. -/
def productOnePoint (y : logSpace K) (σ : Φ) : ℝ :=
  Real.exp (logSpaceExtend K y (InfinitePlace.mk σ.val))

theorem productOnePoint_apply (y : logSpace K) (σ : Φ) :
    Φ.productOnePoint y σ = Real.exp (logSpaceExtend K y (InfinitePlace.mk σ.val)) :=
  (rfl)

theorem productOnePoint_pos (y : logSpace K) (σ : Φ) : 0 < Φ.productOnePoint y σ :=
  Real.exp_pos _

@[simp]
theorem prod_productOnePoint [Fintype Φ] (y : logSpace K) : ∏ σ, Φ.productOnePoint y σ = 1 := by
  simp only [productOnePoint_apply, ← Real.exp_sum, ← Φ.equivInfinitePlace_apply]
  rw [Φ.equivInfinitePlace.sum_comp, sum_logSpaceExtend, Real.exp_zero]

/-- **The action of units on the product-one torus.** Translating the logarithmic coordinates by
the logarithmic embedding of a unit `u` multiplies the coordinate `r_σ` by `|σ(u)|²`. -/
theorem productOnePoint_logEmbedding_add (u : (𝓞 K)ˣ) (y : logSpace K) :
    Φ.productOnePoint (logEmbedding K (.ofMul u) + y) =
      fun σ : Φ ↦ ‖σ.val (u : K)‖ ^ 2 * Φ.productOnePoint y σ := by
  have := CMType.nonempty_iff_isTotallyComplex.mp ⟨Φ⟩
  funext σ
  have h0 : 0 < ‖σ.val (u : K)‖ := norm_pos_iff.2 (by simp)
  simp only [productOnePoint_apply, map_add, Pi.add_apply, logSpaceExtend_logEmbedding,
    Real.exp_add, IsTotallyComplex.mult_eq, InfinitePlace.apply]
  rw [Nat.cast_ofNat, two_mul, Real.exp_add, Real.exp_log h0, sq]

open scoped Classical in
/-- Listing `Φ` with the embedding above `w₀` last identifies `ℝⁿ` with `logSpace K`, preserving
Lebesgue measure, and the point of the torus with logarithmic coordinates `y ∈ ℝⁿ` becomes
`(exp y₁, …, exp yₙ, exp (-∑ⱼ yⱼ))`. -/
theorem exists_measurePreserving_productOnePoint_eq :
    ∃ (n : ℕ) (e : Fin (n + 1) ≃ Φ) (φ : (Fin n → ℝ) ≃ᵐ logSpace K),
      MeasurePreserving φ volume volume ∧ ∀ y, Φ.productOnePoint (φ y) ∘ e =
        fun i ↦ Real.exp (Fin.snoc (α := fun _ ↦ ℝ) y (-∑ j, y j) i) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := InfinitePlace K))
  let e₀ : Fin (n + 1) ≃ InfinitePlace K := (Fintype.equivFinOfCardEq hn).symm
  let e := (Equiv.swap (Fin.last n) (e₀.symm w₀)).trans e₀
  obtain ⟨φ, hφ, hφe⟩ := e.exists_measurePreserving_logSpaceExtend_eq_snoc (by simp [e])
  refine ⟨n, e.trans Φ.equivInfinitePlace.symm, φ, hφ, fun y ↦ funext fun i ↦ ?_⟩
  rw [Function.comp_apply, productOnePoint_apply, ← Φ.equivInfinitePlace_apply, ← hφe,
    Equiv.trans_apply, Equiv.apply_symm_apply]

end TauCeti.CMType
