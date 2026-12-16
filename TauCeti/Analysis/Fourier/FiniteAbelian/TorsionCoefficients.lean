/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.FiniteAbelian.ModuleDual

/-!
# Root-of-unity coefficients of finite Fourier transforms

A finite Fourier transform of a function expressed pointwise as sums of roots of unity
has the same kind of expression when the phases have finite multiplicative order. This
holds automatically for finite additive groups. The number of terms need not increase
except by summing over the input points.
-/

public section

namespace AddChar

/-- If each input value is a sum of at most `N` roots of unity and the phases at `z` have
finite order, then the Fourier transform at `z` is a sum of at most `N * Fintype.card W`
roots of unity. No primitivity or uniform order of the input roots is required. -/
theorem exists_sum_isOfFinOrder_fourierTransform_of_isOfFinOrder {R S W : Type*}
    [CommSemiring R] [CommSemiring S] [AddCommMonoid W] [Module R W] [Fintype W]
    (ψ : AddChar R S) {f : W → S} (z : Module.Dual R W) {N : ℕ}
    (hphase : ∀ w, IsOfFinOrder (ψ (z w)))
    (h : ∀ w, ∃ n ≤ N, ∃ ξ : Fin n → S, (∀ j, IsOfFinOrder (ξ j)) ∧ ∑ j, ξ j = f w) :
    ∃ n ≤ N * Fintype.card W, ∃ ξ : Fin n → S,
      (∀ j, IsOfFinOrder (ξ j)) ∧ ∑ j, ξ j = ψ.fourierTransform f z := by
  classical
  choose n hn ξ hξ hsum using h
  let ι := Σ w : W, Fin (n w)
  let e := Fintype.equivFin ι
  let η (i : ι) := ξ i.1 i.2 * ψ (z i.1)
  refine ⟨Fintype.card ι, ?_, η ∘ e.symm, ?_, ?_⟩
  · rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _w : W, N := Finset.sum_le_sum fun w _ ↦ by simpa using hn w
      _ = _ := by simp [Nat.mul_comm]
  · intro j
    exact (hξ (e.symm j).1 (e.symm j).2).mul (hphase _)
  · simp only [Function.comp_apply]
    rw [e.symm.sum_comp, Fintype.sum_sigma, fourierTransform_apply]
    simp only [η, ← Finset.sum_mul, hsum]

/-- On a finite module with additive inverses, a pointwise sum of at most `N` roots of unity
has Fourier coefficients that are sums of at most `N * Fintype.card W` roots of unity. -/
theorem exists_sum_isOfFinOrder_fourierTransform {R S W : Type*}
    [CommSemiring R] [CommSemiring S] [AddCommGroup W] [Module R W] [Fintype W]
    (ψ : AddChar R S) {f : W → S} (z : Module.Dual R W) {N : ℕ}
    (h : ∀ w, ∃ n ≤ N, ∃ ξ : Fin n → S, (∀ j, IsOfFinOrder (ξ j)) ∧ ∑ j, ξ j = f w) :
    ∃ n ≤ N * Fintype.card W, ∃ ξ : Fin n → S,
      (∀ j, IsOfFinOrder (ξ j)) ∧ ∑ j, ξ j = ψ.fourierTransform f z := by
  refine ψ.exists_sum_isOfFinOrder_fourierTransform_of_isOfFinOrder z (fun w ↦ ?_) h
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨Fintype.card W, Fintype.card_pos, ?_⟩
  rw [← ψ.map_nsmul_eq_pow, ← map_nsmul, card_nsmul_eq_zero, map_zero, map_zero_eq_one]

end AddChar
