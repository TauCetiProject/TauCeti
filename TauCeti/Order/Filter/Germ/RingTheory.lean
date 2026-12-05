/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing
public import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed

import Mathlib.Data.List.Intervals
import TauCeti.RingTheory.Ideal.Operations

/-!
# Ring-theoretic properties of germs

Collects ring-theoretic structures inherited by germs along filters and ultrafilters:
* along a nontrivial filter, divisibility of constant germs agrees with divisibility in the
  base semigroup;
* the germ magma of a `PreValuationRing` along an ultrafilter is a `PreValuationRing`;
* the germ ring of an absolutely integrally closed commutative ring along any filter is
  absolutely integrally closed;
* for any commutative ring `U`, filter `l ≤ atTop` on `ℕ`, and germ `t : l.Germ U`, the germ ring
  `l.Germ U` is `(t)`-adically precomplete.

## References

* Adapted from `New.Variety.preValuationRing_hyperfilter_germ` and
  `New.Variety.surjective_shiftDiff_hyperfilter_germ` in
  `src/Lib/PadicComparison/Descent/TestCovers.lean` of
  [grh-lean](https://github.com/lsernau/grh-lean) (commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Filter Ideal

namespace Filter.Germ

/-- The constant germ of `1` equals `1`. -/
@[simp]
theorem const_one {α U : Type*} [One U] {l : Filter α} :
    (const (1 : U) : l.Germ U) = 1 :=
  -- `const` is definitionally the germ of the constant function, and `1` is pointwise.
  Germ.coe_one

/-- The constant germ of a product equals the product of the constant germs. -/
@[simp]
theorem const_mul {α U : Type*} [Mul U] {l : Filter α} (a b : U) :
    (const (a * b) : l.Germ U) = const a * const b :=
  -- `const` is definitionally the germ of the constant function, and `Mul` is pointwise.
  (Germ.coe_mul (fun _ ↦ a) (fun _ ↦ b)).symm

/-- Along a nontrivial filter `l`, divisibility of constant germs agrees with divisibility
in `U`. -/
@[simp]
theorem const_dvd_const_iff {α U : Type*} [Semigroup U] {l : Filter α} [l.NeBot] {a b : U} :
    (const a : l.Germ U) ∣ const b ↔ a ∣ b :=
  ⟨fun ⟨g, hg⟩ ↦ Germ.inductionOn g (fun f hf ↦ by
      -- `const` is definitionally the germ of the constant function.
      have h : ∀ᶠ k in l, b = a * f k := Germ.coe_eq.mp (hf.trans (Germ.coe_mul (fun _ ↦ a) f))
      obtain ⟨k, hk⟩ := h.exists
      exact ⟨f k, hk⟩) hg,
    fun ⟨c, hc⟩ ↦ ⟨const c, by rw [hc, const_mul]⟩⟩

/-- The germ magma of a `PreValuationRing` along an ultrafilter is a `PreValuationRing`. -/
instance instPreValuationRing {α U : Type*} [Mul U] [PreValuationRing U]
    {φ : Ultrafilter α} : PreValuationRing ((φ : Filter α).Germ U) :=
  ⟨fun x y ↦ Germ.inductionOn₂ x y fun a b ↦ by
    classical
    choose c hc using fun i ↦ PreValuationRing.cond (a i) (b i)
    exact ⟨(c : (φ : Filter α).Germ U),
      (φ.eventually_or.mp (Eventually.of_forall hc)).imp
        (fun h ↦ by rw [← Germ.coe_mul]; exact Germ.coe_eq.mpr h)
        (fun h ↦ by rw [← Germ.coe_mul]; exact Germ.coe_eq.mpr h)⟩⟩

/-- The germ ring of an absolutely integrally closed commutative ring along any filter is
absolutely integrally closed. -/
instance instIsAbsolutelyIntegrallyClosed {α U : Type*} [CommRing U]
    [TauCeti.IsAbsolutelyIntegrallyClosed U] {l : Filter α} :
    TauCeti.IsAbsolutelyIntegrallyClosed (l.Germ U) :=
  have : TauCeti.IsAbsolutelyIntegrallyClosed (α → U) := .pi
  .of_surjective (Germ.coeRingHom l) fun x ↦ Germ.inductionOn x fun f ↦ ⟨f, rfl⟩

/-- For any commutative ring `U`, filter `l ≤ atTop` on `ℕ`, and germ `t : l.Germ U`, the germ
ring `l.Germ U` is `(t)`-adically precomplete. -/
theorem isPrecomplete_span_singleton_of_le_atTop {U : Type*} [CommRing U] {l : Filter ℕ}
    (hl : l ≤ atTop) (t : l.Germ U) : IsPrecomplete (span {t}) (l.Germ U) :=
  Germ.inductionOn t fun t₀ ↦ ⟨fun f hf ↦ by
    classical
    let G := l.Germ U
    have hstep (n : ℕ) : ∃ c : G, (t₀ : G) ^ n * c = f (n + 1) - f n :=
      ((Ideal.mem_span_singleton_pow_smul_top_iff (t₀ : G) (f (n + 1) - f n) n).mp
        (SModEq.sub_mem.mp (hf (Nat.le_succ n)).symm)).imp fun _ ↦ Eq.symm
    choose c hc using hstep
    choose c₀ hc₀ using fun j ↦
      (Germ.inductionOn (c j) fun g ↦ ⟨g, rfl⟩ : ∃ g : ℕ → U, (g : G) = c j)
    let x : ℕ → ℕ → U := fun j k ↦ (List.Ico j k).foldr (fun i z ↦ c₀ i k + t₀ k * z) 0
    have hx (j : ℕ) : (x j : G) - (t₀ : G) * (x (j + 1) : G) = c j := by
      rw [← hc₀ j, ← Germ.coe_mul, ← Germ.coe_sub]
      exact Germ.coe_eq.mpr (hl <|
        (eventually_gt_atTop j).mono fun k hk ↦ by simp [x, List.Ico.eq_cons hk])
    refine ⟨f 0 + (x 0 : G), fun n ↦ ?_⟩
    have htel :
        ∑ j ∈ Finset.range n, (t₀ : G) ^ j * c j = (x 0 : G) - (t₀ : G) ^ n * (x n : G) := by
      have hterm (j : ℕ) :
          (t₀ : G) ^ j * c j =
            (t₀ : G) ^ j * (x j : G) - (t₀ : G) ^ (j + 1) * (x (j + 1) : G) := by
        rw [← hx j, mul_sub, pow_succ, mul_assoc]
      simpa only [hterm, pow_zero, one_mul] using
        Finset.sum_range_sub' (fun j ↦ (t₀ : G) ^ j * (x j : G)) n
    rw [SModEq.sub_mem, Ideal.mem_span_singleton_pow_smul_top_iff]
    exact ⟨-(x n : G), by rw [mul_neg, sub_add_eq_sub_sub, ← Finset.sum_range_sub f n,
      ← Finset.sum_congr rfl fun j _ ↦ hc j, htel, sub_sub_cancel_left]⟩⟩

end Filter.Germ
