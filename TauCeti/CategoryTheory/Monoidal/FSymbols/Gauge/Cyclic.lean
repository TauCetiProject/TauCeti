/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.GradedObject.Twisted.Cyclic
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Contragredient
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Gauge.Relabeling
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Matrix.Subsingleton

/-!
# A gauge invariant of pointed F-symbols, and F-symbols not equivalent to their contragredient

For the group fusion rules of a finite monoid `M`, each F-matrix has at most one entry,
`w(g, h, l)`. If `a ^ n = 1`, the product `∏ j < n, w(a, a ^ j, a)` does not change under a gauge,
and a relabeling `σ` moves it from `a` to `σ a`.

For `M = ℤ/n` and the cocycle of an `n`-th root of unity `ζ`, the product at `a` is `ζ ^ (a ^ 2)`.
The contragredient F-symbols are those of `ζ⁻¹`. So if `ζ` is primitive and some gauge and
relabeling carry the F-symbols to their contragredient, then `-1` is a square modulo `n`. For
`n = 3` it is not: these F-symbols are not equivalent to their contragredient.

## Main definitions

* `TauCeti.FSymbols.cyclic`: the F-symbols of `ℤ/n` given by an `n`-th root of unity.

## Main results

* `TauCeti.FusionRules.gaugeGroup.exists_units_smul_F_ofMul`: the action of a gauge on F-symbols of
  the group fusion rules.
* `TauCeti.FSymbols.prod_range_eq_of_eq_smul_reindex`: the invariant.
* `TauCeti.FSymbols.isSquare_neg_one_of_contragredient_cyclic_eq` and
  `TauCeti.FSymbols.contragredient_cyclic_three_ne`: when the F-symbols of `ζ` are equivalent to
  their contragredient.
-/

public section

open TauCeti.GradedObject

namespace TauCeti

universe u u' v

variable {M : Type u} [Monoid M] [Fintype M] [DecidableEq M] {R : Type v} [CommSemiring R]

/-- A gauge of the group fusion rules acts on the F-symbols through one unit `u g h` for each
product `g * h`. -/
theorem FusionRules.gaugeGroup.exists_units_smul_F_ofMul
    (g : (FusionRules.ofMul M).gaugeGroup R) :
    ∃ u : M → M → Rˣ, ∀ (P : FSymbols R (FusionRules.ofMul M)) (a b c d : M)
      (x : (FusionRules.ofMul M).Left a b c d) (y : (FusionRules.ofMul M).Right a b c d),
      (g • P).F a b c d x y =
        ↑(u a b * u (a * b) c * (u b c)⁻¹ * (u a (b * c))⁻¹) * P.F a b c d x y := by
  let i₀ (a b : M) : Fin ((FusionRules.ofMul M).N a b (a * b)) := ⟨0, by simp⟩
  let u (a b : M) : Rˣ := ⟨(g.val a b (a * b)).val (i₀ a b) (i₀ a b),
    (g.val a b (a * b)).inv (i₀ a b) (i₀ a b),
    Units.val_mul_inv_apply_of_subsingleton _ _,
    (mul_comm _ _).trans (Units.val_mul_inv_apply_of_subsingleton _ _)⟩
  have hu {a b c : M} (i : Fin ((FusionRules.ofMul M).N a b c)) :
      (g.val a b c).val i i = u a b ∧ (g.val a b c).inv i i = ↑(u a b)⁻¹ := by
    obtain rfl := FusionRules.mul_eq_of_ofMul i
    obtain rfl := Subsingleton.elim (i₀ a b) i
    exact ⟨rfl, rfl⟩
  refine ⟨u, fun P a b c d ⟨e, i, j⟩ ⟨f, k, l⟩ ↦ ?_⟩
  obtain rfl := FusionRules.mul_eq_of_ofMul i
  obtain rfl := FusionRules.mul_eq_of_ofMul k
  rw [smul_fSymbols_F, change_apply, Fintype.sum_subsingleton _ k, Fintype.sum_subsingleton _ l,
    Fintype.sum_subsingleton _ i, Fintype.sum_subsingleton _ j, (hu i).1, (hu j).1, (hu k).2,
    (hu l).2]
  push_cast
  ring

namespace FSymbols

variable {M' : Type u'} [Monoid M'] [Fintype M'] [DecidableEq M']

/-- **A gauge invariant of pointed F-symbols.** Let `P` and `P'` be F-symbols of the group fusion
rules of two monoids, with entries `w` and `w'`. If a relabeling `σ` and a gauge carry `P` to `P'`,
then for every `a` with `a ^ n = 1` the products `∏ j < n, w(a, a ^ j, a)` of `P` at `a` and of
`P'` at `σ a` agree. -/
theorem prod_range_eq_of_eq_smul_reindex {P : FSymbols R (FusionRules.ofMul M)}
    {P' : FSymbols R (FusionRules.ofMul M')} {w : M → M → M → R} {w' : M' → M' → M' → R}
    (hw : ∀ a b c d x y, P.F a b c d x y = w a b c)
    (hw' : ∀ a b c d x y, P'.F a b c d x y = w' a b c)
    {σ : (FusionRules.ofMul M).Equiv (FusionRules.ofMul M')}
    {g : (FusionRules.ofMul M').gaugeGroup R} (h : P' = g • P.reindex σ) {a : M} {n : ℕ}
    (ha : a ^ n = 1) :
    ∏ j ∈ Finset.range n, w' (σ a) (σ a ^ j) (σ a) =
      ∏ j ∈ Finset.range n, w a (a ^ j) a := by
  obtain ⟨u, hu⟩ := FusionRules.gaugeGroup.exists_units_smul_F_ofMul g
  have hσ (j : ℕ) : σ a ^ j = σ (a ^ j) := by
    simpa only [FusionRules.Equiv.mulEquivEquiv_symm_apply] using
      (map_pow (FusionRules.Equiv.mulEquivEquiv.symm σ) a j).symm
  -- The unit of the gauge at `j` is a quotient `t j / t (j + 1)`.
  let t (j : ℕ) : Rˣ := u (σ a) (σ a ^ j) / u (σ a ^ j) (σ a)
  have key (j : ℕ) : w' (σ a) (σ a ^ j) (σ a) = ↑(t j / t (j + 1)) * w a (a ^ j) a := by
    have hx : t j / t (j + 1) = u (σ a) (σ a ^ j) * u (σ a * σ a ^ j) (σ a) *
        (u (σ a ^ j) (σ a))⁻¹ * (u (σ a) (σ a ^ j * σ a))⁻¹ := by
      simp only [t, ← pow_succ, ← pow_succ']
      rw [div_div_div_eq, div_eq_mul_inv, mul_inv, ← mul_assoc]
    let x : (FusionRules.ofMul M).Left a (a ^ j) a (a * a ^ j * a) :=
      ⟨a * a ^ j, ⟨0, by simp⟩, ⟨0, by simp⟩⟩
    let y : (FusionRules.ofMul M).Right a (a ^ j) a (a * a ^ j * a) :=
      ⟨a ^ j * a, ⟨0, by simp⟩, ⟨0, by simp [mul_assoc]⟩⟩
    rw [hx, ← hw a (a ^ j) a _ x y, ← reindex_F_leftCongr σ P x y, hσ, ← hu, ← h, hw']
  have ht : t n = t 0 := by simp [t, hσ, ha]
  simp only [key, Finset.prod_mul_distrib]
  rw [← Units.coe_prod, Finset.prod_range_div', ht, div_self', Units.val_one, one_mul]

section Cyclic

variable {n : ℕ} [NeZero n]

/-- The F-symbols of `ℤ/n` given by an `n`-th root of unity `ζ`: for the representatives
`0 ≤ a, b, c < n`, the entry of `F^{abc}_{a+b+c}` is `ζ ^ a` if `b + c ≥ n`, and `1` otherwise. -/
def cyclic (ζ : Rˣ) (hζ : ζ ^ n = 1) :
    FSymbols R (FusionRules.ofMul (Multiplicative (ZMod n))) :=
  ofMulOfCocycle (fun a b c ↦ (TwistingCocycle.cyclic ζ hζ).ω a.toAdd b.toAdd c.toAdd)
    (fun _ _ _ _ ↦ (TwistingCocycle.cyclic ζ hζ).cocycle _ _ _ _)
    fun _ _ ↦ (TwistingCocycle.cyclic ζ hζ).ω_zero _ _

@[simp]
theorem cyclic_F (ζ : Rˣ) (hζ : ζ ^ n = 1) {a b c d : Multiplicative (ZMod n)}
    (x : (FusionRules.ofMul (Multiplicative (ZMod n))).Left a b c d)
    (y : (FusionRules.ofMul (Multiplicative (ZMod n))).Right a b c d) :
    (cyclic ζ hζ).F a b c d x y =
      ↑(ζ ^ (a.toAdd.val * ((b.toAdd.val + c.toAdd.val) / n))) := by
  rw [cyclic, ofMulOfCocycle_F, TwistingCocycle.cyclic_ω]

/-- The contragredient of the F-symbols of `ζ` are the F-symbols of `ζ⁻¹`. -/
@[simp]
theorem contragredient_cyclic (ζ : Rˣ) (hζ : ζ ^ n = 1) :
    (cyclic ζ hζ).contragredient = cyclic ζ⁻¹ (by rw [inv_pow, hζ, inv_one]) := by
  ext a b c d x y
  simp [cyclic]

/-- If a relabeling and a gauge carry the F-symbols of a primitive `n`-th root of unity to their
contragredient, then `-1` is a square modulo `n`. -/
theorem isSquare_neg_one_of_contragredient_cyclic_eq {ζ : Rˣ} (hζ : IsPrimitiveRoot ζ n)
    {σ : (FusionRules.ofMul (Multiplicative (ZMod n))).Equiv
      (FusionRules.ofMul (Multiplicative (ZMod n)))}
    {g : (FusionRules.ofMul (Multiplicative (ZMod n))).gaugeGroup R}
    (h : (cyclic ζ hζ.pow_eq_one).contragredient = g • (cyclic ζ hζ.pow_eq_one).reindex σ) :
    IsSquare (-1 : ZMod n) := by
  let a : Multiplicative (ZMod n) := .ofAdd 1
  have ha : a ^ n = 1 := by simp [a, ← ofAdd_nsmul]
  rw [contragredient_cyclic] at h
  have key := prod_range_eq_of_eq_smul_reindex (fun _ _ _ _ ↦ cyclic_F _ _)
    (fun _ _ _ _ ↦ cyclic_F _ _) h ha
  have hprod (ξ : Rˣ) (hξ : ξ ^ n = 1) (b : Multiplicative (ZMod n)) :
      ∏ j ∈ Finset.range n,
        ((ξ ^ (b.toAdd.val * (((b ^ j).toAdd.val + b.toAdd.val) / n)) : Rˣ) : R) =
          ↑(ξ ^ b.toAdd.val ^ 2) := by
    simpa only [TwistingCocycle.cyclic_ω, Units.coe_prod, toAdd_pow] using
      congrArg Units.val (TwistingCocycle.prod_range_cyclic_ω ξ hξ b.toAdd)
  rw [hprod _ (by rw [inv_pow, hζ.pow_eq_one, inv_one]), hprod _ hζ.pow_eq_one, Units.val_inj,
    inv_pow, inv_eq_iff_mul_eq_one, ← pow_add, hζ.pow_eq_one_iff_dvd,
    ← ZMod.natCast_eq_zero_iff] at key
  refine ⟨(σ a).toAdd, ?_⟩
  simp only [Nat.cast_add, Nat.cast_pow, ZMod.natCast_zmod_val, a, toAdd_ofAdd, one_pow] at key
  linear_combination -key

/-- **F-symbols that are not equivalent to their contragredient**: for a primitive cube root of
unity, no relabeling and gauge carry the F-symbols of `ℤ/3` to their contragredient. -/
theorem contragredient_cyclic_three_ne {ζ : Rˣ} (hζ : IsPrimitiveRoot ζ 3)
    (σ : (FusionRules.ofMul (Multiplicative (ZMod 3))).Equiv
      (FusionRules.ofMul (Multiplicative (ZMod 3))))
    (g : (FusionRules.ofMul (Multiplicative (ZMod 3))).gaugeGroup R) :
    (cyclic ζ hζ.pow_eq_one).contragredient ≠ g • (cyclic ζ hζ.pow_eq_one).reindex σ :=
  fun h ↦ absurd (isSquare_neg_one_of_contragredient_cyclic_eq hζ h) (by decide)

end Cyclic

end FSymbols

end TauCeti
