/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.Gauge.Basic
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Transport
import TauCeti.LinearAlgebra.Matrix.Subsingleton

/-!
# Gauges of pointed F-symbols

For the group fusion rules of a finite set `M` with a unital multiplication, every fusion space has
dimension at most one, so a gauge is given by one unit `u g h` for each product `g * h`. It
multiplies the only entry of the F-matrix of `g, h, l` by
`u(g, h) * u(g * h, l) * u(h, l)⁻¹ * u(g, h * l)⁻¹`.

Let `M` be a finite monoid, and `w(g, h, l)` these entries. If `a ^ n = 1`, the product
`∏ j < n, w(a, a ^ j, a)` does not change under a gauge, and a relabeling `σ` moves it
from `a` to `σ a`.

## Main results

* `TauCeti.FusionRules.gaugeGroup.exists_units_change_ofMul` and
  `TauCeti.FusionRules.gaugeGroup.exists_units_smul_F_ofMul`: the action of a gauge on matrices in
  fusion coordinates and on F-symbols.
* `TauCeti.FSymbols.prod_range_eq_of_eq_smul_reindex`: the invariant.
-/

public section

namespace TauCeti

universe u u' v

variable {R : Type v} [CommSemiring R]

namespace FusionRules.gaugeGroup

variable {M : Type u} [Fintype M] [DecidableEq M]

/-- A gauge of the group fusion rules acts on matrices in fusion coordinates through one unit
`u g h` for each product `g * h`. The multiplication need not be associative. -/
theorem exists_units_change_ofMul [MulOneClass M] (g : (FusionRules.ofMul M).gaugeGroup R) :
    ∃ u : M → M → Rˣ, ∀ (F : ∀ a b c d, Matrix ((FusionRules.ofMul M).Left a b c d)
      ((FusionRules.ofMul M).Right a b c d) R) (a b c d : M)
      (x : (FusionRules.ofMul M).Left a b c d) (y : (FusionRules.ofMul M).Right a b c d),
      change g F a b c d x y =
        ↑(u a b * u (a * b) c * (u b c)⁻¹ * (u a (b * c))⁻¹) * F a b c d x y := by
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
  refine ⟨u, fun F a b c d ⟨e, i, j⟩ ⟨f, k, l⟩ ↦ ?_⟩
  obtain rfl := FusionRules.mul_eq_of_ofMul i
  obtain rfl := FusionRules.mul_eq_of_ofMul k
  rw [change_apply_of_subsingleton, (hu i).1, (hu j).1, (hu k).2, (hu l).2]
  push_cast
  ring

/-- A gauge of the group fusion rules acts on the F-symbols through one unit `u g h` for each
product `g * h`. The multiplication need not be associative. -/
theorem exists_units_smul_F_ofMul [MulOneClass M] (g : (FusionRules.ofMul M).gaugeGroup R) :
    ∃ u : M → M → Rˣ, ∀ (P : FSymbols R (FusionRules.ofMul M)) (a b c d : M)
      (x : (FusionRules.ofMul M).Left a b c d) (y : (FusionRules.ofMul M).Right a b c d),
      (g • P).F a b c d x y =
        ↑(u a b * u (a * b) c * (u b c)⁻¹ * (u a (b * c))⁻¹) * P.F a b c d x y := by
  obtain ⟨u, hu⟩ := exists_units_change_ofMul g
  exact ⟨u, fun P a b c d x y ↦ by rw [smul_fSymbols_F, hu]⟩

end FusionRules.gaugeGroup

namespace FSymbols

variable {M : Type u} [Monoid M] [Fintype M] [DecidableEq M]
  {M' : Type u'} [Monoid M'] [Fintype M'] [DecidableEq M']

/-- **A gauge invariant of pointed F-symbols.** Let `P` and `P'` be F-symbols of the group fusion
rules of two finite monoids, with entries `w` and `w'`. If a relabeling `σ` and a gauge carry `P` to
`P'`, then for every `a` with `a ^ n = 1` the products `∏ j < n, w(a, a ^ j, a)` of `P` at `a` and
of `P'` at `σ a` agree. -/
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

end FSymbols

end TauCeti
