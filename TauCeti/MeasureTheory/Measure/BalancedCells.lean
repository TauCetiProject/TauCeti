/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Order.SuccPred.IntervalSucc
import TauCeti.Order.Interval.Set.RealGrid
import TauCeti.Order.Interval.Set.Subdivision

/-!
# Bounding an additive function of rectangles by its values on small balanced cells

Let `Λ x₁ x₂ y₁ y₂` be a function of the rectangle `[x₁, x₂] × [y₁, y₂]`, with values in a normed
group, which is additive when the rectangle is cut by a vertical or by a horizontal line. An
example is the integral of a continuous function along the boundary of the rectangle. A bound of
`‖Λ‖` by a measure passes from small rectangles to large ones, because a rectangle can be cut by a
grid into cells as small as desired. The cells may moreover be taken *balanced*, neither side being
longer than twice the other, whatever the proportions of the original rectangle.

## Main results

* `TauCeti.norm_le_measureReal_Ioc_prod_Ioc_of_forall_small`: if `‖Λ‖` is at most the measure of
  the rectangle for all balanced rectangles with sides at most `δ`, then it is so for every
  rectangle of finite measure.
-/

public section

open Set MeasureTheory
open scoped ENNReal

namespace TauCeti

/-- A segment of length `w` can be cut into equal pieces whose common length `w / m` is at most
`k` and at least `k / 2`, for every positive `k ≤ w`. -/
private theorem exists_nat_div_le_and_le_two_mul {w k : ℝ} (hk : 0 < k) (hkw : k ≤ w) :
    ∃ m : ℕ, 0 < m ∧ w / m ≤ k ∧ k ≤ 2 * (w / m) := by
  have hone : 1 ≤ w / k := (one_le_div hk).mpr hkw
  have hm : 0 < ⌈w / k⌉₊ := Nat.ceil_pos.mpr (one_pos.trans_le hone)
  have hm' : (0 : ℝ) < ⌈w / k⌉₊ := Nat.cast_pos.mpr hm
  refine ⟨⌈w / k⌉₊, hm, (div_le_comm₀ hk hm').mp (Nat.le_ceil _), ?_⟩
  have hle : (⌈w / k⌉₊ : ℝ) ≤ 2 * (w / k) := by
    linarith [Nat.ceil_lt_add_one (one_pos.le.trans hone)]
  rw [← mul_div_assoc, le_div_iff₀ hm']
  calc k * ⌈w / k⌉₊ ≤ k * (2 * (w / k)) := by gcongr
    _ = 2 * w := by field_simp

/-- The sides of the rectangle `[a, b] × [c, d]` can be subdivided into pieces of length at most
`δ`, so that in every cell of the grid neither side is longer than twice the other. -/
private theorem exists_balanced_grid {a b c d δ : ℝ} (hab : a < b) (hcd : c < d) (hδ : 0 < δ) :
    ∃ (x y : ℕ → ℝ) (m n : ℕ), StrictMono x ∧ StrictMono y ∧ x 0 = a ∧ x m = b ∧ y 0 = c ∧
      y n = d ∧ ∀ i j, x (i + 1) - x i ≤ δ ∧ y (j + 1) - y j ≤ δ ∧
        x (i + 1) - x i ≤ 2 * (y (j + 1) - y j) ∧ y (j + 1) - y j ≤ 2 * (x (i + 1) - x i) := by
  obtain ⟨n, k, -, hk, hkmin, rfl⟩ :=
    Real.exists_nat_step_lt_of_lt hcd (lt_min hδ (sub_pos.mpr hab))
  obtain ⟨hkδ, hkab⟩ := lt_min_iff.mp hkmin
  obtain ⟨m, hm, hle, hge⟩ := exists_nat_div_le_and_le_two_mul hk hkab.le
  have hxs (i : ℕ) : a + (i + 1 : ℕ) * ((b - a) / m) - (a + i * ((b - a) / m)) = (b - a) / m := by
    push_cast; ring
  have hys (j : ℕ) : c + (j + 1 : ℕ) * k - (c + j * k) = k := by push_cast; ring
  refine ⟨fun i ↦ a + i * ((b - a) / m), fun j ↦ c + j * k, m, n,
    strictMono_nat_of_lt_succ fun i ↦ by linarith [hxs i],
    strictMono_nat_of_lt_succ fun j ↦ by linarith [hys j], by simp, by field_simp; ring,
    by simp, rfl, fun i j ↦ ?_⟩
  rw [hxs, hys]
  exact ⟨hle.trans hkδ.le, hkδ.le, by linarith, hge⟩

/-- The half-open cells of a grid are disjoint parts of the rectangle which it subdivides, so their
measures add up to at most the measure of the rectangle. -/
private theorem sum_measureReal_cells_le {ν : Measure (ℝ × ℝ)} {x y : ℕ → ℝ} (hx : Monotone x)
    (hy : Monotone y) {m n : ℕ} (hν : ν (Ioc (x 0) (x m) ×ˢ Ioc (y 0) (y n)) ≠ ∞) :
    ∑ p ∈ Finset.range m ×ˢ Finset.range n,
        ν.real (Ioc (x p.1) (x (p.1 + 1)) ×ˢ Ioc (y p.2) (y (p.2 + 1))) ≤
      ν.real (Ioc (x 0) (x m) ×ˢ Ioc (y 0) (y n)) := by
  have hsub (p : ℕ × ℕ) (hp : p ∈ Finset.range m ×ˢ Finset.range n) :
      Ioc (x p.1) (x (p.1 + 1)) ×ˢ Ioc (y p.2) (y (p.2 + 1)) ⊆
        Ioc (x 0) (x m) ×ˢ Ioc (y 0) (y n) := by
    have hp' : p.1 < m ∧ p.2 < n := by simpa using hp
    exact prod_mono (Ioc_subset_Ioc (hx (Nat.zero_le _)) (hx hp'.1))
      (Ioc_subset_Ioc (hy (Nat.zero_le _)) (hy hp'.2))
  rw [← measureReal_biUnion_finset (fun p _ q _ hpq ↦ ?_)
    (fun _ _ ↦ measurableSet_Ioc.prod measurableSet_Ioc)
    fun p hp ↦ ne_top_of_le_ne_top hν (measure_mono (hsub p hp))]
  · exact measureReal_mono (iUnion₂_subset hsub) hν
  · rw [Function.onFun, disjoint_prod]
    exact (not_and_or.mp (mt Prod.ext_iff.mpr hpq)).imp (hx.pairwise_disjoint_on_Ioc_succ ·)
      (hy.pairwise_disjoint_on_Ioc_succ ·)

/-- **From small balanced cells to all rectangles.** Let `Λ x₁ x₂ y₁ y₂` be additive when the
rectangle `[x₁, x₂] × [y₁, y₂]` in `[a, b] × [c, d]` is cut by a vertical or horizontal line.
Suppose that `‖Λ x₁ x₂ y₁ y₂‖` is at most the `ν`-measure of `(x₁, x₂] × (y₁, y₂]` whenever the
sides have length at most `δ` and neither is longer than twice the other. Then the same bound
holds for the whole rectangle, provided that its measure is finite. -/
theorem norm_le_measureReal_Ioc_prod_Ioc_of_forall_small {G : Type*} [NormedAddCommGroup G]
    {Λ : ℝ → ℝ → ℝ → ℝ → G} {ν : Measure (ℝ × ℝ)} {a b c d δ : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hδ : 0 < δ) (hν : ν (Ioc a b ×ˢ Ioc c d) ≠ ∞)
    (hfst : ∀ x₁ ∈ Icc a b, ∀ x₃ ∈ Icc a b, ∀ x₂ ∈ Icc x₁ x₃, ∀ y₁ ∈ Icc c d, ∀ y₂ ∈ Icc y₁ d,
      Λ x₁ x₂ y₁ y₂ + Λ x₂ x₃ y₁ y₂ = Λ x₁ x₃ y₁ y₂)
    (hsnd : ∀ y₁ ∈ Icc c d, ∀ y₃ ∈ Icc c d, ∀ y₂ ∈ Icc y₁ y₃, ∀ x₁ ∈ Icc a b, ∀ x₂ ∈ Icc x₁ b,
      Λ x₁ x₂ y₁ y₂ + Λ x₁ x₂ y₂ y₃ = Λ x₁ x₂ y₁ y₃)
    (hsmall : ∀ x₁ ∈ Icc a b, ∀ x₂ ∈ Ioc x₁ b, ∀ y₁ ∈ Icc c d, ∀ y₂ ∈ Ioc y₁ d,
      x₂ - x₁ ≤ δ → y₂ - y₁ ≤ δ → x₂ - x₁ ≤ 2 * (y₂ - y₁) → y₂ - y₁ ≤ 2 * (x₂ - x₁) →
      ‖Λ x₁ x₂ y₁ y₂‖ ≤ ν.real (Ioc x₁ x₂ ×ˢ Ioc y₁ y₂)) :
    ‖Λ a b c d‖ ≤ ν.real (Ioc a b ×ˢ Ioc c d) := by
  -- Over a degenerate rectangle `Λ` vanishes by additivity.
  rcases hab.eq_or_lt with rfl | hab'
  · simpa using hfst a ⟨le_rfl, le_rfl⟩ a ⟨le_rfl, le_rfl⟩ a ⟨le_rfl, le_rfl⟩ c ⟨le_rfl, hcd⟩ d
      ⟨hcd, le_rfl⟩
  rcases hcd.eq_or_lt with rfl | hcd'
  · simpa using hsnd c ⟨le_rfl, le_rfl⟩ c ⟨le_rfl, le_rfl⟩ c ⟨le_rfl, le_rfl⟩ a ⟨le_rfl, hab⟩ b
      ⟨hab, le_rfl⟩
  obtain ⟨x, y, m, n, hxmono, hymono, hx0, hxm, hy0, hyn, hcell⟩ :=
    exists_balanced_grid hab' hcd' hδ
  have hxI {i : ℕ} (hi : i ≤ m) : x i ∈ Icc a b :=
    ⟨hx0 ▸ hxmono.monotone i.zero_le, hxm ▸ hxmono.monotone hi⟩
  have hyI {j : ℕ} (hj : j ≤ n) : y j ∈ Icc c d :=
    ⟨hy0 ▸ hymono.monotone j.zero_le, hyn ▸ hymono.monotone hj⟩
  -- Add up `Λ` over the cells of the grid, first along rows and then along columns.
  have hsum : Λ a b c d = ∑ p ∈ Finset.range m ×ˢ Finset.range n,
      Λ (x p.1) (x (p.1 + 1)) (y p.2) (y (p.2 + 1)) := by
    subst hx0 hxm hy0 hyn
    rw [Finset.sum_product, ← hxmono.monotone.sum_range_eq_of_forall_add_eq
      (g := fun x₁ x₂ ↦ Λ x₁ x₂ (y 0) (y n)) fun x₁ h₁ x₃ h₃ x₂ h₂ ↦
        hfst x₁ h₁ x₃ h₃ x₂ h₂ _ ⟨le_rfl, hcd⟩ _ ⟨hcd, le_rfl⟩]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' := Finset.mem_range.mp hi
    exact (hymono.monotone.sum_range_eq_of_forall_add_eq
      (g := fun y₁ y₂ ↦ Λ (x i) (x (i + 1)) y₁ y₂) fun y₁ h₁ y₃ h₃ y₂ h₂ ↦
        hsnd y₁ h₁ y₃ h₃ y₂ h₂ _ (hxI hi'.le) _
          ⟨(hxmono i.lt_succ_self).le, (hxI hi').2⟩).symm
  rw [hsum]
  exact (norm_sum_le_of_le _ fun p hp ↦ by
    have hp' : p.1 < m ∧ p.2 < n := by simpa using hp
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hcell p.1 p.2
    exact hsmall _ (hxI hp'.1.le) _ ⟨hxmono p.1.lt_succ_self, (hxI hp'.1).2⟩ _ (hyI hp'.2.le) _
      ⟨hymono p.2.lt_succ_self, (hyI hp'.2).2⟩ h₁ h₂ h₃ h₄).trans
    (sum_measureReal_cells_le hxmono.monotone hymono.monotone (by rwa [hx0, hxm, hy0, hyn])
      |>.trans_eq (by rw [hx0, hxm, hy0, hyn]))

end TauCeti
