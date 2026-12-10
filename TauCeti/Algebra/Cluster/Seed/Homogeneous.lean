/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.Seed.Exchange
public import TauCeti.Algebra.Cluster.BasedChart.Grading

/-!
# Homogeneous components under seed mutation

Compatible degree maps on two adjacent charts allow homogeneous components to be compared
across a single seed mutation.
-/

public section

namespace TauCeti.Seed

open Finsupp

variable {𝕂 R I K B : Type*} [CommMonoidWithZero 𝕂] [CommSemiring R] [Semiring B] [Algebra R B]
  [Fintype I] [DecidableEq I] {c : CoefficientSystem 𝕂 R} {row : K ↪ I} {u : Rˣ}

/-- An exchange element is homogeneous if all its monomial exponents have the same degree. -/
theorem exchangeElement_mem_grade {G : Type*} [AddMonoid G] (s : Seed c row u B) (i : K)
    (d : (I →₀ ℤ) →+ G) (g : G)
    (hg : ∀ l ≤ (s.state.polynomial i).degree, d (s.state.exchangeExponent i l) = g) :
    s.exchangeElement i ∈ s.chart.grade d g := by
  rw [s.exchangeElement_def]
  exact Submodule.sum_mem _ fun l hl ↦ Submodule.smul_mem _ _
    (hg l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)) ▸ s.chart.monomial_mem_grade d _)

variable [DecidableEq K] {s t : Seed c row u B} {i : K}

variable {G : Type*} [AddCommGroup G]
  {d d' : (I →₀ ℤ) →+ G}

/-- If the degree maps agree on exponents vanishing at the mutation direction and the exchanged
coordinate is homogeneous, a monomial with nonnegative exponent in that direction is homogeneous
in the original chart with its degree in the adjacent chart. -/
theorem IsMutation.monomial_mem_grade_of_compatible (h : s.IsMutation i t)
    (hDegrees : ∀ a, a (row i) = 0 → d' a = d a)
    (hy : (t.chart.monomial (single (row i) 1) : B) ∈ s.chart.grade d (d' (single (row i) 1)))
    {a : I →₀ ℤ} (ha : 0 ≤ a (row i)) :
    (t.chart.monomial a : B) ∈ s.chart.grade d (d' a) := by
  let e : I →₀ ℤ := single (row i) 1
  let a₀ := a - a (row i) • e
  have hoff : a₀ (row i) = 0 := by simp [a₀, e]
  have hsplit : a (row i) • e + a₀ = a := by dsimp only [a₀]; abel
  have hm : (t.chart.monomial a₀ : B) ∈ s.chart.grade d (d' a₀) := by
    rw [h.monomial_eq_of_apply_eq_zero hoff, hDegrees a₀ hoff]
    exact s.chart.monomial_mem_grade d _
  have hn' : (((t.chart.monomial e) ^ a (row i) : Bˣ) : B) ∈
      s.chart.grade d (a (row i) • d' e) := by
    rw [← Int.toNat_of_nonneg ha, zpow_natCast, Units.val_pow_eq_pow_val,
      Nat.cast_smul_eq_nsmul]
    exact s.chart.pow_mem_grade d hy _
  have hp := s.chart.mul_mem_grade d hn' hm
  rw [t.chart.monomial_zpow t.isAlt, t.chart.val_monomial_mul, hsplit,
    ← map_zsmul, ← map_add, hsplit] at hp
  exact (Submodule.smul_mem_iff_of_isUnit (s.chart.grade d (d' a))
    (u ^ t.form (a (row i) • e) a₀).isUnit).mp hp

/-- If the degree maps agree away from the mutated coordinate and the exchanged coordinate
is homogeneous in the original chart, an adjacent component with only nonnegative exponents
in that coordinate lies in the same component of the original chart. -/
theorem IsMutation.grade_le_grade_of_nonneg (h : s.IsMutation i t)
    (hDegrees : ∀ a, a (row i) = 0 → d' a = d a)
    (hy : (t.chart.monomial (single (row i) 1) : B) ∈ s.chart.grade d (d' (single (row i) 1)))
    {g : G} (hn : ∀ a, d' a = g → 0 ≤ a (row i)) :
    t.chart.grade d' g ≤ s.chart.grade d g := by
  rw [BasedChart.grade_def]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a, ha : d' a = g, rfl⟩
  rw [← ha]
  exact h.monomial_mem_grade_of_compatible hDegrees hy (hn a ha)

/-- If compatible degree maps agree off the mutated coordinate and reverse its degree,
a homogeneous sum from the original chart that belongs to the adjacent chart has each
component in the corresponding adjacent degree. The weight records the negated exponent
of the mutated coordinate in the adjacent chart. -/
theorem IsMutation.mem_adjacent_grade_of_sum (h : s.IsMutation i t)
    (weight : G →+ ℤ) (hWeight : ∀ a, weight (d' a) = -a (row i))
    (hDegrees : ∀ a, a (row i) = 0 → d' a = d a)
    (hFlip : d' (single (row i) 1) = -d (single (row i) 1))
    (hy : (t.chart.monomial (single (row i) 1) : B) ∈ s.chart.grade d (d' (single (row i) 1)))
    {A : Finset G} {f : G → B} (hf : ∀ g, f g ∈ s.chart.grade d g)
    (hzero : ∀ g ∉ A, f g = 0) (hsum : ∑ g ∈ A, f g ∈ t.chart.eval.range) (g : G) :
    f g ∈ t.chart.grade d' g := by
  classical
  by_cases hg : g ∈ A
  · obtain ⟨A', f', hf', hz', hs'⟩ := t.chart.exists_sum_grade d' hsum
    let T := A ∪ A'
    let e : I →₀ ℤ := single (row i) 1
    let n := T.sup fun g ↦ (weight g).toNat
    let y := t.chart.monomial e
    have hpow : ((y ^ n : Bˣ) : B) ∈
        t.chart.grade d' ((n : ℤ) • d' e) := by
      simpa only [zpow_natCast] using t.chart.zpow_monomial_mem_grade t.isAlt d' e n
    have hright : ((s.chart.monomial e ^ n : Bˣ) : B) ∈
        s.chart.grade d ((n : ℤ) • d e) := by
      simpa only [zpow_natCast] using s.chart.zpow_monomial_mem_grade s.isAlt d e n
    have hpow' : ((y ^ n : Bˣ) : B) ∈ s.chart.grade d ((n : ℤ) • d' e) :=
      h.grade_le_grade_of_nonneg hDegrees hy (fun a ha ↦ by
        have hn := congrArg weight ha
        simp [hWeight, e] at hn
        omega) hpow
    let w := y ^ n * s.chart.monomial e ^ n
    have hw : (w : B) ∈ s.chart.grade d 0 := by
      simpa [w, e, hFlip, Units.val_mul] using s.chart.mul_mem_grade d hpow' hright
    have hmul (a : G) (ha : a ∈ T) : f' a * (w : B) ∈ s.chart.grade d a := by
      have hnonneg (b : I →₀ ℤ) (hb : d' b = a + (n : ℤ) • d' e) : 0 ≤ b (row i) := by
        have hn := congrArg weight hb
        have hle : (weight a).toNat ≤ n := Finset.le_sup (f := fun a ↦ (weight a).toNat) ha
        simp [hWeight, e] at hn
        omega
      have hmem := h.grade_le_grade_of_nonneg hDegrees hy hnonneg
        (t.chart.mul_mem_grade d' (hf' a) hpow)
      simpa [w, e, hFlip, Units.val_mul, mul_assoc, add_assoc] using
        s.chart.mul_mem_grade d hmem hright
    have hst : ∑ a ∈ T, f a = ∑ a ∈ T, f' a := by
      rw [← Finset.sum_subset Finset.subset_union_left (fun a _ ha ↦ hzero a ha),
        ← Finset.sum_subset Finset.subset_union_right (fun a _ ha ↦ hz' a ha), hs']
    have hcoeff := s.chart.eq_of_sum_grade_eq d (s := T)
      (fun a _ ↦ by simpa using s.chart.mul_mem_grade d (hf a) hw)
      hmul (by simpa only [← Finset.sum_mul] using congrArg (· * (w : B)) hst)
      (Finset.mem_union_left _ hg)
    exact (w.isUnit.mul_right_cancel hcoeff) ▸ hf' g
  · rw [hzero g hg]
    exact Submodule.zero_mem _

end TauCeti.Seed
