/-
Copyright (c) 2026 Guujincheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Guujincheng
-/
module
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Data.Matrix.Mul
/-!
# Summable uniform norm majorants

A normal majorant yields pointwise summability and uniform convergence of finite partial sums.
Finite sums, bounded multipliers and rectangular matrices preserve this property.
-/
public section
open scoped BigOperators Matrix
namespace TauCeti
/-- A summable norm majorant uniform over a set. -/
def HasNormalMajorantOn {I X E : Type*} [NormedAddCommGroup E] (u : I → X → E) (s : Set X) : Prop :=
  ∃ bound : I → ℝ, (∀ n, 0 ≤ bound n) ∧ Summable bound ∧
    ∀ n z, z ∈ s → ‖u n z‖ ≤ bound n

/-- A normal majorant is a nonnegative summable bound uniform on the set. -/
theorem hasNormalMajorantOn_iff {I X E : Type*} [NormedAddCommGroup E]
    (u : I → X → E) (s : Set X) : HasNormalMajorantOn u s ↔
      ∃ b : I → ℝ, (∀ n, 0 ≤ b n) ∧ Summable b ∧ ∀ n z, z ∈ s → ‖u n z‖ ≤ b n := Iff.rfl

namespace HasNormalMajorantOn

/-- A normal majorant gives absolute summability at every point of the set. -/
theorem summable {I X E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {u : I → X → E} {s : Set X} (h : HasNormalMajorantOn u s) {z : X} (hz : z ∈ s) :
    Summable (fun n ↦ u n z) := by
  obtain ⟨b, _, hb, hle⟩ := h
  exact Summable.of_norm_bounded hb (fun n ↦ hle n z hz)

/-- Partial sums converge uniformly on the set to their pointwise sums. -/
theorem tendstoUniformlyOn {I X E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {u : I → X → E} {s : Set X} (h : HasNormalMajorantOn u s) :
    TendstoUniformlyOn (fun t : Finset I ↦ fun z ↦ ∑ n ∈ t, u n z)
      (fun z ↦ ∑' n, u n z) Filter.atTop s := by
  obtain ⟨b, _, hb, hle⟩ := h
  exact tendstoUniformlyOn_tsum hb hle

theorem zero {X : Type*} (s : Set X) :
    HasNormalMajorantOn (fun (_ : ℤ) (_ : X) ↦ (0 : ℂ)) s := by
  exact ⟨0, fun _ ↦ le_rfl, summable_zero, by simp⟩
theorem add {X : Type*} {u v : ℤ → X → ℂ} {s : Set X}
    (hu : HasNormalMajorantOn u s) (hv : HasNormalMajorantOn v s) :
    HasNormalMajorantOn (fun n z ↦ u n z + v n z) s := by
  obtain ⟨bu, hbu, hsumu, hule⟩ := hu
  obtain ⟨bv, hbv, hsumv, hvle⟩ := hv
  refine ⟨fun n ↦ bu n + bv n, fun n ↦ add_nonneg (hbu n) (hbv n), hsumu.add hsumv, ?_⟩
  intro n z hz
  exact (norm_add_le _ _).trans (add_le_add (hule n z hz) (hvle n z hz))

/-- Multiplication by a uniformly bounded function preserves a normal majorant. -/
theorem mul_bounded {X : Type*} {u : ℤ → X → ℂ} {s : Set X}
    (hu : HasNormalMajorantOn u s) (g : X → ℂ) (C : ℝ)
    (hg : ∀ z ∈ s, ‖g z‖ ≤ C) :
    HasNormalMajorantOn (fun n z ↦ g z * u n z) s := by
  let C' := max C 0
  have hC : 0 ≤ C' := le_max_right _ _
  have hg' : ∀ z ∈ s, ‖g z‖ ≤ C' := fun z hz ↦ (hg z hz).trans (le_max_left _ _)
  obtain ⟨b, hb, hsumb, hle⟩ := hu
  refine ⟨fun n ↦ C' * b n, fun n ↦ mul_nonneg hC (hb n), hsumb.mul_left C', ?_⟩
  intro n z hz
  rw [norm_mul]
  exact mul_le_mul (hg' z hz) (hle n z hz) (norm_nonneg _) hC
/-- A constant multiplier is uniformly bounded by its norm. -/
theorem const_mul {X : Type*} {u : ℤ → X → ℂ} {s : Set X}
    (hu : HasNormalMajorantOn u s) (c : ℂ) :
    HasNormalMajorantOn (fun n z ↦ c * u n z) s :=
  hu.mul_bounded (fun _ ↦ c) ‖c‖ (fun _ _ ↦ le_rfl)

/-- Restricting the set preserves a normal majorant. -/
theorem mono {X : Type*} {u : ℤ → X → ℂ} {s t : Set X}
    (hu : HasNormalMajorantOn u s) (hts : t ⊆ s) : HasNormalMajorantOn u t := by
  obtain ⟨b, hb, hsumb, hle⟩ := hu
  exact ⟨b, hb, hsumb, fun n z hz ↦ hle n z (hts hz)⟩

theorem congr {X : Type*} {u v : ℤ → X → ℂ} {s : Set X}
    (hu : HasNormalMajorantOn u s) (h : ∀ n z, u n z = v n z) :
    HasNormalMajorantOn v s := by
  obtain ⟨b, hb, hsumb, hle⟩ := hu
  exact ⟨b, hb, hsumb, fun n z hz ↦ by rw [← h n z]; exact hle n z hz⟩

/-- Integer reindexing preserves a normal majorant when the corresponding power
of the parameter is uniformly bounded. -/
theorem shift_zpow {X : Type*} {a : ℤ → X → ℂ} {q : X → ℂ} {s : Set X}
    (h : HasNormalMajorantOn (fun n z ↦ a n z * q z ^ n) s)
    (m : ℤ) (C : ℝ)
    (hq : ∀ z ∈ s, q z ≠ 0) (hbound : ∀ z ∈ s, ‖q z ^ m‖ ≤ C) :
    HasNormalMajorantOn (fun n z ↦ a (n - m) z * q z ^ n) s := by
  let C' := max C 0
  have hC : 0 ≤ C' := le_max_right _ _
  have hbound' : ∀ z ∈ s, ‖q z ^ m‖ ≤ C' := fun z hz ↦ (hbound z hz).trans (le_max_left _ _)
  obtain ⟨b, hb, hsumb, hle⟩ := h
  have hsumShift : Summable (fun n : ℤ ↦ b (n - m)) := by
    simpa [Function.comp_def, sub_eq_add_neg] using
      (Equiv.addRight (-m)).summable_iff.mpr hsumb
  refine ⟨fun n ↦ C' * b (n - m), fun n ↦ mul_nonneg hC (hb _),
    hsumShift.mul_left C', ?_⟩
  intro n z hz
  have hterm :
      a (n - m) z * q z ^ n =
        q z ^ m * (a (n - m) z * q z ^ (n - m)) := by
    rw [show n = m + (n - m) by ring, zpow_add₀ (hq z hz)]
    ring_nf
  change ‖a (n - m) z * q z ^ n‖ ≤ C' * b (n - m)
  rw [hterm, norm_mul]
  exact mul_le_mul (hbound' z hz) (hle (n - m) z hz) (norm_nonneg _) hC

/-- On a compact set, continuity and nonvanishing supply the bound needed for
integer reindexing. -/
theorem shift_zpow_on_compact {X : Type*} [TopologicalSpace X]
    {a : ℤ → X → ℂ} {q : X → ℂ} {s : Set X}
    (h : HasNormalMajorantOn (fun n z ↦ a n z * q z ^ n) s)
    (m : ℤ) (hs : IsCompact s) (hqcont : ContinuousOn q s)
    (hq : ∀ z ∈ s, q z ≠ 0) :
    HasNormalMajorantOn (fun n z ↦ a (n - m) z * q z ^ n) s := by
  obtain ⟨C, hC⟩ :=
    hs.exists_bound_of_continuousOn (hqcont.zpow₀ m fun z hz ↦ Or.inl (hq z hz))
  exact h.shift_zpow m (max C 0) hq fun z hz ↦
    (hC z hz).trans (le_max_left _ _)

theorem finset_sum {X A : Type*} {s : Set X} (t : Finset A)
    (u : A → ℤ → X → ℂ) (h : ∀ i ∈ t, HasNormalMajorantOn (u i) s) :
    HasNormalMajorantOn (fun n z ↦ ∑ i ∈ t, u i n z) s :=
  (Finset.sum_induction u (HasNormalMajorantOn · s) (fun _ _ ↦ add) (zero s) h).congr
    fun n z ↦ by simp only [Finset.sum_apply]

end HasNormalMajorantOn
/-- A finite matrix of uniformly bounded functions preserves a normal majorant. -/
theorem hasNormalMajorantOn_matrix_mulVec {X μ κ : Type*} [Fintype κ]
    (G : X → Matrix μ κ ℂ) (u : ℤ → X → κ → ℂ) (s : Set X)
    (hu : ∀ y, HasNormalMajorantOn (fun n z ↦ u n z y) s)
    (x : μ) (hG : ∀ y, ∃ C : ℝ, ∀ z ∈ s, ‖G z x y‖ ≤ C) :
    HasNormalMajorantOn (fun n z ↦ (G z *ᵥ u n z) x) s := by
  classical
  have hfinite := HasNormalMajorantOn.finset_sum Finset.univ
    (fun y n z ↦ G z x y * u n z y) fun y _ ↦ by
      obtain ⟨C, hbound⟩ := hG y
      exact (hu y).mul_bounded (fun z ↦ G z x y) C hbound
  refine hfinite.congr fun n z ↦ ?_
  simp [Matrix.mulVec, dotProduct]


end TauCeti
