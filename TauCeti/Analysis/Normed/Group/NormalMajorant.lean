/-
Copyright (c) 2026 Guujincheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Guujincheng
-/
module
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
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

/-- A normal majorant gives summability at every point of the set. -/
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

/-- The zero family has a normal majorant on every set. -/
theorem zero {I X E : Type*} [NormedAddCommGroup E] (s : Set X) :
    HasNormalMajorantOn (fun (_ : I) (_ : X) ↦ (0 : E)) s := by
  exact ⟨0, fun _ ↦ le_rfl, summable_zero, by simp⟩

/-- The sum of two families with normal majorants has a normal majorant. -/
theorem add {I X E : Type*} [NormedAddCommGroup E] {u v : I → X → E} {s : Set X}
    (hu : HasNormalMajorantOn u s) (hv : HasNormalMajorantOn v s) :
    HasNormalMajorantOn (fun n z ↦ u n z + v n z) s := by
  obtain ⟨bu, hbu, hsumu, hule⟩ := hu
  obtain ⟨bv, hbv, hsumv, hvle⟩ := hv
  refine ⟨fun n ↦ bu n + bv n, fun n ↦ add_nonneg (hbu n) (hbv n), hsumu.add hsumv, ?_⟩
  intro n z hz
  exact (norm_add_le _ _).trans (add_le_add (hule n z hz) (hvle n z hz))

/-- Multiplication by a uniformly bounded function preserves a normal majorant. -/
theorem bdd_mul {I X E : Type*} [NormedRing E] {u : I → X → E} {s : Set X}
    (hu : HasNormalMajorantOn u s) (g : X → E) (C : ℝ)
    (hg : ∀ z ∈ s, ‖g z‖ ≤ C) :
    HasNormalMajorantOn (fun n z ↦ g z * u n z) s := by
  let C' := max C 0
  have hC : 0 ≤ C' := le_max_right _ _
  have hg' : ∀ z ∈ s, ‖g z‖ ≤ C' := fun z hz ↦ (hg z hz).trans (le_max_left _ _)
  obtain ⟨b, hb, hsumb, hle⟩ := hu
  refine ⟨fun n ↦ C' * b n, fun n ↦ mul_nonneg hC (hb n), hsumb.mul_left C', ?_⟩
  intro n z hz
  exact (norm_mul_le _ _).trans
    (mul_le_mul (hg' z hz) (hle n z hz) (norm_nonneg _) hC)

/-- Left multiplication by a constant preserves a normal majorant. -/
theorem const_mul {I X E : Type*} [NormedRing E] {u : I → X → E} {s : Set X}
    (hu : HasNormalMajorantOn u s) (c : E) :
    HasNormalMajorantOn (fun n z ↦ c * u n z) s :=
  hu.bdd_mul (fun _ ↦ c) ‖c‖ (fun _ _ ↦ le_rfl)

/-- Restricting the set preserves a normal majorant. -/
theorem mono {I X E : Type*} [NormedAddCommGroup E] {u : I → X → E} {s t : Set X}
    (hu : HasNormalMajorantOn u s) (hts : t ⊆ s) : HasNormalMajorantOn u t := by
  obtain ⟨b, hb, hsumb, hle⟩ := hu
  exact ⟨b, hb, hsumb, fun n z hz ↦ hle n z (hts hz)⟩

/-- A family that agrees on the set with one having a normal majorant has one too. -/
theorem congr {I X E : Type*} [NormedAddCommGroup E] {u v : I → X → E} {s : Set X}
    (hu : HasNormalMajorantOn u s) (h : ∀ n z, z ∈ s → u n z = v n z) :
    HasNormalMajorantOn v s := by
  obtain ⟨b, hb, hsumb, hle⟩ := hu
  exact ⟨b, hb, hsumb, fun n z hz ↦ by rw [← h n z hz]; exact hle n z hz⟩

/-- If `q` is nonvanishing on `s` and `‖q z ^ m‖ ≤ C` there, a normal majorant for
`a n z * q z ^ n` on `s` gives one for `a (n - m) z * q z ^ n`. -/
theorem shift_zpow {X 𝕜 : Type*} [NormedField 𝕜] {a : ℤ → X → 𝕜} {q : X → 𝕜} {s : Set X}
    (h : HasNormalMajorantOn (fun n z ↦ a n z * q z ^ n) s)
    (m : ℤ) (C : ℝ)
    (hq : ∀ z ∈ s, q z ≠ 0) (hbound : ∀ z ∈ s, ‖q z ^ m‖ ≤ C) :
    HasNormalMajorantOn (fun n z ↦ a (n - m) z * q z ^ n) s := by
  obtain ⟨b, hb, hsumb, hle⟩ := h
  have hsumShift : Summable (fun n : ℤ ↦ b (n - m)) := by
    simpa [Function.comp_def, sub_eq_add_neg] using
      (Equiv.addRight (-m)).summable_iff.mpr hsumb
  have hreindex : HasNormalMajorantOn
      (fun n z ↦ a (n - m) z * q z ^ (n - m)) s :=
    ⟨fun n ↦ b (n - m), fun n ↦ hb _, hsumShift, fun n z hz ↦ hle (n - m) z hz⟩
  refine (hreindex.bdd_mul (fun z ↦ q z ^ m) C hbound).congr fun n z hz ↦ ?_
  have hterm :
      a (n - m) z * q z ^ n =
        q z ^ m * (a (n - m) z * q z ^ (n - m)) := by
    rw [show n = m + (n - m) by ring, zpow_add₀ (hq z hz)]
    ring_nf
  exact hterm.symm

/-- If `q` is continuous and nonvanishing on a compact set `s`, a normal majorant for
`a n z * q z ^ n` on `s` gives one for `a (n - m) z * q z ^ n`, for every integer `m`. -/
theorem shift_zpow_of_isCompact {X 𝕜 : Type*} [TopologicalSpace X] [NormedField 𝕜]
    {a : ℤ → X → 𝕜} {q : X → 𝕜} {s : Set X}
    (h : HasNormalMajorantOn (fun n z ↦ a n z * q z ^ n) s)
    (m : ℤ) (hs : IsCompact s) (hqcont : ContinuousOn q s)
    (hq : ∀ z ∈ s, q z ≠ 0) :
    HasNormalMajorantOn (fun n z ↦ a (n - m) z * q z ^ n) s := by
  obtain ⟨C, hC⟩ :=
    hs.exists_bound_of_continuousOn (hqcont.zpow₀ m fun z hz ↦ Or.inl (hq z hz))
  exact h.shift_zpow m (max C 0) hq fun z hz ↦
    (hC z hz).trans (le_max_left _ _)

/-- A finite sum of families with normal majorants has a normal majorant. -/
theorem finsetSum {I X E A : Type*} [NormedAddCommGroup E] {s : Set X} (t : Finset A)
    (u : A → I → X → E) (h : ∀ i ∈ t, HasNormalMajorantOn (u i) s) :
    HasNormalMajorantOn (fun n z ↦ ∑ i ∈ t, u i n z) s :=
  (Finset.sum_induction u (HasNormalMajorantOn · s) (fun _ _ ↦ add) (zero s) h).congr
    fun n z _ ↦ by simp only [Finset.sum_apply]

end HasNormalMajorantOn
/-- If every coordinate of `u` has a normal majorant on `s` and row `x` of `G` is uniformly
bounded there, the `x` coordinate of `G z *ᵥ u n z` has a normal majorant. -/
theorem hasNormalMajorantOn_matrix_mulVec {I X μ κ R : Type*} [Fintype κ] [NormedRing R]
    (G : X → Matrix μ κ R) (u : I → X → κ → R) (s : Set X)
    (hu : ∀ y, HasNormalMajorantOn (fun n z ↦ u n z y) s)
    (x : μ) (hG : ∀ y, ∃ C : ℝ, ∀ z ∈ s, ‖G z x y‖ ≤ C) :
    HasNormalMajorantOn (fun n z ↦ (G z *ᵥ u n z) x) s := by
  classical
  have hfinite := HasNormalMajorantOn.finsetSum Finset.univ
    (fun y n z ↦ G z x y * u n z y) fun y _ ↦ by
      obtain ⟨C, hbound⟩ := hG y
      exact (hu y).bdd_mul (fun z ↦ G z x y) C hbound
  refine hfinite.congr fun n z _ ↦ ?_
  simp [Matrix.mulVec, dotProduct]


end TauCeti
