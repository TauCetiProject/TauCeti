/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import TauCeti.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.LinearAlgebra.AffineSpace.Transverse
import TauCeti.RingTheory.MvPolynomial.SurfaceThroughLines

/-!
# Examples for degree reduction

The theorem of degree reduction
(`TauCeti.exists_ne_zero_totalDegree_le_div_lines_subset_zeroLocus`) puts `L` lines of `K³`, each
with at least `A` points on other lines of the family, in the zero set of a nonzero polynomial of
total degree at most `3 L / A`. Two families of lines test its hypothesis and its bound.

* **The rulings of a quadric.** For distinct `a 1, …, a m` in `K`, the `2 m` lines
  `{x₀ = a i, x₂ = a i x₁}` and `{x₁ = a j, x₂ = a j x₀}` lie in the zero set of `X₀ X₁ - X₂`. Each
  contains exactly `m` points on other lines of the family
  (`TauCeti.QuadricRuling.ncard_setOf_mem_and_exists_mem`). So `L / A = 2` for every `m`, and the
  polynomial `X₀ X₁ - X₂` has total degree two
  (`TauCeti.QuadricRuling.totalDegree_X_mul_X_sub_X`), however large `m` is.
* **Concurrent lines.** If all lines pass through one point, then that point is the only one on two
  lines (`TauCeti.setOf_mem_and_exists_mem_eq_singleton_of_forall_mem`). So `A = 1`, although each
  line meets all the others: the theorem counts points, not lines.
-/

public section

open MvPolynomial Set

namespace TauCeti

variable {K : Type*} [Field K]

/-- For lines through one point `p`, the only point of a line of the family that lies on another
line is `p`: the hypothesis of degree reduction holds with `A = 1` and with no larger `A`, however
many lines there are. -/
theorem setOf_mem_and_exists_mem_eq_singleton_of_forall_mem {σ ι : Type*}
    {ℓ : ι → AffineSubspace K (σ → K)} (hℓ : ∀ i, Module.finrank K (ℓ i).direction = 1)
    {p : σ → K} (hp : ∀ i, p ∈ ℓ i) {i j : ι} (hij : ℓ j ≠ ℓ i) :
    {y | y ∈ ℓ i ∧ ∃ j, ℓ j ≠ ℓ i ∧ y ∈ ℓ j} = {p} := by
  refine subset_antisymm (fun y hy ↦ ?_) (singleton_subset_iff.2 ⟨hp i, j, hij, hp j⟩)
  obtain ⟨hyi, k, hk, hyk⟩ := hy
  exact AffineSubspace.subsingleton_inter_of_finrank_direction_eq_one (hℓ i) (hℓ k) hk.symm
    ⟨hyi, hyk⟩ ⟨hp i, hp k⟩

namespace QuadricRuling

variable {ι : Type*} (a : ι → K)

/-- The lines `{x₀ = a i, x₂ = a i x₁}` and `{x₁ = a i, x₂ = a i x₀}` of the two rulings of the
quadric `x₀ x₁ = x₂`. -/
def line : ι ⊕ ι → AffineSubspace K (Fin 3 → K)
  | .inl i => .mk' ![a i, 0, 0] (K ∙ ![0, 1, a i])
  | .inr i => .mk' ![0, a i, 0] (K ∙ ![1, 0, a i])

@[simp]
theorem mem_line_inl {i : ι} {x : Fin 3 → K} :
    x ∈ line a (.inl i) ↔ x 0 = a i ∧ x 2 = a i * x 1 := by
  rw [line, AffineSubspace.mem_mk'_span_singleton_iff]
  constructor
  · rintro ⟨t, rfl⟩
    simp [mul_comm]
  · rintro ⟨h₀, h₂⟩
    refine ⟨x 1, funext fun k ↦ ?_⟩
    fin_cases k <;> simp [h₀, h₂, mul_comm]

@[simp]
theorem mem_line_inr {i : ι} {x : Fin 3 → K} :
    x ∈ line a (.inr i) ↔ x 1 = a i ∧ x 2 = a i * x 0 := by
  rw [line, AffineSubspace.mem_mk'_span_singleton_iff]
  constructor
  · rintro ⟨t, rfl⟩
    simp [mul_comm]
  · rintro ⟨h₁, h₂⟩
    refine ⟨x 0, funext fun k ↦ ?_⟩
    fin_cases k <;> simp [h₁, h₂, mul_comm]

/-- The members of the two rulings are lines. -/
theorem finrank_direction_line (c : ι ⊕ ι) : Module.finrank K (line a c).direction = 1 := by
  rcases c with i | i <;> rw [line, AffineSubspace.direction_mk'] <;>
    refine finrank_span_singleton fun h ↦ ?_
  · simpa using congrFun h 1
  · simpa using congrFun h 0

/-- The lines of the two rulings lie in the zero set of `X₀ X₁ - X₂`. -/
theorem line_subset_zeroLocus (c : ι ⊕ ι) :
    (line a c : Set (Fin 3 → K)) ⊆ zeroLocus K (Ideal.span {(X 0 * X 1 - X 2 :
      MvPolynomial (Fin 3) K)}) := by
  intro x hx
  rcases c with i | i <;> simp at hx <;> simp [zeroLocus_span, hx, mul_comm]

/-- The polynomial `X₀ X₁ - X₂` has total degree two. -/
theorem totalDegree_X_mul_X_sub_X : (X 0 * X 1 - X 2 : MvPolynomial (Fin 3) K).totalDegree = 2 := by
  have h : (X 0 * X 1 : MvPolynomial (Fin 3) K).totalDegree = 2 := by
    rw [totalDegree_mul_of_isDomain (X_ne_zero 0) (X_ne_zero 1), totalDegree_X, totalDegree_X]
  rw [sub_eq_add_neg, totalDegree_add_eq_left_of_totalDegree_lt (by simp [h, totalDegree_neg]), h]

/-- The points of a line of the first ruling on other lines of the family are its intersection
points with the lines of the second ruling. -/
theorem setOf_mem_and_exists_mem_inl_eq_range (ha : Function.Injective a) (i : ι) :
    {y | y ∈ line a (.inl i) ∧ ∃ c, line a c ≠ line a (.inl i) ∧ y ∈ line a c} =
      range fun j ↦ ![a i, a j, a i * a j] := by
  ext y
  simp only [mem_ofPred_eq, mem_range, Sum.exists, mem_line_inl, mem_line_inr]
  constructor
  · rintro ⟨⟨h₀, h₂⟩, ⟨k, hk, h, -⟩ | ⟨j, -, h, -⟩⟩
    · exact absurd (congrArg (line a ∘ Sum.inl) (ha (h.symm.trans h₀))) hk
    · refine ⟨j, funext fun k ↦ ?_⟩
      fin_cases k <;> simp [h₀, h₂, h]
  · rintro ⟨j, rfl⟩
    refine ⟨by simp, .inr ⟨j, fun h ↦ ?_, by simp [mul_comm]⟩⟩
    -- The line of the second ruling contains two points with distinct first coordinates.
    have h₀ : ![0, a j, 0] ∈ line a (.inl i) := h ▸ by simp
    have h₁ : ![1, a j, a j] ∈ line a (.inl i) := h ▸ by simp
    simp only [mem_line_inl, Matrix.cons_val_zero] at h₀ h₁
    exact zero_ne_one (h₀.1.trans h₁.1.symm)

/-- The points of a line of the second ruling on other lines of the family are its intersection
points with the lines of the first ruling. -/
theorem setOf_mem_and_exists_mem_inr_eq_range (ha : Function.Injective a) (i : ι) :
    {y | y ∈ line a (.inr i) ∧ ∃ c, line a c ≠ line a (.inr i) ∧ y ∈ line a c} =
      range fun j ↦ ![a j, a i, a i * a j] := by
  ext y
  simp only [mem_ofPred_eq, mem_range, Sum.exists, mem_line_inl, mem_line_inr]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, ⟨j, -, h, -⟩ | ⟨k, hk, h, -⟩⟩
    · refine ⟨j, funext fun k ↦ ?_⟩
      fin_cases k <;> simp [h₁, h₂, h]
    · exact absurd (congrArg (line a ∘ Sum.inr) (ha (h.symm.trans h₁))) hk
  · rintro ⟨j, rfl⟩
    refine ⟨by simp, .inl ⟨j, fun h ↦ ?_, by simp [mul_comm]⟩⟩
    have h₀ : ![a j, 0, 0] ∈ line a (.inr i) := h ▸ by simp
    have h₁ : ![a j, 1, a j] ∈ line a (.inr i) := h ▸ by simp
    simp only [mem_line_inr, Matrix.cons_val_one, Matrix.cons_val_zero] at h₀ h₁
    exact zero_ne_one (h₀.1.trans h₁.1.symm)

/-- For `m` distinct parameters, each of the `2 m` lines contains exactly `m` points on other lines
of the family. -/
theorem ncard_setOf_mem_and_exists_mem (ha : Function.Injective a) (c : ι ⊕ ι) :
    {y | y ∈ line a c ∧ ∃ d, line a d ≠ line a c ∧ y ∈ line a d}.ncard = Nat.card ι := by
  rcases c with i | i
  · rw [setOf_mem_and_exists_mem_inl_eq_range a ha, ncard_range_of_injective fun j k h ↦
      ha (by simpa using congrFun h 1)]
  · rw [setOf_mem_and_exists_mem_inr_eq_range a ha, ncard_range_of_injective fun j k h ↦
      ha (by simpa using congrFun h 0)]

end QuadricRuling

end TauCeti
