/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import TauCeti.CategoryTheory.GrothendieckGroup.EulerCharacteristic

/-!
# Alternating classes of a homological functor

Let `F : C ⥤ A` be a homological functor from a pretriangulated category to an essentially small
abelian category, equipped with a shift sequence, so that `F.shift n` is its cohomology in degree
`n`. A distinguished triangle `X ⟶ Y ⟶ Z ⟶ X⟦1⟧` then has a long exact sequence
`⋯ ⟶ Fⁿ X ⟶ Fⁿ Y ⟶ Fⁿ Z ⟶ Fⁿ⁺¹ X ⟶ ⋯` (Mathlib's `Functor.homologySequence_exact₁`,
`Functor.homologySequence_exact₂` and `Functor.homologySequence_exact₃`). Cutting it at the kernels
of the maps `Fⁿ X ⟶ Fⁿ Y` and telescoping shows that the alternating class `∑ₙ (-1)ⁿ [Fⁿ X]` in
abelian `K₀` is additive on distinguished triangles, provided the vertices have cohomology in only
finitely many degrees.

This is the triangle additivity behind the comparisons of triangulated `K₀` with abelian `K₀`
through cohomology: the cohomology of the bounded derived category
(`TauCeti.AbelianK0.boundedDerivedK0Equiv`) and the heart-valued cohomology of a bounded
t-structure (`CategoryTheory.Triangulated.TStructure.heartK0Equiv`).

## Main results

* `TauCeti.AbelianK0.sum_negOnePow_of_shift_obj_eq_of_isZero`: enlarging the finite set of degrees
  beyond the support of the cohomology does not change the alternating class.
* `TauCeti.AbelianK0.sum_negOnePow_of_shift_obj_of_distTriang`: the alternating class of the
  cohomology is additive on distinguished triangles.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe w

variable {C A : Type*} [Category* C] [Category* A] [Abelian A] [EssentiallySmall.{w} A]

namespace AbelianK0

/-- In an exact sequence `X₁ ⟶ X₂ ⟶ X₃`, the class of `X₁` is the sum of the classes of the two
kernels. -/
private lemma of_kernel_add_of_kernel_of_exact {S : ShortComplex A} (hS : S.Exact) :
    (of (kernel S.g) : AbelianK0 A) + of (kernel S.f) = of S.X₁ := by
  rw [of_kernel_add_of_kernel, of_eq_zero_of_isZero (S.exact_iff_isZero_homology.1 hS), zero_add]

variable [HasShift C ℤ] (F : C ⥤ A) [F.ShiftSequence ℤ]

/-- Enlarging a finite range of degrees beyond the support of the cohomology `F.shift n` of an
object does not change the alternating class of its cohomology. -/
theorem sum_negOnePow_of_shift_obj_eq_of_isZero (X : C) {s t : Finset ℤ}
    (hs : ∀ n ∉ s, IsZero ((F.shift n).obj X)) (ht : ∀ n ∉ t, IsZero ((F.shift n).obj X)) :
    ∑ n ∈ s, (n.negOnePow : ℤ) • of ((F.shift n).obj X) =
      ∑ n ∈ t, (n.negOnePow : ℤ) • of ((F.shift n).obj X) := by
  simpa only [finiteEulerSum_def] using
    finiteEulerSum_eq_of_eq_zero (fun n ↦ (of ((F.shift n).obj X) : AbelianK0 A))
      (fun n _ hn ↦ of_eq_zero_of_isZero (hs n hn)) (fun n _ hn ↦ of_eq_zero_of_isZero (ht n hn))

variable [HasZeroObject C] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [F.IsHomological]

/-- The degree-`n` relation behind additivity on a distinguished triangle: cutting the long exact
cohomology sequence at the kernels of `Fⁿ(T.mor₁)` and `Fⁿ⁺¹(T.mor₁)`. -/
private lemma of_shift_obj₁_add_of_shift_obj₃ {T : Triangle C} (hT : T ∈ distTriang C) (n : ℤ) :
    of ((F.shift n).obj T.obj₁) + of ((F.shift n).obj T.obj₃) =
      of ((F.shift n).obj T.obj₂) +
        (of (kernel ((F.shift n).map T.mor₁)) + of (kernel ((F.shift (n + 1)).map T.mor₁))) := by
  have h₁ := of_kernel_add_of_kernel_of_exact (F.homologySequence_exact₂ T hT n)
  have h₂ := of_kernel_add_of_kernel_of_exact (F.homologySequence_exact₃ T hT n (n + 1) rfl)
  have h₃ := of_kernel_add_of_kernel_of_exact (F.homologySequence_exact₁ T hT n (n + 1) rfl)
  dsimp only at h₁ h₂ h₃
  rw [← h₁, ← h₂, ← h₃]
  abel

/-- **The alternating class of the cohomology is additive on distinguished triangles.** For a
homological functor `F` with a shift sequence, a distinguished triangle `X ⟶ Y ⟶ Z ⟶ X⟦1⟧` and
finite sets `s₁`, `s₂`, `s₃` of degrees outside which the cohomology of `X`, `Y` and `Z` vanishes,
`∑ n ∈ s₂, (-1)ⁿ [Fⁿ Y] = ∑ n ∈ s₁, (-1)ⁿ [Fⁿ X] + ∑ n ∈ s₃, (-1)ⁿ [Fⁿ Z]` in abelian `K₀`. -/
theorem sum_negOnePow_of_shift_obj_of_distTriang {T : Triangle C} (hT : T ∈ distTriang C)
    {s₁ s₂ s₃ : Finset ℤ} (h₁ : ∀ n ∉ s₁, IsZero ((F.shift n).obj T.obj₁))
    (h₂ : ∀ n ∉ s₂, IsZero ((F.shift n).obj T.obj₂))
    (h₃ : ∀ n ∉ s₃, IsZero ((F.shift n).obj T.obj₃)) :
    ∑ n ∈ s₂, (n.negOnePow : ℤ) • of ((F.shift n).obj T.obj₂) =
      ∑ n ∈ s₁, (n.negOnePow : ℤ) • of ((F.shift n).obj T.obj₁) +
        ∑ n ∈ s₃, (n.negOnePow : ℤ) • of ((F.shift n).obj T.obj₃) := by
  -- Enclose `s₁ ∪ s₂ ∪ s₃` in an interval `[a, b]` whose end degrees `a` and `b + 1` lie outside
  -- it, so that the two end terms of the telescoping sum vanish.
  obtain ⟨M, hM⟩ := (s₁ ∪ s₂ ∪ s₃).bddBelow
  obtain ⟨N, hN⟩ := (s₁ ∪ s₂ ∪ s₃).bddAbove
  have hI : ∀ n ∉ Finset.Icc (M - 1) (max N (M - 1)), n ∉ s₁ ∪ s₂ ∪ s₃ := fun n hn h ↦ hn <|
    Finset.mem_Icc.2 ⟨by have := hM h; omega, le_max_of_le_left (hN h)⟩
  have hk : ∀ n ∉ s₁ ∪ s₂ ∪ s₃, IsZero (kernel ((F.shift n).map T.mor₁)) := fun n hn ↦
    IsZero.of_mono (kernel.ι _) (h₁ n fun h ↦ hn (by simp [h]))
  have ha : M - 1 ∉ s₁ ∪ s₂ ∪ s₃ := fun h ↦ by have := hM h; omega
  have hb : max N (M - 1) + 1 ∉ s₁ ∪ s₂ ∪ s₃ := fun h ↦ by have := hN h; omega
  rw [sum_negOnePow_of_shift_obj_eq_of_isZero F _ h₁ fun n hn ↦ h₁ n fun h ↦ hI n hn (by simp [h]),
    sum_negOnePow_of_shift_obj_eq_of_isZero F _ h₂ fun n hn ↦ h₂ n fun h ↦ hI n hn (by simp [h]),
    sum_negOnePow_of_shift_obj_eq_of_isZero F _ h₃ fun n hn ↦ h₃ n fun h ↦ hI n hn (by simp [h]),
    ← Finset.sum_add_distrib]
  have key : ∀ n : ℤ, (n.negOnePow : ℤ) • of ((F.shift n).obj T.obj₁) +
      (n.negOnePow : ℤ) • of ((F.shift n).obj T.obj₃) =
      (n.negOnePow : ℤ) • of ((F.shift n).obj T.obj₂) +
        (n.negOnePow : ℤ) • (of (kernel ((F.shift n).map T.mor₁)) +
          of (kernel ((F.shift (n + 1)).map T.mor₁))) := fun n ↦ by
    rw [← smul_add, ← smul_add, of_shift_obj₁_add_of_shift_obj₃ F hT]
  rw [Finset.sum_congr rfl fun n _ ↦ key n, Finset.sum_add_distrib]
  simp_rw [smul_add]
  rw [sum_Icc_negOnePow_smul_add (fun n ↦ of (kernel ((F.shift n).map T.mor₁))) _ _ (by omega),
    of_eq_zero_of_isZero (hk _ ha), of_eq_zero_of_isZero (hk _ hb)]
  simp

end AbelianK0

end TauCeti
