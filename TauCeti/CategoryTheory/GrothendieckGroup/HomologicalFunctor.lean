/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import TauCeti.CategoryTheory.GrothendieckGroup.EulerCharacteristic
import TauCeti.Algebra.Homology.EulerCharacteristic.HomologySequence

/-!
# Alternating classes of a homological functor

Let `F : C ⥤ A` be a homological functor from a pretriangulated category to an essentially small
abelian category, equipped with a shift sequence, so that `F.shift n` is its cohomology in degree
`n`. For an object `X` with cohomology in only finitely many degrees, the alternating class
`∑ₙ (-1)ⁿ [Fⁿ X]` in abelian `K₀` does not depend on the finite range of summation, and it is
additive on distinguished triangles whose vertices have cohomology in only finitely many degrees.

This is the triangle additivity behind the comparisons of triangulated `K₀` with abelian `K₀`
through cohomology: the cohomology of the bounded derived category
(`TauCeti.AbelianK0.boundedDerivedK0Equiv`) and the heart-valued cohomology of a bounded
t-structure (`CategoryTheory.Triangulated.TStructure.heartK0Equiv`).

## Main results

* `TauCeti.AbelianK0.sum_negOnePow_of_shift_obj_eq_of_isZero`: enlarging the finite set of degrees
  beyond the support of the cohomology does not change the alternating class.
* `CategoryTheory.ObjectProperty.IsAdditiveOn.sum_negOnePow_smul_shift_obj_of_distTriang`: the
  alternating sum of the values of an additive function on the cohomology is additive on
  distinguished triangles.
* `TauCeti.AbelianK0.sum_negOnePow_of_shift_obj_of_distTriang`: the alternating class of the
  cohomology is additive on distinguished triangles.
* `TauCeti.AbelianK0.sum_negOnePow_of_shift_obj_of_distTriang_of_prop`: the same in abelian `K₀` of
  the full subcategory of a class of objects which contains the cohomology.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe w

variable {C A : Type*} [Category* C] [Category* A] [Abelian A]

namespace AbelianK0

variable [HasShift C ℤ] (F : C ⥤ A) [F.ShiftSequence ℤ]

/-- Enlarging a finite range of degrees beyond the support of the cohomology `F.shift n` of an
object does not change the alternating class of its cohomology. -/
theorem sum_negOnePow_of_shift_obj_eq_of_isZero [EssentiallySmall.{w} A] (X : C) {s t : Finset ℤ}
    (hs : ∀ n ∉ s, IsZero ((F.shift n).obj X)) (ht : ∀ n ∉ t, IsZero ((F.shift n).obj X)) :
    ∑ n ∈ s, (n.negOnePow : ℤ) • of ((F.shift n).obj X) =
      ∑ n ∈ t, (n.negOnePow : ℤ) • of ((F.shift n).obj X) := by
  simpa only [finiteEulerSum_def] using
    finiteEulerSum_eq_of_eq_zero (fun n ↦ (of ((F.shift n).obj X) : AbelianK0 A))
      (fun n _ hn ↦ of_eq_zero_of_isZero (hs n hn)) (fun n _ hn ↦ of_eq_zero_of_isZero (ht n hn))

variable [HasZeroObject C] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [F.IsHomological]

/-- **Alternating sums of an additive function along the cohomology of a distinguished triangle.**
Let `F` be a homological functor with a shift sequence, `X ⟶ Y ⟶ Z ⟶ X⟦1⟧` a distinguished triangle
whose vertices have cohomology in a class `P` closed under kernels and cokernels, and `v` a function
additive on short exact sequences in `P`. For finite sets `s₁`, `s₂`, `s₃` of degrees outside which
the cohomology of `X`, `Y` and `Z` vanishes,
`∑ n ∈ s₂, (-1)ⁿ v (Fⁿ Y) = ∑ n ∈ s₁, (-1)ⁿ v (Fⁿ X) + ∑ n ∈ s₃, (-1)ⁿ v (Fⁿ Z)`. -/
theorem _root_.CategoryTheory.ObjectProperty.IsAdditiveOn.sum_negOnePow_smul_shift_obj_of_distTriang
    {P : ObjectProperty A} [P.IsClosedUnderKernels] [P.IsClosedUnderCokernels] {G : Type*}
    [AddCommGroup G] {v : A → G} (hv : P.IsAdditiveOn v) {T : Triangle C} (hT : T ∈ distTriang C)
    (hP₁ : ∀ n, P ((F.shift n).obj T.obj₁)) (hP₂ : ∀ n, P ((F.shift n).obj T.obj₂))
    (hP₃ : ∀ n, P ((F.shift n).obj T.obj₃)) {s₁ s₂ s₃ : Finset ℤ}
    (h₁ : ∀ n ∉ s₁, IsZero ((F.shift n).obj T.obj₁))
    (h₂ : ∀ n ∉ s₂, IsZero ((F.shift n).obj T.obj₂))
    (h₃ : ∀ n ∉ s₃, IsZero ((F.shift n).obj T.obj₃)) :
    ∑ n ∈ s₂, (n.negOnePow : ℤ) • v ((F.shift n).obj T.obj₂) =
      ∑ n ∈ s₁, (n.negOnePow : ℤ) • v ((F.shift n).obj T.obj₁) +
        ∑ n ∈ s₃, (n.negOnePow : ℤ) • v ((F.shift n).obj T.obj₃) :=
  hv.sum_negOnePow_smul_X₂_of_exact (F.homologySequence_exact₂ T hT)
    (fun n ↦ F.homologySequence_exact₃ T hT n (n + 1) rfl)
    (fun n ↦ F.homologySequence_exact₁ T hT n (n + 1) rfl) hP₁ hP₂ hP₃ h₁ h₂ h₃

/-- **The alternating class of the cohomology in `K₀` of a subcategory is additive on distinguished
triangles.** Let `F` be a homological functor with a shift sequence, and let
`X ⟶ Y ⟶ Z ⟶ X⟦1⟧` be a distinguished triangle whose vertices have cohomology in a class `P` which
contains zero and is closed under kernels, cokernels and finite products. For finite sets `s₁`,
`s₂`, `s₃` of degrees outside which the cohomology of `X`, `Y` and `Z` vanishes,
`∑ n ∈ s₂, (-1)ⁿ [Fⁿ Y] = ∑ n ∈ s₁, (-1)ⁿ [Fⁿ X] + ∑ n ∈ s₃, (-1)ⁿ [Fⁿ Z]` in abelian `K₀` of the
full subcategory of `P`. -/
theorem sum_negOnePow_of_shift_obj_of_distTriang_of_prop {P : ObjectProperty A} [P.ContainsZero]
    [P.IsClosedUnderKernels] [P.IsClosedUnderCokernels] [P.IsClosedUnderFiniteProducts]
    [EssentiallySmall.{w} P.FullSubcategory] {T : Triangle C} (hT : T ∈ distTriang C)
    (hP₁ : ∀ n, P ((F.shift n).obj T.obj₁)) (hP₂ : ∀ n, P ((F.shift n).obj T.obj₂))
    (hP₃ : ∀ n, P ((F.shift n).obj T.obj₃)) {s₁ s₂ s₃ : Finset ℤ}
    (h₁ : ∀ n ∉ s₁, IsZero ((F.shift n).obj T.obj₁))
    (h₂ : ∀ n ∉ s₂, IsZero ((F.shift n).obj T.obj₂))
    (h₃ : ∀ n ∉ s₃, IsZero ((F.shift n).obj T.obj₃)) :
    ∑ n ∈ s₂, (n.negOnePow : ℤ) • (of ⟨_, hP₂ n⟩ : AbelianK0 P.FullSubcategory) =
      ∑ n ∈ s₁, (n.negOnePow : ℤ) • of ⟨_, hP₁ n⟩ +
        ∑ n ∈ s₃, (n.negOnePow : ℤ) • of ⟨_, hP₃ n⟩ := by
  obtain ⟨v, hv, hvP⟩ := exists_isAdditiveOn_of.{w} P
  simp only [← hvP]
  exact hv.sum_negOnePow_smul_shift_obj_of_distTriang F hT hP₁ hP₂ hP₃ h₁ h₂ h₃

variable [EssentiallySmall.{w} A]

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
  have hv : (⊤ : ObjectProperty A).IsAdditiveOn (of : A → AbelianK0 A) :=
    (ObjectProperty.isAdditiveOn_iff _ _).2 fun _ hS _ _ _ ↦ of_shortExact hS
  exact hv.sum_negOnePow_smul_shift_obj_of_distTriang F hT (fun _ ↦ trivial) (fun _ ↦ trivial)
    (fun _ ↦ trivial) h₁ h₂ h₃

end AbelianK0

end TauCeti
