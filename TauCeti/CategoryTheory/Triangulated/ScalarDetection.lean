/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Submonoid.Membership
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Triangulated.Orthogonal
import TauCeti.CategoryTheory.Linear.Endomorphism
import TauCeti.CategoryTheory.ObjectProperty.Orthogonal

/-!
# Detection of zero objects after reduction and after inversion of scalars

Let `C` be an `R`-linear triangulated category and let `r` be a scalar. The reduction of an object
`X` modulo `r` is the cone of `r • 𝟙 X`. If it is zero, then `r` acts on `X` as an isomorphism. The
object `X` vanishes after inversion of `r` if each morphism from a shift of a weak generator to `X`
is zero after multiplication by a power of `r`. If both conditions are true, then `X` is zero.

This file proves the criterion for a set `S` of scalars in place of `r`. With the cone of
a morphism `f` in place of `X`, the criterion shows that `f` is an isomorphism.

Fargues and Scholze use this argument to compare the algebra of excursion operators with the
invariant functions on the stack of L-parameters over `ℤ_ℓ`. They examine the cone of the comparison
after inversion of `ℓ` and after reduction modulo `ℓ`.

## Main results

* `TauCeti.isZero_iff_isZero_cone_smul_and_exists_smul_eq_zero`: the criterion for a set of scalars.
* `TauCeti.isZero_iff_isZero_cone_smul_and_exists_pow_smul_eq_zero`: the criterion for one scalar.
* `TauCeti.isIso₁_iff_isZero_cone_smul_and_exists_pow_smul_eq_zero`: the criterion for a
  morphism.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Section VIII.5](https://arxiv.org/abs/2102.13459)
-/

public section

open CategoryTheory Limits Pretriangulated

namespace TauCeti

variable {C : Type*} [Category* C] [Preadditive C] {R : Type*} [Semiring R] [Linear R C]

variable [HasShift C ℤ] {P : ObjectProperty C}

variable [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- **Detection by a set of scalars.** Let `P` be a class of weak generators, and let `S` be a set
of scalars. An object `X` is zero if and only if the cones of the multiplications by the elements of
`S` are zero, and each morphism from a shift of an object of `P` to `X` is killed by a product of
elements of `S`. -/
theorem isZero_iff_isZero_cone_smul_and_exists_smul_eq_zero
    (hP : (P.shiftClosure ℤ).rightOrthogonal ≤ IsZero) (S : Set R) {X : C} :
    IsZero X ↔
      (∀ s ∈ S, ∀ (Z : C) (g : X ⟶ Z) (h : Z ⟶ X⟦(1 : ℤ)⟧),
        Triangle.mk (s • 𝟙 X) g h ∈ distTriang C → IsZero Z) ∧
      ∀ K, P K → ∀ (n : ℤ) (f : K⟦n⟧ ⟶ X), ∃ s ∈ Submonoid.closure S, s • f = 0 := by
  refine ⟨fun hX ↦ ⟨fun s _ Z g h hT ↦ ?_, fun K _ n f ↦ ⟨1, one_mem _, hX.eq_of_tgt _ _⟩⟩,
    fun ⟨h₁, h₂⟩ ↦ isZero_of_forall_exists_smul_eq_zero (R := R) hP ?_⟩
  · exact Triangle.isZero₃_of_isIso₁ _ hT ⟨0, hX.eq_of_src _ _, hX.eq_of_src _ _⟩
  · rintro K' ⟨K, n, e, hK⟩ f
    obtain ⟨s, hs, hf⟩ := h₂ K hK n (e.inv ≫ f)
    have : IsIso (s • 𝟙 X) := Linear.isIso_smul_id_of_mem_closure (fun r hr ↦ by
      obtain ⟨Z, g, h, hT⟩ := distinguished_cocone_triangle (r • 𝟙 X)
      exact (Triangle.isZero₃_iff_isIso₁ _ hT).mp (h₁ r hr Z g h hT)) hs
    exact ⟨s, inferInstance, by rw [← cancel_epi e.inv, Linear.comp_smul, hf, comp_zero]⟩

/-- **Detection by one scalar.** An object `X` is zero if and only if its reduction modulo `r` is
zero and it vanishes after inversion of `r`. -/
theorem isZero_iff_isZero_cone_smul_and_exists_pow_smul_eq_zero
    (hP : (P.shiftClosure ℤ).rightOrthogonal ≤ IsZero) (r : R) {X Z : C} {g : X ⟶ Z}
    {h : Z ⟶ X⟦(1 : ℤ)⟧} (hT : Triangle.mk (r • 𝟙 X) g h ∈ distTriang C) :
    IsZero X ↔ IsZero Z ∧ ∀ K, P K → ∀ (n : ℤ) (f : K⟦n⟧ ⟶ X), ∃ m : ℕ, r ^ m • f = 0 := by
  rw [isZero_iff_isZero_cone_smul_and_exists_smul_eq_zero hP {r}]
  simp only [Set.mem_singleton_iff, forall_eq, Submonoid.mem_closure_singleton,
    exists_exists_eq_and]
  refine and_congr_left fun _ ↦ ⟨fun H ↦ H Z g h hT, fun hZ Z' g' h' hT' ↦ ?_⟩
  exact (Triangle.isZero₃_iff_isIso₁ _ hT').mpr ((Triangle.isZero₃_iff_isIso₁ _ hT).mp hZ)

/-- **Detection of isomorphisms.** A morphism with cone `T.obj₃` is an isomorphism if and only if
the reduction of the cone modulo `r` is zero and the cone vanishes after inversion of `r`. -/
theorem isIso₁_iff_isZero_cone_smul_and_exists_pow_smul_eq_zero
    (hP : (P.shiftClosure ℤ).rightOrthogonal ≤ IsZero) (r : R) {T : Triangle C}
    (hT : T ∈ distTriang C) {Z : C} {g : T.obj₃ ⟶ Z} {h : Z ⟶ T.obj₃⟦(1 : ℤ)⟧}
    (hZ : Triangle.mk (r • 𝟙 T.obj₃) g h ∈ distTriang C) :
    IsIso T.mor₁ ↔
      IsZero Z ∧ ∀ K, P K → ∀ (n : ℤ) (f : K⟦n⟧ ⟶ T.obj₃), ∃ m : ℕ, r ^ m • f = 0 := by
  rw [← T.isZero₃_iff_isIso₁ hT, isZero_iff_isZero_cone_smul_and_exists_pow_smul_eq_zero hP r hZ]

end TauCeti
