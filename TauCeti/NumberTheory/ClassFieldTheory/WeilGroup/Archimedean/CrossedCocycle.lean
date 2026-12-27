/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.CrossedCocycle.Splitting
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Archimedean.Galois

/-!
# Crossed cocycles on the real Weil group

A cocycle is determined by its restriction to the complex subgroup and its value at
`j`. For actions through the Galois quotient, the two Weil relations suffice to
construct a cocycle from these data.
-/

public section

namespace TauCeti.ClassFieldTheory.WeilGroupReal

variable {H : Type*} [Group H]

/-- Agreement on the complex subgroup and on `j` determines a crossed cocycle for any action. -/
theorem crossedCocycle_ext {α : WeilGroupReal →* MulAut H} {c d : CrossedCocycle α}
    (hz : ∀ z, c (includeComplex z) = d (includeComplex z)) (hj : c j = d j) : c = d := by
  apply CrossedCocycle.toSemidirectHom_injective (β := α) (η := MonoidHom.id _)
  refine hom_ext (MonoidHom.ext fun z ↦ ?_) ?_
  · ext1 <;> simp [hz]
  · ext1 <;> simp [hj]

variable (β : Gal(ℂ/ℝ) →* MulAut H) (f : ℂˣ →* H) (J : H)
  (hJ : J * β Complex.conjAe J = f (-1))
  (hf : ∀ z, J * β Complex.conjAe (f z) = f (star z) * J)

/-- Extend a homomorphism on the complex subgroup by assigning `J` to `j`, using the
square and conjugation relations in the semidirect product. -/
noncomputable def crossedCocycleOfJ :
    CrossedCocycle (β.comp (toGalois : WeilGroupReal →* Gal(ℂ/ℝ))) :=
  .ofSemidirectHom
    (lift (SemidirectProduct.inl.comp f) ⟨J, Complex.conjAe⟩
      (by
        rw [sq]
        ext1
        · simpa only [SemidirectProduct.mul_left, MonoidHom.comp_apply,
            SemidirectProduct.left_inl] using hJ
        · ext z
          simp)
      fun z ↦ by
        ext1
        · simpa only [SemidirectProduct.mul_left, MonoidHom.comp_apply,
            SemidirectProduct.left_inl, SemidirectProduct.right_inl, map_one,
            MulAut.one_apply] using hf z
        · simp)
    (hom_ext (by ext; simp) (by simp))

@[simp]
theorem crossedCocycleOfJ_includeComplex (z : ℂˣ) :
    crossedCocycleOfJ β f J hJ hf (includeComplex z) = f z := by
  simp [crossedCocycleOfJ]

@[simp]
theorem crossedCocycleOfJ_j : crossedCocycleOfJ β f J hJ hf j = J := by
  simp [crossedCocycleOfJ]

end TauCeti.ClassFieldTheory.WeilGroupReal
