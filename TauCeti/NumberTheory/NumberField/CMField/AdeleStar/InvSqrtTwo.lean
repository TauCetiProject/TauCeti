/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar

/-!
# The infinite adele `1/√2` of a totally complex field

Every infinite place `w` of a totally complex field `E`, for instance a CM field, is complex, so
its completion `E_w` is identified with `ℂ` by the embedding `E_w → ℂ` attached to `w`
(`NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex`). The infinite adele
`NumberField.InfiniteAdeleRing.invSqrtTwo E` has component `1/√2` at every infinite place, read in
`ℂ` through these identifications. When `E` is a CM field, with the conjugation of the infinite
adeles (`NumberField.IsCMField.infiniteAdeleConj`) it satisfies `2 · conj r · r = 1`
(`NumberField.InfiniteAdeleRing.two_mul_star_invSqrtTwo_mul_self`), which makes
`r · (1, −1; 1, 1)` a unitary matrix over the infinite adeles.
-/

public section
noncomputable section

open NumberField ComplexConjugate

namespace NumberField.InfiniteAdeleRing

variable (E : Type*) [Field E]

section IsTotallyComplex

variable [IsTotallyComplex E]

/-- The infinite adele `1/√2` of a totally complex field `E`: at every infinite place `w`, which
is complex, its component is the element of the completion `E_w` sent to `1/√2` by the embedding
`E_w ≃ ℂ` attached to `w`. -/
def invSqrtTwo : InfiniteAdeleRing E := fun w ↦
  (InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)).symm
    ((√2)⁻¹ : ℝ)

/-- The component of `invSqrtTwo E` at an infinite place `w`, read in `ℂ` through `w`, is `1/√2`. -/
@[simp]
theorem extensionEmbedding_invSqrtTwo (w : InfinitePlace E) :
    InfinitePlace.Completion.extensionEmbedding w (invSqrtTwo E w) = ((√2)⁻¹ : ℝ) := by
  rw [invSqrtTwo, ← InfinitePlace.Completion.ringEquivComplexOfIsComplex_apply
    (IsTotallyComplex.isComplex w), RingEquiv.apply_symm_apply]

end IsTotallyComplex

variable [NumberField E] [IsCMField E]

/-- **`2 · conj r · r = 1`** for the infinite adele `r = 1/√2`. -/
theorem two_mul_star_invSqrtTwo_mul_self : 2 * (star (invSqrtTwo E) * invSqrtTwo E) = 1 := by
  funext w
  apply (InfinitePlace.Completion.isometry_extensionEmbedding w).injective
  rw [Pi.mul_apply, Pi.mul_apply, Pi.ofNat_apply, map_mul, map_mul, extensionEmbedding_star_apply,
    extensionEmbedding_invSqrtTwo, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt zero_le_two, Pi.one_apply, map_one, map_ofNat]
  push_cast
  norm_num

/-- **`2 · r · conj r = 1`** for the infinite adele `r = 1/√2`. -/
theorem two_mul_invSqrtTwo_mul_star_self : 2 * (invSqrtTwo E * star (invSqrtTwo E)) = 1 := by
  rw [mul_comm (invSqrtTwo E), two_mul_star_invSqrtTwo_mul_self]

end NumberField.InfiniteAdeleRing
