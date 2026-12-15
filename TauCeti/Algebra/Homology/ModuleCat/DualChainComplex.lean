/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Defs
public import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# The dual chain complex of a cochain complex of modules

A cochain complex `K` of `R`-modules, with `d : Kⁱ → Kⁱ⁺¹`, has a dual chain complex
`CochainComplex.dualChainComplex K` with the same indices: in degree `i` it has the linear forms
on `Kⁱ`, and its differential `(K^∨)ᵢ → (K^∨)ᵢ₋₁` is the transpose `f ↦ f ∘ d` of the differential
`Kⁱ⁻¹ → Kⁱ`, with no sign (`CochainComplex.dualChainComplex_d_apply`).

The index type is any additive right-cancellative semigroup with `1`, so cyclically graded
complexes, such as `ZMod 8`-graded ones, are included. The `ℤ`-indexed dual
`ChainComplex.linearDual` of a chain complex is a different construction: it reverses the degrees
and carries the signs `d f = (-1)^(p + 1) f ∘ d`, which need the integer grading.

The terms of `K^∨` are the dual modules themselves, so that their elements are linear forms.
-/

public section

namespace CochainComplex

variable {R : Type*} [CommRing R] {α : Type*} [AddRightCancelSemigroup α] [One α]

/-- The **dual chain complex** `K^∨` of a cochain complex `K` of `R`-modules: in degree `i` the
linear forms on `Kⁱ`, with differential `(K^∨)ᵢ → (K^∨)ⱼ` the transpose of `d : Kʲ → Kⁱ`. It is
an abbreviation whose terms are the dual modules themselves, so its elements are linear forms. -/
abbrev dualChainComplex (K : CochainComplex (ModuleCat R) α) : ChainComplex (ModuleCat R) α where
  X i := ModuleCat.of R (Module.Dual R (K.X i))
  d i j := ModuleCat.ofHom (K.d j i).hom.dualMap
  shape i j h := by
    rw [K.shape j i h]
    ext f x
    simp
  d_comp_d' i j k _ _ := by
    ext f x
    simp [LinearMap.dualMap_apply, HomologicalComplex.d_comp_d_apply]

/-- The differential of the dual chain complex is the transpose of the differential:
`(d f) x = f (d x)`. Not `@[simp]`: `simp` already proves it, since the abbreviation unfolds. -/
theorem dualChainComplex_d_apply (K : CochainComplex (ModuleCat R) α) (i j : α)
    (f : K.dualChainComplex.X i) (x : K.X j) :
    (K.dualChainComplex.d i j).hom f x = f ((K.d j i).hom x) :=
  (rfl)

end CochainComplex
