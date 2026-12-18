/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Defs
public import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# The dual of a homological complex of modules

A homological complex `K` of `R`-modules of shape `c` has a dual complex
`HomologicalComplex.dual K` of the opposite shape `c.symm`, with the same indices: in degree `i`
it has the linear forms on `K.X i`, and its differential `(K^∨)ᵢ → (K^∨)ⱼ` is the transpose
`f ↦ f ∘ d` of the differential `K.X j → K.X i`, with no sign (`HomologicalComplex.dual_d_apply`).

Since `(ComplexShape.up α).symm` is definitionally `ComplexShape.down α`, the dual of a cochain
complex is a chain complex with the same indices, and conversely. The index type is arbitrary, so
cyclically graded complexes, such as `ZMod 8`-graded ones, are included. The `ℤ`-indexed dual
`ChainComplex.linearDual` of a chain complex is a different construction: it reverses the degrees
and carries the signs `d f = (-1)^(p + 1) f ∘ d`, which need the integer grading.

The terms of `K^∨` are the dual modules themselves, so that their elements are linear forms.
-/

public section

namespace HomologicalComplex

variable {R : Type*} [CommRing R] {ι : Type*} {c : ComplexShape ι}

/-- The **dual** `K^∨` of a homological complex `K` of `R`-modules of shape `c`: the complex of
shape `c.symm` with the linear forms on `K.X i` in degree `i`, and with differential
`(K^∨)ᵢ → (K^∨)ⱼ` the transpose of `d : K.X j → K.X i`. It is an abbreviation whose terms are the
dual modules themselves, so its elements are linear forms. -/
abbrev dual (K : HomologicalComplex (ModuleCat R) c) : HomologicalComplex (ModuleCat R) c.symm where
  X i := ModuleCat.of R (Module.Dual R (K.X i))
  d i j := ModuleCat.ofHom (K.d j i).hom.dualMap
  shape i j h := by
    rw [K.shape j i h]
    ext f x
    simp
  d_comp_d' i j k _ _ := by
    ext f x
    simp [LinearMap.dualMap_apply, HomologicalComplex.d_comp_d_apply]

/-- The differential of the dual complex is the transpose of the differential:
`(d f) x = f (d x)`. Not `@[simp]`: `simp` already proves it, since the abbreviation unfolds. -/
theorem dual_d_apply (K : HomologicalComplex (ModuleCat R) c) (i j : ι)
    (f : K.dual.X i) (x : K.X j) :
    (K.dual.d i j).hom f x = f ((K.d j i).hom x) :=
  (rfl)

end HomologicalComplex
