/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.GroupTheory.GroupExtension.ConjClasses
public import TauCeti.RingTheory.Norm.Units
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Centralizer
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugacy.Descent
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Det.Section
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.SpecialLinear
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Lift

/-!
# Conjugacy classes of `SL(n)` inside a conjugacy class of `GL(n)`

For `γ ∈ SL(n, R)`, `GroupExtension.conjClassesFiberEquiv` and the extension
`Matrix.SpecialLinearGroup.toGLExtension` of `Rˣ` by `SL(n, R)` identify the `SL(n, R)`-classes in
the `GL(n, R)`-class of `γ` with the cosets in `Rˣ` of the determinants of the centralizer of `γ`.
For a regular `γ` over a field, we use `Matrix.GeneralLinearGroup.map_det_centralizer_eq_normGroup`
to express the number of classes as a norm index.

## Main results

* `Matrix.SpecialLinearGroup.map_eq_mk_iff_map_toGL_eq_mk`: two elements of `SL(n, F)` are conjugate
  over an algebraically closed extension of `F` exactly when they are conjugate in `GL(n, F)`.
* `Matrix.SpecialLinearGroup.natCard_conjClasses_map_eq_index_normGroup`: the number of classes of
  `SL(n, F)` in the class of a regular `γ` over an algebraically closed extension.
-/

public section

open TauCeti

namespace Matrix.SpecialLinearGroup

variable {n F : Type*} [Fintype n] [DecidableEq n] [Field F]

/-- **Stable conjugacy in `SL(n)`.** Let `K` be an algebraically closed extension of `F`. A
conjugacy class of `SL(n, F)` lies in the class of `γ` over `K` exactly when it lies in the
`GL(n, F)`-conjugacy class of `γ`. -/
theorem map_eq_mk_iff_map_toGL_eq_mk (K : Type*) [Field K] [IsAlgClosed K] [Algebra F K]
    {c : ConjClasses (SpecialLinearGroup n F)} {γ : SpecialLinearGroup n F} :
    c.map (map (algebraMap F K)) = ConjClasses.mk (map (algebraMap F K) γ) ↔
      c.map toGL = ConjClasses.mk (toGL γ) := by
  obtain ⟨δ, rfl⟩ := ConjClasses.exists_rep c
  simp only [ConjClasses.map_mk, ConjClasses.mk_eq_mk_iff_isConj]
  rw [← isConj_toGL_iff, toGL_map, toGL_map, GeneralLinearGroup.isConj_map_iff]

/-- Let the minimal polynomial of `γ ∈ SL(n, F)` be its characteristic polynomial `χ`, and let `K`
be an algebraically closed extension of `F`. The number of conjugacy classes of `SL(n, F)` in the
conjugacy class of `γ` in `SL(n, K)` is the index in `Fˣ` of the norm group of `F[X] / (χ)`. -/
theorem natCard_conjClasses_map_eq_index_normGroup [Nonempty n] (K : Type*) [Field K]
    [IsAlgClosed K] [Algebra F K] {γ : SpecialLinearGroup n F}
    (hγ : minpoly F (γ : Matrix n n F) = (γ : Matrix n n F).charpoly) :
    Nat.card {c : ConjClasses (SpecialLinearGroup n F) //
      c.map (map (algebraMap F K)) = ConjClasses.mk (map (algebraMap F K) γ)} =
        (normGroup F (AdjoinRoot (γ : Matrix n n F).charpoly)).index := by
  have hdet := GeneralLinearGroup.map_det_centralizer_eq_normGroup (g := toGL γ)
    (by rw [coe_GL_coe_matrix]; exact hγ)
  rw [coe_GL_coe_matrix] at hdet
  have hcard := Nat.card_congr ((toGLExtension n F).conjClassesFiberEquiv γ)
  rw [toGLExtension_inl, toGLExtension_rightHom, ← Subgroup.index_eq_card, hdet] at hcard
  exact (Nat.card_congr (.subtypeEquivRight fun _ ↦ map_eq_mk_iff_map_toGL_eq_mk K)).trans hcard

end Matrix.SpecialLinearGroup
