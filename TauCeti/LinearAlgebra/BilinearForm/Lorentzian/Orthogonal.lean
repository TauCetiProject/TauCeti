/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import TauCeti.LinearAlgebra.BilinearForm.CausalCharacter
public import TauCeti.LinearAlgebra.BilinearForm.Lorentzian.Basic

/-!
# Orthogonal complements of timelike vectors

The quadratic form of a Lorentzian form restricted to the orthogonal complement of a timelike
line is positive definite, so every nonzero vector in that complement is spacelike.
-/

public section

namespace LinearMap.BilinForm.IsLorentzian

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {b : LinearMap.BilinForm ℝ V} {v : V}

/-- For a Lorentzian form `b` and a timelike vector `v`, the restriction of `b` to the
orthogonal complement of the line spanned by `v` has positive definite quadratic form. -/
theorem posDef_restrict_orthogonal_span_singleton (hb : b.IsLorentzian) (hv : b.IsTimelike v) :
    (b.restrict (b.orthogonal (Submodule.span ℝ ({v} : Set V)))).toQuadraticMap.PosDef := by
  intro w hw
  have hvw : b v (w : V) = 0 :=
    (mem_orthogonal_iff.mp w.property) v (Submodule.mem_span_singleton_self v)
  have hw₀ : (w : V) ≠ 0 := by
    intro h
    exact hw (Subtype.ext h)
  have hpos : 0 < b (w : V) (w : V) :=
    hb.apply_self_pos_of_apply_eq_zero (isTimelike_iff.mp hv) hvw hw₀
  simpa only [BilinMap.toQuadraticMap_apply, restrict_apply, domRestrict_apply] using hpos

end LinearMap.BilinForm.IsLorentzian
