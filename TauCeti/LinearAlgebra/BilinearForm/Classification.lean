/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Diagonalization
import TauCeti.LinearAlgebra.BilinearForm.Isometry.WittExtension

/-!
# Classification of symmetric forms when every scalar is a square

A nondegenerate symmetric form over a field in which every element is a square is determined
by its dimension and whether it is alternating. The alternating case is Witt's extension
theorem for the zero subspace; the other case uses orthonormal bases. In particular this applies
over finite fields of characteristic two and separates the two kinds of symmetric pairing on
elementary abelian two-groups. Nondegenerate alternating forms are determined by the dimension
over every field.

## References

* J. Milnor, D. Husemoller, *Symmetric Bilinear Forms*, Chapter I.
-/

public section

namespace LinearMap.BilinForm

open Module

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  {B : LinearMap.BilinForm K V} {C : LinearMap.BilinForm K W}

/-- Nondegenerate alternating forms on spaces of the same dimension are equivalent, over any
field. -/
theorem IsAlt.equivalent_of_finrank_eq (hB : B.IsAlt) (hC : C.IsAlt) (hndB : B.Nondegenerate)
    (hndC : C.Nondegenerate) (hdim : finrank K V = finrank K W) : B.Equivalent C := by
  obtain ⟨e, -⟩ := hB.exists_isometryEquiv_extend hndB hC hndC hdim (S := ⊥) 0
    (Function.injective_of_subsingleton _) fun x y ↦ by simp [Subsingleton.elim x 0]
  exact ⟨e⟩

/-- Over a field in which every scalar is a square, nondegenerate symmetric forms of the
same dimension and the same alternation type are equivalent. -/
theorem IsSymm.equivalent_of_finrank_eq_of_isAlt_iff (hB : B.IsSymm) (hC : C.IsSymm)
    (hsq : ∀ a : K, IsSquare a) (hndB : B.Nondegenerate) (hndC : C.Nondegenerate)
    (hdim : finrank K V = finrank K W) (halt : B.IsAlt ↔ C.IsAlt) : B.Equivalent C := by
  by_cases hb : B.IsAlt
  · exact hb.equivalent_of_finrank_eq (halt.mp hb) hndB hndC hdim
  · exact hB.equivalent_of_finrank_eq hsq hndB (fun h ↦ (hb h).elim) hC hndC
      (fun h ↦ (hb (halt.mpr h)).elim) hdim

end LinearMap.BilinForm
