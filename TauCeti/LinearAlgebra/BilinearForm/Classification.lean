/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Diagonalization
import TauCeti.LinearAlgebra.BilinearForm.Basic
import TauCeti.LinearAlgebra.BilinearForm.Isometry.WittExtension
import TauCeti.LinearAlgebra.SesquilinearForm.Basic

/-!
# Classification of symmetric and alternating forms by dimension

All spaces in this file are finite-dimensional.

A nondegenerate symmetric form on a finite-dimensional space over a field in which every element is
a square is determined by the dimension and whether it is alternating. The alternating case is
Witt's extension theorem for the zero subspace; the other case uses orthonormal bases. In particular
this applies over finite fields of characteristic two and separates the two kinds of symmetric
pairing on finite elementary abelian two-groups. Nondegenerate alternating forms on
finite-dimensional spaces are determined by the dimension over every field.

Away from characteristic two the symmetric and the alternating case can be stated together, for
forms with `B y x = ε * B x y`: here `ε = 1` for a nonzero symmetric form and `ε = -1` for a nonzero
alternating one.

## References

* J. Milnor, D. Husemoller, *Symmetric Bilinear Forms*, Chapter I.
-/

public section

namespace LinearMap.BilinForm

open Module

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  {B : LinearMap.BilinForm K V} {C : LinearMap.BilinForm K W}

/-- Nondegenerate alternating forms on finite-dimensional spaces of the same dimension are
equivalent, over any field. -/
theorem IsAlt.equivalent_of_finrank_eq (hB : B.IsAlt) (hC : C.IsAlt) (hndB : B.Nondegenerate)
    (hndC : C.Nondegenerate) (hdim : finrank K V = finrank K W) : B.Equivalent C := by
  obtain ⟨e, -⟩ := hB.exists_isometryEquiv_extend hndB hC hndC hdim (S := ⊥) 0
    (Function.injective_of_subsingleton _) fun x y ↦ by simp [Subsingleton.elim x 0]
  exact ⟨e⟩

/-- Over a field in which every scalar is a square, nondegenerate symmetric forms on
finite-dimensional spaces of the same dimension are equivalent if they have the same alternation
type. -/
theorem IsSymm.equivalent_of_finrank_eq_of_isAlt_iff (hB : B.IsSymm) (hC : C.IsSymm)
    (hsq : ∀ a : K, IsSquare a) (hndB : B.Nondegenerate) (hndC : C.Nondegenerate)
    (hdim : finrank K V = finrank K W) (halt : B.IsAlt ↔ C.IsAlt) : B.Equivalent C := by
  by_cases hb : B.IsAlt
  · exact hb.equivalent_of_finrank_eq (halt.mp hb) hndB hndC hdim
  · exact hB.equivalent_of_finrank_eq hsq hndB (fun h ↦ (hb h).elim) hC hndC
      (fun h ↦ (hb (halt.mpr h)).elim) hdim

/-- Let `B` and `C` be nondegenerate forms on finite-dimensional spaces of the same dimension, with
`B y x = ε * B x y` and `C y x = ε * C x y` for the same scalar `ε`. If `2 ≠ 0` and every scalar is
a square, then `B` and `C` are equivalent. -/
theorem equivalent_of_finrank_eq_of_apply_eq_mul {ε : K} (h2 : (2 : K) ≠ 0)
    (hsq : ∀ a : K, IsSquare a) (hndB : B.Nondegenerate) (hndC : C.Nondegenerate)
    (hdim : finrank K V = finrank K W) (hB : ∀ x y, B y x = ε * B x y)
    (hC : ∀ x y, C y x = ε * C x y) : B.Equivalent C := by
  rcases subsingleton_or_nontrivial V with _ | _
  · -- Every form on the zero space is alternating.
    have : Subsingleton W := finrank_zero_iff.mp (hdim ▸ finrank_zero_of_subsingleton)
    exact IsAlt.equivalent_of_finrank_eq (fun x ↦ by simp [Subsingleton.elim x 0])
      (fun x ↦ by simp [Subsingleton.elim x 0]) hndB hndC hdim
  obtain ⟨x, y, hy⟩ : ∃ x y, B x y ≠ 0 := by
    by_contra! h
    exact hndB.ne_zero (LinearMap.ext₂ h)
  have hε : ε * ε = 1 := mul_right_cancel₀ hy (by rw [mul_assoc, ← hB, ← hB, one_mul])
  rcases mul_self_eq_one_iff.mp hε with rfl | rfl
  · have hsB : B.IsSymm := isSymm_def.mpr fun x y ↦ by simp [hB x y]
    have hsC : C.IsSymm := isSymm_def.mpr fun x y ↦ by simp [hC x y]
    have h2' : IsLeftRegular (2 : K) := (IsRegular.of_ne_zero h2).left
    exact hsB.equivalent_of_finrank_eq hsq hndB
      (TauCeti.BilinForm.eq_zero_of_isSymm_of_isAlt h2' hsB) hsC hndC
      (TauCeti.BilinForm.eq_zero_of_isSymm_of_isAlt h2' hsC) hdim
  · have h2' (a b : K) (h : 2 • a = 2 • b) : a = b := by simpa [nsmul_eq_mul, h2] using h
    exact IsAlt.equivalent_of_finrank_eq
      (LinearMap.IsAlt.of_neg_eq_flip h2' fun x y ↦ by rw [hB x y, neg_one_mul])
      (LinearMap.IsAlt.of_neg_eq_flip h2' fun x y ↦ by rw [hC x y, neg_one_mul]) hndB hndC hdim

end LinearMap.BilinForm
