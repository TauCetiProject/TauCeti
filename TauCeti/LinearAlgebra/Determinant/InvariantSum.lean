/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant

/-!
# Determinants on invariant direct sums

Compute the determinant on an invariant subspace as a product on
complementary subspaces of it. All subspaces use the same ambient space.
-/

public section

namespace LinearMap

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
  {F : Module.End K V} {A B D : Submodule K V}

/-- On the direct sum of two finite free invariant subspaces, the determinant is
the product of the two restricted determinants. The ambient module may be infinite. -/
theorem det_restrict_eq_mul [Module.Free K A] [Module.Finite K A]
    [Module.Free K B] [Module.Finite K B]
    (ha : ∀ x ∈ A, F x ∈ A) (hb : ∀ x ∈ B, F x ∈ B) (hd : ∀ x ∈ D, F x ∈ D)
    (hi : Disjoint A B) (hs : A ⊔ B = D) :
    LinearMap.det (F.restrict hd) =
      LinearMap.det (F.restrict ha) * LinearMap.det (F.restrict hb) := by
  let f := A.subtype.coprod B.subtype
  have hf : Function.Injective f := by
    rw [← ker_eq_bot, ker_coprod_of_disjoint_range _ _ (by simpa using hi)]
    simp
  have he : range f = D := (Submodule.sup_eq_range A B).symm.trans hs
  let e := (LinearEquiv.ofInjective f hf).trans (LinearEquiv.ofEq _ _ he)
  rw [← LinearMap.det_prodMap, ← LinearMap.det_conj _ e]
  congr 1
  ext x
  obtain ⟨⟨y, z⟩, rfl⟩ := e.surjective x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  exact map_add F (y : V) (z : V)

/-- Equal invariant subspaces give equal determinants. -/
theorem det_restrict_congr (ha : ∀ x ∈ A, F x ∈ A) (hb : ∀ x ∈ B, F x ∈ B)
    (h : A = B) : LinearMap.det (F.restrict ha) = LinearMap.det (F.restrict hb) := by
  subst B
  rfl

end LinearMap
