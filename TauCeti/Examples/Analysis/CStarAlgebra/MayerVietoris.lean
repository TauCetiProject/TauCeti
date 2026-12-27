/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Cone.KTheory
public import TauCeti.Analysis.CStarAlgebra.Pullback.MayerVietoris.Basic

/-!
# Checks for the Mayer–Vietoris sequence of a pullback of C⋆-algebras

* Let `D` consist of two cones over a C⋆-algebra `C`, glued along evaluation at the end point. The
  cones have trivial `K`-theory, so the boundary maps `K₀(C) → K₁(D)` and `K₁(C) → K₀(D)` of the
  Mayer–Vietoris sequence are isomorphisms. In particular the boundary maps are not zero in general.
* If `φ : A → C` is surjective and the `K`-groups of the base `C` vanish, for instance because
  `C = 0` and `D = A × B`, then `K₀(D) → K₀(A) × K₀(B)` is an isomorphism.
-/

public section

namespace TauCeti.CStarPullback

section Cones

variable {C : Type*} [NonUnitalCStarAlgebra C]

/-- The boundary map `K₀(C) → K₁(D)` is an isomorphism when `D` consists of two cones over `C` glued
along `C`. -/
example : Function.Bijective (exponentialBoundary (CStarCone.evalOne (A := C))
    (CStarCone.evalOne (A := C)) CStarCone.evalOne_surjective) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := (exact_sub_exponentialBoundary _ _ x).1 hx
    rw [Subsingleton.elim z 0, map_zero]
  · exact (exact_exponentialBoundary_prod _ _ y).1 (Subsingleton.elim _ _)

/-- The boundary map `K₁(C) → K₀(D)` is an isomorphism when `D` consists of two cones over `C` glued
along `C`. -/
example : Function.Bijective (indexBoundary (CStarCone.evalOne (A := C))
    (CStarCone.evalOne (A := C)) CStarCone.evalOne_surjective) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := (exact_sub_indexBoundary _ _ x).1 hx
    rw [Subsingleton.elim z 0, map_zero]
  · exact (exact_indexBoundary_prod _ _ y).1 (Subsingleton.elim _ _)

end Cones

/-- Over a base with trivial `K`-groups, `K₀` of the pullback of a surjection `φ : A → C` and
`ψ : B → C` is the direct sum of `K₀(A)` and `K₀(B)`. -/
example {A B C : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    [NonUnitalCStarAlgebra C] [Subsingleton (UnitizationKZero ℂ C)]
    [Subsingleton (UnitizationKOne ℂ C)] (φ : A →⋆ₙₐ[ℂ] C) (ψ : B →⋆ₙₐ[ℂ] C)
    (hφ : Function.Surjective φ) :
    Function.Bijective
      ((UnitizationKZero.map (fstHom φ ψ)).prod (UnitizationKZero.map (sndHom φ ψ))) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := (exact_indexBoundary_prod ψ hφ x).1 hx
    rw [Subsingleton.elim z 0, map_zero]
  · exact (exact_unitizationKZero_map_prod_sub φ ψ (.inl hφ) y).1 (Subsingleton.elim _ _)

end TauCeti.CStarPullback
