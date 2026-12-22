/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Cone.KTheory
public import TauCeti.Analysis.CStarAlgebra.Projection.KZero.IndexMap.Exact

/-!
# `K₁` of a C⋆-algebra is `K₀` of its suspension

The cone extension `0 → SA → CA → A → 0` of a C⋆-algebra `A` has a contractible middle term, so
its index map is an isomorphism `K₁(A) ≃ K₀(SA)`
(`TauCeti.UnitizationKOne.suspensionEquiv`), natural in `A`
(`TauCeti.UnitizationKOne.suspensionEquiv_map`). It turns statements about `K₀` of all
C⋆-algebras into statements about `K₁`: a star homomorphism `φ` induces a bijection on `K₁`
exactly when its suspension `Sφ` induces a bijection on `K₀`
(`TauCeti.UnitizationKOne.map_bijective_iff`).

## References

* B. Blackadar, *K-Theory for Operator Algebras*, 2nd ed., Cambridge University Press (1998),
  Theorem 8.2.2 and Corollary 8.2.3.
-/

public section

noncomputable section

namespace TauCeti

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- The cone extension `0 → SA → CA → A → 0` is exact in the middle. -/
theorem CStarSuspension.exact_toCone_evalOne :
    Function.Exact (toCone (A := A)) (CStarCone.evalOne (A := A)) :=
  fun _ ↦ mem_range_toCone_iff.symm

namespace UnitizationKOne

open CStarSuspension CStarCone

variable (A) in
/-- **`K₁(A) ≃ K₀(SA)`**: the index map of the cone extension `0 → SA → CA → A → 0`. -/
def suspensionEquiv : Additive (UnitizationKOne ℂ A) ≃+ UnitizationKZero ℂ (CStarSuspension A) :=
  .ofBijective (indexMap toCone evalOne toCone_injective evalOne_surjective exact_toCone_evalOne)
    ⟨by
      rw [← AddMonoidHom.ker_eq_bot_iff, ← range_map_eq_ker_indexMap, unitizationKOne_map_evalOne]
      exact AddMonoidHom.range_eq_bot_iff.2 rfl, by
      rw [← AddMonoidHom.range_eq_top, range_indexMap_eq_ker_map, unitizationKZero_map_toCone]
      exact AddMonoidHom.ker_zero⟩

/-- The isomorphism `K₁(A) ≃ K₀(SA)` is the index map of the cone extension. -/
theorem suspensionEquiv_apply (x : Additive (UnitizationKOne ℂ A)) :
    suspensionEquiv A x =
      indexMap toCone evalOne toCone_injective evalOne_surjective exact_toCone_evalOne x :=
  (rfl)

/-- The isomorphism `K₁(A) ≃ K₀(SA)` is natural in `A`. -/
theorem suspensionEquiv_map (φ : A →⋆ₙₐ[ℂ] B) (x : UnitizationKOne ℂ A) :
    suspensionEquiv B (.ofMul (UnitizationKOne.map φ x)) =
      UnitizationKZero.map (CStarSuspension.map φ) (suspensionEquiv A (.ofMul x)) :=
  DFunLike.congr_fun (indexMap_comp_map toCone_injective evalOne_surjective exact_toCone_evalOne
    toCone_injective evalOne_surjective exact_toCone_evalOne (β := CStarCone.map φ)
    (toCone_comp_map φ).symm (evalOne_comp_map φ)) (Additive.ofMul x)

/-- A star homomorphism induces a bijection on `K₁` exactly when its suspension induces a
bijection on `K₀`. -/
theorem map_bijective_iff (φ : A →⋆ₙₐ[ℂ] B) :
    Function.Bijective (UnitizationKOne.map φ) ↔
      Function.Bijective (UnitizationKZero.map (CStarSuspension.map φ)) := by
  have h : (suspensionEquiv B ∘ Additive.ofMul) ∘ UnitizationKOne.map φ =
      UnitizationKZero.map (CStarSuspension.map φ) ∘ suspensionEquiv A ∘ Additive.ofMul :=
    funext (suspensionEquiv_map φ)
  rw [← Function.Bijective.of_comp_iff' ((suspensionEquiv B).bijective.comp
    Additive.ofMul.bijective), h, Function.Bijective.of_comp_iff _
    ((suspensionEquiv A).bijective.comp Additive.ofMul.bijective)]

end UnitizationKOne

end TauCeti
