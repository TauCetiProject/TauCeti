/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Extension.Ext.Basic
public import TauCeti.Analysis.CStarAlgebra.Multiplier.Corona.KTheory
import TauCeti.Analysis.Matrix.GeneralLinearGroup.Unitization.Orthogonal

/-!
# The index map as a homomorphism on the Ext monoid

The index map `K₁(A) → K₀(J)` of an extension `0 → J → E → A → 0` is the composite of the map
induced by its Busby invariant `A → 𝓜(ℂ, J) ⧸ J` on `K₁` with the index map of the corona extension.
It vanishes for split extensions, is additive for sums of extensions and depends only on the strong
equivalence class. So it defines a homomorphism from `CStarExt A J` to `Hom(K₁(A), K₀(J))`.

## Main declarations

* `TauCeti.CStarExt.indexHom`: the homomorphism `CStarExt A J →+ (K₁(A) →+ K₀(J))`.
* `TauCeti.CStarExt.indexHom_ofExtension`: its value on the class of an extension is the index map
  of the extension.
* `TauCeti.CStarExt.indexHom_comap`: its naturality in `A`.
* `TauCeti.CStarExt.ofExtension_ne_zero`: an extension with nonzero index map has a nonzero class.
* `TauCeti.BusbyWeaklyEquivalent.unitizationKOne_map_eq`: weakly equivalent Busby invariants induce
  the same map on `K₁`.
* `TauCeti.IsOrthogonalIsometryFamily.unitizationKOne_map_busbySum_apply`: the map induced on `K₁`
  by the sum of two Busby invariants.

## References

* B. Blackadar, *K-Theory for Operator Algebras*, second edition, Cambridge University Press
  (1998), Sections 8.3 and 15.6.
-/

public section

noncomputable section

open DoubleCentralizer TwoSidedIdeal.Quotient
open scoped MultiplierAlgebra

namespace TauCeti

variable {A J : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra J]

variable {τ σ : A →⋆ₙₐ[ℂ] CoronaAlgebra J}

/-- Weakly equivalent Busby invariants induce the same map on `K₁`. -/
theorem BusbyWeaklyEquivalent.unitizationKOne_map_eq (h : BusbyWeaklyEquivalent τ σ) :
    UnitizationKOne.map τ = UnitizationKOne.map σ := by
  obtain ⟨u, hu⟩ := busbyWeaklyEquivalent_iff.1 h
  exact (UnitizationKOne.map_eq_of_eq_mul_mul (fun a ↦ (hu a).symm) fun a ↦ by
    rw [← mul_assoc, Unitary.coe_star_mul_self, one_mul]).symm

/-- The sum of two Busby invariants along a pair of isometries with orthogonal ranges induces on
`K₁` the product of the two induced maps. -/
theorem IsOrthogonalIsometryFamily.unitizationKOne_map_busbySum_apply {s : Fin 2 → 𝓜(ℂ, J)}
    (hs : IsOrthogonalIsometryFamily s) (τ : Fin 2 → A →⋆ₙₐ[ℂ] CoronaAlgebra J)
    (x : UnitizationKOne ℂ A) :
    UnitizationKOne.map (hs.busbySum τ) x =
      UnitizationKOne.map (τ 0) x * UnitizationKOne.map (τ 1) x := by
  rw [busbySum_eq_sumHom]
  exact UnitizationKOne.map_sumHom_apply _ τ x

namespace CStarExt

variable [HasCompletePair 𝓜(ℂ, J)]

variable (A J) in
/-- **The index homomorphism** on the Ext monoid, which sends the class of an extension
`0 → J → E → A → 0` to its index map `K₁(A) → K₀(J)`
(`TauCeti.CStarExt.indexHom_ofExtension`). -/
def indexHom : CStarExt A J →+ (Additive (UnitizationKOne ℂ A) →+ UnitizationKZero ℂ J) :=
  lift (fun τ ↦ (CoronaAlgebra.indexMap J).comp (MonoidHom.toAdditive (UnitizationKOne.map τ)))
    (fun _ _ h ↦ by rw [h.busbyWeaklyEquivalent.unitizationKOne_map_eq])
    (fun s hs τ σ ↦ AddMonoidHom.ext fun x ↦ by
      simp [hs.unitizationKOne_map_busbySum_apply])
    fun τ h ↦ by
      obtain ⟨φ, rfl⟩ := busbySplit_iff.1 h
      rw [UnitizationKOne.map_comp]
      ext x
      simpa using DFunLike.congr_fun (CoronaAlgebra.indexMap_comp_map_eq_zero (B := J))
        (.ofMul (UnitizationKOne.map φ x))

@[simp]
theorem indexHom_mk (τ : A →⋆ₙₐ[ℂ] CoronaAlgebra J) :
    indexHom A J (mk τ) =
      (CoronaAlgebra.indexMap J).comp (MonoidHom.toAdditive (UnitizationKOne.map τ)) :=
  lift_mk ..

/-- The index homomorphism sends the class of an extension to its index map. -/
@[simp]
theorem indexHom_ofExtension {E : Type*} [NonUnitalCStarAlgebra E] {ι : J →⋆ₙₐ[ℂ] E}
    {π : E →⋆ₙₐ[ℂ] A} (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (hex : Function.Exact ι π) :
    indexHom A J (ofExtension ι π hι hπ hex) = UnitizationKOne.indexMap ι π hι hπ hex := by
  rw [ofExtension_eq_mk, indexHom_mk, CoronaAlgebra.indexMap_def]
  -- The multiplier action `E → 𝓜(ℂ, J)` is a morphism to the corona extension, the identity on `J`.
  refine (UnitizationKOne.indexMap_comp_map hι hπ hex _ _ _ (α := .id ℂ J)
    (β := ι.idealToMultiplier hι hex.mul_apply_mem_range) (by simp)
    (ι.busbyInvariant_comp π hι hπ hex).symm).trans ?_
  rw [UnitizationKZero.map_id, AddMonoidHom.id_comp]

/-- **Naturality of the index homomorphism**: the index map of the pullback of an extension along
`f : A' → A` is the composite of the index map of the extension with `K₁(f)`. -/
@[simp]
theorem indexHom_comap {A' : Type*} [NonUnitalCStarAlgebra A'] (f : A' →⋆ₙₐ[ℂ] A)
    (x : CStarExt A J) :
    indexHom A' J (comap f x) =
      (indexHom A J x).comp (MonoidHom.toAdditive (UnitizationKOne.map f)) := by
  induction x with | mk τ
  rw [comap_mk, indexHom_mk, indexHom_mk, UnitizationKOne.map_comp]
  ext x
  simp

/-- An extension with nonzero index map has a nonzero class. -/
theorem ofExtension_ne_zero {E : Type*} [NonUnitalCStarAlgebra E] {ι : J →⋆ₙₐ[ℂ] E}
    {π : E →⋆ₙₐ[ℂ] A} (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (hex : Function.Exact ι π) (h : UnitizationKOne.indexMap ι π hι hπ hex ≠ 0) :
    ofExtension ι π hι hπ hex ≠ 0 := fun h0 ↦
  h <| by rw [← indexHom_ofExtension, h0, map_zero]

end CStarExt

end TauCeti
