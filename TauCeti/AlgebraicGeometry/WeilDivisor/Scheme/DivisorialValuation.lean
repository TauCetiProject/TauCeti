/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Scheme.Stalk.DivisorialValuation
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Order

/-!
# Comparing orders at divisorial valuations

Orders agree when the stalks are identified over a common function field.
-/

public section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
  (f : Y ⟶ X) [IsDominant f] [IsIso f.functionFieldMap]

/-- An isomorphism `e : 𝒪_{Z,z} ≃+* divisorialValuationSubring f η` compatible with the
embeddings into the base function field identifies orders at `z` and `η`. -/
theorem ord_functionFieldMap_eq_of_ringEquiv_divisorialValuationSubring
    [IsLocallyNoetherian Y] (η : Y)
    [IsDiscreteValuationRing (Y.presheaf.stalk η)] {Z : Scheme.{u}} [IsIntegral Z]
    [IsLocallyNoetherian Z] (p : Z ⟶ X) [IsDominant p] [IsIso p.functionFieldMap] {z : Z}
    (e : Z.presheaf.stalk z ≃+* divisorialValuationSubring f η)
    (he : ∀ a, (e a : X.functionField) = stalkToBaseFunctionField p z a)
    (g : X.functionField) :
    Z.ord (p.functionFieldMap g) z = Y.ord (f.functionFieldMap g) η := by
  let σ : Z.presheaf.stalk z ≃+* Y.presheaf.stalk η :=
    e.trans (stalkEquivDivisorialValuationSubring f η).symm
  let τ : Z.functionField ≃+* Y.functionField :=
    p.functionFieldEquiv.symm.trans f.functionFieldEquiv
  have hcompat (a : Z.presheaf.stalk z) : τ (algebraMap (Z.presheaf.stalk z) Z.functionField a) =
      algebraMap (Y.presheaf.stalk η) Y.functionField (σ a) := by
    simp [τ, σ, he]
  have hτ : τ (p.functionFieldMap.hom g) = f.functionFieldMap.hom g := by
    rw [RingEquiv.trans_apply, ← p.functionFieldEquiv_apply, p.functionFieldEquiv.symm_apply_apply,
      f.functionFieldEquiv_apply]
  rw [← hτ]
  exact (_root_.AlgebraicGeometry.Scheme.ord_eq_of_stalkRingEquiv σ τ.toRingHom hcompat _).symm

end AlgebraicGeometry.Scheme.Hom
