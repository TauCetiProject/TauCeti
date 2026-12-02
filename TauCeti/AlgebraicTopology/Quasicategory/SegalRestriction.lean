/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.BaseChange
public import TauCeti.AlgebraicTopology.Quasicategory.InfinityOperad
public import TauCeti.AlgebraicTopology.Quasicategory.Product
public import TauCeti.CategoryTheory.CategoryOfOperators.LM

/-!
# Restricting Segal transports to Assoc and LM

The operator maps to finite pointed sets preserve the designated projections. A family of
chosen Segal transports therefore restricts along either operator map, and its pulled-back
product map is a categorical equivalence. The target fibres for LM are indexed by the
individual output colors. These restrictions supply the Segal condition for monoidal
categories and for categories with a left action, including the empty family of projections.

## References

* J. Lurie, *Higher Algebra*, §§4.1.1 and 4.2.1.
-/

public section

universe u

open CategoryTheory Limits Simplicial SSet

namespace TauCeti

/-- The associative operator projection maps to the designated finite pointed projection. -/
@[simp]
lemma Assoc.edgeMk_ρ_map_toFinPointed (a : Assoc.{u}) (i : Fin a.len) :
    (nerve.edgeMk (Assoc.ρ i)).map (nerveMap Assoc.toFinPointed) =
      nerve.edgeMk (FinPointed.ρ (n := FinPointed.mk a.len) i) := by
  rw [nerve.edgeMk_map_nerveMap]
  have h : Assoc.toFinPointed.map (Assoc.ρ i) = FinPointed.ρ (n := FinPointed.mk a.len) i :=
    (Assoc.toFinPointed_map _).trans (Assoc.ρ_base i)
  exact Edge.ext ((Edge.ofEq_edge _ _ _).trans (congrArg (fun g ↦ (nerve.edgeMk g).edge) h))

/-- The left-module operator projection maps to the designated finite pointed projection. -/
@[simp]
lemma LM.edgeMk_ρ_map_toFinPointed (a : LM.{u}) (i : Fin a.len) :
    (nerve.edgeMk (LM.ρ i)).map (nerveMap LM.toFinPointed) =
      nerve.edgeMk (FinPointed.ρ (n := FinPointed.mk a.len) i) := by
  rw [nerve.edgeMk_map_nerveMap]
  have h : LM.toFinPointed.map (LM.ρ i) = FinPointed.ρ (n := FinPointed.mk a.len) i :=
    (LM.toFinPointed_map _).trans ((congrArg (·.base) (LM.ρ_toAssoc i)).trans (Assoc.ρ_base _))
  exact Edge.ext ((Edge.ofEq_edge _ _ _).trans (congrArg (fun g ↦ (nerve.edgeMk g).edge) h))

variable {X X' : SSet.{u}} {p : X ⟶ nerve FinPointed.{u}} {t : X' ⟶ X}

-- Instance search cannot recover the nerve base when matching `fiber.quasicategory`.
-- Supply `p'` explicitly, including for each component of the product.
/-- A family of transports over finite pointed sets, pulled back to the designated projections
of `Assoc`, gives a categorical equivalence to the product of the fibres exactly when the
original family does. -/
theorem Assoc.isCategoricalEquivalence_piFunctor_baseChange_iff
    {p' : X' ⟶ nerve Assoc.{u}} [InnerFibration p] (a : Assoc.{u})
    (sq : IsPullback t p' p (nerveMap Assoc.toFinPointed))
    (T : ∀ i : Fin a.len, CoCartesianTransport p
      (nerve.edgeMk (FinPointed.ρ (n := FinPointed.mk a.len) i))) :
    letI : InnerFibration p' := InnerFibration.of_isPullback sq
    QCat.IsCategoricalEquivalence
        (X := ⟨fiber p' (nerveEquiv.symm a),
          by exact @fiber.quasicategory _ _ p' inferInstance (nerveEquiv.symm a)⟩)
        (Y := ⟨∏ᶜ fun _ : Fin a.len ↦ (fiber p' (nerveEquiv.symm (Assoc.mk 1)) : SSet),
          by
            exact @quasicategory_piObj (Fin a.len)
              (fun _ ↦ (fiber p' (nerveEquiv.symm (Assoc.mk 1)) : SSet)) inferInstance
              (fun _ ↦ @fiber.quasicategory _ _ p' inferInstance _)⟩)
        (ObjectProperty.homMk (CoCartesianTransport.piFunctor fun i ↦
          ((T i).ofEdgeEq (Assoc.edgeMk_ρ_map_toFinPointed a i).symm).baseChange sq)) ↔
      QCat.IsCategoricalEquivalence
        (X := ⟨fiber p (FinPointed.mk a.len).vertex, inferInstance⟩)
        (Y := ⟨∏ᶜ fun _ : Fin a.len ↦ (fiber p (FinPointed.mk 1).vertex : SSet), inferInstance⟩)
        (ObjectProperty.homMk (CoCartesianTransport.piFunctor T)) := by
  let : InnerFibration p' := InnerFibration.of_isPullback sq
  have := @fiber.quasicategory _ _ p' inferInstance (nerveEquiv.symm a)
  have := @fiber.quasicategory _ _ p' inferInstance (nerveEquiv.symm (Assoc.mk 1))
  exact CoCartesianTransport.isCategoricalEquivalence_piFunctor_ofEdgeEq_baseChange_iff
    (b := nerveMap Assoc.toFinPointed) (e' := fun i ↦ nerve.edgeMk (Assoc.ρ i))
    (fun i ↦ (Assoc.edgeMk_ρ_map_toFinPointed a i).symm) T sq

-- Instance search cannot recover the nerve base when matching `fiber.quasicategory`.
-- Supply `p'` explicitly, including for each component of the product.
/-- A family of transports over finite pointed sets, pulled back to the designated projections
of `LM`, gives a categorical equivalence to the product of the fibres over the individual output
colors exactly when the original family does. -/
theorem LM.isCategoricalEquivalence_piFunctor_baseChange_iff
    {p' : X' ⟶ nerve LM.{u}} [InnerFibration p] (a : LM.{u})
    (sq : IsPullback t p' p (nerveMap LM.toFinPointed))
    (T : ∀ i : Fin a.len, CoCartesianTransport p
      (nerve.edgeMk (FinPointed.ρ (n := FinPointed.mk a.len) i))) :
    letI : InnerFibration p' := InnerFibration.of_isPullback sq
    QCat.IsCategoricalEquivalence
        (X := ⟨fiber p' (nerveEquiv.symm a),
          by exact @fiber.quasicategory _ _ p' inferInstance (nerveEquiv.symm a)⟩)
        (Y := ⟨∏ᶜ fun i : Fin a.len ↦
          (fiber p' (nerveEquiv.symm (⟨1, fun _ ↦ a.color i⟩ : LM)) : SSet),
          by
            exact @quasicategory_piObj (Fin a.len)
              (fun i ↦ (fiber p' (nerveEquiv.symm (⟨1, fun _ ↦ a.color i⟩ : LM)) : SSet))
              inferInstance (fun _ ↦ @fiber.quasicategory _ _ p' inferInstance _)⟩)
        (ObjectProperty.homMk (CoCartesianTransport.piFunctor fun i ↦
          ((T i).ofEdgeEq (LM.edgeMk_ρ_map_toFinPointed a i).symm).baseChange sq)) ↔
      QCat.IsCategoricalEquivalence
        (X := ⟨fiber p (FinPointed.mk a.len).vertex, inferInstance⟩)
        (Y := ⟨∏ᶜ fun _ : Fin a.len ↦ (fiber p (FinPointed.mk 1).vertex : SSet), inferInstance⟩)
        (ObjectProperty.homMk (CoCartesianTransport.piFunctor T)) := by
  let : InnerFibration p' := InnerFibration.of_isPullback sq
  have := @fiber.quasicategory _ _ p' inferInstance (nerveEquiv.symm a)
  have (i : Fin a.len) := @fiber.quasicategory _ _ p' inferInstance
    (nerveEquiv.symm (⟨1, fun _ ↦ a.color i⟩ : LM))
  exact CoCartesianTransport.isCategoricalEquivalence_piFunctor_ofEdgeEq_baseChange_iff
    (b := nerveMap LM.toFinPointed) (e' := fun i ↦ nerve.edgeMk (LM.ρ i))
    (fun i ↦ (LM.edgeMk_ρ_map_toFinPointed a i).symm) T sq

end TauCeti
