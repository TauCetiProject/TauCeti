/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.CategoricalEquivalence
public import TauCeti.AlgebraicTopology.Quasicategory.Product
public import TauCeti.CategoryTheory.CategoryOfOperators.Nerve.Projection

/-!
# Restricting Segal transports to Assoc and LM

The operator maps to finite pointed sets preserve the designated projections. A family of
chosen Segal transports therefore restricts along either operator map, and its pulled-back
product map is a categorical equivalence exactly when the original product map is. The target
fibres for LM are indexed by the individual output colors. Hence these restrictions preserve the
Segal condition, when it holds, for monoidal categories and for categories with a left action,
including the empty family of projections.

## References

* J. Lurie, *Higher Algebra*, §§4.1.1 and 4.2.1.
-/

public section

universe u

open CategoryTheory Limits Simplicial SSet

namespace TauCeti

variable {X X' : SSet.{u}} {p : X ⟶ nerve FinPointed.{u}} {t : X' ⟶ X}

-- Instance search cannot recover the nerve base when matching `fiber.quasicategory` over a vertex
-- `nerveEquiv.symm _`, so the fibre instances over finite pointed sets are supplied explicitly.
/-- A family of transports over finite pointed sets, pulled back to the designated projections
of `Assoc`, gives a categorical equivalence to the product of the fibres exactly when the
original family does. -/
theorem Assoc.isCategoricalEquivalence_piFunctor_baseChange_iff
    {p' : X' ⟶ nerve Assoc.{u}} [InnerFibration p] (a : Assoc.{u})
    (sq : IsPullback t p' p (nerveMap Assoc.toFinPointed))
    (T : ∀ i : Fin a.len, CoCartesianTransport p
      (nerve.edgeMk (FinPointed.ρ (n := FinPointed.mk a.len) i))) :
    QCat.IsCategoricalEquivalence
        (X := ⟨fiber p' (nerveEquiv.symm a), fiber.quasicategory_of_isPullback sq _⟩)
        (Y := ⟨∏ᶜ fun _ : Fin a.len ↦ (fiber p' (nerveEquiv.symm (Assoc.mk 1)) : SSet),
          fiber.quasicategory_piObj_of_isPullback sq _⟩)
        (ObjectProperty.homMk (CoCartesianTransport.piFunctor fun i ↦
          ((T i).ofEdgeEq (Assoc.edgeMk_ρ_map_toFinPointed a i).symm).baseChange sq)) ↔
      QCat.IsCategoricalEquivalence
        (X := ⟨fiber p (nerveEquiv.symm (FinPointed.mk a.len)), fiber.quasicategory p _⟩)
        (Y := ⟨∏ᶜ fun _ : Fin a.len ↦ (fiber p (nerveEquiv.symm (FinPointed.mk 1)) : SSet),
          have := fiber.quasicategory p (nerveEquiv.symm (FinPointed.mk 1))
          inferInstance⟩)
        (ObjectProperty.homMk (CoCartesianTransport.piFunctor T)) :=
  CoCartesianTransport.isCategoricalEquivalence_piFunctor_ofEdgeEq_baseChange_iff
    (b := nerveMap Assoc.toFinPointed) (e' := fun i ↦ nerve.edgeMk (Assoc.ρ i))
    (fun i ↦ (Assoc.edgeMk_ρ_map_toFinPointed a i).symm) T sq

-- Instance search cannot recover the nerve base when matching `fiber.quasicategory` over a vertex
-- `nerveEquiv.symm _`, so the fibre instances over finite pointed sets are supplied explicitly.
/-- A family of transports over finite pointed sets, pulled back to the designated projections
of `LM`, gives a categorical equivalence to the product of the fibres over the individual output
colors exactly when the original family does. -/
theorem LM.isCategoricalEquivalence_piFunctor_baseChange_iff
    {p' : X' ⟶ nerve LM.{u}} [InnerFibration p] (a : LM.{u})
    (sq : IsPullback t p' p (nerveMap LM.toFinPointed))
    (T : ∀ i : Fin a.len, CoCartesianTransport p
      (nerve.edgeMk (FinPointed.ρ (n := FinPointed.mk a.len) i))) :
    QCat.IsCategoricalEquivalence
        (X := ⟨fiber p' (nerveEquiv.symm a), fiber.quasicategory_of_isPullback sq _⟩)
        (Y := ⟨∏ᶜ fun i : Fin a.len ↦
          (fiber p' (nerveEquiv.symm (⟨1, fun _ ↦ a.color i⟩ : LM)) : SSet),
          fiber.quasicategory_piObj_of_isPullback sq _⟩)
        (ObjectProperty.homMk (CoCartesianTransport.piFunctor fun i ↦
          ((T i).ofEdgeEq (LM.edgeMk_ρ_map_toFinPointed a i).symm).baseChange sq)) ↔
      QCat.IsCategoricalEquivalence
        (X := ⟨fiber p (nerveEquiv.symm (FinPointed.mk a.len)), fiber.quasicategory p _⟩)
        (Y := ⟨∏ᶜ fun _ : Fin a.len ↦ (fiber p (nerveEquiv.symm (FinPointed.mk 1)) : SSet),
          have := fiber.quasicategory p (nerveEquiv.symm (FinPointed.mk 1))
          inferInstance⟩)
        (ObjectProperty.homMk (CoCartesianTransport.piFunctor T)) :=
  CoCartesianTransport.isCategoricalEquivalence_piFunctor_ofEdgeEq_baseChange_iff
    (b := nerveMap LM.toFinPointed) (e' := fun i ↦ nerve.edgeMk (LM.ρ i))
    (fun i ↦ (LM.edgeMk_ρ_map_toFinPointed a i).symm) T sq

end TauCeti
