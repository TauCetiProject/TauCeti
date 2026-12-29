/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.Fitting
public import TauCeti.CategoryTheory.Preadditive.KrullSchmidt.AdditiveClosure
import TauCeti.CategoryTheory.Preadditive.Indecomposable.Split

/-!
# Finite-length objects in the additive closure of an indecomposable

For an indecomposable `G`, a finite-length object in `add G` is a finite biproduct of
copies of `G`. Only the object in the closure needs finite length. Atiyah's decomposition
theorem (`TauCeti.exists_iso_biproduct_of_length_ne_top`) applies to that object, and each
of its summands with local endomorphism ring is a retract of a single copy of `G`.
-/

public section

open CategoryTheory.Limits TauCeti

namespace CategoryTheory.Indecomposable

attribute [local instance] Abelian.hasFiniteBiproducts

/-- A finite-length object belongs to `add G` for an indecomposable `G` exactly when it is
isomorphic to a finite biproduct of copies of `G`. -/
theorem additiveClosure_iff_exists_iso_biproduct {C : Type*} [Category* C] [Abelian C]
    {G X : C} (hG : Indecomposable G) (hX : length X ≠ ⊤) :
    additiveClosure G X ↔ ∃ n : ℕ, Nonempty (X ≅ ⨁ fun _ : Fin n ↦ G) := by
  refine ⟨fun h ↦ ?_, fun ⟨n, ⟨e⟩⟩ ↦ additiveClosure_iff.mpr ⟨n, ⟨e.retract⟩⟩⟩
  obtain ⟨n, P, hP, -, ⟨e⟩⟩ := exists_iso_biproduct_of_length_ne_top hX
  refine ⟨n, ⟨e ≪≫ biproduct.mapIso fun j ↦ ?_⟩⟩
  have := hP j
  have hj : additiveClosure G (P j) :=
    (additiveClosure G).prop_of_retract ((biproduct.bicone P).retract j)
      ((additiveClosure G).prop_of_iso e h)
  let r := (additiveClosure_iff_nonempty_retract.mp hj).some
  have := hG.isIso_of_isSplitEpi r.r indecomposable_of_isLocalRing_end.1
  exact (asIso r.r).symm

end CategoryTheory.Indecomposable
