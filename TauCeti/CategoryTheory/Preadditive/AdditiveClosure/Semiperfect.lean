/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.KrullSchmidt.AdditiveClosure
public import TauCeti.CategoryTheory.Preadditive.KrullSchmidt.Semiperfect

/-!
# Semiperfect endomorphism rings in the additive closure of an indecomposable

When idempotents split, an object `X` with semiperfect endomorphism ring decomposes into
summands with local endomorphism rings (`TauCeti.exists_iso_biproduct_of_isSemiperfectRing_end`).
If `X` lies in the additive closure of an indecomposable `G`, each such summand is a nonzero
retract of `G` and hence isomorphic to `G`. This requires no finiteness assumption on `G`.
-/

public section

open CategoryTheory.Limits TauCeti

namespace CategoryTheory.Indecomposable

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

/-- An object with semiperfect endomorphism ring belongs to `add G` for an indecomposable
`G` exactly when it is isomorphic to a finite biproduct of copies of `G`. -/
theorem additiveClosure_iff_exists_iso_biproduct {C : Type*} [Category* C] [Preadditive C]
    [HasFiniteBiproducts C] [IsIdempotentComplete C] {G X : C} [IsSemiperfectRing (End X)]
    (hG : Indecomposable G) :
    additiveClosure G X ↔ ∃ n : ℕ, Nonempty (X ≅ ⨁ fun _ : Fin n ↦ G) := by
  refine ⟨fun h ↦ ?_, fun ⟨n, ⟨e⟩⟩ ↦ additiveClosure_iff.mpr ⟨n, ⟨e.retract⟩⟩⟩
  obtain ⟨n, P, hP, ⟨e⟩⟩ := exists_iso_biproduct_of_isSemiperfectRing_end X
  refine ⟨n, ⟨e ≪≫ biproduct.mapIso fun j ↦ ?_⟩⟩
  have := hP j
  have hj : additiveClosure G (P j) :=
    ObjectProperty.IsStableUnderRetracts.of_biproduct (additiveClosure G) P
      ((additiveClosure G).prop_of_iso e h) j
  let r := (additiveClosure_iff_nonempty_retract.mp hj).some
  have hne : 𝟙 (P j) ≠ 0 := fun h ↦ one_ne_zero (α := End (P j)) (End.ext h)
  have := isIso_of_isIso_comp hne (indecomposable_iff_idempotent_eq_zero_or_id.mp hG).2
    r.i r.r (by rw [r.retract]; infer_instance)
  exact asIso r.i

end CategoryTheory.Indecomposable
