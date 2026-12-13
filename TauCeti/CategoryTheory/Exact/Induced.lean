/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Exact.AdmissibleBaseChange

/-!
# The exact structure induced along an exact functor

Let `F : C ⥤ D` be an additive functor which is conflation-exact for exact structures `E` on `C`
and `E'` on `D`, and let `E''` be another exact structure on `D`. Following Heller, the
conflations of `E` whose image under `F` is a conflation of `E''` form an exact structure
`E.induced hF E''` on `C`.

This is the standard way of producing relative exact structures. A forgetful functor which
remembers less structure is exact for the ambient exact structures, and inducing from the split
exact structure along it selects the conflations which split after forgetting: the short exact
sequences of modules over a ring which split over a subring, or the short exact sequences of
complexes which split in each degree.

Exactness of `F` enters twice. A conflation of `E` whose first map has image an inflation of `E''`
is induced, because its image is a kernel--cokernel pair, so the inflations of the induced
structure are the inflations of `E` with image an inflation of `E''`. And `F` preserves pushouts
of inflations of `E`, so cobase change keeps the image an inflation of `E''`; dually for
deflations.

## Main definitions

* `TauCeti.ExactStructure.induced`: the exact structure `E.induced hF E''` on `C`.

## Main results

* `TauCeti.ExactStructure.induced_conflation_iff`, `TauCeti.ExactStructure.induced_isInflation_iff`
  and `TauCeti.ExactStructure.induced_isDeflation_iff`: conflations, inflations and deflations
  of the induced structure are those of `E` whose image is one of `E''`.
* `TauCeti.ExactStructure.isConflationExact_induced` and
  `TauCeti.ExactStructure.isConflationExact_id_induced`: the functor `F` is exact from the
  induced structure to `E''`, and the identity is exact from the induced structure to `E`.
* `TauCeti.ExactStructure.isConflationExact_induced_iff`: a functor into `C` is exact for the
  induced structure exactly when it is exact for `E` and its composite with `F` is exact for
  `E''`.
* `TauCeti.ExactStructure.induced_self`: inducing from `E'` itself gives back `E`.

## References

* Theo Bühler, *Exact categories*, Expositiones Mathematicae **28** (2010), 1--69,
  <https://arxiv.org/abs/0811.1480>, Exercise 5.3 and Remark 5.4, where the construction is
  attributed to A. Heller, *Homological algebra in abelian categories*, Annals of Mathematics
  **68** (1958), 484--525.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace ExactStructure

variable {C : Type u₁} {D : Type u₂} {K : Type u₃}
variable [Category.{v₁} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
variable [Category.{v₂} D] [Preadditive D] [HasZeroObject D] [HasBinaryBiproducts D]
variable [Category.{v₃} K] [Preadditive K] [HasZeroObject K] [HasBinaryBiproducts K]
variable (E : ExactStructure C) {E' : ExactStructure D} {F : C ⥤ D} [F.Additive]

/-- The conflations of `E` whose image under `F` is a conflation of `E''`. -/
private def inducedConflationClass (F : C ⥤ D) [F.Additive] (E'' : ExactStructure D) :
    ConflationClass C where
  Conflation S := E.Conflation S ∧ E''.Conflation (S.map F)
  isKernelCokernelPair S hS := E.isKernelCokernelPair S hS.1
  isClosedUnderIsomorphisms :=
    { of_iso := fun e hS ↦
        ⟨E.conflation_of_iso e hS.1, E''.conflation_of_iso (F.mapShortComplex.mapIso e) hS.2⟩ }

variable {E} in
/-- An inflation of `E` whose image is an inflation of `E''` is the first map of a conflation of
`E` whose image is a conflation of `E''`: the image of any conflation of `E` completing it is a
kernel--cokernel pair, because `F` is exact. -/
private theorem inducedConflationClass_isInflation_iff (hF : E.IsConflationExact E' F)
    (E'' : ExactStructure D) {X Y : C} (i : X ⟶ Y) :
    (inducedConflationClass E F E'').IsInflation i ↔
      E.IsInflation i ∧ E''.IsInflation (F.map i) := by
  rw [ConflationClass.isInflation_iff]
  constructor
  · rintro ⟨Z, p, zero, hS, hS'⟩
    exact ⟨E.isInflation_f hS, E''.isInflation_f hS'⟩
  · rintro ⟨hi', hi⟩
    obtain ⟨Z, p, zero, hS⟩ := (ConflationClass.isInflation_iff _ _).mp hi'
    exact ⟨Z, p, zero, hS, E''.conflation_of_isColimit_of_isInflation
      (hF.map_isKernelCokernelPair hS).gIsCokernel hi⟩

variable {E} in
/-- A deflation of `E` whose image is a deflation of `E''` is the second map of a conflation of
`E` whose image is a conflation of `E''`. -/
private theorem inducedConflationClass_isDeflation_iff (hF : E.IsConflationExact E' F)
    (E'' : ExactStructure D) {Y Z : C} (p : Y ⟶ Z) :
    (inducedConflationClass E F E'').IsDeflation p ↔
      E.IsDeflation p ∧ E''.IsDeflation (F.map p) := by
  rw [ConflationClass.isDeflation_iff]
  constructor
  · rintro ⟨X, i, zero, hS, hS'⟩
    exact ⟨E.isDeflation_g hS, E''.isDeflation_g hS'⟩
  · rintro ⟨hp', hp⟩
    obtain ⟨X, i, zero, hS⟩ := (ConflationClass.isDeflation_iff _ _).mp hp'
    exact ⟨X, i, zero, hS, E''.conflation_of_isLimit_of_isDeflation
      (hF.map_isKernelCokernelPair hS).fIsKernel hp⟩

/-- The exact structure **induced** on `C` from an exact structure `E''` on `D`, along a functor
`F : C ⥤ D` which is conflation-exact from `E` to some exact structure `E'` on `D`: its
conflations are the conflations of `E` whose image under `F` is a conflation of `E''`
(`TauCeti.ExactStructure.induced_conflation_iff`).

The structure `E'` only witnesses that `F` is exact, and `E''` need not be comparable to it. For
`E''` the split exact structure and `F` a forgetful functor, the induced conflations are the
conflations of `E` which split after forgetting. -/
noncomputable def induced (hF : E.IsConflationExact E' F) (E'' : ExactStructure D) :
    ExactStructure C where
  toConflationClass := inducedConflationClass E F E''
  isInflation_id X := by
    rw [inducedConflationClass_isInflation_iff hF, F.map_id]
    exact ⟨E.isInflation_id _, E''.isInflation_id _⟩
  isDeflation_id X := by
    rw [inducedConflationClass_isDeflation_iff hF, F.map_id]
    exact ⟨E.isDeflation_id _, E''.isDeflation_id _⟩
  isInflation_comp i j hi hj := by
    rw [inducedConflationClass_isInflation_iff hF] at hi hj ⊢
    rw [F.map_comp]
    exact ⟨E.isInflation_comp _ _ hi.1 hj.1, E''.isInflation_comp _ _ hi.2 hj.2⟩
  isDeflation_comp p q hp hq := by
    rw [inducedConflationClass_isDeflation_iff hF] at hp hq ⊢
    rw [F.map_comp]
    exact ⟨E.isDeflation_comp _ _ hp.1 hq.1, E''.isDeflation_comp _ _ hp.2 hq.2⟩
  hasPushouts_inflations :=
    { hasPushout := fun g hi ↦ E.hasPushouts_inflations.hasPushout g
        ((inducedConflationClass_isInflation_iff hF E'' _).mp hi).1 }
  isStableUnderCobaseChange_inflations :=
    { of_isPushout := fun sq hi ↦ by
        have hi' := (inducedConflationClass_isInflation_iff hF E'' _).mp hi
        exact (inducedConflationClass_isInflation_iff hF E'' _).mpr
          ⟨E.isStableUnderCobaseChange_inflations.of_isPushout sq hi'.1,
            E''.isStableUnderCobaseChange_inflations.of_isPushout
              (hF.map_isPushout hi'.1 sq.flip).flip hi'.2⟩ }
  hasPullbacks_deflations :=
    { hasPullback := fun g hp ↦ E.hasPullbacks_deflations.hasPullback g
        ((inducedConflationClass_isDeflation_iff hF E'' _).mp hp).1 }
  isStableUnderBaseChange_deflations :=
    { of_isPullback := fun sq hp ↦ by
        have hp' := (inducedConflationClass_isDeflation_iff hF E'' _).mp hp
        exact (inducedConflationClass_isDeflation_iff hF E'' _).mpr
          ⟨E.isStableUnderBaseChange_deflations.of_isPullback sq hp'.1,
            E''.isStableUnderBaseChange_deflations.of_isPullback
              (hF.map_isPullback hp'.1 sq) hp'.2⟩ }

variable {E} (hF : E.IsConflationExact E' F) (E'' : ExactStructure D)

/-- A short complex is a conflation of the induced structure exactly when it is a conflation of
`E` whose image is a conflation of `E''`. -/
@[simp]
theorem induced_conflation_iff (S : ShortComplex C) :
    (E.induced hF E'').Conflation S ↔ E.Conflation S ∧ E''.Conflation (S.map F) :=
  (Iff.rfl)

/-- A morphism is an inflation of the induced structure exactly when it is an inflation of `E`
whose image is an inflation of `E''`. -/
@[simp]
theorem induced_isInflation_iff {X Y : C} (i : X ⟶ Y) :
    (E.induced hF E'').IsInflation i ↔ E.IsInflation i ∧ E''.IsInflation (F.map i) :=
  inducedConflationClass_isInflation_iff hF E'' i

/-- A morphism is a deflation of the induced structure exactly when it is a deflation of `E`
whose image is a deflation of `E''`. -/
@[simp]
theorem induced_isDeflation_iff {Y Z : C} (p : Y ⟶ Z) :
    (E.induced hF E'').IsDeflation p ↔ E.IsDeflation p ∧ E''.IsDeflation (F.map p) :=
  inducedConflationClass_isDeflation_iff hF E'' p

/-- The functor `F` is conflation-exact from the induced structure to `E''`. -/
theorem isConflationExact_induced : (E.induced hF E'').IsConflationExact E'' F where
  map_conflation hS := ((induced_conflation_iff hF E'' _).mp hS).2

/-- The identity functor is conflation-exact from the induced structure to `E`: every induced
conflation is a conflation of `E`. -/
theorem isConflationExact_id_induced : (E.induced hF E'').IsConflationExact E (𝟭 C) where
  map_conflation hS := by
    simpa only [ShortComplex.map_id] using ((induced_conflation_iff hF E'' _).mp hS).1

/-- A functor into `C` is conflation-exact for the induced structure exactly when it is
conflation-exact for `E` and its composite with `F` is conflation-exact for `E''`. -/
theorem isConflationExact_induced_iff {E₀ : ExactStructure K} (G : K ⥤ C) [G.Additive] :
    E₀.IsConflationExact (E.induced hF E'') G ↔
      E₀.IsConflationExact E G ∧ E₀.IsConflationExact E'' (G ⋙ F) := by
  refine ⟨fun hG ↦ ⟨⟨fun hS ↦ ((induced_conflation_iff hF E'' _).mp (hG.map_conflation hS)).1⟩,
    hG.comp (isConflationExact_induced hF E'')⟩, fun ⟨hG, hGF⟩ ↦ ⟨fun hS ↦ ?_⟩⟩
  exact (induced_conflation_iff hF E'' _).mpr
    ⟨hG.map_conflation hS, by simpa only [ShortComplex.map_comp] using hGF.map_conflation hS⟩

/-- Inducing from the exact structure `E'` for which `F` is conflation-exact gives back `E`. -/
@[simp]
theorem induced_self : E.induced hF E' = E :=
  ExactStructure.ext _ _ fun _ ↦
    ⟨fun hS ↦ hS.1, fun hS ↦ ⟨hS, hF.map_conflation hS⟩⟩

end ExactStructure

end TauCeti
