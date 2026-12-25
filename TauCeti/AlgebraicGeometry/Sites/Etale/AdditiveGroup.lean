/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.Affine.Quasicoherent
import TauCeti.AlgebraicGeometry.Sites.Big.Unit
import TauCeti.CategoryTheory.Sites.SheafCohomology.LongExactSequence

/-!
# The additive group on the small étale site

Restricting the big-site additive structure sheaf gives the sheaf
`𝔾_a : U ↦ Γ(U, 𝒪_U)` used in the Artin–Schreier sequence.
Evaluation at the identity identifies degree-zero cohomology with global functions.
The isomorphism `etaleSheafUnitIso` identifies the étale sheaf of the structure
module with `GaEtale S`, so on an affine scheme its positive cohomology vanishes
by the quasi-coherent case (Stacks Project, Theorem 59.22.4, tag 03P2).
-/

public section

open CategoryTheory MonoidalCategory Opposite

universe u

namespace AlgebraicGeometry.Scheme

variable (S : Scheme.{u})

/-- The additive group of the structure sheaf on the small étale site. -/
noncomputable abbrev GaEtale : Sheaf (smallEtaleTopology S) AddCommGrpCat.{u} :=
  (restrictSmallEtale S).obj (Ga S)

/-- Sections of the additive sheaf over an étale object are its global functions. -/
@[simp↓]
lemma GaEtale_obj (U : S.Etale) :
    (GaEtale S).obj.obj (op U) = AddCommGrpCat.of Γ(U.left, ⊤) := by
  simpa only [GaEtale, restrictSmallEtale, Functor.sheafPushforwardContinuous_obj_obj_obj,
    Etale.forget_obj_left] using! Ga_obj S ((Etale.forget S).obj U)

/-- Restriction of additive sections is pullback of global functions. -/
@[simp↓]
lemma GaEtale_map_apply {U V : S.Etale} (f : U ⟶ V) (a : Γ(V.left, ⊤)) :
    (GaEtale S).obj.map f.op a = f.left.appTop a := by
  simpa only [GaEtale, restrictSmallEtale, Functor.sheafPushforwardContinuous_obj_obj_map,
    Etale.forget_map_left] using! Ga_map_apply S ((Etale.forget S).map f) a

/-- Degree-zero étale cohomology of the additive sheaf is the group of global functions. -/
noncomputable def gaEtaleHZeroEquiv : (GaEtale S).H 0 ≃+ Γ(S, ⊤) :=
  -- As in GaEtale_obj, restriction evaluates on the underlying scheme, here S itself.
  Sheaf.H.equiv₀ (GaEtale S) (Etale.mkIdTerminal S)

/-- The degree-zero equivalence evaluates at the terminal étale object. -/
lemma gaEtaleHZeroEquiv_def :
    gaEtaleHZeroEquiv S = Sheaf.H.equiv₀ (GaEtale S) (Etale.mkIdTerminal S) := (rfl)

/-- The étale sheaf of the structure module is the additive group on the small étale site. -/
noncomputable def etaleSheafUnitIso : Modules.etaleSheaf (𝟙_ S.Modules) ≅ GaEtale S :=
  -- The underlying abelian sheaf of the big unit module is definitionally Ga S.
  (restrictSmallEtale S).mapIso ((SheafOfModules.toSheaf _).mapIso (bigSheafUnitIso S))

-- In both directions, restriction evaluates the big sheaf at the underlying object
-- (Etale.forget S).obj U. Forgetting the module structure leaves the same sections.
/-- On an étale object, the comparison identifies the pullback of the structure
module with the structure module of the source. -/
@[simp]
lemma etaleSheafUnitIso_hom_hom_app_apply (U : S.Etale)
    (s : (Modules.etaleSheaf (𝟙_ S.Modules)).obj.obj (op U)) :
    (etaleSheafUnitIso S).hom.hom.app (op U) s =
      (Modules.pullbackObjUnitIso U.hom).hom.app ⊤ s :=
  bigSheafUnitIso_hom_val_app_apply S ((Etale.forget S).obj U) s

/-- The inverse comparison sends a function to a section of the pulled-back structure module. -/
@[simp]
lemma etaleSheafUnitIso_inv_hom_app_apply (U : S.Etale) (a : Γ(U.left, ⊤)) :
    (etaleSheafUnitIso S).inv.hom.app (op U) a =
      (Modules.pullbackObjUnitIso U.hom).inv.app ⊤ a := by
  simpa only [← bigSheafUnitIso_inv] using!
    unitToBigSheafUnit_val_app_apply S ((Etale.forget S).obj U) a

/-- The additive structure sheaf has no positive étale cohomology on an affine scheme. -/
instance subsingleton_H_gaEtale_succ_of_isAffine [IsAffine S] (n : ℕ) :
    Subsingleton ((GaEtale S).H (n + 1)) :=
  letI := Modules.subsingleton_H_etaleSheaf_succ_of_isAffine n (𝟙_ S.Modules)
  (Sheaf.H.map_bijective_of_isIso (etaleSheafUnitIso S).hom (n + 1)).surjective.subsingleton

end AlgebraicGeometry.Scheme
