/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Simple
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Archimedean.WeightRep.Linear
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.RingTheory.SimpleModule.Rank
import TauCeti.CategoryTheory.Linear.Endomorphism

/-!
# Simple actions of even weight of the real Weil group

For even `n`, taking the vectors fixed by `j` identifies the actions of weight `n` with real vector
spaces. So the actions are classified by their complex dimension, and there is exactly one simple
action up to isomorphism. It has complex dimension one, and its endomorphisms are the real
scalars. No finiteness of the underlying space is assumed.

## Main results

* `WeightRep.nonempty_iso_iff_rank_eq_of_even`: two actions of the same even weight are
  isomorphic exactly when their complex dimensions agree.
* `WeightRep.simple_iff_finrank_eq_one_of_even`: an action of even weight is simple exactly when its
  complex dimension is one.
* `WeightRep.exists_simple_of_even` and `WeightRep.nonempty_iso_of_simple_of_even`: a simple
  action of even weight exists and is unique up to isomorphism.
* `WeightRep.bijective_algebraMap_end_of_simple_of_even`: each endomorphism of a simple
  action of even weight is multiplication by a unique real number.
-/

public section

open CategoryTheory

universe u

namespace TauCeti.ClassFieldTheory.WeilGroupReal.WeightRep

variable {n : ℤ}

/-- Two actions of the same even weight are isomorphic exactly when their underlying complex
spaces have the same dimension, which can be infinite. -/
theorem nonempty_iso_iff_rank_eq_of_even (hn : Even n) (X Y : WeightRep.{u} n) :
    Nonempty (X ≅ Y) ↔ Module.rank ℂ X.space = Module.rank ℂ Y.space := by
  let F := toStarModuleFunctor.{u} hn ⋙ realPointsFunctor
  rw [← rank_realPointsFunctor_obj (X.toStarModule hn),
    ← rank_realPointsFunctor_obj (Y.toStarModule hn), ← Module.nonempty_linearEquiv_iff_rank_eq]
  exact ⟨fun ⟨e⟩ ↦ ⟨(F.mapIso e).toLinearEquiv⟩, fun ⟨e⟩ ↦ ⟨F.preimageIso e.toModuleIso⟩⟩

/-- An action of even weight is simple exactly when its complex dimension is one. -/
theorem simple_iff_finrank_eq_one_of_even (hn : Even n) (X : WeightRep.{u} n) :
    Simple X ↔ Module.finrank ℂ X.space = 1 := by
  rw [← simple_obj_iff (toStarModuleFunctor.{u} hn ⋙ realPointsFunctor) X,
    simple_iff_isSimpleModule, isSimpleModule_iff_finrank_eq_one]
  exact (finrank_realPointsFunctor_obj (X.toStarModule hn)).congr_left

/-- There is a simple action of each even weight. -/
theorem exists_simple_of_even (hn : Even n) : ∃ X : WeightRep.{u} n, Simple X := by
  let F := toStarModuleFunctor.{u} hn ⋙ realPointsFunctor
  have : Simple (ModuleCat.of ℝ (ULift.{u} ℝ)) := by
    rw [simple_iff_isSimpleModule, isSimpleModule_iff_finrank_eq_one]
    simp
  exact ⟨F.objPreimage (ModuleCat.of ℝ (ULift.{u} ℝ)),
    (simple_obj_iff F _).1 (Simple.of_iso (F.objObjPreimageIso _))⟩

/-- Any two simple actions of the same even weight are isomorphic. -/
theorem nonempty_iso_of_simple_of_even (hn : Even n) (X Y : WeightRep.{u} n) [hX : Simple X]
    [hY : Simple Y] : Nonempty (X ≅ Y) := by
  rw [simple_iff_finrank_eq_one_of_even hn, ← Module.rank_eq_one_iff_finrank_eq_one] at hX hY
  rw [nonempty_iso_iff_rank_eq_of_even hn, hX, hY]

/-- The endomorphisms of a simple action of even weight are the real scalars: the structure map
from `ℝ` to its endomorphism algebra is bijective. -/
theorem bijective_algebraMap_end_of_simple_of_even (hn : Even n) (X : WeightRep.{u} n)
    [hX : Simple X] : Function.Bijective (algebraMap ℝ (End X)) := by
  refine ⟨(algebraMap ℝ (End X)).injective, fun f ↦ ?_⟩
  let F := toStarModuleFunctor.{u} hn ⋙ realPointsFunctor
  have h : Module.finrank ℝ (F.obj X) = 1 :=
    (finrank_realPointsFunctor_obj (X.toStarModule hn)).trans
      ((simple_iff_finrank_eq_one_of_even hn X).1 hX)
  obtain ⟨c, hc, -⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one h (F.map f.asHom).hom
  have hr : (algebraMap ℝ (End X) c).asHom.hom.hom = c • LinearMap.id := by simp
  refine ⟨c, End.ext (F.map_injective (ModuleCat.hom_ext (LinearMap.ext fun v ↦
    Subtype.ext ?_)))⟩
  exact (LinearMap.congr_fun hr v.val).trans
    (congrArg Subtype.val (LinearMap.congr_fun hc v)).symm

end TauCeti.ClassFieldTheory.WeilGroupReal.WeightRep
