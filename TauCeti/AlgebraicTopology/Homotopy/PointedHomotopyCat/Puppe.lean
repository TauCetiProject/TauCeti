/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import TauCeti.AlgebraicTopology.Homotopy.PointedHomotopyCat.ReducedMappingCone
public import TauCeti.AlgebraicTopology.Homotopy.PointedHomotopyCat.ZeroMorphisms
public import TauCeti.Topology.Homotopy.ReducedMappingCone.Sequence

/-!
# Exactness of the Puppe sequence on pointed homotopy classes

Precomposing with the maps of the based Puppe sequence gives a long exact sequence of pointed
homotopy classes into any based space. The distinguished element of each term is the constant
class. Exactness says that a class pulls back to the constant class precisely when it is the
pullback of a class on the next term.

The first two exactness statements come from the extension and homotopy extension criteria for
the reduced mapping cone. At the first suspension, the isomorphism `inclConeIso` identifies the
pair with the extension pair for the target inclusion. The reversal in that isomorphism gives
the signed suspension that starts the next block.

## References

* A. Hatcher, *Algebraic Topology*, §4.3, the exact sequence of a cofiber sequence.
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.PointedHomotopyCat

open BasedTopologicalSpace BasedTopologicalSpace.reducedMappingCone

variable {X Y : BasedTopologicalSpace.{u}}

/-- Precomposition into `Z` is exact at `Y` in the sequence `X → Y → C_f`. -/
theorem exact_precomp_incl (f : X ⟶ Y) (Z : BasedTopologicalSpace.{u}) :
    Function.Exact
      (fun k : quotient.obj (reducedMappingCone f) ⟶ quotient.obj Z ↦
        quotient.map (incl f) ≫ k)
      (fun k ↦ quotient.map f ≫ k) := by
  have nullComposite : quotient.map f ≫ quotient.map (incl f) = 0 := by
    rw [← quotient.map_comp, ← quotient.map_zero, quotient_map_eq_iff]
    simpa only [ContinuousMap.HomotopicRel, comp_eq_hom_comp, Hom.toContinuousMap_comp,
      zero_toContinuousMap, Hom.toContinuousMap_id, ContinuousMap.id_comp] using
      Nonempty.intro (nullhomotopy f (Hom.id (reducedMappingCone f)))
  refine Function.Exact.of_comp_eq_zero_of_ker_in_range ?_ ?_
  · funext k
    simp [← Category.assoc, nullComposite]
  · intro k hk
    obtain ⟨g, rfl⟩ := quotient.map_surjective k
    rw [← quotient.map_comp, ← quotient.map_zero, quotient_map_eq_iff,
      comp_eq_hom_comp, Hom.toContinuousMap_comp, zero_toContinuousMap] at hk
    obtain ⟨h, hh⟩ := (exists_extension_iff f g).2 hk
    exact ⟨quotient.map h, by
      dsimp only
      rw [← quotient.map_comp, comp_eq_hom_comp, hh]⟩

/-- Precomposition into `Z` is exact at `C_f` in the sequence `Y → C_f → ΣX`. -/
theorem exact_precomp_collapse (f : X ⟶ Y) (Z : BasedTopologicalSpace.{u}) :
    Function.Exact
      (fun k : quotient.obj (BasedTopologicalSpace.reducedSuspension.obj X) ⟶ quotient.obj Z ↦
        quotient.map (collapse f) ≫ k)
      (fun k ↦ quotient.map (incl f) ≫ k) := by
  intro k
  obtain ⟨h, rfl⟩ := quotient.map_surjective k
  dsimp only
  rw [← quotient.map_comp, ← quotient.map_zero, quotient_map_eq_iff,
    comp_eq_hom_comp, zero_toContinuousMap]
  refine (exists_homotopicRel_comp_collapse_iff f h).symm.trans ?_
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨quotient.map d, by
      dsimp only
      exact (quotient.map_comp ..).symm.trans ((quotient_map_eq_iff _ _).2 hd.symm)⟩
  · rintro ⟨k, hk⟩
    obtain ⟨d, rfl⟩ := quotient.map_surjective k
    dsimp only at hk
    rw [← quotient.map_comp, quotient_map_eq_iff] at hk
    exact ⟨d, hk.symm⟩

/-- Precomposition into `Z` is exact at `ΣX` in `C_f → ΣX → ΣY`, with the second map given by
reversal followed by the suspension of `f`. -/
theorem exact_precomp_signedSuspension (f : X ⟶ Y) (Z : BasedTopologicalSpace.{u}) :
    Function.Exact
      (fun k : quotient.obj (BasedTopologicalSpace.reducedSuspension.obj Y) ⟶ quotient.obj Z ↦
        quotient.map (reducedSuspensionReverse X ≫ BasedTopologicalSpace.reducedSuspension.map f) ≫
          k)
      (fun k ↦ quotient.map (collapse f) ≫ k) := by
  have hcollapse : quotient.map (collapse (incl f)) =
      (inclConeIso f).hom ≫
        quotient.map
          (reducedSuspensionReverse X ≫ BasedTopologicalSpace.reducedSuspension.map f) := by
    rw [← inclConeIso_inv_comp_quotient_map_collapse, Iso.hom_inv_id_assoc]
  intro k
  dsimp only
  rw [← quotient_map_incl_comp_inclConeIso_hom, Category.assoc]
  simpa only [hcollapse, Set.mem_range, Category.assoc, cancel_epi] using
    exact_precomp_collapse (incl f) Z ((inclConeIso f).hom ≫ k)

/-- **Long exact Puppe sequence.** Precomposition into `Z` is exact at every interior term
of the Puppe sequence of `a`. The image of the map from term `n + 2` to term `n + 1` consists
of precisely the classes at `n + 1` that become constant at term `n`. -/
theorem exact_precomp_puppeSequence (a : Arrow BasedTopologicalSpace.{u})
    (Z : BasedTopologicalSpace.{u}) (n : ℕ) :
    Function.Exact
      (fun k : quotient.obj ((puppeSequence.obj a).obj (n + 2)) ⟶ quotient.obj Z ↦
        quotient.map ((puppeSequence.obj a).map (homOfLE (Nat.le_add_right (n + 1) 1))) ≫ k)
      (fun k ↦ quotient.map ((puppeSequence.obj a).map (homOfLE (Nat.le_add_right n 1))) ≫ k) := by
  simp only [puppeSequence_obj_map_succ]
  induction n using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    rcases n with _ | _ | _ | n
    · simpa only [Nat.reduceAdd, puppeStep_one_app, puppeStep_zero_app] using!
        exact_precomp_incl a.hom Z
    · simpa only [Nat.reduceAdd, puppeStep_two_app, puppeStep_one_app] using!
        exact_precomp_collapse a.hom Z
    · simpa only [Nat.reduceAdd, puppeStep_add_three_app, puppeStep_zero_app, puppeStep_two_app,
        signedSuspension_obj_hom] using! exact_precomp_signedSuspension a.hom Z
    · simpa only [puppeStep_add_three_app, puppeTerm, Functor.comp_obj] using!
        ih n (by omega) (signedSuspension.obj a)

end TauCeti.PointedHomotopyCat
