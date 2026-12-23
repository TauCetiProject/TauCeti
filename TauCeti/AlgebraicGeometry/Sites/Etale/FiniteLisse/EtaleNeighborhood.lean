/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.ModuleSheaf
import TauCeti.AlgebraicGeometry.Sites.Etale.GeometricPoint
import TauCeti.CategoryTheory.Sites.Grothendieck

/-!
# Finite lisse sheaves on étale neighbourhoods of a geometric point

A finite lisse étale sheaf of `Λ`-modules on a scheme `X` is constant on the members of an étale
covering of `X`. A geometric point `s` of `X` lifts to one of them, so the sheaf is constant on an
étale neighbourhood of `s`. For finitely many finite lisse sheaves, a common refinement of the
coverings gives one étale neighbourhood of `s` on which all of them are constant.

## Main results

* `CategoryTheory.Sheaf.exists_smallEtalePullback_iso_constantSheaf`: finitely many finite lisse
  sheaves are simultaneously constant on an étale neighbourhood of a geometric point.

## References

* The Stacks Project, Section 59.64, Locally constant sheaves.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry Scheme

namespace CategoryTheory.Sheaf

variable {X : Scheme.{u}} {Λ : Type u} [Ring Λ]

/-- Finitely many finite lisse sheaves are simultaneously constant on an étale neighbourhood of a
geometric point. -/
theorem exists_smallEtalePullback_iso_constantSheaf {ι : Type*} (S : Finset ι)
    (G : ι → Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)) (hG : ∀ i ∈ S, (G i).IsFiniteLisse)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X) :
    ∃ (U : Scheme.{u}) (f : U ⟶ X) (_ : Etale f) (t : Spec (.of Ω) ⟶ U), t ≫ f = s ∧
      ∀ i ∈ S, ∃ M : ModuleCat.{u} Λ, Module.Finite Λ M ∧
        Nonempty ((f.smallEtalePullback (ModuleCat.{u} Λ)).obj (G i) ≅
          (constantSheaf (smallEtaleTopology U) (ModuleCat.{u} Λ)).obj M) := by
  obtain ⟨W, f, hf, t, ht⟩ := exists_comp_left_eq_of_mem_smallEtaleTopology
    ((smallEtaleTopology X).finset_inf_mem (t := S)
      fun i hi ↦ (G i).isLocallyConstantIn_iff (P := ModuleCat.isFG Λ).1 (hG i hi)
        (Etale.mk (𝟙 X))) s
  refine ⟨W.left, W.hom, W.prop, t, ?_, fun i hi ↦ ?_⟩
  · -- The structure morphism of `W` is `f.left`, as `f` is a morphism to the terminal object `𝟙 X`.
    have hW : W.hom = f.left := (MorphismProperty.Over.w f).symm.trans (Category.comp_id _)
    rw [hW, ht]
  obtain ⟨M, hM, e⟩ := ((G i).locallyConstantSieve_smallEtaleTopology_iff _ f).1
    (Finset.inf_le (f := fun i ↦ (G i).locallyConstantSieve (ModuleCat.isFG Λ) _) hi f hf)
  exact ⟨M, M.isFG_iff.1 hM, e⟩

end CategoryTheory.Sheaf
