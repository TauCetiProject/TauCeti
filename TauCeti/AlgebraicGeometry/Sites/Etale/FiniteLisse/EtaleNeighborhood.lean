/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.ModuleSheaf
import TauCeti.AlgebraicGeometry.Sites.Etale.FiniteLisse.Extensions
import TauCeti.AlgebraicGeometry.Sites.Etale.GeometricPoint
import TauCeti.CategoryTheory.Sites.Grothendieck

/-!
# Finite lisse sheaves on étale neighbourhoods of a geometric point

A finite lisse étale sheaf of `Λ`-modules on a scheme `X` is constant on the members of an étale
covering of `X`. A geometric point `s` of `X` lifts to one of them, so the sheaf is constant on an
étale neighbourhood of `s`. For finitely many finite lisse sheaves, a common refinement of the
coverings gives one étale neighbourhood of `s` on which all of them are constant. In the same way,
if `F ⟶ G` is an epimorphism and `G` is a quotient of the constant sheaf on a finite free module,
then on an étale neighbourhood of `s` there is a morphism from this constant sheaf to `F` whose
composite with `F ⟶ G` is an epimorphism.

## Main results

* `CategoryTheory.Sheaf.exists_smallEtalePullback_iso_constantSheaf`: finitely many finite lisse
  sheaves are simultaneously constant on an étale neighbourhood of a geometric point.
* `CategoryTheory.Sheaf.exists_epi_comp_smallEtalePullback_map`: for epimorphisms `F ⟶ G` and
  `P ⟶ G`, with `P` the constant sheaf on a finite free module, there is a morphism `P ⟶ F` on an
  étale neighbourhood of a geometric point whose composite with `F ⟶ G` is an epimorphism.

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
  obtain ⟨W, f, hf, t, ht⟩ := exists_comp_hom_eq_of_mem_smallEtaleTopology
    ((smallEtaleTopology X).finset_inf_mem (t := S)
      fun i hi ↦ (G i).isLocallyConstantIn_iff (P := ModuleCat.isFG Λ).1 (hG i hi)
        (Etale.mk (𝟙 X))) s
  refine ⟨W.left, W.hom, W.prop, t, ht, fun i hi ↦ ?_⟩
  obtain ⟨M, hM, e⟩ := ((G i).locallyConstantSieve_smallEtaleTopology_iff _ f).1
    (Finset.inf_le (f := fun i ↦ (G i).locallyConstantSieve (ModuleCat.isFG Λ) _) hi f hf)
  exact ⟨M, M.isFG_iff.1 hM, e⟩

/-- Let `p : F ⟶ G` be an epimorphism of étale sheaves, and `σ` an epimorphism to `G` from the
constant sheaf on a finite free module `P`. On an étale neighbourhood of a given geometric point,
there is a morphism from the constant sheaf on `P` to `F` whose composite with `p` is an
epimorphism. -/
theorem exists_epi_comp_smallEtalePullback_map
    {F G : Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)} (p : F ⟶ G) [Epi p]
    {P : ModuleCat.{u} Λ} [Module.Free Λ P] [Module.Finite Λ P]
    (σ : (constantSheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)).obj P ⟶ G) [Epi σ]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X) :
    ∃ (U : Scheme.{u}) (f : U ⟶ X) (_ : Etale f) (t : Spec (.of Ω) ⟶ U)
      (g : (constantSheaf (smallEtaleTopology U) (ModuleCat.{u} Λ)).obj P ⟶
        (f.smallEtalePullback (ModuleCat.{u} Λ)).obj F),
      t ≫ f = s ∧ Epi (g ≫ (f.smallEtalePullback (ModuleCat.{u} Λ)).map p) := by
  obtain ⟨R, hR, hlift⟩ := exists_mem_comp_smallEtalePullback_map_eq p σ
  obtain ⟨W, f, hf, t, ht⟩ := exists_comp_hom_eq_of_mem_smallEtaleTopology hR s
  obtain ⟨g, hg⟩ := hlift f hf
  exact ⟨W.left, W.hom, W.prop, t, g, ht,
    (congr_arg (fun φ ↦ Epi φ) hg).mpr (epi_comp _ _)⟩

end CategoryTheory.Sheaf
