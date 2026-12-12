/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.HomotopyOrbits.Descent
public import TauCeti.AlgebraicTopology.SimplicialSet.Factorization
import Mathlib.CategoryTheory.LiftingProperties.Adjunction
import Mathlib.CategoryTheory.LiftingProperties.Limits
import Mathlib.CategoryTheory.Types.Epimorphisms

/-!
# Lifting properties of simplicial orbits

Orbits send projective cofibrations to monomorphisms and projective trivial
cofibrations to anodyne extensions by the adjunction with the trivial action.

For equivariant maps into a principal action there is also a result on fibrations:
the orbit map is a Kan fibration, or a trivial fibration, precisely when the
underlying simplicial map is. Indeed, the orbit square is cartesian and these
lifting properties descend along any degreewise surjection. In particular taking
orbits of a trivial fibration onto a principal action presents the base up to a
trivial fibration.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
open HomotopicalAlgebra MorphismProperty CategoryTheory.Mod
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace SSet

section Descent

variable {E X B Y : SSet.{u}} {q : E ⟶ X} {π : E ⟶ B} {p : X ⟶ Y} {r : B ⟶ Y}
  (sq : IsPullback q π p r) [Epi p]

include sq

/-- A lifting property against a map into a simplex can be tested after pullback
along a degreewise surjection. -/
theorem hasLiftingProperty_iff_of_isPullback_of_epi {A : SSet.{u}} {n : ℕ} (i : A ⟶ Δ[n]) :
    HasLiftingProperty i q ↔ HasLiftingProperty i r := by
  refine ⟨fun h ↦ ?_, fun _ ↦ sq.flip.hasLiftingProperty _⟩
  refine ⟨fun {a b} comm ↦ ?_⟩
  obtain ⟨x, hx⟩ := (epi_iff_surjective (p.app _)).mp inferInstance (yonedaEquiv b)
  let s : Δ[n] ⟶ X := yonedaEquiv.symm x
  have hs : s ≫ p = b := by
    unfold s
    rw [yonedaEquiv_symm_comp, hx, Equiv.symm_apply_apply]
  have w : (i ≫ s) ≫ p = a ≫ r := by rw [Category.assoc, hs, comm.w]
  have lifted : CommSq (sq.lift _ _ w) i q s := ⟨sq.lift_fst _ _ _⟩
  exact ⟨⟨{ l := lifted.lift ≫ π
            fac_left := by rw [← Category.assoc, lifted.fac_left, IsPullback.lift_snd]
            fac_right := by rw [Category.assoc, ← sq.w, ← Category.assoc, lifted.fac_right, hs]
          }⟩⟩

/-- Kan fibrations descend along degreewise surjections. -/
theorem fibration_iff_of_isPullback_of_epi : Fibration q ↔ Fibration r := by
  rw [modelCategoryQuillen.fibration_iff, modelCategoryQuillen.fibration_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ modelCategoryQuillen.J.rlp.of_isPullback sq.flip h⟩
  intro A B' i hi
  simp only [modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨j⟩⟩ := hi
  exact (hasLiftingProperty_iff_of_isPullback_of_epi sq Λ[n + 1, j].ι).mp
    (h _ (modelCategoryQuillen.horn_ι_mem_J _ _))

/-- Trivial fibrations descend along degreewise surjections. -/
theorem rlp_monomorphisms_iff_of_isPullback_of_epi :
    (monomorphisms SSet).rlp q ↔ (monomorphisms SSet).rlp r := by
  rw [rlp_monomorphisms]
  refine ⟨fun h ↦ ?_, fun h ↦ modelCategoryQuillen.I.rlp.of_isPullback sq.flip h⟩
  rintro _ _ _ ⟨n⟩
  exact (hasLiftingProperty_iff_of_isPullback_of_epi sq ∂Δ[n].ι).mp
    (h _ (modelCategoryQuillen.boundary_ι_mem_I _))

end Descent

section Orbits

variable {G : SSet.{u}} [MonObj G] {Q X : Mod SSet G} (q : Q ⟶ X)

/-- Left lifting against maps detected by forgetting the action implies left lifting
of the orbit map against the same class of underlying maps. -/
theorem llp_orbits_map (T : MorphismProperty SSet.{u})
    (hq : (T.inverseImage (Mod.forget G)).llp q) : T.llp ((orbits G).map q) :=
  fun _ _ f hf ↦ ((orbitsAdjunction G).hasLiftingProperty_iff q f).mpr
    (hq ((trivialActionFunctor G).map f) hf)

/-- Orbits send projective cofibrations to monomorphisms. -/
theorem mono_orbits_map
    (hq : ((monomorphisms SSet).rlp.inverseImage (Mod.forget G)).llp q) :
    Mono ((orbits G).map q) := by
  have hm := llp_orbits_map q _ hq
  rw [rlp_monomorphisms, modelCategoryQuillen.llp_rlp_I] at hm
  exact hm

/-- Orbits send projective trivial cofibrations to anodyne extensions. -/
theorem anodyneExtensions_orbits_map
    (hq : ((fibrations SSet).inverseImage (Mod.forget G)).llp q) :
    anodyneExtensions ((orbits G).map q) :=
  llp_orbits_map q _ hq

namespace PrincipalBundle

variable {Y : SSet.{u}} (p : X.X ⟶ Y) (h : IsKernelPair p (snd G X.X) γ[G,X.X])

include h in
/-- For an equivariant map into a principal action, passing to orbits preserves and
reflects Kan fibrations. -/
theorem fibration_orbits_map_iff :
    Fibration ((orbits G).map q) ↔ Fibration q.hom :=
  (fibration_iff_of_isPullback_of_epi (isPullback_orbits_map q p h)).symm

include h in
/-- For an equivariant map into a principal action, passing to orbits preserves and
reflects trivial fibrations. -/
theorem rlp_monomorphisms_orbits_map_iff :
    (monomorphisms SSet).rlp ((orbits G).map q) ↔ (monomorphisms SSet).rlp q.hom :=
  (rlp_monomorphisms_iff_of_isPullback_of_epi (isPullback_orbits_map q p h)).symm

variable [Epi p]

/-- The orbits of a fibration over the total space fibre over the base. -/
theorem fibration_orbits_map_comp_orbitsIso_hom [Fibration q.hom] :
    Fibration ((orbits G).map q ≫ (orbitsIso X p h).hom) :=
  (fibration_iff_of_isPullback_of_epi
    (isPullback_orbits_map_comp_orbitsIso_hom X q p h)).mp inferInstance

/-- A trivial fibration onto a principal action, for instance a projective cofibrant
replacement, induces an actual trivial fibration from the source orbits onto the base. -/
theorem rlp_monomorphisms_orbits_map_comp_orbitsIso_hom
    (hq : (monomorphisms SSet).rlp q.hom) :
    (monomorphisms SSet).rlp ((orbits G).map q ≫ (orbitsIso X p h).hom) :=
  (rlp_monomorphisms_iff_of_isPullback_of_epi
    (isPullback_orbits_map_comp_orbitsIso_hom X q p h)).mp hq

end PrincipalBundle

end Orbits

end SSet
