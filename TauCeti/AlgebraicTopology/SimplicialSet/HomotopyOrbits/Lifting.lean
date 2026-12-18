/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.HomotopyOrbits.Descent
public import TauCeti.AlgebraicTopology.SimplicialSet.Descent
import TauCeti.CategoryTheory.MorphismProperty.LiftingProperty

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

## References

* P. G. Goerss and J. F. Jardine, *Simplicial homotopy theory*, Chapter V, Section 2.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
open HomotopicalAlgebra MorphismProperty CategoryTheory.Mod
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace SSet

section Orbits

variable {G : SSet.{u}} [MonObj G] {Q X : Mod SSet G} (q : Q ⟶ X)

/-- Left lifting against maps detected by forgetting the action implies left lifting
of the orbit map against the same class of underlying maps. -/
theorem llp_orbits_map (T : MorphismProperty SSet.{u})
    (hq : (T.inverseImage (Mod.forget G)).llp q) : T.llp ((orbits G).map q) :=
  (orbitsAdjunction G).strictMap_llp_le_llp
    (P := T.inverseImage (Mod.forget G)) (W := T) (fun _ _ _ hf ↦ hf) _ ⟨hq⟩

/-- Orbits send projective cofibrations to monomorphisms. -/
theorem mono_orbits_map
    (hq : ((monomorphisms SSet).rlp.inverseImage (Mod.forget G)).llp q) :
    Mono ((orbits G).map q) := by
  have hm := llp_orbits_map q _ hq
  rw [rlp_monomorphisms, modelCategoryQuillen.llp_rlp_I] at hm
  exact (monomorphisms.iff _).mp hm

/-- Orbits send projective trivial cofibrations to anodyne extensions. -/
theorem anodyneExtensions_orbits_map
    (hq : ((fibrations SSet).inverseImage (Mod.forget G)).llp q) :
    anodyneExtensions ((orbits G).map q) := by
  rw [anodyneExtensions_eq_llp_rlp, ← modelCategoryQuillen.fibrations_eq]
  exact llp_orbits_map q _ hq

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
