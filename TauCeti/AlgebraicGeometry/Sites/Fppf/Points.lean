/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import TauCeti.AlgebraicGeometry.Sites.Fpqc

/-!
# Lifting points along coverings of schemes

An fpqc covering sieve of the spectrum of a field `K` contains the morphism `Spec L ⟶ Spec K` of a
field extension `L` of `K`. Every point of a scheme lies in the image of an open map which belongs
to a given fppf covering sieve, since flat morphisms locally of finite presentation are open.

## Main results

* `TauCeti.AlgebraicGeometry.Scheme.exists_field_of_mem_fpqcTopology`
* `TauCeti.AlgebraicGeometry.Scheme.exists_isOpenMap_mem_range_of_mem_fppfTopology`
-/

public section

open CategoryTheory

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

/-- Every fpqc covering sieve of the spectrum of a field `K` contains the morphism `Spec L ⟶ Spec K`
of some field extension. -/
theorem Scheme.exists_field_of_mem_fpqcTopology {K : Type u} [Field K]
    {R : Sieve (Spec (.of K))} (hR : R ∈ Scheme.fpqcTopology (Spec (.of K))) :
    ∃ (L : Type u) (_ : Field L) (i : K →+* L), R (Spec.map (CommRingCat.ofHom i)) := by
  obtain ⟨V, g, hg, v, -⟩ :=
    Scheme.exists_mem_range_of_mem_fpqcTopology hR (IsLocalRing.closedPoint K)
  obtain ⟨i, hi⟩ := Spec.map_surjective (V.fromSpecResidueField v ≫ g)
  refine ⟨V.residueField v, inferInstance, i.hom, ?_⟩
  rw [CommRingCat.ofHom_hom, hi]
  exact R.downward_closed hg _

/-- Every point of a scheme `T` lies in the image of an open map `g : V ⟶ T` belonging to a given
fppf covering sieve of `T`. -/
theorem Scheme.exists_isOpenMap_mem_range_of_mem_fppfTopology {T : Scheme.{u}} {R : Sieve T}
    (hR : R ∈ Scheme.fppfTopology T) (t : T) :
    ∃ (V : Scheme.{u}) (g : V ⟶ T), IsOpenMap g ∧ R g ∧ t ∈ Set.range g := by
  rw [Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition] at hR
  obtain ⟨Q, ⟨hs, hQ⟩, hle⟩ := hR
  obtain ⟨_, _, hg, hv⟩ := hs t
  cases hg with
  | @of V g hg =>
  obtain ⟨_, _⟩ := hQ hg
  exact ⟨V, g, g.isOpenMap, hle _ _ hg, hv⟩

end TauCeti.AlgebraicGeometry
