/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Linear.SplitSimpleFamily
public import TauCeti.CategoryTheory.Monoidal.Pivotal.ScalarTrace
import TauCeti.CategoryTheory.Monoidal.Pivotal.Biproduct

/-!
# Pivotal structures and split simple families

Let `C` be a pivotal `R`-linear category, for a commutative semiring `R`, with a split simple family
`S` (`TauCeti.IsSplitSimpleFamily`): the endomorphisms of every member are the scalars, and every
object is a finite biproduct of members. Then the traces are determined by the dimensions of the
members of `S`.

## Main results

* `TauCeti.IsSplitSimpleFamily.sphericalCategory_iff_leftDim_eq_rightDim`: `C` is spherical if and
  only if the left and the right dimension of every member of `S` agree. For all simple objects of a
  finite semisimple category over an algebraically closed field, this is
  `TauCeti.sphericalCategory_iff_leftDim_eq_rightDim`.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], Definition 4.7.14,
  p. 75, for spherical structures.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe w v u

namespace TauCeti

/-- A pivotal structure on a category with a split simple family is spherical if and only if the
left and the right dimension of every member of the family agree. -/
theorem IsSplitSimpleFamily.sphericalCategory_iff_leftDim_eq_rightDim {R : Type w}
    [CommSemiring R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
    [MonoidalCategory C] [HasFiniteBiproducts C] [MonoidalPreadditive C] [MonoidalLinear R C]
    [RigidCategory C] [PivotalCategory C] {ι : Type*} {S : ι → C} (hS : IsSplitSimpleFamily R S) :
    SphericalCategory C ↔ ∀ a, leftDim (S a) = rightDim (S a) := by
  refine ⟨fun _ a ↦ leftDim_eq_rightDim (S a), fun h ↦ ⟨fun {X} f ↦ ?_⟩⟩
  obtain ⟨κ, _, k, ⟨e⟩⟩ := hS.exists_iso_biproduct X
  rw [← leftTrace_conj e, ← rightTrace_conj e, leftTrace_biproduct, rightTrace_biproduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  obtain ⟨r, hr⟩ := (hS.bijective_algebraMap (k i)).2 (End.of
    (biproduct.ι (fun i ↦ S (k i)) i ≫ (e.inv ≫ f ≫ e.hom) ≫ biproduct.π (fun i ↦ S (k i)) i))
  rw [leftTrace_eq_smul_leftDim_of_algebraMap_eq hr,
    rightTrace_eq_smul_rightDim_of_algebraMap_eq hr, h]

end TauCeti
