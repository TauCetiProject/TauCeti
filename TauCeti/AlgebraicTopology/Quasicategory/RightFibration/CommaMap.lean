/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Comma
public import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.Whitehead
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.BaseChange
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.WeakHomotopyEquivalence

/-!
# Fibrewise equivalences and maps of comma simplicial sets

Base changing a map of coslices to a diagram gives a natural map of
comma simplicial sets. This is a weak equivalence if the map on each
fibre over the diagram is. When the index has a right anodyne vertex,
one may test just that fibre, in either direction.
-/

public section

open CategoryTheory Limits Simplicial

universe u

namespace SSet

/-- Two maps related by a commuting square with weak equivalences on the
vertical sides are weak equivalences together. -/
theorem IsWeakHomotopyEquivalence.iff_of_comm {A B D E : SSet.{u}}
    {a : A ⟶ B} {b : D ⟶ E} {f : A ⟶ D} {g : B ⟶ E}
    (h : f ≫ b = a ≫ g) (ha : IsWeakHomotopyEquivalence a) (hb : IsWeakHomotopyEquivalence b) :
    IsWeakHomotopyEquivalence f ↔ IsWeakHomotopyEquivalence g := by
  constructor
  · intro hf
    have : IsWeakHomotopyEquivalence (a ≫ g) := by rw [← h]; infer_instance
    exact .of_precomp a g
  · intro hg
    have : IsWeakHomotopyEquivalence (f ≫ b) := by rw [h]; infer_instance
    exact .of_postcomp f b

namespace comma

variable {C K K' : SSet.{u}} {x y : C _⦋0⦌}
  (k : coslice (const y : Δ[0] ⟶ C) ⟶ coslice (const x : Δ[0] ⟶ C))
  (hk : k ≫ coslice.π _ = coslice.π _) (i : K ⟶ C)

/-- Base change a map of coslices along a diagram. -/
noncomputable def mapCoslice : comma i y ⟶ comma i x :=
  (isPullback i x).lift (π i y) (toCoslice i y ≫ k)
    (by rw [Category.assoc, hk, (isPullback i y).w])

@[reassoc (attr := simp)]
lemma mapCoslice_π : mapCoslice k hk i ≫ π i x = π i y :=
  (isPullback i x).lift_fst _ _ _

@[reassoc (attr := simp)]
lemma mapCoslice_toCoslice : mapCoslice k hk i ≫ toCoslice i x = toCoslice i y ≫ k :=
  (isPullback i x).lift_snd _ _ _

/-- Naturality for a change of indexing simplicial set. -/
theorem mapCoslice_map {i' : K' ⟶ C} (a : K' ⟶ K) (h : a ≫ i = i') :
    mapCoslice k hk i' ≫ map a h = map a h ≫ mapCoslice k hk i := by
  apply (isPullback i x).hom_ext <;> simp

/-- Comparison on fibres with the original map of coslices. -/
theorem isWeakHomotopyEquivalence_fiber_mapCoslice_iff (t : K _⦋0⦌) :
    IsWeakHomotopyEquivalence (fiber.map (mapCoslice k hk i) (mapCoslice_π k hk i) t) ↔
      IsWeakHomotopyEquivalence (fiber.map k hk (i.app _ t)) := by
  refine IsWeakHomotopyEquivalence.iff_of_comm
    (a := (fiber.isoOfIsPullback (isPullback i y).flip t).hom)
    (b := (fiber.isoOfIsPullback (isPullback i x).flip t).hom) ?_ inferInstance inferInstance
  rw [← cancel_mono (fiber (coslice.π _) (i.app _ t)).ι]
  simp

variable [C.Quasicategory]

/-- A fibrewise weak equivalence over the diagram induces a weak equivalence
of the total comma simplicial sets. -/
theorem isWeakHomotopyEquivalence_mapCoslice
    (h : ∀ t : K _⦋0⦌, IsWeakHomotopyEquivalence (fiber.map k hk (i.app _ t))) :
    IsWeakHomotopyEquivalence (mapCoslice k hk i) := by
  apply IsHomotopyEquivalenceOver.isWeakHomotopyEquivalence
    (p := π i y) (q := π i x)
  apply (LeftFibration.forall_isWeakHomotopyEquivalence_fiber_map_iff (mapCoslice_π k hk i)).1
  exact fun t ↦ (isWeakHomotopyEquivalence_fiber_mapCoslice_iff k hk i t).2 (h t)

/-- Over an index with a right anodyne vertex, the fibre at this single
vertex tests equivalence of the total spaces. -/
theorem isWeakHomotopyEquivalence_mapCoslice_iff {t : K _⦋0⦌}
    (ht : rightAnodyneExtensions (const t : Δ[0] ⟶ K)) :
    IsWeakHomotopyEquivalence (mapCoslice k hk i) ↔
      IsWeakHomotopyEquivalence (fiber.map k hk (i.app _ t)) := by
  have he (z : C _⦋0⦌) : IsWeakHomotopyEquivalence (fiber (π i z) t).ι :=
    (rightAnodyneExtensions_le_anodyneExtensions _
      (ht.of_isPullback (fiber.isPullback (π i z) t).flip)).isWeakHomotopyEquivalence
  rw [← isWeakHomotopyEquivalence_fiber_mapCoslice_iff]
  exact (IsWeakHomotopyEquivalence.iff_of_comm (fiber.map_ι _ (mapCoslice_π k hk i) t)
    (he y) (he x)).symm

end comma

end SSet
