/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.ObjectProperty.Approximation.Dimension
public import TauCeti.CategoryTheory.ObjectProperty.Approximation.Orthogonal
public import TauCeti.CategoryTheory.ObjectProperty.HasFiniteResolution.AdditiveClosure

/-!
# Finite additive generators of self-orthogonal subcategories

Let `P` be a self-orthogonal additive subcategory closed under retracts, with each
object of finite projective dimension. Suppose each `add T` for `T` in `P` admits right
approximations. A finite `P`-coresolution of a separator supplies a single additive
generator of `P`. Indeed, take the sum of the terms of the coresolution. Repeated
approximations by its additive closure allow dimension shifting until a given object's
projective dimension is exceeded. The first approximation then splits.

There is no uniform dimension bound in this argument. Dually a resolution of a
coseparator suffices in the case of finite injective dimensions and left approximations.

## References

* M. Auslander and I. Reiten, *Applications of contravariantly finite subcategories*,
  Advances in Mathematics 86 (1991), 111–152, Theorem 5.5, for the application to the
  Ext-injectives of a resolving subcategory of finite modules over an Artin algebra.
-/

public section

namespace CategoryTheory.ObjectProperty

open Limits Opposite TauCeti

universe w v u

attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  (P : ObjectProperty C) [P.IsStableUnderRetracts]
  [P.IsClosedUnderBinaryProducts] {G : C}

/-- A finite coresolution of a separator yields an additive generator for a self-orthogonal
subcategory of objects of finite projective dimension, provided the individual additive
closures admit right approximations. -/
theorem exists_additiveClosure_eq_of_isSeparator
    (hP : P ≤ P.positiveExtRightOrthogonal.{w})
    (hd : ∀ X, P X → ∃ n, HasProjectiveDimensionLE X n)
    (hfin : ∀ T, P T → (additiveClosure T).IsContravariantlyFinite)
    (hG : IsSeparator G) (hg : P.op.hasFiniteResolution (op G)) :
    ∃ T : C, additiveClosure T = P := by
  obtain ⟨_, h⟩ := hasFiniteResolution_iff.1 hg
  obtain ⟨T, hT, hres⟩ := h.exists_additiveClosure_op
  have : P.Nonempty := nonempty_of_prop hT
  have : P.IsClosedUnderFiniteProducts := .mk'
  have hle : additiveClosure T ≤ P := additiveClosure_le_iff.2 hT
  have hr := hP.trans (positiveExtRightOrthogonal_antitone hle)
  have hl : P ≤ P.positiveExtLeftOrthogonal.{w} :=
    (gc_positiveExtRightOrthogonal_positiveExtLeftOrthogonal P (OrderDual.toDual P)).1 hP
  refine ⟨T, le_antisymm hle fun X hX ↦ ?_⟩
  obtain ⟨n, hn⟩ := hd X hX
  exact prop_of_hasProjectiveDimensionLE_of_exists_epi
    (fun _ ↦ (hfin T hT).exists_epi_of_positiveExtRightOrthogonal (hle.trans hr) hG
      (hasFiniteResolutionOfLength.le_hasFiniteResolution _ hres))
    hn (positiveExtLeftOrthogonal_antitone hle X (hl X hX)) (hr X hX)

/-- A finite resolution of a coseparator yields an additive generator for a self-orthogonal
subcategory of objects of finite injective dimension, provided the individual additive
closures admit left approximations. -/
theorem exists_additiveClosure_eq_of_isCoseparator
    (hP : P ≤ P.positiveExtLeftOrthogonal.{w})
    (hd : ∀ X, P X → ∃ n, HasInjectiveDimensionLE X n)
    (hfin : ∀ T, P T → (additiveClosure T).IsCovariantlyFinite)
    (hG : IsCoseparator G) (hg : P.hasFiniteResolution G) :
    ∃ T : C, additiveClosure T = P := by
  obtain ⟨_, h⟩ := hasFiniteResolution_iff.1 hg
  obtain ⟨T, hT, hres⟩ := h.exists_additiveClosure
  have : P.Nonempty := nonempty_of_prop hT
  have : P.IsClosedUnderFiniteProducts := .mk'
  have hle : additiveClosure T ≤ P := additiveClosure_le_iff.2 hT
  have hl := hP.trans (positiveExtLeftOrthogonal_antitone hle)
  have hr : P ≤ P.positiveExtRightOrthogonal.{w} :=
    (gc_positiveExtRightOrthogonal_positiveExtLeftOrthogonal P (OrderDual.toDual P)).2 hP
  refine ⟨T, le_antisymm hle fun X hX ↦ ?_⟩
  obtain ⟨n, hn⟩ := hd X hX
  exact prop_of_hasInjectiveDimensionLE_of_exists_mono
    (fun _ ↦ (hfin T hT).exists_mono_of_positiveExtLeftOrthogonal (hle.trans hl) hG
      (hasFiniteResolutionOfLength.le_hasFiniteResolution _ hres))
    hn (hl X hX) (positiveExtRightOrthogonal_antitone hle X (hr X hX))

end CategoryTheory.ObjectProperty
