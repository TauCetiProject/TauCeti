/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.Monomorphism.Comp
public import TauCeti.AlgebraicGeometry.Stack.ResidualGerbe.FppfCover
import TauCeti.AlgebraicGeometry.Stack.Algebraic.FiberProduct
import TauCeti.AlgebraicGeometry.Stack.Representable.EssImage

/-!
# Residual gerbes

Let `x` be a point of an algebraic stack `X`. The *residual gerbe* of `X` at `x` is the substack
`Z_x` of `X` which is a reduced, locally Noetherian algebraic stack with a single point, mapping to
`x`, and whose inclusion is a monomorphism (Stacks, Definition 100.11.8). It generalizes the
spectrum of the residue field of a point of a scheme. Its existence is not proved here in general,
but it is unique if it exists.

Here the condition that a stack is reduced and locally Noetherian with a single point is stated as
the existence of a surjective, flat and locally finitely presented morphism from the spectrum of a
field (`SchPseudofunctor.IsFppfCoveredBySpecField`). For algebraic stacks the two are equivalent by
Stacks, Lemma 100.11.3, which is not proved here. Stacks, Lemma 100.11.7 also shows that the
residual gerbe exists as soon as some monomorphism to `X` from an algebraic stack with a single
point has image `x`; this is not proved here either.

A morphism `f : Y ⟶ X` is a residual gerbe at `x` (`Hom.IsResidualGerbe`) if it is an equivalence
onto `Z_x`. The main point is that the range of such an `f` is the smallest among the substacks of
`X` which contain `x` and whose inclusion is a monomorphism. This gives uniqueness, and shows that a
morphism `X ⟶ X'` maps `Z_x` into the residual gerbe at the image of `x`. For a monomorphism
`j : X ⟶ X'`, for instance an equivalence or the inclusion of an open substack, the residual gerbe
of `X` at `x` exists exactly when that of `X'` at `j x` does, and then `j` identifies them.

The definitions are stated for every stack in groupoids `X`, and nothing is assumed about its
diagonal; the residual gerbe itself is always an algebraic stack.

## Main definitions

* `TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.IsResidualGerbe`: the morphism `f : Y ⟶ X` is a
  residual gerbe at `x`.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.ResidualGerbeExists`: the residual gerbe of `X` at `x`
  exists.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.residualGerbe`: the residual gerbe, a substack of `X`.

## Main results

* `StackInGroupoids.Hom.IsResidualGerbe.range_eq_residualGerbe`: uniqueness.
* `StackInGroupoids.residualGerbe_le`: the residual gerbe is contained in every substack which
  contains `x` and whose inclusion is a monomorphism.
* `StackInGroupoids.residualGerbe_prop_iff_toPoint_eq`: a field-valued object belongs to the
  residual gerbe at `x` exactly when it represents `x`.
* `StackInGroupoids.residualGerbeExists_of_isFppfCoveredBySpecField`,
  `StackInGroupoids.residualGerbe_eq_top_iff`: the algebraic stacks which are their own residual
  gerbe.
* `StackInGroupoids.residualGerbeExists_pointSetMap_iff`,
  `StackInGroupoids.comap_residualGerbe_pointSetMap`: residual gerbes and monomorphisms.
* `StackInGroupoids.residualGerbe_le_comap`: functoriality.

## References

* [Stacks Project, Section 100.11](https://stacks.math.columbia.edu/tag/06ML)
-/

public section

open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry.StackInGroupoids

open _root_.AlgebraicGeometry SchPseudofunctor

universe u

variable {X X' Y Y' : StackInGroupoids.{u}}

/-! ### Morphisms which are residual gerbes -/

namespace Hom

/-- A morphism `f : Y ⟶ X` is a *residual gerbe* of `X` at the point `x` if it is a monomorphism
from an algebraic stack `Y` which is fppf covered by the spectrum of a field, and `x` is in the
image of `Y`. The stack `Y` has a single point
(`IsFppfCoveredBySpecField.nonempty_unique_pointSet`), which maps to `x`. -/
structure IsResidualGerbe (f : Y.Hom X) (x : X.toSchPseudofunctor.pointSet) : Prop where
  /-- The source is an algebraic stack. -/
  isAlgebraicStack : IsAlgebraicStack Y
  /-- The morphism is a monomorphism. -/
  isMonomorphism : f.IsMonomorphism
  /-- The source is fppf covered by the spectrum of a field. -/
  isFppfCoveredBySpecField : IsFppfCoveredBySpecField Y.toSchPseudofunctor
  /-- The point `x` is in the image. -/
  mem_range : x ∈ Set.range (pointSetMap f)

namespace IsResidualGerbe

variable {f : Y.Hom X} {f' : Y'.Hom X} {x x' : X.toSchPseudofunctor.pointSet}

/-- The image of a residual gerbe at `x` is `{x}`. -/
theorem range_pointSetMap (hf : f.IsResidualGerbe x) : Set.range (pointSetMap f) = {x} := by
  obtain ⟨_⟩ := hf.isFppfCoveredBySpecField.nonempty_unique_pointSet
  obtain ⟨y, hy⟩ := hf.mem_range
  rw [Set.range_unique, ← hy, Subsingleton.elim y default]

/-- A morphism is a residual gerbe at no more than one point. -/
theorem point_unique (hf : f.IsResidualGerbe x) (hf' : f.IsResidualGerbe x') : x = x' :=
  Set.singleton_injective (hf.range_pointSetMap.symm.trans hf'.range_pointSetMap)

/-- **Minimality.** The range of a residual gerbe at `x` is contained in every substack of `X` which
contains `x` and whose inclusion is a monomorphism. -/
theorem range_le (hf : f.IsResidualGerbe x) {W : Substack X} (hW : W.ι.IsMonomorphism)
    (hx : x ∈ W.support) :
    Substack.range f hf.isMonomorphism.isFiberwiseFullyFaithful ≤ W := by
  obtain ⟨y, rfl⟩ := hf.mem_range
  refine (Substack.range_le_iff f _).2 fun T z ↦ (Substack.comap_prop_iff f W z).1 ?_
  rw [hf.isFppfCoveredBySpecField.comap_eq_top f hW hx]
  exact Substack.top_prop z

/-- **Uniqueness of residual gerbes.** Two residual gerbes at `x` have the same range. -/
theorem range_eq_range (hf : f.IsResidualGerbe x) (hf' : f'.IsResidualGerbe x) :
    Substack.range f hf.isMonomorphism.isFiberwiseFullyFaithful =
      Substack.range f' hf'.isMonomorphism.isFiberwiseFullyFaithful :=
  le_antisymm
    (hf.range_le ((Substack.isMonomorphism_range_ι_iff _ _).2 hf'.isMonomorphism)
      (by rw [Substack.support_range]; exact hf'.mem_range))
    (hf'.range_le ((Substack.isMonomorphism_range_ι_iff _ _).2 hf.isMonomorphism)
      (by rw [Substack.support_range]; exact hf.mem_range))

/-- **Uniqueness of residual gerbes.** Two residual gerbes at `x` are equivalent over `X`. -/
theorem exists_isFiberwiseEquiv (hf : f.IsResidualGerbe x) (hf' : f'.IsResidualGerbe x) :
    ∃ e : Y.toSchPseudofunctor ⟶ Y'.toSchPseudofunctor, IsFiberwiseEquiv e ∧
      Nonempty (e ≫ f' ≅ (show Y.toSchPseudofunctor ⟶ _ from f)) :=
  Substack.range_eq_range_iff.1 (hf.range_eq_range hf')

/-- A morphism equivalent over `X` to a residual gerbe at `x` is a residual gerbe at `x`. -/
theorem of_isFiberwiseEquiv (hf : f.IsResidualGerbe x)
    {e : Y'.toSchPseudofunctor ⟶ Y.toSchPseudofunctor} (he : IsFiberwiseEquiv e)
    (i : e ≫ f ≅ (show Y'.toSchPseudofunctor ⟶ _ from f')) : f'.IsResidualGerbe x := by
  have (S : LocallyDiscrete Scheme.{u}ᵒᵖ) : (e.app S).toFunctor.IsEquivalence :=
    (isFiberwiseEquiv_iff e).1 he S.as.unop
  refine ⟨hf.isAlgebraicStack.of_equiv he, ?_,
    (isFppfCoveredBySpecField_iff_of_isEquivalence e).2 hf.isFppfCoveredBySpecField, ?_⟩
  · rw [isMonomorphism_iff_representableProperty, representableProperty_iff_of_sourceEquiv e i.symm]
    exact (isMonomorphism_iff_representableProperty f).1 hf.isMonomorphism
  · rw [← pointSetMap_eq_of_iso i, pointSetMap_comp,
      (pointSetMap_bijective_of_isEquivalence e).surjective.range_comp]
    exact hf.mem_range

/-- Whether a morphism is a residual gerbe at `x` depends only on its range. -/
theorem of_range_eq_range (hf : f.IsResidualGerbe x) {hff' : f'.IsFiberwiseFullyFaithful}
    (h : Substack.range f' hff' =
      Substack.range f hf.isMonomorphism.isFiberwiseFullyFaithful) : f'.IsResidualGerbe x := by
  obtain ⟨e, he, ⟨i⟩⟩ := Substack.range_eq_range_iff.1 h
  exact hf.of_isFiberwiseEquiv he i

/-- The inclusion of the range of a residual gerbe is a residual gerbe. -/
theorem range_ι (hf : f.IsResidualGerbe x) :
    (Substack.range f hf.isMonomorphism.isFiberwiseFullyFaithful).ι.IsResidualGerbe x :=
  hf.of_range_eq_range (hff' := Substack.isFiberwiseFullyFaithful_ι _) (Substack.range_ι _)

end IsResidualGerbe

/-- The identity of `X` is a residual gerbe at a point of `X` exactly when `X` is an algebraic stack
which is fppf covered by the spectrum of a field. -/
@[simp]
theorem isResidualGerbe_id_iff {x : X.toSchPseudofunctor.pointSet} :
    IsResidualGerbe (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) x ↔
      IsAlgebraicStack X ∧ IsFppfCoveredBySpecField X.toSchPseudofunctor :=
  ⟨fun h ↦ ⟨h.isAlgebraicStack, h.isFppfCoveredBySpecField⟩, fun h ↦
    ⟨h.1, isMonomorphism_id X, h.2, x, congrFun (pointSetMap_id X.toSchPseudofunctor) x⟩⟩

/-- **Residual gerbes and monomorphisms.** Let `j : X ⟶ X'` be a monomorphism. A morphism
`f : Y ⟶ X` is a residual gerbe at `x` exactly when `f ≫ j` is a residual gerbe at `j x`. -/
theorem isResidualGerbe_vcomp_iff {f : Y.Hom X} {j : X.Hom X'} (hj : j.IsMonomorphism)
    {x : X.toSchPseudofunctor.pointSet} :
    IsResidualGerbe (Pseudofunctor.StrongTrans.vcomp f j) (pointSetMap j x) ↔
      f.IsResidualGerbe x := by
  have hr : pointSetMap j x ∈ Set.range (pointSetMap (Pseudofunctor.StrongTrans.vcomp f j)) ↔
      x ∈ Set.range (pointSetMap f) := by
    rw [Pseudofunctor.StrongTrans.vcomp_eq_comp, pointSetMap_comp, Set.range_comp,
      hj.pointSetMap_injective.mem_set_image]
  have hm (h : IsMonomorphism (Pseudofunctor.StrongTrans.vcomp f j)) : f.IsMonomorphism := by
    rw [isMonomorphism_iff_representableProperty] at h ⊢
    rw [Pseudofunctor.StrongTrans.vcomp_eq_comp] at h
    exact h.of_comp hj.isFiberwiseFullyFaithful
  exact ⟨fun h ↦ ⟨h.isAlgebraicStack, hm h.isMonomorphism, h.isFppfCoveredBySpecField,
      hr.1 h.mem_range⟩,
    fun h ↦ ⟨h.isAlgebraicStack, h.isMonomorphism.comp hj, h.isFppfCoveredBySpecField,
      hr.2 h.mem_range⟩⟩

end Hom

/-! ### The residual gerbe of a point -/

/-- The *residual gerbe of `X` at `x` exists* if some monomorphism to `X`, from an algebraic stack
which is fppf covered by the spectrum of a field, has `x` in its image (compare Stacks, Definition
100.11.8). Stacks, Lemma 100.11.7 proves that some weaker conditions are equivalent; they are not
treated here. -/
def ResidualGerbeExists (x : X.toSchPseudofunctor.pointSet) : Prop :=
  ∃ (Y : StackInGroupoids.{u}) (f : Y.Hom X), f.IsResidualGerbe x

variable {x : X.toSchPseudofunctor.pointSet}

/-- Unfolds `ResidualGerbeExists`. -/
theorem residualGerbeExists_iff :
    ResidualGerbeExists x ↔ ∃ (Y : StackInGroupoids.{u}) (f : Y.Hom X), f.IsResidualGerbe x :=
  Iff.rfl

/-- If some morphism is a residual gerbe at `x`, the residual gerbe at `x` exists. -/
theorem Hom.IsResidualGerbe.residualGerbeExists {f : Y.Hom X} (hf : f.IsResidualGerbe x) :
    ResidualGerbeExists x :=
  ⟨Y, f, hf⟩

/-- If `X` is itself an algebraic stack which is fppf covered by the spectrum of a field, its
residual gerbe exists at every point `x`. It is all of `X`, by `residualGerbe_eq_top_iff`. -/
theorem residualGerbeExists_of_isFppfCoveredBySpecField (hX : IsAlgebraicStack X)
    (hX' : IsFppfCoveredBySpecField X.toSchPseudofunctor) (x : X.toSchPseudofunctor.pointSet) :
    ResidualGerbeExists x :=
  (Hom.isResidualGerbe_id_iff.2 ⟨hX, hX'⟩).residualGerbeExists

/-- The *residual gerbe* of `X` at `x`, if it exists: the unique substack of `X` whose inclusion is
a residual gerbe at `x` (compare Stacks, Definition 100.11.8). -/
noncomputable def residualGerbe (h : ResidualGerbeExists x) : Substack X :=
  Substack.range h.choose_spec.choose
    h.choose_spec.choose_spec.isMonomorphism.isFiberwiseFullyFaithful

/-- The inclusion of the residual gerbe at `x` is a residual gerbe at `x`: the residual gerbe is an
algebraic stack which is fppf covered by the spectrum of a field, and its inclusion is a
monomorphism with image `{x}`. -/
theorem isResidualGerbe_residualGerbe_ι (h : ResidualGerbeExists x) :
    (residualGerbe h).ι.IsResidualGerbe x :=
  h.choose_spec.choose_spec.range_ι

/-- **Uniqueness of the residual gerbe.** The range of every residual gerbe at `x` is the residual
gerbe of `X` at `x`. -/
theorem Hom.IsResidualGerbe.range_eq_residualGerbe {f : Y.Hom X} (hf : f.IsResidualGerbe x)
    (h : ResidualGerbeExists x) :
    Substack.range f hf.isMonomorphism.isFiberwiseFullyFaithful = residualGerbe h :=
  hf.range_eq_range h.choose_spec.choose_spec

/-- A substack of `X` is the residual gerbe at `x` exactly when its inclusion is a residual gerbe at
`x`. -/
theorem eq_residualGerbe_iff (h : ResidualGerbeExists x) {Z : Substack X} :
    Z = residualGerbe h ↔ Z.ι.IsResidualGerbe x :=
  ⟨fun hZ ↦ hZ ▸ isResidualGerbe_residualGerbe_ι h,
    fun hZ ↦ (Substack.range_ι Z).symm.trans (hZ.range_eq_residualGerbe h)⟩

/-- The residual gerbe at `x` exists exactly when there is a unique substack of `X` whose inclusion
is a residual gerbe at `x`. -/
theorem residualGerbeExists_iff_existsUnique :
    ResidualGerbeExists x ↔ ∃! Z : Substack X, Z.ι.IsResidualGerbe x :=
  ⟨fun h ↦ ⟨residualGerbe h, isResidualGerbe_residualGerbe_ι h,
      fun _ hZ ↦ (eq_residualGerbe_iff h).2 hZ⟩,
    fun ⟨_, hZ, _⟩ ↦ hZ.residualGerbeExists⟩

/-- The support of the residual gerbe at `x` is `{x}`. -/
@[simp]
theorem support_residualGerbe (h : ResidualGerbeExists x) : (residualGerbe h).support = {x} := by
  rw [Substack.support_def]
  exact (isResidualGerbe_residualGerbe_ι h).range_pointSetMap

/-- **Minimality.** The residual gerbe at `x` is contained in every substack of `X` which contains
`x` and whose inclusion is a monomorphism. -/
theorem residualGerbe_le (h : ResidualGerbeExists x) {W : Substack X} (hW : W.ι.IsMonomorphism)
    (hx : x ∈ W.support) : residualGerbe h ≤ W :=
  h.choose_spec.choose_spec.range_le hW hx

/-- An object of `X` over the spectrum of a field belongs to the residual gerbe at `x` exactly when
it represents `x` (compare Stacks, Lemma 100.11.11). -/
@[simp]
theorem residualGerbe_prop_iff_toPoint_eq (h : ResidualGerbeExists x)
    {y : X.toSchPseudofunctor.FieldValuedObject} :
    (residualGerbe h).prop _ y.obj ↔ y.toPoint = x := by
  rw [← Substack.toPoint_mem_support_iff_of_isRepresentableBySpaces _
    (isResidualGerbe_residualGerbe_ι h).isMonomorphism.isRepresentableBySpaces,
    support_residualGerbe, Set.mem_singleton_iff]

/-- The residual gerbe at a point of `X` is all of `X` exactly when `X` is an algebraic stack
which is fppf covered by the spectrum of a field. -/
theorem residualGerbe_eq_top_iff (h : ResidualGerbeExists x) :
    residualGerbe h = ⊤ ↔ IsAlgebraicStack X ∧ IsFppfCoveredBySpecField X.toSchPseudofunctor := by
  have hZ := isResidualGerbe_residualGerbe_ι h
  refine ⟨fun htop ↦ ?_, fun ⟨_, hX⟩ ↦ hX.eq_top_of_nonempty_support hZ.isMonomorphism
    (by simp)⟩
  have he : (residualGerbe h).ι.IsFiberwiseEquiv := Substack.isFiberwiseEquiv_ι_iff.2 htop
  have (S : LocallyDiscrete Scheme.{u}ᵒᵖ) :
      ((residualGerbe h).ι.app S).toFunctor.IsEquivalence :=
    (Hom.isFiberwiseEquiv_iff _).1 he S.as.unop
  exact ⟨(isAlgebraicStack_iff_of_isFiberwiseEquiv he).1 hZ.isAlgebraicStack,
    (isFppfCoveredBySpecField_iff_of_isEquivalence (residualGerbe h).ι).1
      hZ.isFppfCoveredBySpecField⟩

/-! ### Morphisms of stacks -/

/-- **Functoriality.** A morphism `f : X ⟶ X'` maps the residual gerbe at `x` into the residual
gerbe at `f x`, if both exist. So it restricts to a morphism of residual gerbes
(`Substack.lift`; compare Stacks, Lemma 100.11.13). -/
theorem residualGerbe_le_comap (f : X.Hom X') (h : ResidualGerbeExists x)
    (h' : ResidualGerbeExists (pointSetMap f x)) :
    residualGerbe h ≤ (residualGerbe h').comap f :=
  residualGerbe_le h
    (Substack.isMonomorphism_comap_ι f (isResidualGerbe_residualGerbe_ι h').isMonomorphism)
    (by simp)

section Monomorphism

variable {j : X.Hom X'}

/-- If `Z'` is a substack of `X'` whose inclusion is a residual gerbe at `j x`, for a monomorphism
`j : X ⟶ X'`, then the inclusion of its inverse image in `X` is a residual gerbe at `x`. -/
theorem Hom.IsResidualGerbe.comap_ι (hj : j.IsMonomorphism) {Z' : Substack X'}
    (h : Z'.ι.IsResidualGerbe (pointSetMap j x)) : (Z'.comap j).ι.IsResidualGerbe x := by
  -- The composite `Z'.comap j ⟶ X ⟶ X'` is a monomorphism, and its range is contained in `Z'` and
  -- contains `j x`. By minimality of `Z'` the range is `Z'`.
  have hx : x ∈ Set.range (pointSetMap (Z'.comap j).ι) := by
    rw [← Substack.support_def, Substack.support_comap, Set.mem_preimage, Substack.support_def]
    exact h.mem_range
  have hm := (Substack.isMonomorphism_comap_ι j h.isMonomorphism).comp hj
  refine (Hom.isResidualGerbe_vcomp_iff hj).1
    (h.of_range_eq_range (hff' := hm.isFiberwiseFullyFaithful) (le_antisymm ?_ (h.range_le ?_ ?_)))
  · rw [Substack.range_ι, Substack.range_le_iff]
    exact fun _ y ↦ (Substack.comap_prop_iff j Z' y.obj).1 y.property
  · exact (Substack.isMonomorphism_range_ι_iff _ _).2 hm
  · rw [Substack.support_range, Pseudofunctor.StrongTrans.vcomp_eq_comp, pointSetMap_comp,
      Set.range_comp]
    exact Set.mem_image_of_mem _ hx

/-- **Existence and monomorphisms.** For a monomorphism `j : X ⟶ X'`, for instance an equivalence or
the inclusion of an open substack, the residual gerbe of `X'` at `j x` exists exactly when that of
`X` at `x` does. -/
theorem residualGerbeExists_pointSetMap_iff (hj : j.IsMonomorphism) :
    ResidualGerbeExists (pointSetMap j x) ↔ ResidualGerbeExists x :=
  ⟨fun h ↦ ((isResidualGerbe_residualGerbe_ι h).comap_ι hj).residualGerbeExists,
    fun ⟨_, _, hf⟩ ↦ ((Hom.isResidualGerbe_vcomp_iff hj).2 hf).residualGerbeExists⟩

/-- For a monomorphism `j : X ⟶ X'`, for instance an equivalence or the inclusion of an open
substack, the residual gerbe of `X` at `x` is the inverse image of that of `X'` at `j x`. -/
theorem comap_residualGerbe_pointSetMap (hj : j.IsMonomorphism) (h : ResidualGerbeExists x)
    (h' : ResidualGerbeExists (pointSetMap j x)) :
    (residualGerbe h').comap j = residualGerbe h :=
  (eq_residualGerbe_iff h).2 ((isResidualGerbe_residualGerbe_ι h').comap_ι hj)

/-- For a monomorphism `j : X ⟶ X'`, for instance an equivalence or the inclusion of an open
substack, the residual gerbe of `X'` at `j x` is the image of that of `X` at `x`: the composite
`residualGerbe h ⟶ X ⟶ X'` is an equivalence onto it. -/
theorem range_residualGerbe_ι_vcomp (hj : j.IsMonomorphism) (h : ResidualGerbeExists x)
    (h' : ResidualGerbeExists (pointSetMap j x)) :
    Substack.range (Pseudofunctor.StrongTrans.vcomp (residualGerbe h).ι j)
      ((residualGerbe h).isFiberwiseFullyFaithful_ι.comp hj.isFiberwiseFullyFaithful) =
        residualGerbe h' :=
  ((Hom.isResidualGerbe_vcomp_iff hj).2
    (isResidualGerbe_residualGerbe_ι h)).range_eq_residualGerbe h'

end Monomorphism

end TauCeti.AlgebraicGeometry.StackInGroupoids
