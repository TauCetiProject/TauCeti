/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Morphisms.Separated

/-!
# Field points detect morphisms from a reduced scheme

For a reduced scheme locally of finite type over an algebraically closed field, its
field-valued points determine every morphism to a scheme
(`AlgebraicGeometry.Scheme.Hom.ext_of_algClosedPoints`). Each closed point where
two morphisms agree has a neighbourhood on which both maps have the same affine target.
These neighbourhoods cover the source by the Jacobson property. On each of them the rational
points are dense, so the two maps agree by the density test for separated targets,
`AlgebraicGeometry.ext_of_dense_iUnion_range_of_isSeparated`.
-/

public section

open CategoryTheory Limits Topology

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {K : Type u} [Field K] [IsAlgClosed K] {X Y : Scheme.{u}}
    (b : X ⟶ Spec (.of K)) [LocallyOfFiniteType b] [IsReduced X]

/-- Maps from a reduced scheme locally of finite type over an algebraically closed field
agree if they agree on its rational points. The target is an arbitrary scheme. -/
theorem ext_of_algClosedPoints {f g : X ⟶ Y}
    (h : ∀ (p : Spec (.of K) ⟶ X), p ≫ b = 𝟙 _ → p ≫ f = p ≫ g) : f = g := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace b
  refine Scheme.hom_ext_of_forall f g fun x ↦ ?_
  obtain ⟨z, hxz, hz⟩ := nonempty_inter_closedPoints
    (Set.singleton_nonempty x).closure isClosed_closure.isLocallyClosed
  have he : f z = g z := by
    have e := congrArg (fun m : Spec (.of K) ⟶ Y ↦ m default)
      (h (pointOfClosedPoint b z hz) (pointOfClosedPoint_comp b z hz))
    have ez : (pointOfClosedPoint b z hz) default = z := pointOfClosedPoint_apply b z hz _
    rwa [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, ez] at e
  obtain ⟨U, hU⟩ := (TopologicalSpace.IsOpenCover.mk (iSup_affineOpens_eq_top Y)).exists_mem
    (f z)
  -- on the neighbourhood `V` of `x`, both maps land in the affine open `U`
  let V : X.Opens := f ⁻¹ᵁ U.val ⊓ g ⁻¹ᵁ U.val
  refine ⟨V, (specializes_iff_mem_closure.mpr hxz).mem_open V.isOpen
    ⟨f.mem_preimage.mpr hU, g.mem_preimage.mpr (he ▸ hU)⟩, ?_⟩
  rw [← f.resLE_comp_ι (U := U.val) (V := V) inf_le_left,
    ← g.resLE_comp_ι (U := U.val) (V := V) inf_le_right]
  apply congrArg (· ≫ U.val.ι)
  have : IsAffine (U.val : Scheme) := U.property
  have : IsReduced V := isReduced_of_isOpenImmersion V.ι
  let bV := V.ι ≫ b
  have : JacobsonSpace V := LocallyOfFiniteType.jacobsonSpace bV
  -- the rational points of `V` are dense, as they hit every closed point
  have hdense : Dense (⋃ p : {p : Spec (.of K) ⟶ V // p ≫ bV = 𝟙 _}, Set.range p.val) := by
    refine (dense_iff_closure_eq.mpr closure_closedPoints).mono fun y hy ↦ ?_
    exact Set.mem_iUnion.mpr ⟨⟨pointOfClosedPoint bV y hy, pointOfClosedPoint_comp bV y hy⟩,
      default, pointOfClosedPoint_apply bV y hy _⟩
  refine ext_of_dense_iUnion_range_of_isSeparated (terminal.from (U.val : Scheme))
    (terminal.hom_ext _ _) (fun p : {p : Spec (.of K) ⟶ V // p ≫ bV = 𝟙 _} ↦ p.val) hdense
    fun p ↦ ?_
  apply (cancel_mono U.val.ι).mp
  rw [Category.assoc, Category.assoc, Scheme.Hom.resLE_comp_ι, Scheme.Hom.resLE_comp_ι,
    ← Category.assoc, ← Category.assoc]
  exact h (p.val ≫ V.ι) ((Category.assoc _ _ _).trans p.property)

end AlgebraicGeometry.Scheme.Hom
