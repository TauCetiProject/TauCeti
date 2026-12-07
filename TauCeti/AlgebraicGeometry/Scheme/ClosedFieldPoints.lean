/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# Field points detect morphisms from a reduced scheme

For a reduced scheme locally of finite type over an algebraically closed field, its
field-valued points determine every morphism to a scheme. Each closed point where
two morphisms agree has a neighbourhood on which both maps have the same affine target.
These neighbourhoods cover the source by the Jacobson property.
-/

public section

open CategoryTheory Limits Topology

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {K : Type u} [Field K] [IsAlgClosed K] {X Y : Scheme.{u}}
    (b : X ⟶ Spec (.of K)) [LocallyOfFiniteType b] [IsReduced X]

private theorem ext_of_algClosedPoints_of_separated [Y.IsSeparated] {f g : X ⟶ Y}
    (h : ∀ (p : Spec (.of K) ⟶ X), p ≫ b = 𝟙 _ → p ≫ f = p ≫ g) : f = g := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace b
  apply ext_of_fromSpecResidueField_eq _ _ (terminal.from Y) (closedPoints X)
    (dense_iff_closure_eq.mpr closure_closedPoints) _ (terminal.hom_ext _ _)
  intro x hx
  apply (cancel_epi (Spec.map (residueFieldIsoBase b x hx).hom)).mp
  simp only [← Category.assoc]
  exact h (pointOfClosedPoint b x hx) (pointOfClosedPoint_comp b x hx)

/-- Maps from a reduced scheme locally of finite type over an algebraically closed field
agree if they agree on its rational points. The target is an arbitrary scheme. -/
theorem ext_of_algClosedPoints {f g : X ⟶ Y}
    (h : ∀ (p : Spec (.of K) ⟶ X), p ≫ b = 𝟙 _ → p ≫ f = p ≫ g) : f = g := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace b
  let V (U : Y.affineOpens) : X.Opens := f ⁻¹ᵁ U.val ⊓ g ⁻¹ᵁ U.val
  have hV : TopologicalSpace.IsOpenCover V := by
    apply TopologicalSpace.IsOpenCover.mk
    apply top_unique
    intro x _
    obtain ⟨z, hxz, hz⟩ := nonempty_inter_closedPoints
      (Set.singleton_nonempty x).closure isClosed_closure.isLocallyClosed
    have he : f z = g z := by
      have e := congrArg (fun m : Spec (.of K) ⟶ Y ↦ m default)
        (h (pointOfClosedPoint b z hz) (pointOfClosedPoint_comp b z hz))
      change f ((pointOfClosedPoint b z hz) default) = g ((pointOfClosedPoint b z hz) default) at e
      have ez : (pointOfClosedPoint b z hz) default = z := pointOfClosedPoint_apply b z hz _
      rwa [ez] at e
    obtain ⟨U, hU⟩ := (TopologicalSpace.IsOpenCover.mk (iSup_affineOpens_eq_top Y)).exists_mem
      (f z)
    refine TopologicalSpace.Opens.mem_iSup.mpr ⟨U, ?_⟩
    apply (specializes_iff_mem_closure.mpr hxz).mem_open (V U).isOpen
    exact ⟨hU, show g z ∈ U.val from he ▸ hU⟩
  apply Scheme.Cover.hom_ext (X.openCoverOfIsOpenCover V hV)
  intro U
  change (V U).ι ≫ f = (V U).ι ≫ g
  rw [← f.resLE_comp_ι (U := U.val) (V := V U) inf_le_left,
    ← g.resLE_comp_ι (U := U.val) (V := V U) inf_le_right]
  apply congrArg (· ≫ U.val.ι)
  have : IsAffine (U.val : Scheme) := U.property
  have : IsReduced (V U : Scheme) := isReduced_of_isOpenImmersion (V U).ι
  apply ext_of_algClosedPoints_of_separated ((V U).ι ≫ b)
  intro p hp
  apply (cancel_mono U.val.ι).mp
  rw [Category.assoc, Category.assoc, Scheme.Hom.resLE_comp_ι, Scheme.Hom.resLE_comp_ι,
    ← Category.assoc, ← Category.assoc]
  exact h (p ≫ (V U).ι) ((Category.assoc _ _ _).trans hp)

end AlgebraicGeometry.Scheme.Hom
