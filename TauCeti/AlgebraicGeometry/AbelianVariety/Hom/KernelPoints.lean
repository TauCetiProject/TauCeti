/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.MorphismGroup
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.AlgebraicGeometry.AbelianVariety.PointSubgroupClosure
import TauCeti.AlgebraicGeometry.GroupScheme.Kernel.Finite
import TauCeti.AlgebraicGeometry.RationalPoint.AlgClosed
import TauCeti.AlgebraicGeometry.RationalPoint.Finite.AlgClosed

/-!
# Rational points of the kernel of a homomorphism of abelian varieties

Let `f : A ⟶ B` be a homomorphism of abelian varieties over an algebraically closed field `K`. This
file relates the finiteness of `f` to the group of rational points of `A` which `f` maps to zero.

* If this group is finite, then `f` is finite
  (`TauCeti.AlgebraicGeometry.AbelianVariety.isFinite_toSchemeHom_of_finite_setOf_comp_eq_one`).
* If `f` is not finite, then `f` vanishes on an abelian subvariety of `A` of nonzero dimension
  (`TauCeti.AlgebraicGeometry.AbelianVariety.exists_isClosedImmersion_comp_eq_one_of_not_isFinite`):
  the identity component of the Zariski closure of that group.

The zero homomorphism is written `1`, as the group law on homomorphisms is written multiplicatively.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped TauCeti.AlgebraicGeometry.AbelianVariety.Hom

universe u

namespace TauCeti.AlgebraicGeometry.AbelianVariety

variable {K : Type u} [Field K] [IsAlgClosed K] {A B : AbelianVariety K} (f : A ⟶ B)

/-- A homomorphism of abelian varieties over an algebraically closed field is finite if it maps
only finitely many rational points to zero. -/
theorem isFinite_toSchemeHom_of_finite_setOf_comp_eq_one
    (h : {a : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver | a ≫ Hom.toOverHom f = 1}.Finite) :
    IsFinite (Hom.toSchemeHom f) := by
  have hproper := isProper_toSchemeHom f
  rw [toSchemeHom_eq_hom_hom_hom_hom_left] at hproper ⊢
  -- It suffices that the kernel of `f` has finitely many points.
  refine (Grp.isFinite_iff_isFinite_kernel f.hom.hom).mpr ?_
  have : IsProper (kernel f.hom.hom).X.hom :=
    MorphismProperty.of_isPullback (GroupScheme.isPullback_kernel_left f.hom.hom) hproper
  have := h.to_subtype
  have : Finite (𝟙_ (Over (Spec (.of K))) ⟶ Over.mk (kernel f.hom.hom).X.hom) := by
    -- `Over.mk X.hom` is `X` by eta; `isFinite_of_finite_points` needs the instance for `Over.mk`.
    change Finite (𝟙_ (Over (Spec (.of K))) ⟶ (kernel f.hom.hom).X)
    refine Finite.of_injective
      (β := {a : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver | a ≫ Hom.toOverHom f = 1})
      (fun y ↦ ⟨y ≫ (kernel.ι f.hom.hom).hom.hom, ?_⟩)
      fun y y' hy ↦ (cancel_mono (kernel.ι f.hom.hom).hom.hom).mp (congrArg Subtype.val hy)
    rw [Set.mem_ofPred_eq, toOverHom_eq_forget₂Grp_map, CommGrp.forget₂Grp_map_hom, Category.assoc,
      GroupScheme.kernel_ι_comp_hom, MonObj.comp_one]
  exact Scheme.Hom.isFinite_of_finite_points _

/-- The rational points which `f` maps to zero contain every rational point of their Zariski
closure. -/
private theorem comp_eq_one_of_pointValue_mem_closure {x : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver}
    (hx : Over.pointValue x ∈ closure (Over.pointValue ''
      {a : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver | a ≫ Hom.toOverHom f = 1})) :
    x ≫ Hom.toOverHom f = 1 := by
  let z : 𝟙_ (Over (Spec (.of K))) ⟶ B.toOver := 1
  have hz : IsClosed {Over.pointValue z} :=
    (pointEquivClosedPoint B.toOver.hom ⟨z.left, Over.w z⟩).property
  have key : Over.pointValue x ∈ (Hom.toOverHom f).left ⁻¹' {Over.pointValue z} := by
    refine closure_minimal ?_ (hz.preimage (Hom.toOverHom f).left.continuous) hx
    rintro _ ⟨a, ha, rfl⟩
    rw [Set.mem_preimage, Set.mem_singleton_iff, ← Over.pointValue_comp, Set.mem_ofPred_eq.mp ha]
  exact Over.OverMorphism.ext (ext_of_apply_closedPoint_eq B.toOver.hom
    (Over.w (x ≫ Hom.toOverHom f)) (Over.w z) key)

/-- Over an algebraically closed field, a homomorphism of abelian varieties that is not finite
vanishes on an abelian subvariety of nonzero dimension. -/
theorem exists_isClosedImmersion_comp_eq_one_of_not_isFinite
    (hf : ¬ IsFinite (Hom.toSchemeHom f)) :
    ∃ (C : AbelianVariety K) (j : C ⟶ A), IsClosedImmersion (Hom.toSchemeHom j) ∧ C.dim ≠ 0 ∧
      j ≫ f = 1 := by
  let Z : Subgroup (𝟙_ (Over (Spec (.of K))) ⟶ A.toOver) :=
    (MonoidHom.mk' (· ≫ Hom.toOverHom f) fun a b ↦ MonObj.mul_comp a b _).ker
  have hZ {a : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver} : a ∈ Z ↔ a ≫ Hom.toOverHom f = 1 :=
    MonoidHom.mem_ker
  let j := A.pointSubgroupClosureIdentityComponentι Z
  refine ⟨_, j, inferInstance, fun h0 ↦ hf ?_, ?_⟩
  · have := A.finite_of_dim_pointSubgroupClosureIdentityComponent_eq_zero Z h0
    exact isFinite_toSchemeHom_of_finite_setOf_comp_eq_one f
      ((Set.toFinite (Z : Set _)).subset fun a ha ↦ hZ.mpr ha)
  · -- `j ≫ f` vanishes on rational points, hence is zero, as its source is reduced.
    refine Hom.ext (Scheme.Hom.ext_of_rationalPoints
      (A.pointSubgroupClosureIdentityComponent Z).toOver.hom fun p hp ↦ ?_)
    let q : 𝟙_ (Over (Spec (.of K))) ⟶ (A.pointSubgroupClosureIdentityComponent Z).toOver :=
      Over.homMk p hp
    have hq : q ≫ Hom.toOverHom (j ≫ f) = 1 := by
      rw [Hom.toOverHom_comp, ← Category.assoc]
      exact hZ.mp (comp_toOverHom_pointSubgroupClosureIdentityComponentι_mem
        (fun x hx ↦ hZ.mpr (comp_eq_one_of_pointValue_mem_closure f hx)) q)
    have hq' : q ≫ Hom.toOverHom (j ≫ f) = q ≫ Hom.toOverHom 1 := by
      rw [hq, Hom.toOverHom_one, MonObj.comp_one]
    exact congrArg Over.Hom.left hq'

end TauCeti.AlgebraicGeometry.AbelianVariety
