/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.CategoryTheory.Action.Monoidal
public import Mathlib.CategoryTheory.Monoidal.End
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import Mathlib.CategoryTheory.ObjectProperty.Retract
public import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Objects on which a set of group elements acts trivially

Let `G` be a monoid and `V` a category. For a set `S` of elements of `G`, this file studies the
objects of `Action V G` on which each element of `S` acts as the identity. If `S` is a normal
subgroup, these are the objects whose action descends to the quotient `G ⧸ S`.

The class is closed under retracts, limits, colimits and tensor products. It passes along an
equivariant morphism in two cases: to the target if the underlying morphism is an epimorphism, and
to the source if the underlying morphism is a monomorphism. It is not closed under extensions: see
`TauCeti.CategoryTheory.Action.TrivialOn.Extension` for this.

## Main definitions

* `Action.isTrivialOn S`: the property that each element of `S` acts as the identity.

## Main results

* `Action.isTrivialOn_submonoidClosure` and `Action.isTrivialOn_subgroupClosure`: the class depends
  only on the submonoid, or the subgroup, that `S` generates.
* `Action.isTrivialOn_eq_essImage_res`: for a normal subgroup `N`, the objects on which `N` acts
  trivially are those which come from an action of `G ⧸ N`.
* `Action.isTrivialOn_pi_iff`: a finite product of submonoids acts trivially exactly when each
  factor does.
* `Action.isTrivialOn_of_epi` and `Action.isTrivialOn_of_mono`: passage along an equivariant
  morphism.
-/

public section

open CategoryTheory Limits MonoidalCategory

namespace Action

variable {V : Type*} [Category* V] {G : Type*} [Monoid G]

variable (V) in
/-- The property that each element of the set `S` acts as the identity on an object with an action
of `G`. -/
def isTrivialOn (S : Set G) : ObjectProperty (Action V G) := fun M ↦ ∀ g ∈ S, M.ρ g = 1

variable {S : Set G} {M N : Action V G}

theorem isTrivialOn_iff : isTrivialOn V S M ↔ ∀ g ∈ S, M.ρ g = 1 := (Iff.rfl)

/-- A set acts trivially exactly when its elements act by the identity morphism. -/
theorem isTrivialOn_iff_asHom : isTrivialOn V S M ↔ ∀ g ∈ S, (M.ρ g).asHom = 𝟙 M.V :=
  forall₂_congr fun _ _ ↦ End.ext_iff

/-- A set acts trivially exactly when it is contained in the kernel of the action. -/
theorem isTrivialOn_iff_subset_mker : isTrivialOn V S M ↔ S ⊆ MonoidHom.mker M.ρ := (Iff.rfl)

/-- If a set acts trivially, then so does each smaller set. -/
theorem isTrivialOn_antitone : Antitone (isTrivialOn V (G := G)) :=
  fun _ _ h _ hM g hg ↦ hM g (h hg)

/-- A submonoid acts trivially exactly when a generating set does. -/
@[simp]
theorem isTrivialOn_submonoidClosure (S : Set G) :
    isTrivialOn V (Submonoid.closure S : Set G) = isTrivialOn V S := by
  ext M
  simp only [isTrivialOn_iff_subset_mker, SetLike.coe_subset_coe, Submonoid.closure_le]

/-- The restriction of `M` along `f` is trivial on `S` exactly when `M` is trivial on the image of
`S`. -/
@[simp]
theorem isTrivialOn_res_obj_iff {H : Type*} [Monoid H] (f : H →* G) {S : Set H} :
    isTrivialOn V S ((res V f).obj M) ↔ isTrivialOn V (f '' S) M :=
  (Set.forall_mem_image (p := fun g ↦ M.ρ g = 1)).symm

/-- The product of the submonoids `P i` acts trivially exactly when each factor does. -/
theorem isTrivialOn_pi_iff {ι : Type*} [Finite ι] [DecidableEq ι] {G : ι → Type*}
    [∀ i, Monoid (G i)] {P : ∀ i, Submonoid (G i)} {M : Action V (∀ i, G i)} :
    isTrivialOn V (Set.univ.pi fun i ↦ (P i : Set (G i))) M ↔
      ∀ i, isTrivialOn V (MonoidHom.mulSingle G i '' (P i : Set (G i))) M := by
  rw [← Submonoid.coe_pi]
  exact Submonoid.pi_le_iff (J := MonoidHom.mker M.ρ)

/-- The product of the images of the homomorphisms `φ i` acts trivially exactly when each of the
groups `H i` does. -/
theorem isTrivialOn_pi_mrange_iff {ι : Type*} [Finite ι] [DecidableEq ι] {G H : ι → Type*}
    [∀ i, Monoid (G i)] [∀ i, Monoid (H i)] {φ : ∀ i, H i →* G i} {M : Action V (∀ i, G i)} :
    isTrivialOn V (Set.univ.pi fun i ↦ (MonoidHom.mrange (φ i) : Set (G i))) M ↔
      ∀ i, isTrivialOn V (Set.range ((MonoidHom.mulSingle G i).comp (φ i))) M := by
  simp_rw [isTrivialOn_pi_iff, MonoidHom.coe_mrange, MonoidHom.coe_comp, Set.range_comp]

/-! ### Passage along equivariant morphisms -/

/-- If `S` acts trivially on `M`, then it acts trivially on the target of each equivariant morphism
from `M` whose underlying morphism is an epimorphism. -/
theorem isTrivialOn_of_epi (f : M ⟶ N) [Epi f.hom] (hM : isTrivialOn V S M) :
    isTrivialOn V S N := isTrivialOn_iff_asHom.mpr fun g hg ↦ by
  rw [← cancel_epi f.hom, ← f.comm, isTrivialOn_iff_asHom.mp hM g hg, Category.id_comp,
    Category.comp_id]

/-- If `S` acts trivially on `N`, then it acts trivially on the source of each equivariant morphism
to `N` whose underlying morphism is a monomorphism. -/
theorem isTrivialOn_of_mono (f : M ⟶ N) [Mono f.hom] (hN : isTrivialOn V S N) :
    isTrivialOn V S M := isTrivialOn_iff_asHom.mpr fun g hg ↦ by
  rw [← cancel_mono f.hom, f.comm, isTrivialOn_iff_asHom.mp hN g hg, Category.id_comp,
    Category.comp_id]

/-- The class of objects on which `S` acts trivially is closed under retracts. -/
instance : (isTrivialOn V S).IsStableUnderRetracts where
  of_retract r h :=
    have : IsSplitEpi r.r.hom := (r.map (forget V G)).instIsSplitEpiR
    isTrivialOn_of_epi r.r h

/-- If `S` acts trivially on each object of a diagram, then it acts trivially on each cone whose
underlying cone is a limit cone. -/
theorem isTrivialOn_of_isLimit {J : Type*} [Category* J] {K : J ⥤ Action V G} {c : Cone K}
    (hc : IsLimit ((forget V G).mapCone c)) (hK : ∀ j, isTrivialOn V S (K.obj j)) :
    isTrivialOn V S c.pt := isTrivialOn_iff_asHom.mpr fun g hg ↦ hc.hom_ext fun j ↦ by
  have h := (c.π.app j).comm g
  rw [isTrivialOn_iff_asHom.mp (hK j) g hg, Category.comp_id] at h
  exact h.trans (Category.id_comp _).symm

/-- If `S` acts trivially on each object of a diagram, then it acts trivially on each cocone whose
underlying cocone is a colimit cocone. -/
theorem isTrivialOn_of_isColimit {J : Type*} [Category* J] {K : J ⥤ Action V G} {c : Cocone K}
    (hc : IsColimit ((forget V G).mapCocone c)) (hK : ∀ j, isTrivialOn V S (K.obj j)) :
    isTrivialOn V S c.pt := isTrivialOn_iff_asHom.mpr fun g hg ↦ hc.hom_ext fun j ↦ by
  have h := (c.ι.app j).comm g
  rw [isTrivialOn_iff_asHom.mp (hK j) g hg, Category.id_comp] at h
  exact h.symm.trans (Category.comp_id _).symm

/-- The class of objects on which `S` acts trivially is closed under limits. -/
instance {J : Type*} [Category* J] [PreservesLimitsOfShape J (forget V G)] :
    (isTrivialOn V S).IsClosedUnderLimitsOfShape J where
  limitsOfShape_le _ := fun ⟨c⟩ ↦
    isTrivialOn_of_isLimit (isLimitOfPreserves (forget V G) c.isLimit) c.prop_diag_obj

/-- The class of objects on which `S` acts trivially is closed under colimits. -/
instance {J : Type*} [Category* J] [PreservesColimitsOfShape J (forget V G)] :
    (isTrivialOn V S).IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le _ := fun ⟨c⟩ ↦
    isTrivialOn_of_isColimit (isColimitOfPreserves (forget V G) c.isColimit) c.prop_diag_obj

/-- The class of objects on which `S` acts trivially is closed under finite products. -/
instance [HasFiniteProducts V] : (isTrivialOn V S).IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape J _ := have := hasLimitsOfShape_discrete V J; inferInstance

/-! ### Functors and tensor products -/

section Functor

variable {W : Type*} [Category* W] (F : V ⥤ W)

/-- A functor preserves the triviality of an action. -/
theorem isTrivialOn_mapAction_obj (hM : isTrivialOn V S M) :
    isTrivialOn W S ((F.mapAction G).obj M) := isTrivialOn_iff_asHom.mpr fun g hg ↦ by
  simp [Functor.mapAction_obj_ρ_apply_asHom, isTrivialOn_iff_asHom.mp hM g hg]

/-- A faithful functor preserves and reflects the triviality of an action. -/
@[simp]
theorem isTrivialOn_mapAction_obj_iff [F.Faithful] :
    isTrivialOn W S ((F.mapAction G).obj M) ↔ isTrivialOn V S M :=
  ⟨fun h ↦ isTrivialOn_iff_asHom.mpr fun g hg ↦ F.map_injective <| by
    simpa [Functor.mapAction_obj_ρ_apply_asHom] using isTrivialOn_iff_asHom.mp h g hg,
    isTrivialOn_mapAction_obj F⟩

end Functor

/-- The class of objects on which `S` acts trivially contains the unit and is closed under tensor
products. -/
instance [MonoidalCategory V] : (isTrivialOn V S).IsMonoidal where
  prop_unit _ _ := rfl
  prop_tensor M N hM hN := isTrivialOn_iff_asHom.mpr fun g hg ↦ by
    simp [isTrivialOn_iff_asHom.mp hM g hg, isTrivialOn_iff_asHom.mp hN g hg]

attribute [local instance] endofunctorMonoidalCategory in
/-- If `S` acts trivially on `M(A)`, and trivially on the functor `N`, then it acts trivially on
`(M ⊗ N)(A)`, which is `N(M(A))`. The hypothesis that `S` acts trivially on `N(A)` is not enough. -/
theorem isTrivialOn_mapAction_evaluation_tensorObj {M N : Action (V ⥤ V) G} {A : V}
    (hM : isTrivialOn V S ((((evaluation V V).obj A).mapAction G).obj M))
    (hN : isTrivialOn (V ⥤ V) S N) :
    isTrivialOn V S ((((evaluation V V).obj A).mapAction G).obj (M ⊗ N)) :=
  isTrivialOn_iff_asHom.mpr fun g hg ↦ by
    have hM' : (M.ρ g).asHom.app A = 𝟙 _ := isTrivialOn_iff_asHom.mp hM g hg
    -- The value of `M ⊗ N` at `A` is `N.V.obj (M.V.obj A)`, by definition of the tensor product.
    change ((M ⊗ N).ρ g).asHom.app A = 𝟙 _
    simp [hM', isTrivialOn_iff_asHom.mp hN g hg]

/-! ### Groups -/

section Group

variable {G : Type*} [Group G]

/-- A subgroup acts trivially exactly when a generating set does. -/
@[simp]
theorem isTrivialOn_subgroupClosure (S : Set G) :
    isTrivialOn V (Subgroup.closure S : Set G) = isTrivialOn V S := by
  ext M
  exact Subgroup.closure_le M.ρ.ker

/-- **Descent to the quotient.** A normal subgroup `N` acts trivially on an object exactly when the
action comes from an action of `G ⧸ N`. By `Action.full_res`, the category of the actions of
`G ⧸ N` is equivalent to the full subcategory of these objects. -/
theorem isTrivialOn_eq_essImage_res (N : Subgroup G) [N.Normal] :
    isTrivialOn V (N : Set G) = (res V (QuotientGroup.mk' N)).essImage := by
  ext M
  refine ⟨fun h ↦ ⟨⟨M.V, QuotientGroup.lift N M.ρ h⟩, ⟨mkIso (Iso.refl _) fun g ↦ ?_⟩⟩,
    fun ⟨M', ⟨e⟩⟩ ↦ (isTrivialOn V _).prop_of_iso e ?_⟩
  · -- By `Action.res_obj_V` and `Action.res_obj_ρ`, the restricted object is `M.V`, and `g` acts on
    -- it by the lift at the class of `g`, which `QuotientGroup.lift_mk'` identifies with `M.ρ g`.
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · rw [isTrivialOn_res_obj_iff]
    rintro _ ⟨g, hg, rfl⟩
    rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff g).mpr hg, map_one]

end Group

end Action
