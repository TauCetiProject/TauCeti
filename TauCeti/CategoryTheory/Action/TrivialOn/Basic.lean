/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.CategoryTheory.Action.Monoidal
public import Mathlib.CategoryTheory.Galois.ContAction
public import Mathlib.CategoryTheory.Monoidal.End
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import Mathlib.CategoryTheory.ObjectProperty.Retract
public import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Objects on which a set of group elements acts trivially

Let `G` be a monoid and `V` a category. For a set `S` of elements of `G`, this file studies the
objects of `Action V G` on which each element of `S` acts as the identity. This is Mathlib's object
property `Action.trivialOnSet V S`. If `S` is a normal subgroup, these are the objects whose action
descends to the quotient `G ⧸ S`.

Mathlib shows that the class is closed under limits and colimits. This file adds the closure under
retracts, finite products and tensor products. The property passes along an equivariant morphism in
two cases: to the target if the underlying morphism is an epimorphism, and to the source if the
underlying morphism is a monomorphism. The class is not closed under extensions: see
`TauCeti.CategoryTheory.Action.TrivialOn.Extension` for this.

## Main results

* `Action.trivialOnSet_submonoidClosure` and `Action.trivialOnSet_subgroupClosure`: the class
  depends only on the submonoid, or the subgroup, that `S` generates.
* `Action.trivialOnSet_eq_essImage_res`: for a normal subgroup `N`, the objects on which `N` acts
  trivially are those which come from an action of `G ⧸ N`.
* `Action.trivialOnSet_pi_iff`: a finite product of submonoids acts trivially exactly when each
  factor does.
* `Action.trivialOnSet_of_epi` and `Action.trivialOnSet_of_mono`: passage along an equivariant
  morphism.
-/

public section

open CategoryTheory Limits MonoidalCategory

namespace Action

variable {V : Type*} [Category* V] {G : Type*} [Monoid G]
  {S : Set G} {M N : Action V G}

theorem trivialOnSet_iff : trivialOnSet V S M ↔ ∀ g ∈ S, M.ρ g = 1 := (Iff.rfl)

/-- A set acts trivially exactly when its elements act by the identity morphism. -/
theorem trivialOnSet_iff_asHom : trivialOnSet V S M ↔ ∀ g ∈ S, (M.ρ g).asHom = 𝟙 M.V :=
  forall₂_congr fun _ _ ↦ End.ext_iff

/-- A set acts trivially exactly when it is contained in the kernel of the action. -/
theorem trivialOnSet_iff_subset_mker : trivialOnSet V S M ↔ S ⊆ MonoidHom.mker M.ρ := (Iff.rfl)

/-- A submonoid acts trivially exactly when a generating set does. -/
@[simp]
theorem trivialOnSet_submonoidClosure (S : Set G) :
    trivialOnSet V (Submonoid.closure S : Set G) = trivialOnSet V S := by
  ext M
  simp only [trivialOnSet_iff_subset_mker, SetLike.coe_subset_coe, Submonoid.closure_le]

/-- The restriction of `M` along `f` is trivial on `S` exactly when `M` is trivial on the image of
`S`. -/
@[simp]
theorem trivialOnSet_res_obj_iff {H : Type*} [Monoid H] (f : H →* G) {S : Set H} :
    trivialOnSet V S ((res V f).obj M) ↔ trivialOnSet V (f '' S) M :=
  -- By `Action.res_obj_ρ`, the action of `x` on the restriction is `M.ρ (f x)`.
  (Set.forall_mem_image (p := fun g ↦ M.ρ g = 1)).symm

/-- The product of the submonoids `P i` acts trivially exactly when each factor does. -/
theorem trivialOnSet_pi_iff {ι : Type*} [Finite ι] [DecidableEq ι] {G : ι → Type*}
    [∀ i, Monoid (G i)] {P : ∀ i, Submonoid (G i)} {M : Action V (∀ i, G i)} :
    trivialOnSet V (Set.univ.pi fun i ↦ (P i : Set (G i))) M ↔
      ∀ i, trivialOnSet V (MonoidHom.mulSingle G i '' (P i : Set (G i))) M := by
  rw [← Submonoid.coe_pi]
  exact Submonoid.pi_le_iff (J := MonoidHom.mker M.ρ)

/-- The product of the images of the homomorphisms `φ i` acts trivially exactly when each of the
groups `H i` does. -/
theorem trivialOnSet_pi_mrange_iff {ι : Type*} [Finite ι] [DecidableEq ι] {G H : ι → Type*}
    [∀ i, Monoid (G i)] [∀ i, Monoid (H i)] {φ : ∀ i, H i →* G i} {M : Action V (∀ i, G i)} :
    trivialOnSet V (Set.univ.pi fun i ↦ (MonoidHom.mrange (φ i) : Set (G i))) M ↔
      ∀ i, trivialOnSet V (Set.range ((MonoidHom.mulSingle G i).comp (φ i))) M := by
  simp_rw [trivialOnSet_pi_iff, MonoidHom.coe_mrange, MonoidHom.coe_comp, Set.range_comp]

/-! ### Passage along equivariant morphisms -/

/-- If `S` acts trivially on `M`, then it acts trivially on the target of each equivariant morphism
from `M` whose underlying morphism is an epimorphism. -/
theorem trivialOnSet_of_epi (f : M ⟶ N) [Epi f.hom] (hM : trivialOnSet V S M) :
    trivialOnSet V S N := trivialOnSet_iff_asHom.mpr fun g hg ↦ by
  rw [← cancel_epi f.hom, ← f.comm, trivialOnSet_iff_asHom.mp hM g hg, Category.id_comp,
    Category.comp_id]

/-- If `S` acts trivially on `N`, then it acts trivially on the source of each equivariant morphism
to `N` whose underlying morphism is a monomorphism. -/
theorem trivialOnSet_of_mono (f : M ⟶ N) [Mono f.hom] (hN : trivialOnSet V S N) :
    trivialOnSet V S M := trivialOnSet_iff_asHom.mpr fun g hg ↦ by
  rw [← cancel_mono f.hom, f.comm, trivialOnSet_iff_asHom.mp hN g hg, Category.id_comp,
    Category.comp_id]

/-- The class of objects on which `S` acts trivially is closed under retracts. -/
instance : (trivialOnSet V S).IsStableUnderRetracts where
  of_retract r h :=
    have : IsSplitEpi r.r.hom := (r.map (forget V G)).instIsSplitEpiR
    trivialOnSet_of_epi r.r h

/-- If `S` acts trivially on each object of a diagram, then it acts trivially on each cone whose
underlying cone is a limit cone. -/
theorem trivialOnSet_of_isLimit {J : Type*} [Category* J] {K : J ⥤ Action V G} {c : Cone K}
    (hc : IsLimit ((forget V G).mapCone c)) (hK : ∀ j, trivialOnSet V S (K.obj j)) :
    trivialOnSet V S c.pt := trivialOnSet_iff_asHom.mpr fun g hg ↦ hc.hom_ext fun j ↦ by
  simp [dsimp% (c.π.app j).comm g, trivialOnSet_iff_asHom.mp (hK j) g hg]

/-- If `S` acts trivially on each object of a diagram, then it acts trivially on each cocone whose
underlying cocone is a colimit cocone. -/
theorem trivialOnSet_of_isColimit {J : Type*} [Category* J] {K : J ⥤ Action V G} {c : Cocone K}
    (hc : IsColimit ((forget V G).mapCocone c)) (hK : ∀ j, trivialOnSet V S (K.obj j)) :
    trivialOnSet V S c.pt := trivialOnSet_iff_asHom.mpr fun g hg ↦ hc.hom_ext fun j ↦ by
  simp [← dsimp% (c.ι.app j).comm g, trivialOnSet_iff_asHom.mp (hK j) g hg]

/-- The class of objects on which `S` acts trivially is closed under finite products. -/
instance [HasFiniteProducts V] : (trivialOnSet V S).IsClosedUnderFiniteProducts :=
  .mk'

/-! ### Functors and tensor products -/

section Functor

variable {W : Type*} [Category* W] (F : V ⥤ W)

/-- A functor preserves the triviality of an action. -/
theorem trivialOnSet_mapAction_obj (hM : trivialOnSet V S M) :
    trivialOnSet W S ((F.mapAction G).obj M) := trivialOnSet_iff_asHom.mpr fun g hg ↦ by
  simp [Functor.mapAction_obj_ρ_apply_asHom, trivialOnSet_iff_asHom.mp hM g hg]

/-- A faithful functor preserves and reflects the triviality of an action. -/
@[simp]
theorem trivialOnSet_mapAction_obj_iff [F.Faithful] :
    trivialOnSet W S ((F.mapAction G).obj M) ↔ trivialOnSet V S M :=
  ⟨fun h ↦ trivialOnSet_iff_asHom.mpr fun g hg ↦ F.map_injective <| by
    simpa [Functor.mapAction_obj_ρ_apply_asHom] using trivialOnSet_iff_asHom.mp h g hg,
    trivialOnSet_mapAction_obj F⟩

end Functor

/-- The class of objects on which `S` acts trivially contains the unit and is closed under tensor
products. -/
instance [MonoidalCategory V] : (trivialOnSet V S).IsMonoidal where
  prop_unit _ _ := tensorUnit_ρ
  prop_tensor M N hM hN := trivialOnSet_iff_asHom.mpr fun g hg ↦ by
    simp [trivialOnSet_iff_asHom.mp hM g hg, trivialOnSet_iff_asHom.mp hN g hg]

attribute [local instance] endofunctorMonoidalCategory in
/-- If `S` acts trivially on `M(A)`, and trivially on the functor `N`, then it acts trivially on
`(M ⊗ N)(A)`, which is `N(M(A))`. The hypothesis that `S` acts trivially on `N(A)` is not enough. -/
theorem trivialOnSet_mapAction_evaluation_tensorObj {M N : Action (V ⥤ V) G} {A : V}
    (hM : trivialOnSet V S ((((evaluation V V).obj A).mapAction G).obj M))
    (hN : trivialOnSet (V ⥤ V) S N) :
    trivialOnSet V S ((((evaluation V V).obj A).mapAction G).obj (M ⊗ N)) :=
  trivialOnSet_iff_asHom.mpr fun g hg ↦ by
    -- The two identities are of `M.V.obj A`, by `Functor.mapAction_obj_V`.
    have hM' : (M.ρ g).asHom.app A = 𝟙 _ :=
      (Functor.mapAction_obj_ρ_apply_asHom ..).symm.trans (trivialOnSet_iff_asHom.mp hM g hg)
    rw [Functor.mapAction_obj_ρ_apply_asHom]
    -- The value of `M ⊗ N` at `A` is `N.V.obj (M.V.obj A)`, by definition of the tensor product.
    change ((M ⊗ N).ρ g).asHom.app A = 𝟙 _
    simp [hM', trivialOnSet_iff_asHom.mp hN g hg]

/-! ### Groups -/

section Group

variable {G : Type*} [Group G]

/-- A subgroup acts trivially exactly when a generating set does. -/
@[simp]
theorem trivialOnSet_subgroupClosure (S : Set G) :
    trivialOnSet V (Subgroup.closure S : Set G) = trivialOnSet V S := by
  ext M
  rw [trivialOnSet_iff_subset_mker, trivialOnSet_iff_subset_mker, ← MonoidHom.ker_toSubmonoid,
    Subgroup.coe_toSubmonoid, SetLike.coe_subset_coe, Subgroup.closure_le]

/-- **Descent to the quotient.** A normal subgroup `N` acts trivially on an object exactly when the
action comes from an action of `G ⧸ N`. By `Action.full_res`, the category of the actions of
`G ⧸ N` is equivalent to the full subcategory of these objects. -/
theorem trivialOnSet_eq_essImage_res (N : Subgroup G) [N.Normal] :
    trivialOnSet V (N : Set G) = (res V (QuotientGroup.mk' N)).essImage := by
  ext M
  refine ⟨fun h ↦ ⟨⟨M.V, QuotientGroup.lift N M.ρ (trivialOnSet_iff.mp h)⟩,
      ⟨mkIso (Iso.refl _) fun g ↦ ?_⟩⟩,
    fun ⟨M', ⟨e⟩⟩ ↦ (trivialOnSet V _).prop_of_iso e ?_⟩
  · -- By `Action.res_obj_V` and `Action.res_obj_ρ`, the restricted object is `M.V`, and `g` acts on
    -- it by the lift at the class of `g`, which `QuotientGroup.lift_mk'` identifies with `M.ρ g`.
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · rw [trivialOnSet_res_obj_iff]
    rintro _ ⟨g, hg, rfl⟩
    rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff g).mpr hg, map_one]

end Group

end Action
