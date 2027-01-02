/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.PreservesLocallyBijective
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import TauCeti.CategoryTheory.Sites.Canonical
import TauCeti.CategoryTheory.Monoidal.Cartesian.Grp.Yoneda
import TauCeti.GroupTheory.Commutator.Basic

/-!
# Central extensions of group objects as sheaves of groups, and their commutator pairings

Let `C` be a cartesian monoidal category with a Grothendieck topology `J`, and let `A` and `M` be
group objects of `C`. This file defines central extensions `1 → M → E → A → 1` of sheaves of groups
over an object `U` of `C` (`TauCeti.CategoryTheory.CentralExtension`). Here `E` is a sheaf of groups
on `C/U`, while `A` and `M` enter through their presheaves of points, which are sheaves when `J` is
subcanonical: a point over `V → U` is a morphism from `V`.
The projection to `A` is surjective only locally, so points of `A` lift to `E` only locally.

Let `A` be commutative and `J` subcanonical. A central extension over the terminal object has a
*commutator pairing* `e : A ⊗ A ⟶ M` (`TauCeti.CategoryTheory.CentralExtension.commutatorPairing`),
the morphism which sends a pair of points `(x, y)` of `A` to the commutator of lifts of `x` and `y`
to `E`. Two lifts of a point differ by a section of the central subgroup `M`, so the commutator of
lifts of `x` and `y` does not depend on them, and it lies in `M` because `x` and `y` commute. The
commutators of local lifts therefore glue to a point of `M`
(`TauCeti.CategoryTheory.CentralExtension.existsUnique_commutatorElement_eq`), as the topology is
subcanonical. Applied to the two projections `A ⊗ A ⟶ A` this gives the pairing.

## Main definitions

* `TauCeti.CategoryTheory.CentralExtension J A M U`: a central extension of `A` by `M` over `U`, as
  a sheaf of groups on `C/U`.
* `TauCeti.CategoryTheory.CentralExtension.ofIsSheaf`: the central extension over `U` given by a
  central extension of presheaves of groups on `C` whose middle term is a sheaf.
* `TauCeti.CategoryTheory.CentralExtension.commutatorPairing`: the commutator pairing.

## Main results

* `TauCeti.CategoryTheory.CentralExtension.commutatorElement_eq` and
  `TauCeti.CategoryTheory.CentralExtension.eq_commutatorPairing`: the commutator pairing computes
  the commutators of the extension, and is determined by this property.

## References

* G. Boxer, F. Calegari, T. Gee, V. Pilloni, *Modularity theorems for abelian surfaces*,
  arXiv:2502.20645v1, Remark 10.3.2 and (10.3.3).
* G. Faltings, C.-L. Chai, *Degeneration of abelian varieties*, the introduction to Chapter I.5.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Opposite

open scoped MonObj commutatorElement

universe v u

namespace TauCeti.CategoryTheory

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  (J : GrothendieckTopology C) {A M : C} [GrpObj A] [GrpObj M]

variable (A M) in
/-- A central extension `1 → M → E → A → 1` over `U`. Here `E` is a sheaf of groups on `C/U` for the
topology `J.over U`, and `A` and `M` enter through their presheaves of points, which are not assumed
to be sheaves: over `V → U`, `inl` maps `V ⟶ M` to `E(V)` and `rightHom` maps `E(V)` to `V ⟶ A`. The
map `inl` is injective with central image equal to the kernel of `rightHom`, and the map `rightHom`
is locally surjective. -/
structure CentralExtension (U : C) where
  /-- The middle term `E` of the extension, a presheaf of groups on `C/U`. -/
  middle : (Over U)ᵒᵖ ⥤ GrpCat.{v}
  /-- The middle term is a sheaf for the induced topology `J.over U`. -/
  isSheaf : Presheaf.IsSheaf (J.over U) middle
  /-- The inclusion of `M`, on points over `U`. -/
  inl : (Over.forget U).op ⋙ yonedaGrpObj M ⟶ middle
  /-- The projection to `A`, on points over `U`. -/
  rightHom : middle ⟶ (Over.forget U).op ⋙ yonedaGrpObj A
  /-- The inclusion of `M` is injective. -/
  inl_injective (V : (Over U)ᵒᵖ) : Function.Injective (inl.app V).hom
  /-- The image of `M` is the kernel of the projection. -/
  range_inl_eq_ker_rightHom (V : (Over U)ᵒᵖ) : (inl.app V).hom.range = (rightHom.app V).hom.ker
  /-- The image of `M` is central. -/
  commute_inl (V : (Over U)ᵒᵖ) (m : V.unop.left ⟶ M) (u : middle.obj V) :
    Commute ((inl.app V).hom m) u
  /-- The projection is locally surjective: points of `A` lift locally. -/
  isLocallySurjective_rightHom : Presheaf.IsLocallySurjective (J.over U) rightHom

attribute [instance] CentralExtension.isLocallySurjective_rightHom

variable {J}

namespace CentralExtension

/-- The central extension over `U` obtained by restricting to `C/U` a central extension
`1 → M → E → A → 1` of presheaves of groups on `C` whose middle term `E` is a sheaf and whose
projection is locally surjective. -/
-- Exposed so that the sections of its middle term are sections of `E` by definition.
@[expose] def ofIsSheaf (E : Cᵒᵖ ⥤ GrpCat.{v}) (hE : Presheaf.IsSheaf J E)
    (i : yonedaGrpObj M ⟶ E) (π : E ⟶ yonedaGrpObj A)
    (hi : ∀ V, Function.Injective (i.app V).hom)
    (hiπ : ∀ V, (i.app V).hom.range = (π.app V).hom.ker)
    (hc : ∀ (V : Cᵒᵖ) (m : V.unop ⟶ M) (u : E.obj V), Commute ((i.app V).hom m) u)
    [Presheaf.IsLocallySurjective J π] (U : C) : CentralExtension J A M U where
  middle := (Over.forget U).op ⋙ E
  isSheaf := (Over.forget U).op_comp_isSheaf (J.over U) J ⟨E, hE⟩
  inl := Functor.whiskerLeft _ i
  rightHom := Functor.whiskerLeft _ π
  -- The components of the two whiskered morphisms are components of `i` and `π` by definition.
  inl_injective _ := hi _
  range_inl_eq_ker_rightHom _ := hiπ _
  commute_inl _ m u := hc _ m u
  isLocallySurjective_rightHom :=
    Presheaf.isLocallySurjective_whisker (J.over U) J (Over.forget U) π

section OfIsSheaf

variable {E : Cᵒᵖ ⥤ GrpCat.{v}} {hE : Presheaf.IsSheaf J E} {i : yonedaGrpObj M ⟶ E}
  {π : E ⟶ yonedaGrpObj A} {hi : ∀ V, Function.Injective (i.app V).hom}
  {hiπ : ∀ V, (i.app V).hom.range = (π.app V).hom.ker}
  {hc : ∀ (V : Cᵒᵖ) (m : V.unop ⟶ M) (u : E.obj V), Commute ((i.app V).hom m) u}
  [Presheaf.IsLocallySurjective J π] {U : C}

/-- The middle term of `ofIsSheaf` is the restriction of `E` to `C/U`. -/
@[simp]
theorem ofIsSheaf_middle :
    (ofIsSheaf E hE i π hi hiπ hc U).middle = (Over.forget U).op ⋙ E :=
  rfl

/-- The inclusion of `M` in `ofIsSheaf` is given by the components of `i`. -/
@[simp]
theorem ofIsSheaf_inl_app (V : (Over U)ᵒᵖ) :
    (ofIsSheaf E hE i π hi hiπ hc U).inl.app V = i.app (op V.unop.left) :=
  rfl

/-- The projection of `ofIsSheaf` to `A` is given by the components of `π`. -/
@[simp]
theorem ofIsSheaf_rightHom_app (V : (Over U)ᵒᵖ) :
    (ofIsSheaf E hE i π hi hiπ hc U).rightHom.app V = π.app (op V.unop.left) :=
  rfl

end OfIsSheaf

section

variable {U : C} (W : CentralExtension J A M U)

/-- Restricting a point `x : V.left ⟶ X` of a group object `X` along `g : V' ⟶ V` in `C/U`
precomposes it with `g.left`: this is `yonedaGrpObj_map_hom_apply` for the morphism `g.left`. -/
private lemma map_yonedaGrpObj_apply {X : C} [GrpObj X] {V V' : Over U} (g : V' ⟶ V)
    (x : V.left ⟶ X) : (((Over.forget U).op ⋙ yonedaGrpObj X).map g.op).hom x = g.left ≫ x :=
  -- `Over.forget U` sends `g` to `g.left` by definition.
  yonedaGrpObj_map_hom_apply X g.left.op x

/-- A morphism `g : V' ⟶ V` is a member of the image sieve of a point `x` of `A` over `V` exactly
when `g.left ≫ x` lifts to a section of the extension over `V'`. -/
lemma imageSieve_rightHom_apply_iff {V V' : Over U} {x : V.left ⟶ A} {g : V' ⟶ V} :
    Presheaf.imageSieve W.rightHom x g ↔
      ∃ u : W.middle.obj (op V'), (W.rightHom.app _).hom u = g.left ≫ x :=
  (iff_of_eq (Presheaf.imageSieve_apply W.rightHom (U := V) x V' g)).trans
    (exists_congr fun _ ↦ iff_of_eq (congrArg (_ = ·) (map_yonedaGrpObj_apply g x)))

/-- Restricting a section of `M` along `g` precomposes it with `g.left`. -/
lemma map_inl_apply {V V' : Over U} (g : V' ⟶ V) (m : V.left ⟶ M) :
    (W.middle.map g.op).hom ((W.inl.app (op V)).hom m) = (W.inl.app (op V')).hom (g.left ≫ m) := by
  rw [← map_yonedaGrpObj_apply g m]
  exact (NatTrans.naturality_apply W.inl g.op m).symm

/-- Restricting a section of the extension along `g` precomposes its image in `A` with `g.left`. -/
lemma rightHom_map_apply {V V' : Over U} (g : V' ⟶ V) (u : W.middle.obj (op V)) :
    (W.rightHom.app (op V')).hom ((W.middle.map g.op).hom u) =
      g.left ≫ (W.rightHom.app (op V)).hom u :=
  (NatTrans.naturality_apply W.rightHom g.op u).trans (map_yonedaGrpObj_apply g _)

/-- A section of the extension has trivial image in `A` exactly when it comes from a point of
`M`. -/
lemma rightHom_apply_eq_one_iff {V : (Over U)ᵒᵖ} {u : W.middle.obj V} :
    (W.rightHom.app V).hom u = 1 ↔ ∃ m : V.unop.left ⟶ M, (W.inl.app V).hom m = u := by
  rw [← MonoidHom.mem_ker, ← W.range_inl_eq_ker_rightHom]
  -- A section of `yonedaGrpObj M` over `V` is a morphism `V.unop.left ⟶ M` by definition.
  exact MonoidHom.mem_range

/-- The kernel of the projection to `A` is central. -/
theorem ker_rightHom_le_center (V : (Over U)ᵒᵖ) :
    (W.rightHom.app V).hom.ker ≤ Subgroup.center (W.middle.obj V) := by
  rw [← W.range_inl_eq_ker_rightHom]
  rintro _ ⟨m, rfl⟩
  exact Subgroup.mem_center_iff.2 fun u ↦ (W.commute_inl V m u).symm

/-- The commutator of two sections only depends on their images in `A`. -/
theorem commutatorElement_eq_of_rightHom_eq {V : (Over U)ᵒᵖ} {u u' v v' : W.middle.obj V}
    (hu : (W.rightHom.app V).hom u = (W.rightHom.app V).hom u')
    (hv : (W.rightHom.app V).hom v = (W.rightHom.app V).hom v') : ⁅u, v⁆ = ⁅u', v'⁆ :=
  MonoidHom.commutatorElement_eq_of_ker_le_center (W.ker_rightHom_le_center V) hu hv

variable [BraidedCategory C] [IsCommMonObj A]

/-- The commutator of two sections comes from a point of `M`, because `A` is commutative. -/
theorem exists_inl_eq_commutatorElement {V : (Over U)ᵒᵖ} (u v : W.middle.obj V) :
    ∃ m : V.unop.left ⟶ M, (W.inl.app V).hom m = ⁅u, v⁆ :=
  -- The value of the presheaf of points of `A` at `V` is the group `V.unop.left ⟶ A` by definition,
  -- and this group is commutative.
  W.rightHom_apply_eq_one_iff.1 (MonoidHom.mem_ker.1
    ((W.rightHom.app V).hom.commutatorElement_mem_ker_iff.2 (mul_comm (G := V.unop.left ⟶ A) _ _)))

variable [J.Subcanonical]

/-- For points `x` and `y` of `A` over `V`, there is a unique point `m` of `M` over `V` that
computes the commutators of all lifts of restrictions of `x` and `y`. -/
theorem existsUnique_commutatorElement_eq {V : Over U} (x y : V.left ⟶ A) :
    ∃! m : V.left ⟶ M, ∀ ⦃V' : Over U⦄ (g : V' ⟶ V) (u v : W.middle.obj (op V')),
      (W.rightHom.app _).hom u = g.left ≫ x → (W.rightHom.app _).hom v = g.left ≫ y →
        ⁅u, v⁆ = (W.inl.app _).hom (g.left ≫ m) := by
  let R := Presheaf.imageSieve W.rightHom x ⊓ Presheaf.imageSieve W.rightHom y
  have hR : R ∈ J.over U V :=
    (J.over U).intersection_covering (Presheaf.imageSieve_mem _ W.rightHom x)
      (Presheaf.imageSieve_mem _ W.rightHom y)
  -- On a member of `R` both points lift, and the commutator of the lifts gives a point of `M`.
  have key {V' : Over U} (g : V' ⟶ V) (hg : R g) : ∃ m : V'.left ⟶ M,
      ∀ u v : W.middle.obj (op V'), (W.rightHom.app _).hom u = g.left ≫ x →
        (W.rightHom.app _).hom v = g.left ≫ y → ⁅u, v⁆ = (W.inl.app _).hom m := by
    obtain ⟨u, hu⟩ := W.imageSieve_rightHom_apply_iff.1 hg.1
    obtain ⟨v, hv⟩ := W.imageSieve_rightHom_apply_iff.1 hg.2
    obtain ⟨m, hm⟩ := W.exists_inl_eq_commutatorElement u v
    exact ⟨m, fun u' v' hu' hv' ↦ (W.commutatorElement_eq_of_rightHom_eq (hu'.trans hu.symm)
      (hv'.trans hv.symm)).trans hm.symm⟩
  choose m hm using @key
  have hcompat {V'' V' : Over U} (k : V'' ⟶ V') (g : V' ⟶ V) (hg : R g) :
      m (k ≫ g) (R.downward_closed hg k) = k.left ≫ m g hg := by
    obtain ⟨u, hu⟩ := W.imageSieve_rightHom_apply_iff.1 hg.1
    obtain ⟨v, hv⟩ := W.imageSieve_rightHom_apply_iff.1 hg.2
    apply W.inl_injective
    rw [← W.map_inl_apply, ← hm g hg u v hu hv, map_commutatorElement]
    refine (hm (k ≫ g) (R.downward_closed hg k) _ _ ?_ ?_).symm
    · rw [W.rightHom_map_apply, hu, Over.comp_left, Category.assoc]
    · rw [W.rightHom_map_apply, hv, Over.comp_left, Category.assoc]
  -- In the gluing, `yoneda.obj M` restricts a point along `g` by precomposition with `g.left`, by
  -- definition. So `hcompat` is the compatibility of the family `m`, and `n` is an amalgamation
  -- exactly when `g.left ≫ n = m g hg` for all members `g` of `R`.
  obtain ⟨n, hn, hn'⟩ := J.isSheaf_over_forget_op_comp_yoneda_obj U M R hR (fun _ g hg ↦ m g hg)
    ((Presieve.compatible_iff_sieveCompatible _).2 fun _ _ g k hg ↦ hcompat k g hg)
  refine ⟨n, fun V' g u v hu hv ↦ ?_, fun n' hn'' ↦ hn' n' fun V' g hg ↦ ?_⟩
  · have hg : R g := ⟨W.imageSieve_rightHom_apply_iff.2 ⟨u, hu⟩,
      W.imageSieve_rightHom_apply_iff.2 ⟨v, hv⟩⟩
    exact (hm g hg u v hu hv).trans (congrArg (W.inl.app _).hom (hn g hg).symm)
  · obtain ⟨u, hu⟩ := W.imageSieve_rightHom_apply_iff.1 hg.1
    obtain ⟨v, hv⟩ := W.imageSieve_rightHom_apply_iff.1 hg.2
    exact W.inl_injective _ ((hn'' g u v hu hv).symm.trans (hm g hg u v hu hv))

end

variable [BraidedCategory C] [IsCommMonObj A] [J.Subcanonical]
  (W : CentralExtension J A M (𝟙_ C))

/-- **The commutator pairing of a central extension** `1 → M → E → A → 1` of sheaves of groups on
`C`: it sends a pair of points of `A` to the commutator of local lifts to `E`
(`CentralExtension.commutatorElement_eq`). -/
noncomputable def commutatorPairing : A ⊗ A ⟶ M :=
  (W.existsUnique_commutatorElement_eq (V := Over.mk (toUnit (A ⊗ A))) (fst A A) (snd A A)).choose

/-- The commutator of two sections is the value of the commutator pairing on their images. -/
theorem commutatorElement_eq (V : (Over (𝟙_ C))ᵒᵖ) (u v : W.middle.obj V) :
    ⁅u, v⁆ = (W.inl.app V).hom
      (lift ((W.rightHom.app V).hom u) ((W.rightHom.app V).hom v) ≫ W.commutatorPairing) :=
  -- The two sections lie over the morphism `lift _ _` to `Over.mk (toUnit (A ⊗ A))`, whose
  -- underlying object is `A ⊗ A` and whose points `fst` and `snd` restrict to their images.
  (W.existsUnique_commutatorElement_eq (V := Over.mk (toUnit (A ⊗ A))) (fst A A)
    (snd A A)).choose_spec.1 (V' := V.unop)
      (Over.homMk (lift ((W.rightHom.app V).hom u) ((W.rightHom.app V).hom v)) (toUnit_unique _ _))
      u v (lift_fst _ _).symm (lift_snd _ _).symm

/-- The commutator pairing is the only morphism that computes the commutators of the extension. -/
theorem eq_commutatorPairing {e : A ⊗ A ⟶ M}
    (h : ∀ (V : (Over (𝟙_ C))ᵒᵖ) (u v : W.middle.obj V), ⁅u, v⁆ = (W.inl.app V).hom
      (lift ((W.rightHom.app V).hom u) ((W.rightHom.app V).hom v) ≫ e)) :
    e = W.commutatorPairing := by
  refine (W.existsUnique_commutatorElement_eq (V := Over.mk (toUnit (A ⊗ A))) (fst A A)
    (snd A A)).choose_spec.2 e fun V' g u v hu hv ↦ ?_
  rw [h, hu, hv, lift_comp_fst_snd]

end CentralExtension

end TauCeti.CategoryTheory
