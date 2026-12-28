/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Projective.Basic
import TauCeti.Algebra.Coalgebra.Comodule.CodRestrictOfInjective
import TauCeti.Algebra.Coalgebra.Comodule.OfSubmodule

/-!
# Kernels of morphisms of finitely generated comodules

Let `C` be a coalgebra over a commutative ring `R`. If `C` is not flat, or if `R` is not
Noetherian, then a morphism of finitely generated `C`-comodules need not have a kernel which is
again a finitely generated comodule. This file constructs and uses kernels under hypotheses on the
morphism. An injective morphism of comodules `i : N ⟶ Y` presents the kernel of `g : Y ⟶ Z` as a
module if the sequence `N → Y → Z` is exact. If also `i ⊗ C` is injective, which is automatic for
flat `C` and for `i` with a linear retraction, then morphisms of comodules into the kernel factor
through `i` as morphisms of comodules. Only the construction of kernels uses subtraction in `R`.

## Main results

* `TauCeti.FGComoduleCat.exact_toLinearMap_iff`: exactness in terms of the underlying linear maps.
* `TauCeti.FGComoduleCat.exact_comp_iff_of_injective`: exactness after an injective morphism.
* `TauCeti.FGComoduleCat.exists_surjective_comp_eq_of_exact`: if `N → Y → Z` is exact and `i ⊗ C` is
  injective, then a morphism whose range is the kernel of `Y ⟶ Z` factors through `i : N ⟶ Y` as a
  surjection onto `N`.
* `TauCeti.FGComoduleCat.exists_isProjective_exact_of_surjective`: a surjection of finite projective
  comodules has a finite projective kernel.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.FGComoduleCat

universe u v w

section CommSemiring

variable {R : Type u} [CommSemiring R] {C : Type v} [AddCommMonoid C] [Module R C] [Coalgebra R C]

/-- Exactness of a sequence of finitely generated comodules, in terms of the underlying linear
maps. -/
theorem exact_toLinearMap_iff {X Y Z : FGComoduleCat.{u, v, w} R C} {f : X ⟶ Y} {g : Y ⟶ Z} :
    Function.Exact f.hom.toLinearMap g.hom.toLinearMap ↔ Function.Exact f g := by
  rw [funext (hom_toLinearMap_apply f), funext (hom_toLinearMap_apply g)]

/-- Exactness at the middle term does not change if the second morphism is followed by an injective
morphism. -/
theorem exact_comp_iff_of_injective {X Y Z W : FGComoduleCat.{u, v, w} R C} {f : X ⟶ Y}
    {g : Y ⟶ Z} {i : Z ⟶ W} (hi : Function.Injective i) :
    Function.Exact f (g ≫ i) ↔ Function.Exact f g := by
  rw [← exact_toLinearMap_iff, ← exact_toLinearMap_iff, toLinearMap_comp]
  exact Function.Injective.comp_exact_iff_exact (i := i.hom.toLinearMap) hi

/-- Let `i : N ⟶ Y` be a morphism with range the kernel of `g`, such that `i ⊗ C` is injective. Then
`i` is injective too. If `C` is flat or `i` has a linear retraction, then conversely `i ⊗ C` is
injective as soon as `i` is. A morphism `f` whose range is the kernel of `g` factors through `i` as
a surjection onto `N`. -/
theorem exists_surjective_comp_eq_of_exact {N X Y Z : FGComoduleCat.{u, v, w} R C}
    {i : N ⟶ Y} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hiC : Function.Injective (i.hom.toLinearMap.rTensor C))
    (hig : Function.Exact i g) (hfg : Function.Exact f g) :
    ∃ p : X ⟶ N, Function.Surjective p ∧ p ≫ i = f := by
  have hi : Function.Injective i := i.hom.injective_of_injective_rTensor hiC
  have hf (x : X) : f x ∈ LinearMap.range i.hom.toLinearMap :=
    (hig _).mp (hfg.apply_apply_eq_zero x)
  let p : X ⟶ N := ofHom (f.hom.codRestrictOfInjectiveRTensor i.hom hiC hf)
  have hp (x : X) : i (p x) = f x :=
    f.hom.codRestrictOfInjectiveRTensor_comp_apply i.hom hiC hf x
  refine ⟨p, fun n ↦ ?_, ConcreteCategory.hom_ext _ _ fun x ↦
    (ConcreteCategory.comp_apply p i x).trans (hp x)⟩
  obtain ⟨x, hx⟩ := (hfg (i n)).mp (hig.apply_apply_eq_zero n)
  exact ⟨x, hi ((hp x).trans hx)⟩

end CommSemiring

variable {R : Type u} [CommRing R] {C : Type v} [AddCommMonoid C] [Module R C] [Coalgebra R C]

/-- A surjection between finite projective comodules has a finite projective kernel. The coalgebra
need not be flat: the kernel is a direct summand as a module, so it inherits a coaction. -/
theorem exists_isProjective_exact_of_surjective {W V : FGComoduleCat.{u, v, w} R C}
    [Module.Projective R W] [Module.Projective R V] (p : W ⟶ V) (hp : Function.Surjective p) :
    ∃ (K : FGComoduleCat.{u, v, w} R C) (i : K ⟶ W), isProjective R C K ∧
      Function.Injective i ∧ Function.Exact i p := by
  let _ : AddCommGroup W := Module.addCommMonoidToAddCommGroup R
  let _ : AddCommGroup V := Module.addCommMonoidToAddCommGroup R
  let _ : AddCommGroup C := Module.addCommMonoidToAddCommGroup R
  let f : W →ₗ[R] V := p.hom.toLinearMap
  have hex : Function.Exact (LinearMap.ker f).subtype f := f.exact_subtype_ker_map
  obtain ⟨r, hr⟩ := ((hex.split_tfae Subtype.val_injective hp).out 1 2).mp
    (Module.projective_lifting_property f LinearMap.id hp)
  have hj (Q : Type v) [AddCommMonoid Q] [Module R Q] :
      Function.Injective ((LinearMap.ker f).subtype.rTensor Q) :=
    LinearMap.injective_of_comp_eq_id _ (r.rTensor Q) <| by
      rw [← LinearMap.rTensor_comp, hr, LinearMap.rTensor_id]
  -- The sequence stays exact after the tensor product with `C`, so the coaction restricts.
  have hmem (x : W) (hx : x ∈ LinearMap.ker f) : Comodule.coact (R := R) (C := C) x ∈
      LinearMap.range ((LinearMap.ker f).subtype.rTensor C) :=
    (rTensor_exact C hex hp _).mp <| (p.hom.map_coact_apply x).trans <| by
      rw [← Comodule.Hom.coe_toLinearMap, LinearMap.mem_ker.mp hx, map_zero]
  let _ : Comodule R C (LinearMap.ker f) := .ofSubmodule _ (hj C) (hj _) hmem
  have : Module.Projective R (LinearMap.ker f) := .of_split _ r hr
  have : Module.Finite R (LinearMap.ker f) :=
    .of_surjective r (LinearMap.surjective_of_comp_eq_id _ r hr)
  let i : Comodule.Hom R C (LinearMap.ker f) W := .ofSubmoduleSubtype _ (hj C) (hj _) hmem
  have hi : i.toLinearMap = (LinearMap.ker f).subtype :=
    Comodule.Hom.ofSubmoduleSubtype_toLinearMap ..
  exact ⟨of (LinearMap.ker f), ofHom i,
    (isProjective_iff _).mpr ‹Module.Projective R (LinearMap.ker f)›,
    i.injective_of_injective_rTensor (hi ▸ hj C), exact_toLinearMap_iff.mp (hi ▸ hex)⟩

end TauCeti.FGComoduleCat
