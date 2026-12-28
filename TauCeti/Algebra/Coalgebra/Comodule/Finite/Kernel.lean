/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Projective.Basic
import TauCeti.Algebra.Coalgebra.Comodule.CodRestrictOfInjective
import TauCeti.Algebra.Coalgebra.Comodule.OfInjective

/-!
# Kernels of morphisms of finitely generated comodules

Let `C` be a coalgebra over a commutative ring `R`. If `C` is not flat, or if `R` is not
Noetherian, then a morphism of finitely generated `C`-comodules need not have a kernel which is
again a finitely generated comodule. This file constructs and uses kernels under hypotheses on the
morphism. A comodule `N` with an injective morphism `i : N ⟶ Y` plays the role of the kernel of
`g : Y ⟶ Z` if the sequence `N → Y → Z` is exact.

## Main results

* `TauCeti.FGComoduleCat.exists_isProjective_exact_of_surjective`: a surjection of finite projective
  comodules has a finite projective kernel.
* `TauCeti.FGComoduleCat.exists_surjective_comp_eq_of_exact`: a morphism whose range is the kernel
  factors as a surjection onto the kernel.
* `TauCeti.FGComoduleCat.exact_toLinearMap_iff`: exactness in terms of the underlying linear maps.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.FGComoduleCat

universe u v w

variable {R : Type u} [CommRing R] {C : Type v} [AddCommMonoid C] [Module R C] [Coalgebra R C]

/-- Exactness of a sequence of finitely generated comodules, in terms of the underlying linear
maps. -/
theorem exact_toLinearMap_iff {X Y Z : FGComoduleCat.{u, v, w} R C} {f : X ⟶ Y} {g : Y ⟶ Z} :
    Function.Exact f.hom.toLinearMap g.hom.toLinearMap ↔ Function.Exact f g := by
  rw [funext (hom_toLinearMap_apply f), funext (hom_toLinearMap_apply g)]

/-- A surjection between finite projective comodules has a finite projective kernel. The coalgebra
need not be flat: the kernel is a direct summand as a module, so it inherits a coaction. -/
theorem exists_isProjective_exact_of_surjective {W V : FGComoduleCat.{u, v, w} R C}
    [Module.Projective R W] [Module.Projective R V] (p : W ⟶ V) (hp : Function.Surjective p) :
    ∃ (K : FGComoduleCat.{u, v, w} R C) (i : K ⟶ W), isProjective R C K ∧
      Function.Injective i ∧ Function.Exact i p := by
  let _ : AddCommGroup W := Module.addCommMonoidToAddCommGroup R
  let _ : AddCommGroup V := Module.addCommMonoidToAddCommGroup R
  let f : W →ₗ[R] V := p.hom.toLinearMap
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f LinearMap.id hp
  let j : LinearMap.ker f →ₗ[R] W := (LinearMap.ker f).subtype
  -- The splitting `s` of `f` gives a retraction `r` of the inclusion `j` of the kernel.
  let r : W →ₗ[R] LinearMap.ker f := (LinearMap.id - s ∘ₗ f).codRestrict _ fun x ↦ by
    simpa [sub_eq_zero] using (LinearMap.congr_fun hs (f x)).symm
  have hjr : j ∘ₗ r = LinearMap.id - s ∘ₗ f := LinearMap.subtype_comp_codRestrict ..
  have hrj : r ∘ₗ j = LinearMap.id := LinearMap.ext fun x ↦ Subtype.ext <| by
    have h := LinearMap.congr_fun hjr (x : W)
    simpa [j, LinearMap.mem_ker.mp x.property] using h
  have hrC : j.rTensor C ∘ₗ r.rTensor C ∘ₗ Comodule.coact (R := R) (C := C) (M := W) ∘ₗ j =
      Comodule.coact (R := R) (C := C) (M := W) ∘ₗ j := LinearMap.ext fun x ↦ by
    have h : f.rTensor C (Comodule.coact (R := R) (C := C) (x : W)) = 0 :=
      (p.hom.map_coact_apply (x : W)).trans <| by
        rw [← Comodule.Hom.coe_toLinearMap, LinearMap.mem_ker.mp x.property, map_zero]
    rw [← LinearMap.comp_assoc, ← LinearMap.rTensor_comp, hjr, LinearMap.rTensor_sub,
      LinearMap.rTensor_comp]
    simp [j, h]
  have hj : Function.Injective (j.rTensor (C ⊗[R] C)) :=
    LinearMap.injective_of_comp_eq_id _ (r.rTensor _) <| by
      rw [← LinearMap.rTensor_comp, hrj, LinearMap.rTensor_id]
  let _ : Comodule R C (LinearMap.ker f) := .ofInjective _ j Subtype.val_injective hj hrC
  have : Module.Projective R (LinearMap.ker f) := .of_split j r hrj
  have : Module.Finite R (LinearMap.ker f) :=
    .of_surjective r (LinearMap.surjective_of_comp_eq_id j r hrj)
  let i : of (R := R) (C := C) (LinearMap.ker f) ⟶ W := ofHom
    { toLinearMap := j
      map_coact := (congrArg (TensorProduct.map j .id ∘ₗ ·)
        (Comodule.ofInjective_coact _ j Subtype.val_injective hj hrC)).trans hrC }
  exact ⟨_, i, (isProjective_iff _).mpr ‹Module.Projective R (LinearMap.ker f)›,
    Subtype.val_injective, fun w ↦ ⟨fun hw ↦ ⟨⟨w, hw⟩, rfl⟩, fun ⟨x, hx⟩ ↦ hx ▸ x.property⟩⟩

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

end TauCeti.FGComoduleCat
