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
morphism. An injective morphism of comodules `i : N ⟶ Y` presents the kernel of `g : Y ⟶ Z` as a
module if the sequence `N → Y → Z` is exact. If also `i ⊗ C` is injective, which is automatic for
flat `C` and for `i` with a linear retraction, then morphisms of comodules into the kernel factor
through `i` as morphisms of comodules. Only the construction of kernels uses subtraction in `R`.

## Main results

* `TauCeti.FGComoduleCat.exact_toLinearMap_iff`: exactness in terms of the underlying linear maps.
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
  let j : LinearMap.ker f →ₗ[R] W := (LinearMap.ker f).subtype
  have hex : Function.Exact j f := f.exact_subtype_ker_map
  obtain ⟨r, hr⟩ := ((hex.split_tfae Subtype.val_injective hp).out 1 2).mp
    (Module.projective_lifting_property f LinearMap.id hp)
  have hj (Q : Type v) [AddCommMonoid Q] [Module R Q] : Function.Injective (j.rTensor Q) :=
    LinearMap.injective_of_comp_eq_id _ (r.rTensor Q) <| by
      rw [← LinearMap.rTensor_comp, hr, LinearMap.rTensor_id]
  -- The sequence stays exact after the tensor product with `C`, so the coaction restricts.
  have hmem (x : LinearMap.ker f) :
      Comodule.coact (R := R) (C := C) (x : W) ∈ LinearMap.range (j.rTensor C) :=
    (rTensor_exact C hex hp _).mp <| (p.hom.map_coact_apply (x : W)).trans <| by
      rw [← Comodule.Hom.coe_toLinearMap, LinearMap.mem_ker.mp x.property, map_zero]
  let ρ : LinearMap.ker f →ₗ[R] LinearMap.ker f ⊗[R] C :=
    LinearMap.codRestrictOfInjective (Comodule.coact ∘ₗ j) (j.rTensor C) (hj C) hmem
  have hρ : j.rTensor C ∘ₗ ρ = Comodule.coact ∘ₗ j := LinearMap.codRestrictOfInjective_comp ..
  let _ : Comodule R C (LinearMap.ker f) := .ofInjective ρ j Subtype.val_injective (hj _) hρ
  have : Module.Projective R (LinearMap.ker f) := .of_split j r hr
  have : Module.Finite R (LinearMap.ker f) :=
    .of_surjective r (LinearMap.surjective_of_comp_eq_id j r hr)
  let i : Comodule.Hom R C (LinearMap.ker f) W :=
    { toLinearMap := j
      map_coact := by
        rw [Comodule.ofInjective_coact ρ j Subtype.val_injective (hj _) hρ, ← LinearMap.rTensor_def,
          hρ] }
  exact ⟨of (LinearMap.ker f), ofHom i,
    (isProjective_iff _).mpr ‹Module.Projective R (LinearMap.ker f)›, Subtype.val_injective,
    exact_toLinearMap_iff.mp hex⟩

end TauCeti.FGComoduleCat
