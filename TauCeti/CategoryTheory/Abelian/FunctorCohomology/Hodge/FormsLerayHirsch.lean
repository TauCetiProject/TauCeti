/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.HodgePair.MulPairing
public import TauCeti.Algebra.Category.Grp.FunctorTensor.FreeProd
public import TauCeti.Algebra.Homology.Ext.FiniteLerayHirsch
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Basic
public import TauCeti.Algebra.Category.CommAlgCat.HodgePair.Coprod
import TauCeti.Algebra.Homology.Ext.EquivFor.Basic

/-!
# The Leray–Hirsch property of forms on a represented Hodge pair

Let `k` be a commutative ring and `c = (A, A^ι)` a Hodge pair over `k`, with functor of points
`h_c = Hom(c, -)`. A form `x ∈ ⋀_A A^ι` is a class of degree `0` on `h_c`, with coefficients in
the exterior algebras `⋀`; multiplying by it is a class `formClass c x` of degree `0` from
`⋀ ⊗ ℤ[h_c]` to `⋀`. This file shows that the forms in a `k`-basis of `⋀_A A^ι` (over a field,
there always is one) have the
Leray–Hirsch property for `– ⊗ ℤ[h_c]` at every represented functor `ℤ[h_c']`: every class on
`ℤ[h_c'] ⊗ ℤ[h_c]` is, in exactly one way, a sum of products of classes on `ℤ[h_c']` with these
forms.

Both sides have degree `0` (free abelian functors on corepresentable functors are projective), and
are forms by the additive Yoneda lemma: forms on `c'` on the left, and forms on the coproduct
`coprod c' c`, which corepresents `h_c' × h_c`, on the right. In these terms the Leray–Hirsch map
is `TauCeti.CommAlgCat.HodgePair.formsProd`, which is bijective by
`TauCeti.CommAlgCat.HodgePair.formsProd_bijective`.

## Main definitions and results

* `TauCeti.CommAlgCat.HodgePair.formClass c x`: the product with a form `x` on `c`, as a class of
  degree `0` from `⋀ ⊗ ℤ[h_c]` to `⋀`, additive in `x` (`formClass_add`, `formClass_zero`).
* `TauCeti.CommAlgCat.HodgePair.mk₀_comp_map_formClass`: the class of a form `x` on `c'` times
  `formClass c y` is, on `coprod c' c`, the form `inl_* x * inr_* y`.
* `TauCeti.CommAlgCat.HodgePair.lerayHirsch_formClass_bijective`: the Leray–Hirsch map of
  `– ⊗ ℤ[h_c]` and the classes `formClass c (b j)` of a `k`-basis `b` of the forms on `c` is
  bijective at every `ℤ[h_c']`.

## Provenance

Adapted from `New.Variety.exists_basis_forms_lerayHirsch` and
`New.Variety.pullbackAlong_cross_sectionEquiv` in `src/Lib/Cohomology/Hodge/Kunneth.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

open CategoryTheory Limits Opposite Abelian DirectSum TensorProduct

universe t u

namespace TauCeti.CommAlgCat.HodgePair

variable {k : Type u} [CommRing k] [HasExt.{t} (HodgePair.{u} k ⥤ AddCommGrpCat.{u})]

/-- The product with a form `x` on `c`, as a class of degree `0` from `⋀ ⊗ ℤ[h_c]` to `⋀`: the
form is the morphism `ℤ[h_c] ⟶ ⋀` of the additive Yoneda lemma, followed by the wedge
product. -/
noncomputable def formClass (c : HodgePair.{u} k)
    (x : ExteriorAlgebra c.baseAlg (c.Index → c.baseAlg)) :
    TotalExt.{t} (((objectwiseTensor _).obj exteriorAddCommGrp).obj
      (coyoneda.obj (op c) ⋙ AddCommGrpCat.free)) exteriorAddCommGrp :=
  TotalExt.mk₀ (((objectwiseTensor _).obj exteriorAddCommGrp).map
    (((Functor.CorepresentableBy.coyoneda (op c)).freeHomAddEquiv exteriorAddCommGrp).symm x) ≫
      exteriorMulPairing)

/-- `formClass c x` is the class of the morphism `⋀ ⊗ ℤ[h_c] ⟶ ⋀` given by `x` and the wedge
product. -/
theorem formClass_def (c : HodgePair.{u} k) (x : ExteriorAlgebra c.baseAlg (c.Index → c.baseAlg)) :
    formClass.{t} c x = TotalExt.mk₀ (((objectwiseTensor _).obj exteriorAddCommGrp).map
      (((Functor.CorepresentableBy.coyoneda (op c)).freeHomAddEquiv exteriorAddCommGrp).symm x) ≫
        exteriorMulPairing) :=
  (rfl)

/-- The class of a form is additive in the form. -/
@[simp]
theorem formClass_add (c : HodgePair.{u} k)
    (x y : ExteriorAlgebra c.baseAlg (c.Index → c.baseAlg)) :
    formClass.{t} c (x + y) = formClass c x + formClass c y := by
  let e := (Functor.CorepresentableBy.coyoneda (op c)).freeHomAddEquiv exteriorAddCommGrp
  rw [formClass_def, formClass_def, formClass_def, ← map_add, ← Ext.mk₀_add,
    ← Preadditive.add_comp, ← Functor.map_add]
  exact congrArg (fun f ↦ TotalExt.mk₀ (((objectwiseTensor _).obj exteriorAddCommGrp).map f ≫
    exteriorMulPairing)) (map_add e.symm x y)

/-- The class of the zero form is zero. -/
@[simp]
theorem formClass_zero (c : HodgePair.{u} k) : formClass.{t} c 0 = 0 := by
  simpa using formClass_add.{t} c 0 0

/-- The Leray–Hirsch class of a form `x` on `c'` and a form `y` on `c`, pulled back to
`ℤ[h_c' × h_c]`, is the product `inl_* x * inr_* y` on `coprod c' c`. -/
theorem mk₀_comp_map_formClass (c c' : HodgePair.{u} k)
    (x : ExteriorAlgebra c'.baseAlg (c'.Index → c'.baseAlg))
    (y : ExteriorAlgebra c.baseAlg (c.Index → c.baseAlg)) :
    TotalExt.comp.{t} (Z := exteriorAddCommGrp) (TotalExt.mk₀
        (Functor.freeProdToTensorIso (coyoneda.obj (op c')) (coyoneda.obj (op c))).hom)
      (TotalExt.comp (TotalExt.map
          ((objectwiseTensor _).flip.obj (coyoneda.obj (op c) ⋙ AddCommGrpCat.free))
          (TotalExt.mk₀ (((Functor.CorepresentableBy.coyoneda (op c')).freeHomAddEquiv
            exteriorAddCommGrp).symm x)))
        (formClass.{t} c y)) =
      TotalExt.mk₀ (((coprodCorepresentableBy c' c).freeHomAddEquiv exteriorAddCommGrp).symm
        (ExteriorAlgebra.semilinearMap (inl c' c).mod x *
          ExteriorAlgebra.semilinearMap (inr c' c).mod y)) := by
  rw [TotalExt.map_mk₀, formClass, TotalExt.mk₀_comp_mk₀, TotalExt.mk₀_comp_mk₀]
  refine congrArg TotalExt.mk₀
    (((coprodCorepresentableBy c' c).freeHomAddEquiv _).symm_apply_eq.2 ?_).symm
  -- evaluate the composite at the universal point `(inl, inr)` of `coprod c' c`, one morphism
  -- at a time
  rw [Functor.CorepresentableBy.freeHomAddEquiv_comp,
    Functor.CorepresentableBy.freeHomAddEquiv_apply, coprodCorepresentableBy_homEquiv,
    Functor.freeProdToTensorIso_hom, Functor.freeProdToTensor_app_of, FunctorToTypes.prodMk_fst,
    FunctorToTypes.prodMk_snd, Category.comp_id, Category.comp_id]
  set v := ((Functor.CorepresentableBy.coyoneda (op c')).freeHomAddEquiv
    exteriorAddCommGrp).symm x
  set w := ((Functor.CorepresentableBy.coyoneda (op c)).freeHomAddEquiv
    exteriorAddCommGrp).symm y
  have h₁ : v.app (coprod c' c) (FreeAddCommGroup.of (inl c' c)) =
      exteriorAddCommGrp.map (inl c' c) x :=
    Functor.CorepresentableBy.freeHomAddEquiv_symm_apply_app_of _ _ _ _
  have h₂ : w.app (coprod c' c) (FreeAddCommGroup.of (inr c' c)) =
      exteriorAddCommGrp.map (inr c' c) y :=
    Functor.CorepresentableBy.freeHomAddEquiv_symm_apply_app_of _ _ _ _
  -- the tensor maps act on the pure tensor of the two generators factorwise, `v` on the left
  -- factor and then `w` on the right one
  refine Eq.trans ?_ (((congrArg (exteriorMulPairing.app (coprod c' c)) ((congrArg _
    (objectwiseTensor.map_app_app_tmul v _ (coprod c' c) (FreeAddCommGroup.of (inl c' c))
      (FreeAddCommGroup.of (inr c' c)))).trans
    (objectwiseTensor.obj_map_app_tmul exteriorAddCommGrp w (coprod c' c) _ _))).trans
    (exteriorMulPairing_app_tmul (coprod c' c) _ _)).symm)
  rw [h₁, h₂, exteriorAddCommGrp_map_apply, exteriorAddCommGrp_map_apply]

/-- **Leray–Hirsch for forms on a represented Hodge pair.** If `b` is a `k`-basis of the forms on
`c`, the Leray–Hirsch map of `– ⊗ ℤ[h_c]` and the products with the forms `b j` is bijective at
`ℤ[h_c']` for every Hodge pair `c'`: every class on `ℤ[h_c'] ⊗ ℤ[h_c]` is, in exactly one way, a
sum of products of classes on `ℤ[h_c']` with these forms. -/
theorem lerayHirsch_formClass_bijective (c c' : HodgePair.{u} k) {J : Type*}
    (b : Module.Basis J k (ExteriorAlgebra c.baseAlg (c.Index → c.baseAlg))) :
    Function.Bijective (TotalExt.lerayHirsch
      ((objectwiseTensor _).flip.obj (coyoneda.obj (op c) ⋙ AddCommGrpCat.free))
      (fun j ↦ formClass.{t} c (b j)) (coyoneda.obj (op c') ⋙ AddCommGrpCat.free)) := by
  classical
  let e := coprodCorepresentableBy c' c
  have : (coyoneda.obj (op c') ⨯ coyoneda.obj (op c)).IsCorepresentable := e.isCorepresentable
  -- `ℤ[h_c' × h_c] ≅ ℤ[h_c'] ⊗ ℤ[h_c]`
  let π := Functor.freeProdToTensorIso (coyoneda.obj (op c')) (coyoneda.obj (op c))
  -- classes on `ℤ[h_c']` and on `ℤ[h_c' × h_c]` are forms on `c'` and on `coprod c' c`
  let α : ExteriorAlgebra c'.baseAlg (c'.Index → c'.baseAlg) ≃+
      TotalExt.{t} (coyoneda.obj (op c') ⋙ AddCommGrpCat.free) exteriorAddCommGrp :=
    ((Functor.CorepresentableBy.coyoneda (op c')).freeHomAddEquiv exteriorAddCommGrp).symm.trans
      TotalExt.addEquivOfProjective
  let β : ExteriorAlgebra (coprod c' c).baseAlg ((coprod c' c).Index → (coprod c' c).baseAlg) ≃+
      TotalExt.{t} ((coyoneda.obj (op c') ⨯ coyoneda.obj (op c)) ⋙ AddCommGrpCat.free)
        exteriorAddCommGrp :=
    (e.freeHomAddEquiv exteriorAddCommGrp).symm.trans TotalExt.addEquivOfProjective
  let A : (⨁ _ : J, _) ≃+ ⨁ _, _ := DFinsupp.mapRange.addEquiv fun _ ↦ α
  let LH := TotalExt.lerayHirsch
    ((objectwiseTensor _).flip.obj (coyoneda.obj (op c) ⋙ AddCommGrpCat.free))
    (fun j ↦ formClass.{t} c (b j)) (coyoneda.obj (op c') ⋙ AddCommGrpCat.free)
  let pull := TotalExt.comp.{t} (TotalExt.mk₀ π.hom) (Z := exteriorAddCommGrp)
  -- in these terms the Leray–Hirsch map is `formsProd`
  have key (j : J) (x : ExteriorAlgebra c'.baseAlg (c'.Index → c'.baseAlg)) :
      (pull.comp (LH.comp A.toAddMonoidHom)) (DirectSum.of _ j x) =
        (β.toAddMonoidHom.comp (formsProd c' c b).toAddMonoidHom) (DirectSum.of _ j x) := by
    have hA : A (DirectSum.of _ j x) = DirectSum.of _ j (α x) :=
      DFinsupp.mapRange_single (hf := fun _ ↦ map_zero α)
    have hψ : formsProd c' c b (DirectSum.of _ j x) =
        ExteriorAlgebra.semilinearMap (inl c' c).mod x *
          ExteriorAlgebra.semilinearMap (inr c' c).mod (b j) :=
      formsProd_of c' c _ j x
    simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, LinearMap.toAddMonoidHom_coe,
      hA, hψ]
    have hα : α x = TotalExt.mk₀
        (((Functor.CorepresentableBy.coyoneda (op c')).freeHomAddEquiv _).symm x) :=
      TotalExt.addEquivOfProjective_apply _
    have hβ (v) : β v = TotalExt.mk₀ ((e.freeHomAddEquiv _).symm v) :=
      TotalExt.addEquivOfProjective_apply _
    dsimp only [LH, pull]
    rw [hα, hβ, TotalExt.lerayHirsch_of]
    exact mk₀_comp_map_formClass c c' x (b j)
  have h : pull ∘ LH ∘ A = β ∘ formsProd c' c b :=
    funext (DFunLike.congr_fun (DirectSum.addHom_ext key))
  have hb := β.bijective.comp (formsProd_bijective c' c b)
  rw [← h] at hb
  exact (Function.Bijective.of_comp_iff _ A.bijective).1
    ((((isExtEquivFor_iff_bijective_totalExt_mk₀_comp _).1
      (isExtEquivFor_of_isIso π.hom)).of_comp_iff' _).1 hb)

end TauCeti.CommAlgCat.HodgePair
