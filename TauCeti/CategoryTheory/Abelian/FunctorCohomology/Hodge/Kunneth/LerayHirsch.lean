/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Hodge.FormsLerayHirsch
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Hodge.CrossProduct
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Total.Corepresentable
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Total.ExternalProduct
public import TauCeti.Algebra.Homology.Ext.FiniteLerayHirsch
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.Data.Finsupp.ToDFinsupp

/-!
# Leray–Hirsch for the products with Hodge classes

Let `N` be a functor on Hodge pairs over a field `k` of characteristic zero; the characteristic
makes the exterior algebras `⋀` torsion-free, hence flat over `ℤ`, so that `– ⊗ ⋀` is exact. A
Hodge class `x` of degree `a` on `N` gives a class `crossClass x` from `N ⊗ ⋀` to `⋀` of degree
`a`: `x ⊗ ⋀` followed by the wedge product. Choosing a `k`-basis of the Hodge classes of `N` in
each degree, this file shows that the Leray–Hirsch map of `N ⊗ –` and these products is bijective
at every `M` in every closed class containing the free abelian functors `ℤ[h_c]`, when `N` has
flat values and lies in all these classes. On `ℤ[h_c]` it is the Leray–Hirsch property of the
forms on `c` (`lerayHirsch_formClass_bijective`), read through `ℤ[h_c] ⊗ ℤ[h_c'] ≅ ℤ[h_c × h_c']`.

## Main declarations

* `TauCeti.CommAlgCat.HodgePair.crossClass x`: the product with a Hodge class `x` of `N`.
* `TauCeti.CommAlgCat.HodgePair.hodgeBasisClass`: the Hodge classes of a `k`-basis of each degree
  of `N`, indexed by `TauCeti.CommAlgCat.HodgePair.HodgeBasisIndex N`.
* `TauCeti.CommAlgCat.HodgePair.lerayHirsch_crossClass_bijective`: the Leray–Hirsch map of these
  products is bijective at every `M` in these closed classes.

## References

* `leanprover-community/riemann-hypothesis` at commit `bc0e48a9c6`, file
  `src/Lib/Cohomology/Hodge/Kunneth.lean` (declarations `New.Variety.cross_comp_eq_comp_cross`,
  `New.Variety.bijective_lerayHirsch_reprBy`, `New.Variety.kunneth`); Apache 2.0, Copyright 2026
  Anthropic, PBC. The statements are adapted from these declarations.
-/

public section

open CategoryTheory Limits Opposite Abelian DirectSum TensorProduct TauCeti.Abelian

universe t u

namespace TauCeti.CommAlgCat.HodgePair

variable {k : Type u} [Field k] [CharZero k] [HasExt.{t} (HodgePair.{u} k ⥤ AddCommGrpCat.{u})]


/-- The product with a class `x` of degree `a` on `N`: the class of `N ⊗ ⋀ ⟶ ⋀` obtained from
`x ⊗ ⋀` followed by the wedge product. -/
noncomputable def crossClass {N : HodgePair.{u} k ⥤ AddCommGrpCat.{u}} {a : ℕ}
    (x : Ext.{t} N exteriorAddCommGrp a) :
    TotalExt.{t} (((objectwiseTensor _).obj N).obj exteriorAddCommGrp) exteriorAddCommGrp :=
  TotalExt.comp
    (TotalExt.map ((objectwiseTensor _).flip.obj exteriorAddCommGrp) (DirectSum.of _ a x))
    (TotalExt.mk₀ exteriorMulPairing)

/-- Unfolding lemma for `crossClass`. -/
lemma crossClass_def {N : HodgePair.{u} k ⥤ AddCommGrpCat.{u}} {a : ℕ}
    (x : Ext.{t} N exteriorAddCommGrp a) :
    crossClass x = TotalExt.comp
      (TotalExt.map ((objectwiseTensor _).flip.obj exteriorAddCommGrp) (DirectSum.of _ a x))
      (TotalExt.mk₀ exteriorMulPairing) :=
  (rfl)

@[simp]
lemma crossClass_zero {N : HodgePair.{u} k ⥤ AddCommGrpCat.{u}} {a : ℕ} :
    crossClass (0 : Ext.{t} N exteriorAddCommGrp a) = 0 := by
  simp [crossClass_def]

@[simp]
lemma crossClass_add {N : HodgePair.{u} k ⥤ AddCommGrpCat.{u}} {a : ℕ}
    (x y : Ext.{t} N exteriorAddCommGrp a) : crossClass (x + y) = crossClass x + crossClass y := by
  simp [crossClass_def]

variable (N : HodgePair.{u} k ⥤ AddCommGrpCat.{u}) [N.HasFlatValues]

/-- The indices of the Hodge classes in a `k`-basis of each degree of `N`. -/
abbrev HodgeBasisIndex : Type _ :=
  Σ a : ℕ, Module.Basis.ofVectorSpaceIndex k (ExtWithAction.{t} (exteriorAction (k := k)) N a)

/-- The Hodge class of `N` with index `i`. -/
noncomputable def hodgeBasisClass (i : HodgeBasisIndex.{t} N) :
    Ext.{t} N exteriorAddCommGrp i.1 :=
  ExtWithAction.toExt _ (Module.Basis.ofVectorSpace k _ i.2)

omit [CharZero k] [N.HasFlatValues] in
/-- Unfolding lemma for `hodgeBasisClass`. -/
lemma hodgeBasisClass_def (i : HodgeBasisIndex.{t} N) :
    hodgeBasisClass N i = ExtWithAction.toExt _ (Module.Basis.ofVectorSpace k _ i.2) :=
  (rfl)

/-- `DirectSum.of` is `DFinsupp.single` by definition. -/
private lemma directSum_of_eq_single {ι : Type*} [DecidableEq ι] (β : ι → Type*)
    [∀ i, AddCommMonoid (β i)] (i : ι) (x : β i) : DirectSum.of β i x = DFinsupp.single i x :=
  rfl

/-- A `k`-basis of the forms on `c`. -/
private noncomputable abbrev formsBasis (c : HodgePair.{u} k) :=
  Module.Basis.ofVectorSpace k (ExteriorAlgebra c.baseAlg (c.Index → c.baseAlg))

/-- On generators, the Leray–Hirsch maps for the products with Hodge classes of `N` and for the
products with forms on `c` agree. -/
private lemma lerayHirsch_crossClass_eq (c : HodgePair.{u} k) (i : HodgeBasisIndex.{t} N)
    (j : Module.Basis.ofVectorSpaceIndex k (ExteriorAlgebra c.baseAlg (c.Index → c.baseAlg)))
    (r : k) :
    TotalExt.comp (TotalExt.map ((objectwiseTensor _).obj N)
        ((Functor.CorepresentableBy.coyoneda (op c)).totalExtAddEquiv.{t} exteriorAddCommGrp
          (r • formsBasis c j)))
        (crossClass (hodgeBasisClass N i)) =
      TotalExt.comp (TotalExt.map ((objectwiseTensor _).flip.obj
          (coyoneda.obj (op c) ⋙ AddCommGrpCat.free))
          (DirectSum.of _ i.1 (ExtWithAction.toExt _
            (r • Module.Basis.ofVectorSpace k _ i.2))))
        (formClass.{t} c (formsBasis c j)) := by
  set e := Functor.CorepresentableBy.coyoneda (op c)
  set ρ := (exteriorAction (k := k) r).asHom
  set X := hodgeBasisClass N i with hX
  -- scaling a form by `r` is composing its morphism `ℤ[h_c] ⟶ ⋀` with the action of `r`
  have hy : e.totalExtAddEquiv.{t} exteriorAddCommGrp (r • formsBasis c j) =
      TotalExt.comp (TotalExt.mk₀ ((e.freeHomAddEquiv exteriorAddCommGrp).symm (formsBasis c j)))
        (TotalExt.mk₀ ρ) := by
    have h := e.totalExtAddEquiv_comp_mk₀ (α := ρ) (g := formsBasis c j)
    rw [e.totalExtAddEquiv_apply exteriorAddCommGrp (formsBasis c j)] at h
    exact (h.trans (congrArg _ (exteriorAction_app_apply r c (formsBasis c j)))).symm
  -- scaling a Hodge class by `r` is composing it with the action of `r`
  have hx : (DirectSum.of _ i.1 (ExtWithAction.toExt _
      (r • Module.Basis.ofVectorSpace k _ i.2)) : TotalExt.{t} N exteriorAddCommGrp) =
      TotalExt.comp (DirectSum.of _ i.1 X) (TotalExt.mk₀ ρ) := by
    rw [ExtWithAction.toExt_smul, TotalExt.mk₀, TotalExt.comp_of_of _ _ (add_zero i.1), hX,
      hodgeBasisClass_def]
  have hbal : ((objectwiseTensor _).map ρ).app exteriorAddCommGrp ≫ exteriorMulPairing =
      ((objectwiseTensor _).obj exteriorAddCommGrp).map ρ ≫ exteriorMulPairing :=
    (exteriorAction_map_app_comp_exteriorMulPairing r).trans
      (exteriorAction_obj_map_comp_exteriorMulPairing r).symm
  rw [hy, hx, crossClass,
    formClass_def, ← TotalExt.mk₀_comp_mk₀, ← TotalExt.comp_assoc, ← TotalExt.comp_assoc,
    ← TotalExt.externalProduct_apply, ← TotalExt.externalProduct_mk₀_right]
  exact (TotalExt.externalProduct_comp_mk₀_eq_of_balanced ρ ρ _ _ hbal _ _).symm

open scoped Classical in
/-- **First factor of the Künneth formula, at a represented second factor.** Let `k` be a field of
characteristic zero, and let `N` have flat values and lie in every closed class containing the free
abelian functors `ℤ[h_c]`. Then the Leray–Hirsch map of `N ⊗ –` and the products with a
`k`-basis of the Hodge classes of `N` is bijective at every `ℤ[h_c]`. -/
theorem lerayHirsch_crossClass_coyoneda_bijective
    (hN : ∀ (P : ObjectProperty (HodgePair.{u} k ⥤ AddCommGrpCat.{u})) [P.IsClosedClass],
      (∀ c, P (coyoneda.obj (op c) ⋙ AddCommGrpCat.free)) → P N)
    (c : HodgePair.{u} k) :
    Function.Bijective (TotalExt.lerayHirsch ((objectwiseTensor _).obj N)
      (fun i : HodgeBasisIndex.{t} N ↦ crossClass (hodgeBasisClass N i))
      (coyoneda.obj (op c) ⋙ AddCommGrpCat.free)) := by
  -- dévissage in `N`: the products with the forms of a basis of the forms on `c`
  have h₂ := hN (fun M ↦ Function.Bijective (TotalExt.lerayHirsch
    ((objectwiseTensor _).flip.obj (coyoneda.obj (op c) ⋙ AddCommGrpCat.free))
    (fun j ↦ formClass.{t} c (formsBasis c j)) M))
    (fun c' ↦ lerayHirsch_formClass_bijective.{t} c c' (formsBasis c))
  -- both sides are free on the pairs of a Hodge class of `N` and a form on `c`
  let α : ExteriorAlgebra c.baseAlg (c.Index → c.baseAlg) ≃+
      TotalExt.{t} (coyoneda.obj (op c) ⋙ AddCommGrpCat.free) exteriorAddCommGrp :=
    (Functor.CorepresentableBy.coyoneda (op c)).totalExtAddEquiv exteriorAddCommGrp
  let F₁ := Finsupp.curryAddEquiv.trans ((Finsupp.mapRange.addEquiv
    ((formsBasis c).repr.symm.toAddEquiv.trans α)).trans (finsuppAddEquivDFinsupp
      (ι := HodgeBasisIndex.{t} N)))
  let β : (HodgeBasisIndex.{t} N →₀ k) ≃+ TotalExt.{t} N exteriorAddCommGrp :=
    sigmaFinsuppAddEquivDFinsupp.trans (DFinsupp.mapRange.addEquiv fun a ↦
      (Module.Basis.ofVectorSpace k (ExtWithAction.{t} (exteriorAction (k := k)) N a)).repr.symm
        |>.toAddEquiv.trans (ExtWithAction.toExt _))
  let F₂ := (Finsupp.domCongr (Equiv.prodComm _ _)).trans (Finsupp.curryAddEquiv.trans
    ((Finsupp.mapRange.addEquiv β).trans (finsuppAddEquivDFinsupp
      (ι := Module.Basis.ofVectorSpaceIndex k (ExteriorAlgebra c.baseAlg (c.Index → c.baseAlg))))))
  have h : ⇑(TotalExt.lerayHirsch ((objectwiseTensor _).obj N)
      (fun i : HodgeBasisIndex.{t} N ↦ crossClass (hodgeBasisClass N i))
      (coyoneda.obj (op c) ⋙ AddCommGrpCat.free)) ∘ F₁ =
      ⇑(TotalExt.lerayHirsch ((objectwiseTensor _).flip.obj
        (coyoneda.obj (op c) ⋙ AddCommGrpCat.free))
        (fun j ↦ formClass.{t} c (formsBasis c j)) N) ∘ F₂ := by
    refine funext fun w ↦ ?_
    induction w using Finsupp.induction_linear with
    | zero => simp only [Function.comp_apply, map_zero]
    | add w w' hw hw' => simp only [Function.comp_apply, map_add] at hw hw' ⊢; rw [hw, hw']
    | single p r =>
      obtain ⟨i, j⟩ := p
      have h₁ : F₁ (Finsupp.single (i, j) r) = DirectSum.of _ i (α (r • formsBasis c j)) := by
        simp only [F₁, AddEquiv.trans_apply, Finsupp.coe_curryAddEquiv, Finsupp.curry_single,
          Finsupp.mapRange.addEquiv_apply, AddEquiv.coe_trans, AddEquiv.coe_mk,
          Module.Basis.coe_repr_symm, Module.Basis.coe_ofVectorSpace, AddHom.toFun_eq_coe,
          LinearMap.coe_toAddHom, LinearEquiv.invFun_eq_symm, LinearEquiv.symm_symm,
          Equiv.coe_fn_mk, Finsupp.mapRange_single, Function.comp_apply,
          Finsupp.linearCombination_single, finsuppAddEquivDFinsupp_apply,
          Finsupp.toDFinsupp_single]
        rw [directSum_of_eq_single]
      have h₂ : F₂ (Finsupp.single (i, j) r) = DirectSum.of _ j (DirectSum.of _ i.1
          (ExtWithAction.toExt _ (r • Module.Basis.ofVectorSpace k _ i.2))) := by
        simp only [F₂, β, AddEquiv.trans_apply, Finsupp.domCongr_apply,
          Finsupp.equivMapDomain_single, Equiv.prodComm_apply, Prod.swap_prod_mk,
          Finsupp.coe_curryAddEquiv, Finsupp.curry_single, Finsupp.mapRange.addEquiv_apply,
          Finsupp.mapRange_single, finsuppAddEquivDFinsupp_apply, Finsupp.toDFinsupp_single,
          sigmaFinsuppAddEquivDFinsupp_apply, sigmaFinsuppEquivDFinsupp_single]
        rw [directSum_of_eq_single, directSum_of_eq_single]
        exact congrArg (DFinsupp.single j) ((DFinsupp.mapRange_single
          (hf := fun _ ↦ map_zero _)).trans (congrArg (DFinsupp.single i.1)
            (congrArg (ExtWithAction.toExt _) (Module.Basis.repr_symm_single _ _ _))))
      rw [Function.comp_apply, Function.comp_apply, h₁, h₂, TotalExt.lerayHirsch_of,
        TotalExt.lerayHirsch_of]
      exact lerayHirsch_crossClass_eq N c i j r
  exact (Function.Bijective.of_comp_iff _ F₁.bijective).1 (h ▸ h₂.comp F₂.bijective)

/-- **Leray–Hirsch for the products with the Hodge classes of `N`.** Let `k` be a field of
characteristic zero, and let `N` have flat values and lie in every closed class containing the free
abelian functors `ℤ[h_c]`. Then for every `M` in all these classes, the Leray–Hirsch map of
`N ⊗ –` and the products with the chosen `k`-basis `xᵢ` of the Hodge classes of `N` is bijective
at `M`: every class on `N ⊗ M` is `∑ᵢ xᵢ × vᵢ` for a unique finitely supported family `vᵢ` of
classes on `M`. -/
theorem lerayHirsch_crossClass_bijective
    (hN : ∀ (P : ObjectProperty (HodgePair.{u} k ⥤ AddCommGrpCat.{u})) [P.IsClosedClass],
      (∀ c, P (coyoneda.obj (op c) ⋙ AddCommGrpCat.free)) → P N)
    {M : HodgePair.{u} k ⥤ AddCommGrpCat.{u}}
    (hM : ∀ (P : ObjectProperty (HodgePair.{u} k ⥤ AddCommGrpCat.{u})) [P.IsClosedClass],
      (∀ c, P (coyoneda.obj (op c) ⋙ AddCommGrpCat.free)) → P M) :
    Function.Bijective (TotalExt.lerayHirsch ((objectwiseTensor _).obj N)
      (fun i : HodgeBasisIndex.{t} N ↦ crossClass (hodgeBasisClass N i)) M) :=
  hM (fun M ↦ Function.Bijective (TotalExt.lerayHirsch ((objectwiseTensor _).obj N)
    (fun i : HodgeBasisIndex.{t} N ↦ crossClass (hodgeBasisClass N i)) M))
    (lerayHirsch_crossClass_coyoneda_bijective N hN)

end TauCeti.CommAlgCat.HodgePair
