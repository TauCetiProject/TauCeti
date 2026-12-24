/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

import Mathlib.Algebra.FiveLemma
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.RingTheory.Flat.Basic
import TauCeti.Algebra.Exact.LongSequence
import TauCeti.Algebra.Homology.Ext.Basic
public import TauCeti.Logic.Function.BijectiveUpTo

/-!
# Flat base change of `Ext`-groups along actions on the target

Let `C` be an abelian category, `A ⟶ B` a flat map of commutative rings, `F` an object of `C`
with an action `ρ : A →+* End F` of `A`, and `G` an object with an action `σ : B →+* End G` of
`B`, together with a morphism `η : F ⟶ G` intertwining the two actions. For every object `P`
the groups `Ext P F n` and `Ext P G n` are modules over `A` and `B`
(`TauCeti.Abelian.ExtWithAction`), and there is a `B`-linear base change map
```
  B ⊗[A] Ext P F n ⟶ Ext P G n,   b ⊗ x ↦ b • η_* x
```
(`TauCeti.Abelian.ExtWithAction.baseChange`). We show that the class of objects `P` for
which these maps are bijective in all degrees is closed under isomorphisms, binary biproducts and
cokernels of monomorphisms between its members. The last point is the five lemma applied to the
long exact sequences of `Ext`-groups, the first of which stays exact after `B ⊗[A] -` since `B`
is flat over `A`.

For two actions `ρ` of `A` and `ρ'` of `A'` on `F`, the identity of `Ext P F n` is an additive
equivalence (`TauCeti.Abelian.ExtWithAction.addEquiv`); for a ring map `f : A' →+* A` with
`ρ' a = ρ (f a)`, it is `f`-semilinear (`TauCeti.Abelian.ExtWithAction.restrictScalars`).

This is the algebraic core of flat base change for the cohomology of quasi-coherent modules,
where `P` runs through the free abelian sheaves `ℤ_U` on opens `U` and a short exact sequence
`0 ⟶ ℤ_{U ∩ V} ⟶ ℤ_U ⊕ ℤ_V ⟶ ℤ_{U ∪ V} ⟶ 0` gives the Mayer–Vietoris sequence.

## Main statements

- `TauCeti.Abelian.ExtWithAction.bijective_X₃_of_shortExact`,
  `TauCeti.Abelian.ExtWithAction.bijective_X₂_of_shortExact`,
  `TauCeti.Abelian.ExtWithAction.bijective_X₁_of_shortExact`: two-out-of-three on short exact
  sequences for any family of additive maps `M ⊗[A] ExtWithAction ρ P n →+ ExtWithAction σ P n`
  commuting with `precompLinearMap`, with `M` flat over `A`.
- `TauCeti.Abelian.ExtWithAction.addEquiv`: for actions `ρ` of `A` and `ρ'` of `A'` on `F`, the
  identity of `Ext P F n` as an additive equivalence.
- `TauCeti.Abelian.ExtWithAction.restrictScalars`: when moreover `ρ' a = ρ (f a)` along
  `f : A' →+* A`, the same map is `f`-semilinear
  (`TauCeti.Abelian.ExtWithAction.coe_restrictScalars`,
  `TauCeti.Abelian.ExtWithAction.restrictScalars_bijective`).
- `TauCeti.Abelian.ExtWithAction.bijective_baseChange_of_iso`,
  `TauCeti.Abelian.ExtWithAction.bijective_baseChange_biprod`,
  `TauCeti.Abelian.ExtWithAction.bijective_baseChange_of_shortExact`: the closure
  properties of the objects for which the base change maps are bijective.
-/

public section

universe w v u

open CategoryTheory Limits TensorProduct CategoryTheory.Abelian CategoryTheory.Abelian.Ext

namespace TauCeti.Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

section Action

variable {A : Type*} [Semiring A] {F : C} (ρ : A →+* End F)

/-- `Ext P F n` with the action of `A` induced by an action `ρ : A →+* End F` of `A` on `F`,
`a • x = ρ(a)_* x`. -/
-- Expose the synonym so its inherited additive and scalar instances share the Ext carrier.
@[expose]
def ExtWithAction (_ρ : A →+* End F) (P : C) (n : ℕ) : Type w := Ext P F n

namespace ExtWithAction

noncomputable instance (P : C) (n : ℕ) : AddCommGroup (ExtWithAction ρ P n) :=
  inferInstanceAs (AddCommGroup (Ext P F n))

/-- The action of `A` on `Ext P F n` pulled back along `ρ` from Mathlib's action
`CategoryTheory.Abelian.Ext.moduleEndRight` of `End F` by postcomposition. -/
noncomputable instance (P : C) (n : ℕ) : Module A (ExtWithAction ρ P n) :=
  Module.compHom (Ext P F n) ρ

/-- The identification of `ExtWithAction ρ P n` with `Ext P F n`. -/
noncomputable def toExt {P : C} {n : ℕ} : ExtWithAction ρ P n ≃+ Ext P F n := AddEquiv.refl _

/-- The identification with `Ext P F n` does not change the underlying class. -/
lemma toExt_apply {P : C} {n : ℕ} (x : ExtWithAction ρ P n) : toExt ρ x = x :=
  (rfl)

@[simp]
lemma toExt_smul {P : C} {n : ℕ} (a : A) (x : ExtWithAction ρ P n) :
    toExt ρ (a • x) = (toExt ρ x).comp (mk₀ (ρ a).asHom) (add_zero n) :=
  smul_end_def (ρ a) (toExt ρ x)

/-- Scalar multiplication on a class coming from an `Ext` group is postcomposition with
the scalar endomorphism on the coefficients. -/
@[simp]
lemma smul_toExt_symm {P : C} {n : ℕ} (a : A) (y : Ext P F n) :
    a • (toExt ρ).symm y = (toExt ρ).symm (y.comp (mk₀ (ρ a).asHom) (add_zero n)) := by
  apply (toExt ρ).injective
  rw [toExt_smul, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

/-- Precomposition with `α : Ext P P' m` is `A`-linear. -/
noncomputable def precompLinearMap {P P' : C} {m : ℕ} (α : Ext P P' m) {n n' : ℕ} (h : m + n = n') :
    ExtWithAction ρ P' n →ₗ[A] ExtWithAction ρ P n' where
  toFun x := (toExt ρ).symm (α.comp (toExt ρ x) h)
  map_add' x y := comp_add α (toExt ρ x) (toExt ρ y) h
  map_smul' a x := comp_end_smul α (toExt ρ x) h (ρ a)

@[simp]
lemma toExt_precompLinearMap {P P' : C} {m : ℕ} (α : Ext P P' m) {n n' : ℕ} (h : m + n = n')
    (x : ExtWithAction ρ P' n) : toExt ρ (precompLinearMap ρ α h x) = α.comp (toExt ρ x) h :=
  (rfl)

/-- Precomposition with the identity morphism is the identity map. -/
@[simp]
lemma precompLinearMap_mk₀_id {P : C} (n : ℕ) :
    precompLinearMap ρ (mk₀ (𝟙 P)) (zero_add n) = LinearMap.id := by
  ext x
  apply (toExt ρ).injective
  rw [toExt_precompLinearMap, mk₀_id_comp, LinearMap.id_apply]

/-- Precomposition reverses composition: precomposing with `α.comp β` is precomposing with `β`,
then with `α`. -/
lemma precompLinearMap_comp {P P' P'' : C} {a b c : ℕ} (α : Ext P P' a) (β : Ext P' P'' b)
    (h : a + b = c) {n n' n'' : ℕ} (h₁ : b + n = n') (h₂ : a + n' = n'') (h₃ : c + n = n'') :
    precompLinearMap ρ (α.comp β h) h₃ =
      (precompLinearMap ρ α h₂).comp (precompLinearMap ρ β h₁) := by
  ext x
  apply (toExt ρ).injective
  rw [LinearMap.comp_apply, toExt_precompLinearMap, toExt_precompLinearMap, toExt_precompLinearMap]
  exact comp_assoc α β (toExt ρ x) h h₁ (by omega)

/-- Precomposing with `f ≫ g` is precomposing with `g`, then with `f`. -/
lemma precompLinearMap_mk₀_comp {P P' P'' : C} (f : P ⟶ P') (g : P' ⟶ P'') (n : ℕ) :
    precompLinearMap ρ (mk₀ (f ≫ g)) (zero_add n) =
      (precompLinearMap ρ (mk₀ f) (zero_add n)).comp
        (precompLinearMap ρ (mk₀ g) (zero_add n)) := by
  rw [← mk₀_comp_mk₀]
  exact precompLinearMap_comp ρ _ _ _ _ _ _

/-- Precomposition with an isomorphism, as an `A`-linear equivalence. -/
noncomputable def precompLinearEquiv {P P' : C} (e : P ≅ P') (n : ℕ) :
    ExtWithAction ρ P' n ≃ₗ[A] ExtWithAction ρ P n :=
  LinearEquiv.ofLinearMap (precompLinearMap ρ (mk₀ e.hom) (zero_add n))
    (precompLinearMap ρ (mk₀ e.inv) (zero_add n))
    (by rw [← precompLinearMap_mk₀_comp, e.hom_inv_id, precompLinearMap_mk₀_id])
    (by rw [← precompLinearMap_mk₀_comp, e.inv_hom_id, precompLinearMap_mk₀_id])

@[simp]
lemma toExt_precompLinearEquiv {P P' : C} (e : P ≅ P') (n : ℕ) (x : ExtWithAction ρ P' n) :
    toExt ρ (precompLinearEquiv ρ e n x) = (mk₀ e.hom).comp (toExt ρ x) (zero_add n) :=
  (rfl)

@[simp]
lemma toExt_precompLinearEquiv_symm {P P' : C} (e : P ≅ P') (n : ℕ) (x : ExtWithAction ρ P n) :
    toExt ρ ((precompLinearEquiv ρ e n).symm x) =
      (mk₀ e.inv).comp (toExt ρ x) (zero_add n) :=
  (rfl)

/-- The linear map underlying `precompLinearEquiv ρ e n` is precomposition with `mk₀ e.hom`. -/
lemma precompLinearEquiv_toLinearMap {P P' : C} (e : P ≅ P') (n : ℕ) :
    (precompLinearEquiv ρ e n).toLinearMap = precompLinearMap ρ (mk₀ e.hom) (zero_add n) :=
  LinearMap.ext fun x ↦ (toExt ρ).injective <| by
    rw [LinearEquiv.coe_toLinearMap, toExt_precompLinearEquiv, toExt_precompLinearMap]

/-- Exactness of the rows of the long exact sequence of `Ext`-groups, in the form needed for the
five lemma. -/
lemma exact_precompLinearMap_mk₀_g_f {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ) :
    Function.Exact (precompLinearMap ρ (mk₀ S.g) (zero_add n))
      (precompLinearMap ρ (mk₀ S.f) (zero_add n)) :=
  (ShortComplex.ab_exact_iff_function_exact _).1 (contravariant_sequence_exact₂' hS F n)

lemma exact_precompLinearMap_mk₀_f_extClass {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ) :
    Function.Exact (precompLinearMap ρ (mk₀ S.f) (zero_add n))
      (precompLinearMap ρ hS.extClass (add_comm 1 n)) :=
  (ShortComplex.ab_exact_iff_function_exact _).1
    (contravariant_sequence_exact₁' hS F n (n + 1) (add_comm 1 n))

lemma exact_precompLinearMap_extClass_mk₀_g {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ) :
    Function.Exact (precompLinearMap ρ hS.extClass (add_comm 1 n))
      (precompLinearMap ρ (mk₀ S.g) (zero_add (n + 1))) :=
  (ShortComplex.ab_exact_iff_function_exact _).1
    (contravariant_sequence_exact₃' hS F n (n + 1) (add_comm 1 n))

section RestrictScalars

variable {A' : Type*} [Semiring A'] (ρ' : A' →+* End F)

/-- For two actions `ρ` of `A` and `ρ'` of `A'` on the same `F`, the identity of `Ext P F n`, as
an additive equivalence `ExtWithAction ρ' P n ≃+ ExtWithAction ρ P n`. -/
noncomputable def addEquiv (P : C) (n : ℕ) : ExtWithAction ρ' P n ≃+ ExtWithAction ρ P n :=
  (toExt ρ').trans (toExt ρ).symm

/-- `addEquiv` does not change the underlying `Ext` class. -/
@[simp]
lemma toExt_addEquiv (P : C) (n : ℕ) (x : ExtWithAction ρ' P n) :
    toExt ρ (addEquiv ρ ρ' P n x) = toExt ρ' x :=
  AddEquiv.apply_symm_apply _ _

/-- The inverse of `addEquiv` does not change the underlying `Ext` class. -/
@[simp]
lemma toExt_addEquiv_symm (P : C) (n : ℕ) (x : ExtWithAction ρ P n) :
    toExt ρ' ((addEquiv ρ ρ' P n).symm x) = toExt ρ x :=
  AddEquiv.apply_symm_apply _ _

variable (f : A' →+* A) {ρ'}

/-- For an action `ρ'` of `A'` on `F` with `ρ' a = ρ (f a)`, the identity of `Ext P F n`, as an
`f`-semilinear map from the `A'`-module `ExtWithAction ρ' P n` to the `A`-module
`ExtWithAction ρ P n`. -/
noncomputable def restrictScalars (h : ∀ a, ρ' a = ρ (f a)) (P : C) (n : ℕ) :
    ExtWithAction ρ' P n →ₛₗ[f] ExtWithAction ρ P n where
  toFun x := (toExt ρ).symm (toExt ρ' x)
  map_add' x y := by simp only [map_add]
  map_smul' a x := by rw [smul_toExt_symm, toExt_smul, h]

/-- `restrictScalars` is the identity of `Ext P F n`. -/
lemma restrictScalars_apply (h : ∀ a, ρ' a = ρ (f a)) (P : C) (n : ℕ) (x : ExtWithAction ρ' P n) :
    restrictScalars ρ f h P n x = (toExt ρ).symm (toExt ρ' x) :=
  (rfl)

/-- `restrictScalars` is `addEquiv` as a function. -/
lemma coe_restrictScalars (h : ∀ a, ρ' a = ρ (f a)) (P : C) (n : ℕ) :
    ⇑(restrictScalars ρ f h P n) = addEquiv ρ ρ' P n :=
  (rfl)

/-- `restrictScalars` does not change the underlying `Ext` class. -/
@[simp]
lemma toExt_restrictScalars (h : ∀ a, ρ' a = ρ (f a)) (P : C) (n : ℕ)
    (x : ExtWithAction ρ' P n) : toExt ρ (restrictScalars ρ f h P n x) = toExt ρ' x := by
  rw [restrictScalars_apply, AddEquiv.apply_symm_apply]

/-- `restrictScalars` is bijective. -/
lemma restrictScalars_bijective (h : ∀ a, ρ' a = ρ (f a)) (P : C) (n : ℕ) :
    Function.Bijective (restrictScalars ρ f h P n) := by
  rw [coe_restrictScalars]
  exact (addEquiv ρ ρ' P n).bijective

end RestrictScalars

end ExtWithAction

end Action

namespace ExtWithAction

section BaseChange

variable {A B : Type*} [CommSemiring A] [CommSemiring B] [Algebra A B] {F G : C}
  (ρ : A →+* End F) (σ : B →+* End G) (η : F ⟶ G)
  (hη : ∀ a, (ρ a).asHom ≫ η = η ≫ (σ (algebraMap A B a)).asHom)

/-- Base change of target actions on `Ext`: the linear extension of postcomposition with `η`.
On pure tensors it sends `b ⊗ x` to `b • η_* x`. -/
noncomputable def baseChange (P : C) (n : ℕ) :
    B ⊗[A] ExtWithAction ρ P n →ₗ[B] ExtWithAction σ P n := by
  letI : Module A (ExtWithAction σ P n) := Module.compHom _ (algebraMap A B)
  letI : IsScalarTower A B (ExtWithAction σ P n) := .of_algebraMap_smul fun _ _ ↦ rfl
  exact LinearMap.liftBaseChange B
    { toFun := fun x ↦ (toExt σ).symm ((toExt ρ x).comp (mk₀ η) (add_zero n))
      map_add' := fun x y ↦ add_comp _ _ _ (add_zero n)
      map_smul' := fun a x ↦ by
        -- Both transported scalar actions are postcomposition by the target endomorphism.
        change ((toExt ρ x).comp (mk₀ (ρ a).asHom) (add_zero n)).comp (mk₀ η) (add_zero n) =
          ((toExt ρ x).comp (mk₀ η) (add_zero n)).comp
            (mk₀ (σ (algebraMap A B a)).asHom) (add_zero n)
        rw [comp_assoc_of_third_deg_zero, comp_assoc_of_third_deg_zero,
          mk₀_comp_mk₀, mk₀_comp_mk₀, hη] }

@[simp]
lemma baseChange_tmul (P : C) (n : ℕ) (b : B) (x : ExtWithAction ρ P n) :
    toExt σ (baseChange ρ σ η hη P n (b ⊗ₜ x)) =
      (toExt ρ x).comp (mk₀ (η ≫ (σ b).asHom)) (add_zero n) := by
  -- The tensor lift applies the target action after postcomposition with `η`.
  change ((toExt ρ x).comp (mk₀ η) (add_zero n)).comp (mk₀ (σ b).asHom) (add_zero n) = _
  rw [comp_assoc_of_third_deg_zero, mk₀_comp_mk₀]

/-- The base change maps commute with precomposition. -/
lemma baseChange_comp_lTensor_precompLinearMap {P P' : C} {m : ℕ} (α : Ext P P' m) {n n' : ℕ}
    (h : m + n = n') :
    (baseChange ρ σ η hη P n').toAddMonoidHom.comp
        ((precompLinearMap ρ α h).lTensor B).toAddMonoidHom =
      (precompLinearMap σ α h).toAddMonoidHom.comp (baseChange ρ σ η hη P' n).toAddMonoidHom := by
  ext z
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | tmul b x =>
    apply (toExt σ).injective
    simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
      LinearMap.lTensor_tmul, toExt_precompLinearMap, baseChange_tmul]
    exact comp_assoc_of_third_deg_zero _ _ _ _

lemma baseChange_lTensor_precompLinearMap_apply {P P' : C} {m : ℕ} (α : Ext P P' m) {n n' : ℕ}
    (h : m + n = n') (z : B ⊗[A] ExtWithAction ρ P' n) :
    baseChange ρ σ η hη P n' ((precompLinearMap ρ α h).lTensor B z) =
      precompLinearMap σ α h (baseChange ρ σ η hη P' n z) :=
  DFunLike.congr_fun (baseChange_comp_lTensor_precompLinearMap ρ σ η hη α h) z

/-- The base change maps are bijective for an object isomorphic to one for which they are. -/
lemma bijective_baseChange_of_iso {P P' : C} (e : P ≅ P') {n : ℕ}
    (h : Function.Bijective (baseChange ρ σ η hη P n)) :
    Function.Bijective (baseChange ρ σ η hη P' n) := by
  have key : ⇑(precompLinearEquiv σ e n) ∘ ⇑(baseChange ρ σ η hη P' n) =
      ⇑(baseChange ρ σ η hη P n) ∘ ⇑((precompLinearEquiv ρ e n).lTensor B) :=
    funext fun z ↦
      (baseChange_lTensor_precompLinearMap_apply ρ σ η hη (mk₀ e.hom) (zero_add n) z).symm
  refine (Function.Bijective.of_comp_iff' (precompLinearEquiv σ e n).bijective _).mp ?_
  rw [key]
  exact h.comp (LinearEquiv.bijective _)

/-- The base change maps are bijective for a binary biproduct of objects for which they are. -/
lemma bijective_baseChange_biprod {P₁ P₂ : C} {n : ℕ}
    (h₁ : Function.Bijective (baseChange ρ σ η hη P₁ n))
    (h₂ : Function.Bijective (baseChange ρ σ η hη P₂ n)) :
    Function.Bijective (baseChange ρ σ η hη (P₁ ⊞ P₂) n) := by
  let πF : ExtWithAction ρ (P₁ ⊞ P₂) n →ₗ[A] ExtWithAction ρ P₁ n × ExtWithAction ρ P₂ n :=
    (precompLinearMap ρ (mk₀ biprod.inl) (zero_add n)).prod
      (precompLinearMap ρ (mk₀ biprod.inr) (zero_add n))
  have hπF : Function.Bijective πF := (biprodAddEquiv (Y := F) (n := n)).bijective
  let πG : ExtWithAction σ (P₁ ⊞ P₂) n → ExtWithAction σ P₁ n × ExtWithAction σ P₂ n :=
    fun x ↦ (precompLinearMap σ (mk₀ biprod.inl) (zero_add n) x,
      precompLinearMap σ (mk₀ biprod.inr) (zero_add n) x)
  have hπG : Function.Bijective πG := (biprodAddEquiv (Y := G) (n := n)).bijective
  have key : πG ∘ ⇑(baseChange ρ σ η hη (P₁ ⊞ P₂) n) =
      Prod.map (baseChange ρ σ η hη P₁ n) (baseChange ρ σ η hη P₂ n) ∘
        ⇑(TensorProduct.prodRight A A B _ _) ∘ ⇑(πF.lTensor B) := by
    have hprod (z : B ⊗[A] ExtWithAction ρ (P₁ ⊞ P₂) n) :
        TensorProduct.prodRight A A B _ _ (πF.lTensor B z) =
          ((precompLinearMap ρ (mk₀ biprod.inl) (zero_add n)).lTensor B z,
            (precompLinearMap ρ (mk₀ biprod.inr) (zero_add n)).lTensor B z) := by
      induction z using TensorProduct.inductionOn with
      | tmul b x => rfl
      | add z z' hz hz' =>
        simp only [map_add, hz, hz']
        rfl
    funext z
    -- The canonical product splitting identifies both components with precomposition.
    change _ = Prod.map (baseChange ρ σ η hη P₁ n) (baseChange ρ σ η hη P₂ n)
      (TensorProduct.prodRight A A B _ _ (πF.lTensor B z))
    rw [hprod]
    exact Prod.ext
      (baseChange_lTensor_precompLinearMap_apply ρ σ η hη (mk₀ biprod.inl) (zero_add n) z).symm
      (baseChange_lTensor_precompLinearMap_apply ρ σ η hη (mk₀ biprod.inr) (zero_add n) z).symm
  refine (Function.Bijective.of_comp_iff' hπG _).mp ?_
  rw [key]
  exact (h₁.prodMap h₂).comp ((LinearEquiv.bijective _).comp
    (LinearEquiv.lTensor B (LinearEquiv.ofBijective πF hπF)).bijective)


end BaseChange

section TwoOutOfThree

variable {A B : Type*} [CommRing A] [Semiring B] (M : Type*) [AddCommGroup M] [Module A M]
  [Module.Flat A M] {F G : C} (ρ : A →+* End F) (σ : B →+* End G)
  (φ : ∀ (P : C) (n : ℕ), M ⊗[A] ExtWithAction ρ P n →+ ExtWithAction σ P n)
  (hφ : ∀ {P P' : C} {m k k' : ℕ} (α : Ext P P' m) (h : m + k = k'),
    (φ P k').comp ((precompLinearMap ρ α h).lTensor M).toAddMonoidHom =
      (precompLinearMap σ α h).toAddMonoidHom.comp (φ P' k))

include hφ

/-- **Two out of three (right term)** for a family of maps
`M ⊗[A] ExtWithAction ρ P n →+ ExtWithAction σ P n` commuting with `precompLinearMap`, with `M`
flat over `A`. -/
lemma bijective_X₃_of_shortExact {S : ShortComplex C} (hS : S.ShortExact)
    (h₁ : ∀ n, Function.Bijective (φ S.X₁ n)) (h₂ : ∀ n, Function.Bijective (φ S.X₂ n)) (n : ℕ) :
    Function.Bijective (φ S.X₃ n) := by
  have := hS.epi_g
  cases n with
  | zero =>
    exact AddMonoidHom.bijective_of_bijective_of_injective_of_left_exact
      (hc₁ := (hφ (mk₀ S.g) (zero_add 0)).symm) (hc₂ := (hφ (mk₀ S.f) (zero_add 0)).symm)
      (hf₁ := Module.Flat.lTensor_exact M (exact_precompLinearMap_mk₀_g_f ρ hS 0))
      (hg₁ := exact_precompLinearMap_mk₀_g_f σ hS 0)
      (hi₂ := h₂ 0) (hi₃ := (h₁ 0).injective)
      (hf₀ := Module.Flat.lTensor_preserves_injective_linearMap _
        (precomp_mk₀_injective_of_epi F S.g))
      (hg₀ := precomp_mk₀_injective_of_epi G S.g)
  | succ n =>
    exact AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
      (hc₁ := (hφ (mk₀ S.f) (zero_add n)).symm) (hc₂ := (hφ hS.extClass (add_comm 1 n)).symm)
      (hc₃ := (hφ (mk₀ S.g) (zero_add (n + 1))).symm)
      (hc₄ := (hφ (mk₀ S.f) (zero_add (n + 1))).symm)
      (hf₁ := Module.Flat.lTensor_exact M (exact_precompLinearMap_mk₀_f_extClass ρ hS n))
      (hf₂ := Module.Flat.lTensor_exact M (exact_precompLinearMap_extClass_mk₀_g ρ hS n))
      (hf₃ := Module.Flat.lTensor_exact M (exact_precompLinearMap_mk₀_g_f ρ hS (n + 1)))
      (hg₁ := exact_precompLinearMap_mk₀_f_extClass σ hS n)
      (hg₂ := exact_precompLinearMap_extClass_mk₀_g σ hS n)
      (hg₃ := exact_precompLinearMap_mk₀_g_f σ hS (n + 1))
      (hi₁ := (h₂ n).surjective) (hi₂ := h₁ n) (hi₄ := h₂ (n + 1)) (hi₅ := (h₁ (n + 1)).injective)

/-- The long exact sequence in `M ⊗[A] ExtWithAction ρ` induced by a short exact sequence `hS`
for a flat `A`-module `M`. -/
private noncomputable def longExactSeq_lTensor {A' : Type*} [CommRing A'] (M' : Type*)
    [AddCommGroup M'] [Module A' M'] [Module.Flat A' M'] {F' : C} (ρ' : A' →+* End F')
    {S : ShortComplex C} (hS : S.ShortExact) : TauCeti.LongExactSeq where
  A n := M' ⊗[A'] ExtWithAction ρ' S.X₃ n
  B n := M' ⊗[A'] ExtWithAction ρ' S.X₂ n
  C n := M' ⊗[A'] ExtWithAction ρ' S.X₁ n
  f n := ((precompLinearMap ρ' (mk₀ S.g) (zero_add n)).lTensor M').toAddMonoidHom
  g n := ((precompLinearMap ρ' (mk₀ S.f) (zero_add n)).lTensor M').toAddMonoidHom
  δ n := ((precompLinearMap ρ' hS.extClass (add_comm 1 n)).lTensor M').toAddMonoidHom
  exact_f_g n := Module.Flat.lTensor_exact M' (exact_precompLinearMap_mk₀_g_f ρ' hS n)
  exact_g_delta n := Module.Flat.lTensor_exact M' (exact_precompLinearMap_mk₀_f_extClass ρ' hS n)
  exact_delta_f n := Module.Flat.lTensor_exact M' (exact_precompLinearMap_extClass_mk₀_g ρ' hS n)
  injective_f := have := hS.epi_g
    Module.Flat.lTensor_preserves_injective_linearMap _ (precomp_mk₀_injective_of_epi F' S.g)

/-- **Stepwise four-lemma (right term)** for a family of maps
`M ⊗[A] ExtWithAction ρ P n →+ ExtWithAction σ P n` commuting with `precompLinearMap`, with `M`
flat over `A`: `r + 1` conditions of `BijectiveUpTo` on `S.X₂` and `r` on `S.X₁` yield `r + 1`
conditions on `S.X₃`. -/
lemma bijectiveUpTo_X₃_of_shortExact {S : ShortComplex C} (hS : S.ShortExact) {r : ℕ}
    (h₂ : TauCeti.BijectiveUpTo (fun n ↦ (φ S.X₂ n : _ → _)) (r + 1))
    (h₁ : TauCeti.BijectiveUpTo (fun n ↦ (φ S.X₁ n : _ → _)) r) :
    TauCeti.BijectiveUpTo (fun n ↦ (φ S.X₃ n : _ → _)) (r + 1) :=
  TauCeti.LongExactSeq.IsHom.four_lemma
    (L := longExactSeq_lTensor M ρ hS) (L' := hS.extContravariantLongExactSeq G)
    { comm_f_apply := fun n x ↦ DFunLike.congr_fun (hφ (mk₀ S.g) (zero_add n)) x
      comm_g_apply := fun n x ↦ DFunLike.congr_fun (hφ (mk₀ S.f) (zero_add n)) x
      comm_delta_apply := fun n x ↦ DFunLike.congr_fun (hφ hS.extClass (add_comm 1 n)) x }
    (r := r + 1) h₂ h₁

/-- **Two out of three (middle term)** for a family of maps
`M ⊗[A] ExtWithAction ρ P n →+ ExtWithAction σ P n` commuting with `precompLinearMap`, with `M`
flat over `A`. -/
lemma bijective_X₂_of_shortExact {S : ShortComplex C} (hS : S.ShortExact)
    (h₁ : ∀ n, Function.Bijective (φ S.X₁ n)) (h₃ : ∀ n, Function.Bijective (φ S.X₃ n)) (n : ℕ) :
    Function.Bijective (φ S.X₂ n) := by
  have := hS.epi_g
  cases n with
  | zero =>
    exact AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
      (f₁ := (0 : PUnit.{1} →+ M ⊗[A] ExtWithAction ρ S.X₃ 0))
      (g₁ := (0 : PUnit.{1} →+ ExtWithAction σ S.X₃ 0))
      (i₁ := AddMonoidHom.id PUnit.{1})
      (hc₁ := by ext; simp) (hc₂ := (hφ (mk₀ S.g) (zero_add 0)).symm)
      (hc₃ := (hφ (mk₀ S.f) (zero_add 0)).symm) (hc₄ := (hφ hS.extClass (add_comm 1 0)).symm)
      (hf₁ := (LinearMap.exact_zero_iff_injective (R := A) PUnit.{1}
        ((precompLinearMap ρ (mk₀ S.g) (zero_add 0)).lTensor M)).mpr
        (Module.Flat.lTensor_preserves_injective_linearMap _
          (precomp_mk₀_injective_of_epi F S.g)))
      (hf₂ := Module.Flat.lTensor_exact M (exact_precompLinearMap_mk₀_g_f ρ hS 0))
      (hf₃ := Module.Flat.lTensor_exact M (exact_precompLinearMap_mk₀_f_extClass ρ hS 0))
      (hg₁ := (LinearMap.exact_zero_iff_injective (R := ℤ) PUnit.{1}
        (precompLinearMap σ (mk₀ S.g) (zero_add 0)).toAddMonoidHom.toIntLinearMap).mpr
        (precomp_mk₀_injective_of_epi G S.g))
      (hg₂ := exact_precompLinearMap_mk₀_g_f σ hS 0)
      (hg₃ := exact_precompLinearMap_mk₀_f_extClass σ hS 0)
      (hi₁ := Function.surjective_id) (hi₂ := h₃ 0) (hi₄ := h₁ 0) (hi₅ := (h₃ 1).injective)
  | succ n =>
    exact AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
      (hc₁ := (hφ hS.extClass (add_comm 1 n)).symm)
      (hc₂ := (hφ (mk₀ S.g) (zero_add (n + 1))).symm)
      (hc₃ := (hφ (mk₀ S.f) (zero_add (n + 1))).symm)
      (hc₄ := (hφ hS.extClass (add_comm 1 (n + 1))).symm)
      (hf₁ := Module.Flat.lTensor_exact M (exact_precompLinearMap_extClass_mk₀_g ρ hS n))
      (hf₂ := Module.Flat.lTensor_exact M (exact_precompLinearMap_mk₀_g_f ρ hS (n + 1)))
      (hf₃ := Module.Flat.lTensor_exact M (exact_precompLinearMap_mk₀_f_extClass ρ hS (n + 1)))
      (hg₁ := exact_precompLinearMap_extClass_mk₀_g σ hS n)
      (hg₂ := exact_precompLinearMap_mk₀_g_f σ hS (n + 1))
      (hg₃ := exact_precompLinearMap_mk₀_f_extClass σ hS (n + 1))
      (hi₁ := (h₁ n).surjective) (hi₂ := h₃ (n + 1)) (hi₄ := h₁ (n + 1))
      (hi₅ := (h₃ (n + 2)).injective)

/-- **Two out of three (left term)** for a family of maps
`M ⊗[A] ExtWithAction ρ P n →+ ExtWithAction σ P n` commuting with `precompLinearMap`, with `M`
flat over `A`. -/
lemma bijective_X₁_of_shortExact {S : ShortComplex C} (hS : S.ShortExact)
    (h₂ : ∀ n, Function.Bijective (φ S.X₂ n)) (h₃ : ∀ n, Function.Bijective (φ S.X₃ n)) (n : ℕ) :
    Function.Bijective (φ S.X₁ n) :=
  AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
    (hc₁ := (hφ (mk₀ S.g) (zero_add n)).symm) (hc₂ := (hφ (mk₀ S.f) (zero_add n)).symm)
    (hc₃ := (hφ hS.extClass (add_comm 1 n)).symm)
    (hc₄ := (hφ (mk₀ S.g) (zero_add (n + 1))).symm)
    (hf₁ := Module.Flat.lTensor_exact M (exact_precompLinearMap_mk₀_g_f ρ hS n))
    (hf₂ := Module.Flat.lTensor_exact M (exact_precompLinearMap_mk₀_f_extClass ρ hS n))
    (hf₃ := Module.Flat.lTensor_exact M (exact_precompLinearMap_extClass_mk₀_g ρ hS n))
    (hg₁ := exact_precompLinearMap_mk₀_g_f σ hS n)
    (hg₂ := exact_precompLinearMap_mk₀_f_extClass σ hS n)
    (hg₃ := exact_precompLinearMap_extClass_mk₀_g σ hS n)
    (hi₁ := (h₃ n).surjective) (hi₂ := h₂ n) (hi₄ := h₃ (n + 1)) (hi₅ := (h₂ (n + 1)).injective)

end TwoOutOfThree

section FlatBaseChange

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] {F G : C}
  (ρ : A →+* End F) (σ : B →+* End G) (η : F ⟶ G)
  (hη : ∀ a, (ρ a).asHom ≫ η = η ≫ (σ (algebraMap A B a)).asHom)
  [Module.Flat A B]

/-- **Two out of three for base change.** Let `0 ⟶ P₁ ⟶ P₂ ⟶ P₃ ⟶ 0` be short exact. If the
base change maps of `P₁` and `P₂` are bijective in all degrees, then so are those of `P₃`: this is
the five lemma for the long exact sequences of `Ext`-groups, the first one tensored with the flat
`A`-module `B`. -/
lemma bijective_baseChange_of_shortExact {S : ShortComplex C} (hS : S.ShortExact)
    (h₁ : ∀ n, Function.Bijective (baseChange ρ σ η hη S.X₁ n))
    (h₂ : ∀ n, Function.Bijective (baseChange ρ σ η hη S.X₂ n)) (n : ℕ) :
    Function.Bijective (baseChange ρ σ η hη S.X₃ n) :=
  bijective_X₃_of_shortExact B ρ σ (fun P k ↦ (baseChange ρ σ η hη P k).toAddMonoidHom)
    (fun α h ↦ baseChange_comp_lTensor_precompLinearMap ρ σ η hη α h) hS h₁ h₂ n

end FlatBaseChange

end ExtWithAction

end TauCeti.Abelian
