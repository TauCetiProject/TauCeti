/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.BimodAdjunction
import TauCeti.LinearAlgebra.TensorProduct.Balanced.FiniteProjective
import TauCeti.LinearAlgebra.TensorProduct.Balanced.Unit

/-!
# Tensoring finitely generated projective modules with a bimodule

Let `M` be an `(A, B)`-bimodule that is finitely generated and projective as a left `A`-module.
Then `P ↦ M ⊗_B P` is an exact functor from finitely generated projective `B`-modules to finitely
generated projective `A`-modules. It is functorial and additive in `M`: maps of bimodules induce
natural transformations, the regular bimodule gives the identity functor, and a direct sum of
bimodules gives the direct sum of the functors.

Extension of scalars along `f : B →+* A` (`RingHom.finiteProjectiveModulesExtendScalars`) is the
case where `M` is `A` with `B` acting on the right through `f`.

## Main definitions

* `TauCeti.finiteProjectiveModulesTensor A B M`: the functor `P ↦ M ⊗_B P` on finitely generated
  projective modules.
* `TauCeti.finiteProjectiveModulesTensorMap`: the natural transformation of a map of bimodules.
* `TauCeti.finiteProjectiveModulesTensorSelfIso`: tensoring with the regular bimodule is the
  identity functor.
* `TauCeti.finiteProjectiveModulesTensorBiprodIso`: `(M ⊗_B -) ⊞ (M' ⊗_B -) ≅ M'' ⊗_B -` for an
  isomorphism of bimodules `M × M' ≃ M''`.

## Main results

* `TauCeti.isConflationExact_finiteProjectiveModulesTensor`: the functor is conflation-exact.

## References

* C. A. Weibel, *The K-book*, Grad. Stud. Math. 145 (2013), Chapter II, §2.
-/

public section

noncomputable section

open CategoryTheory Limits MulOpposite

universe u

namespace TauCeti

open BalancedTensorProduct

variable (A B : Type u) [Ring A] [Ring B] (M M' M'' : Type u)
  [AddCommGroup M] [Module A M] [Module Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]
  [AddCommGroup M'] [Module A M'] [Module Bᵐᵒᵖ M'] [SMulCommClass A Bᵐᵒᵖ M']
  [AddCommGroup M''] [Module A M''] [Module Bᵐᵒᵖ M''] [SMulCommClass A Bᵐᵒᵖ M'']
  [Module.Finite A M] [Module.Projective A M] [Module.Finite A M'] [Module.Projective A M']
  [Module.Finite A M''] [Module.Projective A M'']

/-- `M ⊗_B -` preserves finitely generated projective modules when the bimodule `M` is finitely
generated and projective as a left module. -/
theorem finiteProjectiveModules_le_inverseImage_bimodLeftFunctor :
    finiteProjectiveModules B ≤ (finiteProjectiveModules A).inverseImage
      (bimodLeftFunctor A B M) := by
  intro P hP
  obtain ⟨_, _⟩ := finiteProjectiveModules_iff.mp hP
  exact finiteProjectiveModules_iff.mpr ⟨finite_left ℤ B A M P, projective_left ℤ B A M P⟩

/-- **Tensoring with a bimodule on finitely generated projective modules**: the functor
`P ↦ M ⊗_B P`, for an `(A, B)`-bimodule `M` that is finitely generated and projective as a left
module. -/
-- Exposed so that elements of its values can be written as tensors in `M ⊗_B P`.
@[expose]
def finiteProjectiveModulesTensor :
    (finiteProjectiveModules B).FullSubcategory ⥤ (finiteProjectiveModules A).FullSubcategory :=
  (finiteProjectiveModules A).lift
    ((finiteProjectiveModules B).ι ⋙ bimodLeftFunctor A B M)
    fun P ↦ finiteProjectiveModules_le_inverseImage_bimodLeftFunctor A B M P.obj P.property

instance : (finiteProjectiveModulesTensor A B M).Additive := by
  -- The composite with the faithful inclusion is an additive functor by definition.
  have : (finiteProjectiveModulesTensor A B M ⋙ (finiteProjectiveModules A).ι).Additive :=
    inferInstanceAs ((finiteProjectiveModules B).ι ⋙ bimodLeftFunctor A B M).Additive
  exact Functor.additive_of_comp_faithful _ (finiteProjectiveModules A).ι

/-- Tensoring with a bimodule is conflation-exact on finitely generated projective modules: every
conflation of these splits, and an additive functor preserves split short exact sequences. -/
theorem isConflationExact_finiteProjectiveModulesTensor :
    (finiteProjectiveModulesExactStructure B).IsConflationExact
      (finiteProjectiveModulesExactStructure A) (finiteProjectiveModulesTensor A B M) := by
  rw [finiteProjectiveModulesExactStructure_eq_split,
    finiteProjectiveModulesExactStructure_eq_split]
  exact ExactStructure.isConflationExact_split _

variable {A B M M' M''}

/-- The natural transformation `M ⊗_B - ⟶ M' ⊗_B -` of functors on finitely generated projective
modules induced by a map of bimodules `f : M → M'`. -/
def finiteProjectiveModulesTensorMap (f : M →ₗ[A] M')
    (hf : ∀ (b : B) m, f (op b • m) = op b • f m) :
    finiteProjectiveModulesTensor A B M ⟶ finiteProjectiveModulesTensor A B M' where
  app P := ObjectProperty.homMk ((bimodLeftFunctorMap f hf).app P.obj)
  naturality _ _ g := ObjectProperty.hom_ext _ ((bimodLeftFunctorMap f hf).naturality g.hom)

/-- On underlying modules, `TauCeti.finiteProjectiveModulesTensorMap` is
`TauCeti.BalancedTensorProduct.bimodLeftFunctorMap`. -/
@[simp]
theorem finiteProjectiveModulesTensorMap_app_hom (f : M →ₗ[A] M')
    (hf : ∀ (b : B) m, f (op b • m) = op b • f m)
    (P : (finiteProjectiveModules B).FullSubcategory) :
    ((finiteProjectiveModulesTensorMap f hf).app P).hom = (bimodLeftFunctorMap f hf).app P.obj :=
  (rfl)

variable (A B M) in
/-- The identity of a bimodule induces the identity transformation. -/
@[simp]
theorem finiteProjectiveModulesTensorMap_id :
    finiteProjectiveModulesTensorMap (B := B) (LinearMap.id : M →ₗ[A] M) (fun _ _ ↦ rfl) = 𝟙 _ :=
  NatTrans.ext <| funext fun P ↦ ObjectProperty.hom_ext _
    (NatTrans.congr_app (bimodLeftFunctorMap_id A B M) P.obj)

/-- A composite of maps of bimodules induces the composite transformation. -/
theorem finiteProjectiveModulesTensorMap_comp (g : M' →ₗ[A] M'')
    (hg : ∀ (b : B) m, g (op b • m) = op b • g m) (f : M →ₗ[A] M')
    (hf : ∀ (b : B) m, f (op b • m) = op b • f m) :
    finiteProjectiveModulesTensorMap (B := B) (g ∘ₗ f)
        (fun b m ↦ by rw [LinearMap.comp_apply, hf, hg, LinearMap.comp_apply]) =
      finiteProjectiveModulesTensorMap f hf ≫ finiteProjectiveModulesTensorMap g hg :=
  NatTrans.ext <| funext fun P ↦ ObjectProperty.hom_ext _
    (NatTrans.congr_app (bimodLeftFunctorMap_comp g hg f hf) P.obj)

variable (A B M M') in
/-- The zero map of bimodules induces the zero transformation. -/
@[simp]
theorem finiteProjectiveModulesTensorMap_zero :
    finiteProjectiveModulesTensorMap (B := B) (0 : M →ₗ[A] M')
      (fun _ _ ↦ (smul_zero _).symm) = 0 :=
  NatTrans.ext <| funext fun P ↦ ObjectProperty.hom_ext _
    (NatTrans.congr_app (bimodLeftFunctorMap_zero A B M M') P.obj)

/-- A sum of maps of bimodules induces the sum of the transformations. -/
theorem finiteProjectiveModulesTensorMap_add (f g : M →ₗ[A] M')
    (hf : ∀ (b : B) m, f (op b • m) = op b • f m) (hg : ∀ (b : B) m, g (op b • m) = op b • g m) :
    finiteProjectiveModulesTensorMap (B := B) (f + g)
        (fun b m ↦ by rw [LinearMap.add_apply, hf, hg, LinearMap.add_apply, smul_add]) =
      finiteProjectiveModulesTensorMap f hf + finiteProjectiveModulesTensorMap g hg :=
  NatTrans.ext <| funext fun P ↦ ObjectProperty.hom_ext _
    (NatTrans.congr_app (bimodLeftFunctorMap_add f g hf hg) P.obj)

variable (B) in
/-- Tensoring with the regular bimodule is isomorphic to the identity functor, through
`B ⊗_B P ≃ P`. -/
def finiteProjectiveModulesTensorSelfIso : finiteProjectiveModulesTensor B B B ≅ 𝟭 _ :=
  NatIso.ofComponents (fun P ↦ ObjectProperty.isoMk _ ((bimodLeftFunctorSelfIso B).app P.obj))
    fun g ↦ ObjectProperty.hom_ext _ ((bimodLeftFunctorSelfIso B).hom.naturality g.hom)

/-- On underlying modules, `TauCeti.finiteProjectiveModulesTensorSelfIso` is
`TauCeti.BalancedTensorProduct.bimodLeftFunctorSelfIso`. -/
@[simp]
theorem finiteProjectiveModulesTensorSelfIso_hom_app_hom
    (P : (finiteProjectiveModules B).FullSubcategory) :
    ((finiteProjectiveModulesTensorSelfIso B).hom.app P).hom =
      (bimodLeftFunctorSelfIso B).hom.app P.obj :=
  (rfl)

/-- On underlying modules, the inverse of `TauCeti.finiteProjectiveModulesTensorSelfIso` is that of
`TauCeti.BalancedTensorProduct.bimodLeftFunctorSelfIso`. -/
@[simp]
theorem finiteProjectiveModulesTensorSelfIso_inv_app_hom
    (P : (finiteProjectiveModules B).FullSubcategory) :
    ((finiteProjectiveModulesTensorSelfIso B).inv.app P).hom =
      (bimodLeftFunctorSelfIso B).inv.app P.obj :=
  (rfl)

/-- **Tensoring with a direct sum of bimodules.** An isomorphism of bimodules `M × M' ≃ M''` gives
an isomorphism `(M ⊗_B -) ⊞ (M' ⊗_B -) ≅ M'' ⊗_B -`. -/
def finiteProjectiveModulesTensorBiprodIso (e : (M × M') ≃ₗ[A] M'')
    (he : ∀ (b : B) x, e (op b • x) = op b • e x) :
    finiteProjectiveModulesTensor A B M ⊞ finiteProjectiveModulesTensor A B M' ≅
      finiteProjectiveModulesTensor A B M'' :=
  have he' (b : B) (m : M'') : e.symm (op b • m) = op b • e.symm m := by
    rw [e.symm_apply_eq, he, e.apply_symm_apply]
  have h₁ : (.fst A M M' ∘ₗ e.symm.toLinearMap) ∘ₗ e.toLinearMap ∘ₗ .inl A M M' = .id := by
    ext; simp
  have h₂ : (.snd A M M' ∘ₗ e.symm.toLinearMap) ∘ₗ e.toLinearMap ∘ₗ .inl A M M' = 0 := by
    ext; simp
  have h₃ : (.fst A M M' ∘ₗ e.symm.toLinearMap) ∘ₗ e.toLinearMap ∘ₗ .inr A M M' = 0 := by
    ext; simp
  have h₄ : (.snd A M M' ∘ₗ e.symm.toLinearMap) ∘ₗ e.toLinearMap ∘ₗ .inr A M M' = .id := by
    ext; simp
  have h₅ : (e.toLinearMap ∘ₗ .inl A M M') ∘ₗ .fst A M M' ∘ₗ e.symm.toLinearMap +
      (e.toLinearMap ∘ₗ .inr A M M') ∘ₗ .snd A M M' ∘ₗ e.symm.toLinearMap = .id := by
    ext; simp [← map_add]
  let c : BinaryBicone (finiteProjectiveModulesTensor A B M)
      (finiteProjectiveModulesTensor A B M') :=
    { pt := finiteProjectiveModulesTensor A B M''
      inl := finiteProjectiveModulesTensorMap (e.toLinearMap ∘ₗ .inl A M M')
        fun b m ↦ by simpa using he b (m, 0)
      inr := finiteProjectiveModulesTensorMap (e.toLinearMap ∘ₗ .inr A M M')
        fun b m ↦ by simpa using he b (0, m)
      fst := finiteProjectiveModulesTensorMap (.fst A M M' ∘ₗ e.symm.toLinearMap)
        fun b m ↦ by simp [he']
      snd := finiteProjectiveModulesTensorMap (.snd A M M' ∘ₗ e.symm.toLinearMap)
        fun b m ↦ by simp [he']
      inl_fst := (finiteProjectiveModulesTensorMap_comp _ _ _ _).symm.trans (by simp [h₁])
      inl_snd := (finiteProjectiveModulesTensorMap_comp _ _ _ _).symm.trans (by simp [h₂])
      inr_fst := (finiteProjectiveModulesTensorMap_comp _ _ _ _).symm.trans (by simp [h₃])
      inr_snd := (finiteProjectiveModulesTensorMap_comp _ _ _ _).symm.trans (by simp [h₄]) }
  have hc : c.fst ≫ c.inl + c.snd ≫ c.inr = 𝟙 c.pt :=
    (congrArg₂ (· + ·) (finiteProjectiveModulesTensorMap_comp _ _ _ _).symm
      (finiteProjectiveModulesTensorMap_comp _ _ _ _).symm).trans <|
        (finiteProjectiveModulesTensorMap_add _ _ _ _).symm.trans (by simp [h₅, c])
  (biprod.uniqueUpToIso _ _ (isBinaryBilimitOfTotal c hc)).symm

/-- On the first summand, `TauCeti.finiteProjectiveModulesTensorBiprodIso e he` is induced by the
restriction of `e` to `M`. -/
@[reassoc (attr := simp)]
theorem inl_finiteProjectiveModulesTensorBiprodIso_hom (e : (M × M') ≃ₗ[A] M'')
    (he : ∀ (b : B) x, e (op b • x) = op b • e x) :
    biprod.inl ≫ (finiteProjectiveModulesTensorBiprodIso e he).hom =
      finiteProjectiveModulesTensorMap (e.toLinearMap ∘ₗ .inl A M M')
        fun b m ↦ by simpa using he b (m, 0) := by
  simp [finiteProjectiveModulesTensorBiprodIso]

/-- On the second summand, `TauCeti.finiteProjectiveModulesTensorBiprodIso e he` is induced by the
restriction of `e` to `M'`. -/
@[reassoc (attr := simp)]
theorem inr_finiteProjectiveModulesTensorBiprodIso_hom (e : (M × M') ≃ₗ[A] M'')
    (he : ∀ (b : B) x, e (op b • x) = op b • e x) :
    biprod.inr ≫ (finiteProjectiveModulesTensorBiprodIso e he).hom =
      finiteProjectiveModulesTensorMap (e.toLinearMap ∘ₗ .inr A M M')
        fun b m ↦ by simpa using he b (0, m) := by
  simp [finiteProjectiveModulesTensorBiprodIso]

end TauCeti
