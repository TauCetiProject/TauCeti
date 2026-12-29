/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.ExternalTensor
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Projective.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.ScalarExtension.BaseChange
public import TauCeti.Algebra.Coalgebra.Comodule.Free.BaseChange
public import TauCeti.Algebra.Coalgebra.Comodule.Free.ExternalTensor
public import TauCeti.Algebra.HopfAlgebra.FiniteDual.Basic
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Iso

/-!
# Finite free comodules

Let `C` be a finite projective coalgebra over `R`. The free `C`-comodule on a finite `R`-module `K`
is finite over `R`, so it is an object `TauCeti.FGComoduleCat.free R C K` of the category of finite
comodules. Every finite comodule is a quotient of the free comodule on some `R^n`. A surjection onto
the free comodule on a projective module `K` splits.

## Main definitions

* `TauCeti.FGComoduleCat.free`: the free comodule on a finite module, as a finite comodule.
* `TauCeti.FGComoduleCat.freeCongr`: linearly equivalent modules have isomorphic free comodules.
* `TauCeti.FGComoduleCat.externalTensorFreeIso`: the external tensor product of free comodules is
  free.
* `TauCeti.FGComoduleCat.baseChangeFreeIso`: the scalar extension of a free comodule is free.

## Main results

* `TauCeti.FGComoduleCat.exists_free_surjective`: every finite comodule is a quotient of a free one.
* `TauCeti.FGComoduleCat.exists_comp_eq_of_free`: the lifting property of free comodules on
  projective modules, and `TauCeti.FGComoduleCat.nonempty_retract_free_of_surjective`, the splitting
  of surjections onto them.

## References

* M. Sweedler, *Hopf Algebras*, Chapter 2.
-/

public noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.FGComoduleCat

universe u v w

attribute [local instance] Comodule.free Comodule.externalTensor

section CommSemiring

variable (R : Type u) [CommSemiring R] (C : Type v) [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [Module.Finite R C] [Module.Projective R C]
  (K : Type w) [AddCommMonoid K] [Module R K] [Module.Finite R K]

/-- The free comodule on a finite module `K` over a finite projective coalgebra, as a finite
comodule. Its comodule structure is `Comodule.free`. The definition is exposed, so that linear maps
between the underlying modules can be compared. -/
@[expose] def free : FGComoduleCat.{u, v, max u v w} R C :=
  of (WithConv (Module.Dual R C) ⊗[R] K)

/-- The comodule underlying `free R C K` is the free comodule `Comodule.free`. -/
theorem free_def : free R C K = of (R := R) (C := C) (WithConv (Module.Dual R C) ⊗[R] K) :=
  (rfl)

/-- The free comodule on a finite projective module is projective over `R`. -/
theorem isProjective_free [Module.Projective R K] : isProjective R C (free R C K) :=
  (isProjective_iff _).mpr <|
    inferInstanceAs (Module.Projective R (WithConv (Module.Dual R C) ⊗[R] K))

/-- Over a coalgebra which is a free `R`-module, the free comodule on a free module is a free
`R`-module. -/
instance moduleFree_free [Module.Free R C] [Module.Free R K] : Module.Free R (free R C K) :=
  have : Module.Free R (WithConv (Module.Dual R C)) :=
    .of_equiv (WithConv.linearEquiv R (Module.Dual R C)).symm
  inferInstanceAs (Module.Free R (WithConv (Module.Dual R C) ⊗[R] K))

variable {K} in
/-- Linearly equivalent modules have isomorphic free comodules. -/
def freeCongr {K' : Type w} [AddCommMonoid K'] [Module R K'] [Module.Finite R K']
    (e : K ≃ₗ[R] K') : free R C K ≅ free R C K' :=
  (ComoduleCat.isFG (R := R) (C := C)).isoMk (ComoduleCat.freeIsoOfLinearEquiv R C e)

variable {K} in
/-- The isomorphism `freeCongr R C e` is `id ⊗ e` on the underlying modules. -/
@[simp]
theorem freeCongr_hom_toLinearMap {K' : Type w} [AddCommMonoid K'] [Module R K']
    [Module.Finite R K'] (e : K ≃ₗ[R] K') :
    (freeCongr R C e).hom.hom.toLinearMap = e.toLinearMap.lTensor _ :=
  -- By definition, the morphism of `freeCongr R C e` is that of `ComoduleCat.freeIsoOfLinearEquiv`.
  (congrArg Comodule.Hom.toLinearMap (ComoduleCat.freeIsoOfLinearEquiv_hom R C e)).trans
    (Comodule.Hom.freeMap_toLinearMap _)

variable {R C}

/-- Every finite comodule over a finite projective coalgebra is a quotient of the free comodule on
some `R^n`. -/
theorem exists_free_surjective (V : FGComoduleCat.{u, v, max u v} R C) :
    ∃ (n : ℕ) (p : free R C (Fin n → R) ⟶ V), Function.Surjective p := by
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin' R V
  refine ⟨n, ofHom (Comodule.Hom.freeLift g), fun v ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hg v
  exact ⟨1 ⊗ₜ x, Comodule.Hom.freeLift_one_tmul g x⟩

/-- **Free comodules on projective modules are projective.** A morphism from the free comodule on a
projective module lifts along every surjective morphism. -/
theorem exists_comp_eq_of_free [Module.Projective R K] {V W : FGComoduleCat.{u, v, max u v w} R C}
    (f : free R C K ⟶ V) (p : W ⟶ V) (hp : Function.Surjective p) :
    ∃ g : free R C K ⟶ W, g ≫ p = f := by
  -- By definition, `free R C K` is the module `WithConv (Module.Dual R C) ⊗[R] K` with the
  -- comodule structure `Comodule.free`.
  let f' : Comodule.Hom R C (WithConv (Module.Dual R C) ⊗[R] K) V := f.hom
  obtain ⟨g, hg⟩ := Module.projective_lifting_property p.hom.toLinearMap
    (Comodule.Hom.freeEquiv f') hp
  exact ⟨ofHom (Comodule.Hom.freeLift g), ObjectProperty.hom_ext _ <|
    (Comodule.Hom.comp_freeLift p.hom g).trans <| (congrArg _ hg).trans <|
      (Comodule.Hom.freeEquiv_symm_apply _).symm.trans (Comodule.Hom.freeEquiv.symm_apply_apply f')⟩

variable {K} in
/-- A surjection onto the free comodule on a projective module splits. -/
theorem nonempty_retract_free_of_surjective [Module.Projective R K]
    {W : FGComoduleCat.{u, v, max u v w} R C} (p : W ⟶ free R C K) (hp : Function.Surjective p) :
    Nonempty (Retract (free R C K) W) := by
  obtain ⟨g, hg⟩ := exists_comp_eq_of_free K (𝟙 _) p hp
  exact ⟨⟨g, p, hg⟩⟩

end CommSemiring

section ExternalTensor

variable (R : Type u) [CommSemiring R]
  (B C : Type v) [AddCommMonoid B] [Module R B] [Coalgebra R B] [Module.Finite R B]
  [Module.Projective R B] [AddCommMonoid C] [Module R C] [Coalgebra R C] [Module.Finite R C]
  [Module.Projective R C]
  (K L : Type w) [AddCommMonoid K] [Module R K] [Module.Finite R K]
  [AddCommMonoid L] [Module R L] [Module.Finite R L]

/-- The external tensor product of the free comodules on `K` and `L` is the free comodule on
`K ⊗[R] L`. -/
def externalTensorFreeIso :
    externalTensor R B C (free R B K) (free R C L) ≅ free R (B ⊗[R] C) (K ⊗[R] L) :=
  isoOfLinearEquiv (Comodule.externalTensorFreeEquiv R B C K L)
    Comodule.map_externalCoact_externalTensorFreeEquiv

/-- The isomorphism `externalTensorFreeIso` is `Comodule.externalTensorFreeEquiv` on the underlying
modules. -/
@[simp]
theorem externalTensorFreeIso_hom_toLinearMap :
    (externalTensorFreeIso R B C K L).hom.hom.toLinearMap =
      (Comodule.externalTensorFreeEquiv R B C K L).toLinearMap :=
  isoOfLinearEquiv_hom_toLinearMap _ _

end ExternalTensor

section BaseChange

variable (R : Type u) [CommSemiring R] (C : Type v) [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [Module.Finite R C] [Module.Projective R C]
  (K : Type w) [AddCommMonoid K] [Module R K] [Module.Finite R K]
  (A : Type u) [CommSemiring A] [Algebra R A]

/-- The scalar extension of the free comodule on `K` is the free comodule on `A ⊗[R] K`. -/
def baseChangeFreeIso :
    (baseChange.{u, v, max u v w, u} R C A).obj (free R C K) ≅ free A (A ⊗[R] C) (A ⊗[R] K) :=
  (isoOfBijective (M := free A (A ⊗[R] C) (A ⊗[R] K))
    (N := (baseChange.{u, v, max u v w, u} R C A).obj (free R C K))
    (Comodule.freeBaseChangeHom R C K A) (Comodule.freeBaseChangeHom_bijective A)).symm

/-- The inverse of `baseChangeFreeIso` is `Comodule.freeBaseChangeHom` on the underlying modules. -/
@[simp]
theorem baseChangeFreeIso_inv_toLinearMap :
    (baseChangeFreeIso R C K A).inv.hom.toLinearMap =
      (Comodule.freeBaseChangeEquiv R C K A).symm.toLinearMap := by
  have h := isoOfBijective_hom (M := free A (A ⊗[R] C) (A ⊗[R] K))
    (N := (baseChange.{u, v, max u v w, u} R C A).obj (free R C K))
    (Comodule.freeBaseChangeHom R C K A) (Comodule.freeBaseChangeHom_bijective A)
  exact (congrArg (fun q ↦ q.hom.toLinearMap) h).trans (Comodule.freeBaseChangeHom_toLinearMap A)

end BaseChange

end TauCeti.FGComoduleCat
