/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
public import TauCeti.Algebra.Module.LocalizedModule.Saturation
public import TauCeti.CategoryTheory.Exact.Subobject
public import TauCeti.RingTheory.PruferDomain.Projective
import TauCeti.Algebra.Category.ModuleCat.Subobject
import TauCeti.CategoryTheory.Subobject.FullSubcategory
import TauCeti.Order.Hom.Set

/-!
# Admissible subobjects of finitely generated projective modules

Let `P` be a finitely generated projective module over a ring `R`. In the exact category `P(R)` of
such modules, a morphism is an inflation exactly when it is injective with projective cokernel. So
the admissible subobjects of `P` are the submodules `N` with projective quotient `P ⧸ N`, that is,
the direct summands of `P`.

Let `R` be a Prüfer domain, for instance a Dedekind domain, with fraction field `K`. A finitely
generated module over `R` is projective exactly when it is torsion-free. So `N` is admissible
exactly when it is saturated in `P`, and localization identifies the admissible subobjects of `P`
with the subspaces of `V = K ⊗ P`. The inverse sends a subspace `W` to `W ∩ P`.

## Main definitions

* `TauCeti.FiniteProjectiveModules.admissibleSubobjectOrderIso P`: the admissible subobjects of `P`
  are its submodules with projective quotient.
* `TauCeti.FiniteProjectiveModules.admissibleSubobjectOrderIsoSubmodule K f`: over a Prüfer domain,
  they are the subspaces of `V`, for a localization `f : P → V` at the nonzero elements.

## Main results

* `TauCeti.FiniteProjectiveModules.admissibleSubobjectOrderIso_symm_apply`: the admissible subobject
  of a submodule with projective quotient is represented by the inclusion `ofSubmoduleι`.
* `TauCeti.FiniteProjectiveModules.finiteProjectiveModules_quotient_submoduleOf`: over a Prüfer
  domain, `N₁ ⧸ (N₀ ∩ N₁)` is finitely generated projective if `P ⧸ N₀` and `P ⧸ N₁` are
  torsion-free.
* `TauCeti.FiniteProjectiveModules.admissibleSubobjectOrderIsoSubmodule_mk`: over a Prüfer domain,
  an admissible subobject corresponds to the subspace which it spans.
* `TauCeti.FiniteProjectiveModules.admissibleSubobjectOrderIsoSubmodule_symm_apply`: the admissible
  subobject that corresponds to a subspace `W` is represented by the inclusion of `W ∩ P`.
* `TauCeti.FiniteProjectiveModules.admissibleSubobjectOrderIsoSubmodule_mk_comp`: naturality of
  the identification with subspaces for inflations, in particular for isomorphisms.

## References

* Daniel Quillen, *Finite generation of the groups `K_i` of rings of algebraic integers*, in
  *Algebraic K-theory I*, Lecture Notes in Mathematics **341** (1973), 179--198, §1.
* Bruno Kahn, *Around Quillen's theorem A*, <https://arxiv.org/abs/1108.2441>, §4.2.
-/

public section

noncomputable section

open CategoryTheory Module TauCeti.ExactStructure
open scoped nonZeroDivisors

universe u

namespace TauCeti.FiniteProjectiveModules

section Ring

variable {R : Type u} [Ring R]

/-- The submodule of `P` attached to an admissible subobject, as an order embedding: the range of
the inclusion. -/
private def submoduleEmbedding (P : (finiteProjectiveModules R).FullSubcategory) :
    (finiteProjectiveModulesExactStructure R).AdmissibleSubobject P ↪o Submodule R P.obj :=
  (OrderEmbedding.subtype _).trans <|
    ((finiteProjectiveModules R).subobjectOrderEmbedding P).trans
      (ModuleCat.subobjectModule P.obj).toOrderEmbedding

private theorem submoduleEmbedding_mk {P X : (finiteProjectiveModules R).FullSubcategory}
    (i : X ⟶ P) (hi : (finiteProjectiveModulesExactStructure R).IsInflation i) :
    submoduleEmbedding P (.mk i hi) = LinearMap.range i.hom.hom := by
  have := hi.mono
  simp [submoduleEmbedding, ModuleCat.subobjectModule_mk]

/-- A submodule `N` of `P` with projective quotient `P ⧸ N`, as a finitely generated projective
module: it is a direct summand of `P`. -/
abbrev ofSubmodule {P : (finiteProjectiveModules R).FullSubcategory} (N : Submodule R P.obj)
    (hN : Module.Projective R (P.obj ⧸ N)) : (finiteProjectiveModules R).FullSubcategory :=
  ⟨.of R N, by
    obtain ⟨N', hN'⟩ := N.isComplemented_of_projective_quotient
    exact finiteProjectiveModules_iff.2 ⟨.of_isCompl hN', .of_isCompl hN'⟩⟩

/-- The inclusion in `P` of a submodule with projective quotient, as a morphism of finitely
generated projective modules. -/
abbrev ofSubmoduleι {P : (finiteProjectiveModules R).FullSubcategory} (N : Submodule R P.obj)
    (hN : Module.Projective R (P.obj ⧸ N)) : ofSubmodule N hN ⟶ P :=
  ObjectProperty.homMk (ModuleCat.ofHom N.subtype)

/-- The inclusion in `P` of a submodule with projective quotient is an inflation. -/
theorem isInflation_ofSubmoduleι {P : (finiteProjectiveModules R).FullSubcategory}
    (N : Submodule R P.obj) (hN : Module.Projective R (P.obj ⧸ N)) :
    (finiteProjectiveModulesExactStructure R).IsInflation (ofSubmoduleι N hN) :=
  (finiteProjectiveModulesExactStructure_isInflation_iff R _).2
    ⟨N.injective_subtype, N.range_subtype.symm ▸ hN⟩

/-- **The admissible subobjects of a finitely generated projective module `P`** are the submodules
`N` of `P` with projective quotient `P ⧸ N`, that is, the direct summands of `P`. An admissible
subobject goes to the range of its inclusion. -/
def admissibleSubobjectOrderIso (P : (finiteProjectiveModules R).FullSubcategory) :
    (finiteProjectiveModulesExactStructure R).AdmissibleSubobject P ≃o
      {N : Submodule R P.obj // Module.Projective R (P.obj ⧸ N)} :=
  OrderIso.ofSurjective
    (OrderEmbedding.ofMapLEIff
      (fun S ↦ ⟨submoduleEmbedding P S, by
        obtain ⟨X, i, hi, rfl⟩ := S.exists_eq_mk
        exact submoduleEmbedding_mk i hi ▸
          ((finiteProjectiveModulesExactStructure_isInflation_iff R i).1 hi).2⟩)
      fun _ _ ↦ (submoduleEmbedding P).le_iff_le)
    fun ⟨N, hN⟩ ↦ ⟨.mk (ofSubmoduleι N hN) (isInflation_ofSubmoduleι N hN),
      Subtype.ext ((submoduleEmbedding_mk _ _).trans N.range_subtype)⟩

/-- The submodule attached to the admissible subobject represented by an inflation is the range of
the inflation. -/
@[simp]
theorem coe_admissibleSubobjectOrderIso_mk {P X : (finiteProjectiveModules R).FullSubcategory}
    (i : X ⟶ P) (hi : (finiteProjectiveModulesExactStructure R).IsInflation i) :
    (admissibleSubobjectOrderIso P (.mk i hi) : Submodule R P.obj) = LinearMap.range i.hom.hom :=
  submoduleEmbedding_mk i hi

/-- The admissible subobject attached to a submodule with projective quotient is represented by the
inclusion of the submodule. -/
@[simp]
theorem admissibleSubobjectOrderIso_symm_apply {P : (finiteProjectiveModules R).FullSubcategory}
    (N : {N : Submodule R P.obj // Module.Projective R (P.obj ⧸ N)}) :
    (admissibleSubobjectOrderIso P).symm N =
      .mk (ofSubmoduleι N.val N.property) (isInflation_ofSubmoduleι N.val N.property) := by
  rw [OrderIso.symm_apply_eq]
  ext1
  simp

end Ring

section PruferDomain

variable {R : Type u} [CommRing R] [IsDomain R] [IsPruferDomain R]

/-- If the quotients of `P` by the submodules `N₀` and `N₁` are torsion-free, then the quotient of
`N₁` by its intersection with `N₀` is finitely generated and projective. -/
theorem finiteProjectiveModules_quotient_submoduleOf
    {P : (finiteProjectiveModules R).FullSubcategory} (N₀ N₁ : Submodule R P.obj)
    [Module.IsTorsionFree R (P.obj ⧸ N₀)] [Module.IsTorsionFree R (P.obj ⧸ N₁)] :
    finiteProjectiveModules R (.of R (N₁ ⧸ N₀.submoduleOf N₁)) := by
  obtain ⟨N, hN⟩ := N₁.isComplemented_of_projective_quotient
  have := Module.Finite.of_isCompl hN
  have : Module.IsTorsionFree R (N₁ ⧸ N₀.submoduleOf N₁) := by
    rw [Submodule.submoduleOf]
    exact Submodule.isTorsionFree_quotient_comap _ _
  exact finiteProjectiveModules_iff.2 ⟨inferInstanceAs (Module.Finite R (N₁ ⧸ _)),
    inferInstanceAs (Module.Projective R (N₁ ⧸ _))⟩

variable (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

section

variable {P : (finiteProjectiveModules R).FullSubcategory} {V : Type*} [AddCommGroup V]
  [Module R V] [Module K V] [IsScalarTower R K V] (f : P.obj →ₗ[R] V) [IsLocalizedModule R⁰ f]

/-- **Admissible subobjects of `P` are subspaces of `K ⊗ P`.** Let `R` be a Prüfer domain with
fraction field `K`, for instance a Dedekind domain, and let `f : P → V` be the localization of a
finitely generated projective module `P` at the nonzero elements, so that `V` is a model of `K ⊗ P`.
An admissible subobject of `P` goes to the subspace which it spans in `V`, and a subspace `W`
goes to `W ∩ P`. -/
def admissibleSubobjectOrderIsoSubmodule :
    (finiteProjectiveModulesExactStructure R).AdmissibleSubobject P ≃o Submodule K V :=
  (admissibleSubobjectOrderIso P).trans <|
    ((OrderIso.refl (Submodule R P.obj)).subtypeEquiv
      (p := fun N ↦ Module.Projective R (P.obj ⧸ N)) (q := (Submodule.saturation R⁰).IsClosed)
      fun _ ↦ Submodule.projective_quotient_iff_isClosed_saturation_nonZeroDivisors).trans
      (Submodule.saturatedOrderIso K R⁰ f).symm

/-- The admissible subobject represented by an inflation goes to the localization of its range. -/
@[simp]
theorem admissibleSubobjectOrderIsoSubmodule_mk {X : (finiteProjectiveModules R).FullSubcategory}
    (i : X ⟶ P) (hi : (finiteProjectiveModulesExactStructure R).IsInflation i) :
    admissibleSubobjectOrderIsoSubmodule K f (.mk i hi) =
      (LinearMap.range i.hom.hom).localized' K R⁰ f := by
  simp only [admissibleSubobjectOrderIsoSubmodule, OrderIso.trans_apply,
    Submodule.saturatedOrderIso_symm_apply]
  exact congrArg _ ((OrderIso.subtypeEquiv_apply_coe _ _ _).trans
    (coe_admissibleSubobjectOrderIso_mk i hi))

/-- The admissible subobject that corresponds to a subspace `W` of `K ⊗ P` is represented by the
inclusion of the intersection `W ∩ P`. -/
@[simp]
theorem admissibleSubobjectOrderIsoSubmodule_symm_apply (W : Submodule K V) :
    (admissibleSubobjectOrderIsoSubmodule K f).symm W =
      .mk (ofSubmoduleι ((W.restrictScalars R).comap f) inferInstance)
        (isInflation_ofSubmoduleι _ inferInstance) := by
  rw [OrderIso.symm_apply_eq, admissibleSubobjectOrderIsoSubmodule_mk]
  exact ((congrArg _ (Submodule.range_subtype _)).trans
    ((Submodule.localized'gi K R⁰ f).l_u_eq W)).symm

end

/-- **Naturality in `P`.** Let `i : P ↣ P'` be an inflation, for instance an isomorphism, and let
`g : V → V'` be the induced linear map. The image under `i` of an admissible subobject of `P`
corresponds to the image under `g` of its subspace. -/
theorem admissibleSubobjectOrderIsoSubmodule_mk_comp
    {P P' X : (finiteProjectiveModules R).FullSubcategory} {V V' : Type*}
    [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
    [AddCommGroup V'] [Module R V'] [Module K V'] [IsScalarTower R K V']
    (f : P.obj →ₗ[R] V) [IsLocalizedModule R⁰ f] (f' : P'.obj →ₗ[R] V') [IsLocalizedModule R⁰ f']
    {l : X ⟶ P} (hl : (finiteProjectiveModulesExactStructure R).IsInflation l)
    {i : P ⟶ P'} (hi : (finiteProjectiveModulesExactStructure R).IsInflation i)
    {g : V →ₗ[K] V'} (hg : ∀ x, g (f x) = f' (i.hom.hom x)) :
    admissibleSubobjectOrderIsoSubmodule K f'
        (.mk (l ≫ i) ((finiteProjectiveModulesExactStructure R).isInflation_comp _ _ hl hi)) =
      (admissibleSubobjectOrderIsoSubmodule K f (.mk l hl)).map g := by
  rw [admissibleSubobjectOrderIsoSubmodule_mk, admissibleSubobjectOrderIsoSubmodule_mk,
    ← Submodule.localized'_map_of_commutes K R⁰ f f' i.hom.hom g hg]
  simp [LinearMap.range_comp]

end PruferDomain

end TauCeti.FiniteProjectiveModules
