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

* `TauCeti.FiniteProjectiveModules.isInflation_iff`: the inflations of `P(R)`.
* `Submodule.projective_quotient_iff_isClosed_saturation`: over a Prüfer domain, the quotient of a
  finitely generated module by a submodule is projective exactly when the submodule is saturated.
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

variable (R : Type u) [Ring R]

/-- A morphism of finitely generated projective modules is an inflation exactly when it is injective
with projective cokernel. -/
theorem isInflation_iff {X Y : (finiteProjectiveModules R).FullSubcategory} (i : X ⟶ Y) :
    (finiteProjectiveModulesExactStructure R).IsInflation i ↔
      Function.Injective i.hom.hom ∧ Module.Projective R (Y.obj ⧸ LinearMap.range i.hom.hom) := by
  constructor
  · intro hi
    obtain ⟨Z, p, hp, h⟩ := (ConflationClass.isInflation_iff _ i).1 hi
    have h' := (finiteProjectiveModulesExactStructure_conflation_iff R _).1 h
    have : Module.Projective R (Y.obj ⧸ LinearMap.ker p.hom.hom) :=
      .of_equiv (p.hom.hom.quotKerEquivOfSurjective h'.moduleCat_surjective_g).symm
    exact ⟨h'.moduleCat_injective_f, h'.exact.moduleCat_range_eq_ker ▸ this⟩
  · rintro ⟨hi, hp⟩
    let p : Y ⟶ of R (Y.obj ⧸ LinearMap.range i.hom.hom) :=
      ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.range i.hom.hom).mkQ)
    have hip : i ≫ p = 0 := by
      ext x
      simp [p]
    refine ConflationClass.isInflation_f _ (S := ShortComplex.mk i p hip)
      ((finiteProjectiveModulesExactStructure_conflation_iff R _).2 ?_)
    exact ModuleCat.shortComplex_shortExact _ i.hom.hom.exact_map_mkQ_range hi
      (Submodule.mkQ_surjective _)

/-- The inclusion of the finitely generated projective modules in all modules preserves
monomorphisms. -/
instance : (finiteProjectiveModules R).ι.PreservesMonomorphisms where
  preserves f _ := (ModuleCat.mono_iff_injective _).2 (injective_hom_of_mono f)

variable {R}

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
        exact submoduleEmbedding_mk i hi ▸ ((isInflation_iff R i).1 hi).2⟩)
      fun _ _ ↦ (submoduleEmbedding P).le_iff_le)
    fun ⟨N, hN⟩ ↦ by
      -- A section of `P ⟶ P ⧸ N` gives a retraction of `P` onto `N`.
      obtain ⟨s, hs⟩ := Module.projective_lifting_property N.mkQ .id N.mkQ_surjective
      let r : P.obj →ₗ[R] N := (.id - s ∘ₗ N.mkQ).codRestrict N fun x ↦
        N.ker_mkQ.le <| LinearMap.mem_ker.2 <| by
          simpa [sub_eq_zero] using (LinearMap.congr_fun hs (N.mkQ x)).symm
      have hr : r ∘ₗ N.subtype = .id := by
        ext x
        simp [r, (Submodule.Quotient.mk_eq_zero N).2 x.property]
      have : Module.Projective R N := .of_split _ _ hr
      have : Module.Finite R N :=
        .of_surjective r (LinearMap.surjective_of_comp_eq_id _ _ hr)
      let i : of R N ⟶ P := ObjectProperty.homMk (ModuleCat.ofHom N.subtype)
      have hi : LinearMap.range i.hom.hom = N := N.range_subtype
      exact ⟨.mk i ((isInflation_iff R i).2 ⟨N.injective_subtype, hi.symm ▸ hN⟩),
        Subtype.ext ((submoduleEmbedding_mk i _).trans hi)⟩

/-- The submodule attached to the admissible subobject represented by an inflation is the range of
the inflation. -/
@[simp]
theorem coe_admissibleSubobjectOrderIso_mk {P X : (finiteProjectiveModules R).FullSubcategory}
    (i : X ⟶ P) (hi : (finiteProjectiveModulesExactStructure R).IsInflation i) :
    (admissibleSubobjectOrderIso P (.mk i hi) : Submodule R P.obj) = LinearMap.range i.hom.hom :=
  submoduleEmbedding_mk i hi

end Ring

section PruferDomain

variable {R : Type u} [CommRing R] [IsDomain R] [IsPruferDomain R]

/-- Over a Prüfer domain, the quotient of a finitely generated module by a submodule `N` is
projective exactly when `N` is saturated, that is, `x ∈ N` if `r • x ∈ N` for some `r ≠ 0`. -/
theorem _root_.Submodule.projective_quotient_iff_isClosed_saturation {M : Type*} [AddCommGroup M]
    [Module R M] [Module.Finite R M] {N : Submodule R M} :
    Module.Projective R (M ⧸ N) ↔ (Submodule.saturation R⁰).IsClosed N := by
  rw [Submodule.isClosed_saturation_nonZeroDivisors_iff]
  exact ⟨fun _ ↦ inferInstance, fun _ ↦ inferInstance⟩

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
      fun _ ↦ Submodule.projective_quotient_iff_isClosed_saturation).trans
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

/-- The submodule of `P` given by the admissible subobject that corresponds to a subspace `W` of
`K ⊗ P` is the intersection `W ∩ P`. -/
@[simp]
theorem coe_admissibleSubobjectOrderIso_symm_apply (W : Submodule K V) :
    (admissibleSubobjectOrderIso P ((admissibleSubobjectOrderIsoSubmodule K f).symm W) :
      Submodule R P.obj) = (W.restrictScalars R).comap f := by
  simp only [admissibleSubobjectOrderIsoSubmodule, OrderIso.symm_trans_apply,
    OrderIso.apply_symm_apply, OrderIso.symm_symm]
  exact (OrderIso.subtypeEquiv_symm_apply_coe _ _ _).trans
    (Submodule.coe_saturatedOrderIso_apply K R⁰ f W)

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
