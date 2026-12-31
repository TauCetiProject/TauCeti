/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Ring.Shrink
public import Mathlib.CategoryTheory.ObjectProperty.Retract
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Categorical and module projectivity

A module that is projective as an object of `ModuleCat` and receives a surjection from a
projective module is a projective module. No smallness assumption on the ring is needed: the
splitting of the surjection is produced by the lifting property of the object itself. Likewise a
retract in `ModuleCat` of a finitely generated or projective module is finitely generated or
projective, without smallness assumptions. A module linearly equivalent to the ring is projective
as an object of `ModuleCat`.

## Main definitions

* `TauCeti.finiteProjectiveModules`: the class of finitely generated projective modules, as an
  object property of `ModuleCat R`.

## Main results

* `LinearMap.moduleProjective_of_projective_of_surjective`: categorical projectivity of a module
  that is the image of a projective module gives `Module.Projective`.
* `CategoryTheory.Retract.moduleFinite`, `CategoryTheory.Retract.moduleProjective`: a retract of a
  finitely generated, respectively projective, module is finitely generated, respectively
  projective. An instance states both for the class `TauCeti.finiteProjectiveModules`.
* `ModuleCat.projective_of_linearEquiv`: a module linearly equivalent to the ring is projective.
* `ModuleCat.exists_retract_coproduct_shrink`: every projective module in `ModuleCat.{v} R`
  (when `R` is `v`-small) is a retract of a coproduct of copies of `Shrink.{v} R`.
-/

public section

open CategoryTheory

universe u v

variable {R : Type u} [Ring R]

/-- A module `M` that is projective as an object of `ModuleCat` and receives a surjection from a
projective module is projective: the identity of `M` lifts through the surjection, which
splits it. -/
theorem LinearMap.moduleProjective_of_projective_of_surjective {P M : Type v}
    [AddCommGroup P] [Module R P] [Module.Projective R P] [AddCommGroup M] [Module R M]
    [Projective (ModuleCat.of R M)] {f : P →ₗ[R] M} (hf : Function.Surjective f) :
    Module.Projective R M := by
  have : Epi (ModuleCat.ofHom f) := (ModuleCat.epi_iff_surjective _).mpr hf
  let s := Projective.factorThru (𝟙 (ModuleCat.of R M)) (ModuleCat.ofHom f)
  have hs : s ≫ ModuleCat.ofHom f = 𝟙 (ModuleCat.of R M) := Projective.factorThru_comp _ _
  exact Module.Projective.of_split s.hom f
    (by ext x; simpa using ConcreteCategory.congr_hom hs x)

namespace CategoryTheory.Retract

/-- A retract of a finitely generated module is finitely generated. -/
theorem moduleFinite {M N : ModuleCat.{v} R} (h : Retract M N) [Module.Finite R N] :
    Module.Finite R M :=
  .of_surjective h.r.hom ((ModuleCat.epi_iff_surjective _).1 inferInstance)

/-- A retract of a projective module is projective. -/
theorem moduleProjective {M N : ModuleCat.{v} R} (h : Retract M N) [Module.Projective R N] :
    Module.Projective R M :=
  .of_split h.i.hom h.r.hom (by rw [← ModuleCat.hom_comp, h.retract, ModuleCat.hom_id])

end CategoryTheory.Retract

namespace TauCeti

variable (R) in
/-- The object property of being a finitely generated projective module. -/
def finiteProjectiveModules : ObjectProperty (ModuleCat.{u} R) :=
  fun M => Module.Finite R M ∧ Module.Projective R M

@[simp] theorem finiteProjectiveModules_iff {M : ModuleCat.{u} R} :
    finiteProjectiveModules R M ↔ Module.Finite R M ∧ Module.Projective R M := Iff.rfl

variable (R) in
/-- A direct summand of a finitely generated projective module is finitely generated and
projective. In particular the finitely generated projective modules are closed under
isomorphisms. -/
instance : (finiteProjectiveModules R).IsStableUnderRetracts where
  of_retract {M N} h hN := by
    obtain ⟨_, _⟩ := finiteProjectiveModules_iff.mp hN
    exact finiteProjectiveModules_iff.mpr ⟨h.moduleFinite, h.moduleProjective⟩

end TauCeti

/-- A module linearly equivalent to its ring of scalars is projective as an object of `ModuleCat`:
the preimage of `1` is a basis. -/
theorem ModuleCat.projective_of_linearEquiv {M : ModuleCat.{u} R} (e : M ≃ₗ[R] R) :
    Projective M :=
  ModuleCat.projective_of_free ((Module.Basis.singleton Unit R).map e.symm)

/-- Every projective module `P` in `ModuleCat.{v} R` (with `[Small.{v} R]`) is a retract of a
coproduct of copies of the regular module `Shrink.{v} R`. -/
theorem ModuleCat.exists_retract_coproduct_shrink [Small.{v} R]
    (P : ModuleCat.{v} R) [Projective P] :
    ∃ (c : Limits.Cofan (fun _ : P ↦ ModuleCat.of R (Shrink.{v} R))),
      Nonempty (Limits.IsColimit c) ∧ Nonempty (Retract P c.pt) := by
  classical
  let X : P → ModuleCat.{v} R := fun _ ↦ ModuleCat.of R (Shrink.{v} R)
  let c : Limits.Cofan X := ModuleCat.coproductCocone X
  have hc : Limits.IsColimit c := ModuleCat.coproductCoconeIsColimit X
  let e := Shrink.linearEquiv.{v} R R
  let φ (p : P) : X p ⟶ P := ModuleCat.ofHom
    { toFun x := e x • p
      map_add' x y := by rw [map_add, add_smul]
      map_smul' r x := by rw [map_smul, smul_assoc, RingHom.id_apply] }
  let π : c.pt ⟶ P := Limits.Cofan.IsColimit.desc hc φ
  have hπ : Epi π := by
    refine (ModuleCat.epi_iff_surjective π).mpr fun p ↦ ⟨c.inj p (e.symm 1), ?_⟩
    have hfac : π (c.inj p (e.symm 1)) = φ p (e.symm 1) :=
      ConcreteCategory.congr_hom (Limits.Cofan.IsColimit.fac hc φ p) (e.symm 1)
    rw [hfac]
    simp [φ]
  exact ⟨c, ⟨hc⟩, ⟨⟨Projective.factorThru (𝟙 P) π, π, Projective.factorThru_comp _ _⟩⟩⟩
