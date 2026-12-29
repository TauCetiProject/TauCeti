/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Projective
public import TauCeti.CategoryTheory.Exact.Projective
public import TauCeti.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Module.Shrink
public import TauCeti.CategoryTheory.Abelian.Projective.Dimension.Basic
import Mathlib.CategoryTheory.Abelian.Refinements
import TauCeti.Algebra.Module.Submodule.Finite

/-!
# Projective objects and projective dimension of finitely generated modules

A finitely generated projective module is a projective object of `FGModuleCat R`, and conversely;
every finitely generated module is a quotient of a finite free module, so `FGModuleCat R` has
enough projectives. An equivalence between categories of finitely generated modules carries the
regular module to a projective module. Over a left noetherian ring, the projective dimension of a
finitely generated module in `FGModuleCat R` is at most its projective dimension among all modules.
Over a division ring, every finite-dimensional module is free and hence projective; consequently,
every short exact sequence of finite-dimensional modules splits, and the canonical exact structure
is the split one.

## Main results

* `FGModuleCat.projective`: every finite-dimensional module over a division ring is projective.
* `FGModuleCat.projective_of_moduleProjective`: every finitely generated projective module is a
  projective object.
* `FGModuleCat.projective_biprod`: finite projective modules are closed under biproducts.
* `FGModuleCat.projective_tensorObj`: finite projective modules are closed under tensor products.
* `FGModuleCat.projective_of_free`: every finite free module is projective.
* `FGModuleCat.enoughProjectives`: every finitely generated module is a quotient of a finite free
  module.
* `FGModuleCat.projective_obj_iff`: a finitely generated module is projective in `ModuleCat R`
  exactly when it is projective in `FGModuleCat R`.
* `FGModuleCat.moduleProjective_of_projective`: a projective object of `FGModuleCat R` is a
  projective `R`-module, provided `R` is small relative to the universe of the modules.
* `FGModuleCat.moduleProjective_isProjective_obj`: the same, as an instance on the full
  subcategory of projective objects.
* `CategoryTheory.Equivalence.moduleProjective_functor_obj_regular`: an equivalence between the
  categories of finitely generated modules carries the regular module to a projective module.
* `FGModuleCat.hasProjectiveDimensionLE_of_forget₂`: over a left noetherian ring, a finitely
  generated module of projective dimension at most `n` among all modules has projective dimension
  at most `n` in `FGModuleCat R`.
* `FGModuleCat.nonempty_splitting_of_shortExact`: every short exact sequence of finite-dimensional
  modules over a division ring splits.
* `FGModuleCat.abelian_eq_split`: consequently, the canonical exact structure on
  finite-dimensional modules over a division ring is the split one.
-/

public section

namespace FGModuleCat

open CategoryTheory CategoryTheory.Limits TauCeti

universe u v

variable (R : Type u) [Ring R]

attribute [local instance] HasBinaryBiproducts.of_hasBinaryCoproducts

/-- A biproduct of finitely generated projective modules is projective. -/
theorem projective_biprod
    (X Y : FGModuleCat.{v} R) [Module.Projective R X] [Module.Projective R Y] :
    Module.Projective R ((X ⊞ Y : FGModuleCat.{v} R) : Type v) :=
  Module.Projective.of_equiv' (FGModuleCat.isoToLinearEquiv (FGModuleCat.biprodIsoProd X Y)).symm

open MonoidalCategory in
/-- A tensor product of finitely generated projective modules is projective. -/
-- Instance search does not see through the `FGModuleCat` tensor object to its carrier, the module
-- tensor product, so Mathlib's `Module.Projective.tensorProduct` does not apply on its own.
instance projective_tensorObj {S : Type u} [CommRing S]
    (X Y : FGModuleCat.{u} S) [Module.Projective S X] [Module.Projective S Y] :
    Module.Projective S ((X ⊗ Y : FGModuleCat.{u} S) : Type u) :=
  Module.Projective.tensorProduct

/-- A finitely generated projective module is a projective object of `FGModuleCat R`. -/
theorem projective_of_moduleProjective (X : FGModuleCat.{v} R)
    [Module.Projective R X] : Projective X := by
  apply (forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)).projective_of_map_projective
  have hP : Module.Projective R X.obj := inferInstanceAs (Module.Projective R X)
  exact @ModuleCat.projective_of_categoryTheory_projective R _ X.obj hP

/-- Every finite free module is a projective object. -/
theorem projective_of_free (X : FGModuleCat.{v} R) [Module.Free R X] :
    Projective X := by
  let _ : Module.Projective R X := Module.Projective.of_basis (Module.Free.chooseBasis R X)
  exact FGModuleCat.projective_of_moduleProjective R X

variable {R} in
/-- A projective object among the finitely generated modules is projective as an `R`-module. The
smallness hypothesis holds automatically when the modules live in a universe containing `R`. -/
theorem moduleProjective_of_projective [Small.{v} R]
    (X : FGModuleCat.{v} R) [Projective X] : Module.Projective R X := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R X
  let e := Shrink.linearEquiv.{v} R (Fin n → R)
  let p : FGModuleCat.of R (Shrink.{v} (Fin n → R)) ⟶ X := FGModuleCat.ofHom (f ∘ₗ e.toLinearMap)
  let _ : Epi p := ConcreteCategory.epi_of_surjective p (hf.comp e.surjective)
  let s := Projective.factorThru (𝟙 X) p
  apply Module.Projective.of_split s.hom.hom p.hom.hom
  apply LinearMap.ext
  intro x
  exact congrArg (fun g : X ⟶ X ↦ g.hom.hom x) (Projective.factorThru_comp (𝟙 X) p)

variable {R} in
/-- An object of the full subcategory of projective objects of `FGModuleCat R` is a projective
`R`-module. -/
instance moduleProjective_isProjective_obj [Small.{v} R]
    (P : (isProjective (FGModuleCat.{v} R)).FullSubcategory) : Module.Projective R P.obj :=
  have : Projective P.obj := P.property
  moduleProjective_of_projective P.obj

variable {R} in
/-- An epimorphism onto a finitely generated module remains epic after precomposition
with a suitable map from a finitely generated module. -/
theorem exists_epi_comp (X : FGModuleCat.{v} R) {Y : ModuleCat.{v} R}
    (f : Y ⟶ X.obj) [Epi f] : ∃ (P : FGModuleCat.{v} R) (i : P.obj ⟶ Y), Epi (i ≫ f) := by
  have : Module.Finite R X.obj := X.property
  have htop := (ModuleCat.epi_iff_range_eq_top f).mp inferInstance
  obtain ⟨N, hN, hmap⟩ := Module.Finite.fg_top.exists_fg_map_eq_of_le_range htop.ge
  have : Module.Finite R N := Module.Finite.iff_fg.mpr hN
  exact ⟨of R N, ModuleCat.ofHom N.subtype, (ModuleCat.epi_iff_range_eq_top _).mpr
    ((LinearMap.range_domRestrict N f.hom).trans hmap)⟩

variable {R} in
/-- A finitely generated module is projective among all modules exactly when it is a projective
object of `FGModuleCat R`. -/
theorem projective_obj_iff (X : FGModuleCat.{v} R) :
    Projective X.obj ↔ Projective X := by
  let F := (ModuleCat.isFG.{v} R).ι
  refine ⟨F.projective_of_map_projective, fun hX ↦ ⟨fun g f _ ↦ ?_⟩⟩
  -- Refine the lift to an epimorphism onto X with finitely generated source, then split it.
  obtain ⟨Y, π, _, l, hl⟩ := surjective_up_to_refinements_of_epi f g
  obtain ⟨P, i, hi⟩ := X.exists_epi_comp π
  let p : P ⟶ X := ObjectProperty.homMk (i ≫ π)
  have : Epi p := (F.epi_map_iff_epi p).mp hi
  let s := Projective.factorThru (𝟙 X) p
  have hs : s.hom ≫ i ≫ π = 𝟙 X.obj := F.congr_map (Projective.factorThru_comp (𝟙 X) p)
  refine ⟨s.hom ≫ i ≫ l, ?_⟩
  simpa only [Category.assoc, hl, Category.id_comp] using hs =≫ g

/-- The inclusion of finitely generated modules into all modules preserves projectives. -/
instance :
    (forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)).PreservesProjectiveObjects :=
  -- By definition, `forget₂` is the full-subcategory inclusion sending `X` to `X.obj`.
  ⟨fun {X} hX ↦ (projective_obj_iff X).2 hX⟩

/-- An equivalence between the categories of finitely generated modules carries the regular module
to a projective module. -/
theorem _root_.CategoryTheory.Equivalence.moduleProjective_functor_obj_regular
    {A B : Type u} [Ring A] [Ring B] (e : FGModuleCat.{u} A ≌ FGModuleCat.{u} B) :
    Module.Projective B (e.functor.obj (FGModuleCat.of A A)) := by
  have : Projective (FGModuleCat.of A A) := FGModuleCat.projective_of_free A _
  have : Projective (e.functor.obj (FGModuleCat.of A A)) := (e.map_projective_iff _).mpr this
  exact FGModuleCat.moduleProjective_of_projective _

variable {R} in
/-- `FGModuleCat R` has enough projectives: every finitely generated module is a quotient of a
finite free module. The smallness hypothesis holds automatically when the modules live in a
universe containing `R`. -/
instance enoughProjectives [Small.{v} R] :
    EnoughProjectives (FGModuleCat.{v} R) where
  presentation X := by
    obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R X
    let e := Shrink.linearEquiv.{v} R (Fin n → R)
    let _ : Module.Free R (Shrink.{v} (Fin n → R)) := .of_equiv e.symm
    exact ⟨{
      p := FGModuleCat.of R (Shrink.{v} (Fin n → R))
      projective := FGModuleCat.projective_of_free R _
      f := FGModuleCat.ofHom (f ∘ₗ e.toLinearMap)
      epi := ConcreteCategory.epi_of_surjective _ (hf.comp e.surjective) }⟩

variable {R} in
/-- **Projective dimension of finitely generated modules**: over a left noetherian ring, a
finitely generated module whose projective dimension is at most `n` among all modules also has
projective dimension at most `n` in `FGModuleCat R`. The smallness hypothesis holds automatically
when the modules live in a universe containing `R`. -/
theorem hasProjectiveDimensionLE_of_forget₂ [Small.{v} R]
    [IsNoetherianRing R] (n : ℕ) (X : FGModuleCat.{v} R)
    (hX : HasProjectiveDimensionLE ((forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)).obj X) n) :
    HasProjectiveDimensionLE X n := by
  induction n generalizing X with
  | zero =>
    have : Projective ((forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)).obj X) :=
      projective_iff_hasProjectiveDimensionLT_one.2 hX
    have : Module.Projective R X := ModuleCat.projective_of_module_projective
      ((forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)).obj X)
    exact projective_iff_hasProjectiveDimensionLT_one.1
      (FGModuleCat.projective_of_moduleProjective R X)
  | succ n ih =>
    -- The short exact sequence `0 ⟶ K ⟶ P ⟶ X ⟶ 0` with `P` finite free, and its image among
    -- all modules. The syzygies stay finitely generated, and the `n`-th one is projective.
    let S := Projective.kernelShortComplex X
    have hS : S.ShortExact := Projective.kernelShortComplex_shortExact X
    have hS' := hS.map_of_exact (forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R))
    -- Instance search does not see the carrier of `Projective.over X` through `forget₂`.
    have hP : Projective (S.map (forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R))).X₂ :=
      @ModuleCat.projective_of_categoryTheory_projective R _
        ((forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)).obj (Projective.over X))
        (FGModuleCat.moduleProjective_of_projective (Projective.over X))
    have hK := ih S.X₁ ((hS'.hasProjectiveDimensionLT_X₃_iff n hP).1 hX)
    exact (hS.hasProjectiveDimensionLT_X₃_iff n inferInstance).2 hK

variable (k : Type u) [DivisionRing k]

/-- Every finite-dimensional vector space over a division ring is a projective object. -/
theorem projective (X : FGModuleCat.{v} k) : Projective X :=
  FGModuleCat.projective_of_free k X

/-- Every short exact sequence of finite-dimensional vector spaces over a division ring splits. -/
theorem nonempty_splitting_of_shortExact
    {S : ShortComplex (FGModuleCat.{v} k)}
    (hS : S.ShortExact) : Nonempty S.Splitting := by
  have h₃ : (ExactStructure.abelian (FGModuleCat.{v} k)).isProjective S.X₃ :=
    (ExactStructure.abelian_isProjective_iff S.X₃).mpr (FGModuleCat.projective k S.X₃)
  exact ⟨(ExactStructure.abelian (FGModuleCat.{v} k)).splittingOfProjective
    ((ExactStructure.abelian_conflation S).mpr hS) h₃⟩

/-- **On finite-dimensional vector spaces over a division ring, the canonical exact structure is
the split one**: both have the same conflations, since every short exact sequence splits. -/
theorem abelian_eq_split :
    ExactStructure.abelian (FGModuleCat.{v} k) = ExactStructure.split (FGModuleCat.{v} k) :=
  (ExactStructure.eq_split_iff _).mpr fun hS ↦
    nonempty_splitting_of_shortExact k ((ExactStructure.abelian_conflation _).mp hS)

end FGModuleCat
