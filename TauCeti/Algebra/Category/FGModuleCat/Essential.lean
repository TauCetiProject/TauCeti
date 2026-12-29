/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FGModuleCat.Injective
public import TauCeti.Algebra.Category.FGModuleCat.Projective
public import TauCeti.Algebra.Module.Injective.Envelope.ModuleCat
public import TauCeti.Algebra.Module.ProjectiveCover.ModuleCat
public import TauCeti.Algebra.Module.ProjectiveCover.Semiperfect
public import TauCeti.CategoryTheory.Projective.Opposite
import TauCeti.Algebra.Category.FGModuleCat.MatlisDuality.Basic
import TauCeti.Algebra.Module.Submodule.Finite
import TauCeti.Algebra.Subalgebra.Center.Basic
import TauCeti.Logic.Small.Opposite

/-!
# Projective covers and injective envelopes of finitely generated modules

The inclusion of finitely generated modules into all modules preserves and reflects
essential epimorphisms and essential monomorphisms. The test maps in the ambient category
may have arbitrary domains or codomains. On the epimorphism side one can restrict the
domain to a finitely generated submodule still mapping onto the target. On the
monomorphism side one can replace the codomain by the image.

This makes the module-theoretic criteria for projective covers and injective envelopes
available in finite algebra models of abelian categories. Over a semiperfect ring every
finitely generated module has a projective cover. For an Artin algebra, Matlis duality
turns the cover over the opposite algebra into an injective envelope.

See Etingof, Gelaki, Nikshych and Ostrik, *Tensor Categories*, §1.8, and Auslander,
Reiten and Smalø, *Representation Theory of Artin Algebras*, §II.3.
-/

public section

open CategoryTheory Opposite TauCeti

universe u v w

namespace FGModuleCat

variable {R : Type u} [Ring R] {X Y : FGModuleCat.{v} R}

/-- Essential epimorphisms between finitely generated modules can be tested entirely
within the category of finitely generated modules, even over a non-Noetherian ring. -/
@[simp]
theorem isEssentialEpi_hom_iff (f : X ⟶ Y) : IsEssentialEpi f.hom ↔ IsEssentialEpi f := by
  let F := (ModuleCat.isFG.{v} R).ι
  refine ⟨fun h ↦ ⟨(F.epi_map_iff_epi f).1 h.epi, fun g hg ↦ ?_⟩,
    fun h ↦ ⟨(F.epi_map_iff_epi f).2 h.epi, fun {Z} g hg ↦ ?_⟩⟩
  · exact (F.epi_map_iff_epi g).1 (h.epi_of_epi_comp g.hom (F.map_epi (g ≫ f)))
  · have : Module.Finite R Y.obj := Y.property
    have htop := (ModuleCat.epi_iff_range_eq_top _).mp hg
    obtain ⟨N, hN, hmap⟩ := Module.Finite.fg_top.exists_fg_map_eq_of_le_range htop.ge
    have : Module.Finite R N := Module.Finite.iff_fg.mpr hN
    let i := ModuleCat.ofHom N.subtype
    let p : of R N ⟶ X := ObjectProperty.homMk (i ≫ g)
    have hp : Epi (p ≫ f) := by
      apply (F.epi_map_iff_epi _).mp
      simp only [F, ObjectProperty.ι_map, ObjectProperty.FullSubcategory.comp_hom, p,
        ObjectProperty.homMk_hom, Category.assoc, ModuleCat.epi_iff_range_eq_top]
      rw [ModuleCat.hom_comp, LinearMap.range_comp]
      rw [ModuleCat.hom_ofHom, Submodule.range_subtype]
      exact hmap
    have : Epi (i ≫ g) := (F.epi_map_iff_epi p).2 (h.epi_of_epi_comp p hp)
    exact epi_of_epi i g

/-- Essential monomorphisms between finitely generated modules agree in the finite
and ambient module categories. -/
@[simp]
theorem isEssentialMono_hom_iff (f : X ⟶ Y) : IsEssentialMono f.hom ↔ IsEssentialMono f := by
  let F := (ModuleCat.isFG.{v} R).ι
  refine ⟨fun h ↦ ⟨(F.mono_map_iff_mono f).1 h.mono, fun g hg ↦ ?_⟩,
    fun h ↦ ⟨(F.mono_map_iff_mono f).2 h.mono, fun {Z} g hg ↦ ?_⟩⟩
  · exact (F.mono_map_iff_mono g).1 (h.mono_of_mono_comp g.hom (F.map_mono (f ≫ g)))
  · have : Module.Finite R Y.obj := Y.property
    let p : Y ⟶ of R (LinearMap.range g.hom) := ofHom g.hom.rangeRestrict
    have hp : Mono (f ≫ p) := by
      rw [mono_iff_injective]
      exact fun x y hxy ↦ (ModuleCat.mono_iff_injective _).mp hg (congrArg Subtype.val hxy)
    rw [ModuleCat.mono_iff_injective]
    exact fun x y hxy ↦ (mono_iff_injective p).mp (h.mono_of_mono_comp p hp) (Subtype.ext hxy)

/-- A finitely generated module has a projective cover in the ambient module category
exactly when it has one among finitely generated modules. The source of any ambient
cover is already finite by `TauCeti.IsProjectiveCover.finite`. -/
@[simp]
theorem hasProjectiveCover_obj_iff [Small.{v} R] (X : FGModuleCat.{v} R) :
    HasProjectiveCover X.obj ↔ HasProjectiveCover X := by
  rw [hasProjectiveCover_iff, hasProjectiveCover_iff]
  constructor
  · rintro ⟨P, p, hP, hp⟩
    have : Module.Finite R X.obj := X.property
    have hfin := (isProjectiveCover_iff_projective_and_isEssentialEpi.2 ⟨hP, hp⟩).finite
    let Q : FGModuleCat.{v} R := ⟨P, hfin⟩
    let q : Q ⟶ X := ObjectProperty.homMk p
    exact ⟨Q, q, (projective_obj_iff Q).1 hP, (isEssentialEpi_hom_iff q).1 hp⟩
  · rintro ⟨P, p, hP, hp⟩
    exact ⟨P.obj, p.hom, (projective_obj_iff P).2 hP, (isEssentialEpi_hom_iff p).2 hp⟩

/-- Finitely generated modules over a semiperfect ring have projective covers in
`FGModuleCat`. This includes all finite-dimensional algebras over a field. -/
theorem hasProjectiveCover [Small.{v} R] [IsSemiperfectRing R] (X : FGModuleCat.{v} R) :
    HasProjectiveCover X := by
  rw [← hasProjectiveCover_obj_iff, hasProjectiveCover_iff_exists_isProjectiveCover]
  obtain ⟨P, _, _, p, hp⟩ := exists_isProjectiveCover_of_isSemiperfectRing (R := R) X
  exact hp.exists_isProjectiveCover_comp_subtype (Finsupp.linearCombination_id_surjective R X)

/-- Finitely generated modules over an Artin algebra admit injective envelopes within
the category of finitely generated modules. -/
theorem exists_injective_and_isEssentialMono (k : Type w) [CommRing k] [IsArtinianRing k]
    [Algebra k R] [Module.Finite k R] [Small.{v} R] (X : FGModuleCat.{v} R) :
    ∃ (I : FGModuleCat.{v} R) (i : X ⟶ I), Injective I ∧ IsEssentialMono i := by
  -- The center is small in the module universe even when the given base is larger.
  have : Module.Finite k (Subalgebra.center k R) :=
    Module.Finite.of_injective (Subalgebra.center k R).val.toLinearMap Subtype.val_injective
  have := IsArtinianRing.of_finite k (Subalgebra.center k R)
  have : Module.Finite (Subalgebra.center k R) R := Subalgebra.finite_centerAlgebra_of_finite
  obtain ⟨E, _, _, f, hf, -⟩ :=
    exists_isInjectiveEnvelope_quotient_jacobson.{u, v} (Subalgebra.center k R)
  let D := hf.fgModuleCatMatlisDuality (A := R)
  have := IsArtinianRing.of_finite k Rᵐᵒᵖ
  exact (hasProjectiveCover_op_iff X).mp <| (D.functor.hasProjectiveCover_obj_iff (op X)).mp
    (hasProjectiveCover (D.functor.obj (op X)))

end FGModuleCat

namespace CategoryTheory.Equivalence

open FGModuleCat

variable {C : Type*} [Category* C] {R : Type u} [Ring R] [Small.{v} R]
  (e : C ≌ FGModuleCat.{v} R) {X P I : C}

/-- A finite module model detects projective covers by the underlying linear map,
including projectivity of its domain. -/
@[simp]
theorem isProjectiveCover_map_iff (p : P ⟶ X) :
    IsProjectiveCover (e.functor.map p).hom.hom ↔ Projective P ∧ IsEssentialEpi p := by
  simp only [isProjectiveCover_iff_projective_and_isEssentialEpi, projective_obj_iff,
    e.map_projective_iff, isEssentialEpi_hom_iff, e.functor.isEssentialEpi_map_iff]

/-- In a finite module model a morphism is a projective cover precisely when its
image is isomorphic over the target to a given cover in the ambient module category. -/
theorem projective_and_isEssentialEpi_iff_exists_iso (p : P ⟶ X)
    {Q : ModuleCat.{v} R} {q : Q ⟶ (e.functor.obj X).obj} (hq : IsProjectiveCover q.hom) :
    Projective P ∧ IsEssentialEpi p ↔
      ∃ a : (e.functor.obj P).obj ≅ Q, a.hom ≫ q = (e.functor.map p).hom := by
  rw [← e.isProjectiveCover_map_iff, isProjectiveCover_iff_projective_and_isEssentialEpi]
  have := hq.projective_obj
  constructor
  · rintro ⟨hP, hp⟩
    exact hp.exists_iso hq.isEssentialEpi
  · rintro ⟨a, ha⟩
    rw [← ha]
    exact ⟨Projective.of_iso a.symm inferInstance,
      (isEssentialEpi_of_isIso _).comp hq.isEssentialEpi⟩

variable [IsNoetherianRing R]

/-- Over a left Noetherian ring a finite module model detects injective envelopes by
the underlying linear map, including injectivity of its codomain. -/
@[simp]
theorem isInjectiveEnvelope_map_iff (i : X ⟶ I) :
    IsInjectiveEnvelope (e.functor.map i).hom.hom ↔ Injective I ∧ IsEssentialMono i := by
  simp only [isInjectiveEnvelope_iff_injective_and_isEssentialMono, injective_obj_iff,
    e.map_injective_iff, isEssentialMono_hom_iff, e.functor.isEssentialMono_map_iff]

/-- A morphism in a category modelled by finite modules is an injective envelope
precisely when its image agrees under the source with a chosen ambient envelope.
In particular the comparison does not require a finiteness assumption on that envelope. -/
theorem injective_and_isEssentialMono_iff_exists_iso (i : X ⟶ I)
    {J : ModuleCat.{v} R} {j : (e.functor.obj X).obj ⟶ J} (hj : IsInjectiveEnvelope j.hom) :
    Injective I ∧ IsEssentialMono i ↔
      ∃ a : (e.functor.obj I).obj ≅ J, (e.functor.map i).hom ≫ a.hom = j := by
  rw [← e.isInjectiveEnvelope_map_iff, isInjectiveEnvelope_iff_injective_and_isEssentialMono]
  have := hj.injective_obj
  constructor
  · rintro ⟨hI, hi⟩
    exact hi.exists_iso hj.isEssentialMono
  · rintro ⟨a, ha⟩
    exact ⟨Injective.of_iso a.symm inferInstance,
      (isEssentialMono_comp_isIso_iff _ a.hom).mp (ha.symm ▸ hj.isEssentialMono)⟩

end CategoryTheory.Equivalence
