/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import TauCeti.Algebra.Category.FGModuleCat.Basic
public import TauCeti.CategoryTheory.IrreducibleMorphism
public import Mathlib.RingTheory.Artinian.Defs
import TauCeti.Algebra.Category.FGModuleCat.Injective
import TauCeti.Algebra.Category.FGModuleCat.Projective
import TauCeti.Algebra.Category.ModuleCat.AuslanderReiten.Sequence
import TauCeti.CategoryTheory.AlmostSplit.Components

/-!
# Irreducible morphisms of finitely generated modules, among all modules

Let `A` be an Artin algebra. A morphism between finitely generated indecomposable `A`-modules can
be tested for irreducibility in `FGModuleCat A`, where factorizations pass through finitely
generated modules, or in `ModuleCat A`, where they pass through arbitrary modules. The two notions
agree (`FGModuleCat.isIrreducibleMorphism_hom_iff`).

A morphism irreducible among all modules is irreducible among finitely generated ones because the
inclusion is fully faithful. For the converse, let `f : X ⟶ Y` be irreducible in `FGModuleCat A`.
If `Y` is not projective, it ends an almost-split sequence of `A`-modules with finitely generated
middle term `W`, and `f` factors through `W ⟶ Y`; irreducibility in `FGModuleCat A` makes the
first factor a split monomorphism, so `f` is the restriction of the final map to a retract of the
middle term. If `X` is not injective, the dual argument applies. The remaining case, `X` injective
and `Y` projective, does not occur: an irreducible morphism is a monomorphism or an epimorphism,
and it would split.

## References

* M. Auslander, I. Reiten, S. O. Smalø, *Representation Theory of Artin Algebras*, Cambridge
  University Press (1995), Section V.5.
-/

public section

namespace FGModuleCat

open CategoryTheory TauCeti

universe u v w

/-- A morphism of finitely generated modules that is irreducible as a morphism of modules is
irreducible in `FGModuleCat A`. -/
theorem isIrreducibleMorphism_of_hom {A : Type v} [Ring A] {X Y : FGModuleCat.{w} A} {f : X ⟶ Y}
    (hf : IsIrreducibleMorphism f.hom) : IsIrreducibleMorphism f := by
  let F : FGModuleCat.{w} A ⥤ ModuleCat.{w} A := ObjectProperty.ι _
  refine isIrreducibleMorphism_iff.mpr ⟨fun _ ↦ hf.not_isSplitMono
    (inferInstance : IsSplitMono (F.map f)), fun _ ↦ hf.not_isSplitEpi
    (inferInstance : IsSplitEpi (F.map f)), fun Z g h hgh ↦ ?_⟩
  rcases hf.factors (F.map g) (F.map h) (by rw [← F.map_comp, hgh]; rfl) with hg | hh
  · exact Or.inl (IsSplitMono.mk' ⟨F.preimage (retraction (F.map g)), F.map_injective (by simp)⟩)
  · exact Or.inr ((F.isSplitEpi_iff h).mp hh)

variable (R : Type u) {A : Type v} [CommRing R] [IsArtinianRing R] [Ring A] [Algebra R A]
  [Module.Finite R A] [Small.{w} A]

include R

/-- Over an Artin algebra, a morphism of finitely generated indecomposable modules that is
irreducible in `FGModuleCat A` is irreducible as a morphism of `A`-modules. -/
theorem isIrreducibleMorphism_hom {X Y : FGModuleCat.{w} A} (hX : Indecomposable X.obj)
    (hY : Indecomposable Y.obj) {f : X ⟶ Y} (hf : IsIrreducibleMorphism f) :
    IsIrreducibleMorphism f.hom := by
  have : IsArtinianRing A := IsArtinianRing.of_finite R A
  let F : FGModuleCat.{w} A ⥤ ModuleCat.{w} A := ObjectProperty.ι _
  have hsm : ¬ IsSplitMono (F.map f) := fun _ ↦ hf.not_isSplitMono
    (IsSplitMono.mk' ⟨F.preimage (retraction (F.map f)), F.map_injective (by simp)⟩)
  have hse : ¬ IsSplitEpi (F.map f) := fun h ↦ hf.not_isSplitEpi ((F.isSplitEpi_iff f).mp h)
  by_cases hp : Projective Y.obj
  · have hi : ¬ Injective X.obj := fun hi ↦ by
      have := (projective_obj_iff Y).mp hp
      have := (injective_obj_iff X).mp hi
      rcases hf.mono_or_epi with h | h
      · exact hf.not_isSplitMono
          (IsSplitMono.mk' ⟨Injective.factorThru (𝟙 X) f, Injective.comp_factorThru _ _⟩)
      · exact hf.not_isSplitEpi
          (IsSplitEpi.mk' ⟨Projective.factorThru (𝟙 Y) f, Projective.factorThru_comp _ _⟩)
    obtain ⟨Z, W, i, p, h, hZ, -, hS⟩ :=
      ModuleCat.exists_isAlmostSplit_of_not_injective R X.obj hX hi
    obtain ⟨q, hq⟩ := hS.isLeftAlmostSplit_f.factors Y.obj (F.map f) hsm
    let Z' : FGModuleCat.{w} A := ⟨Z, (ModuleCat.isFG_iff _).mpr hZ⟩
    let i' : X ⟶ Z' := F.preimage i
    let q' : Z' ⟶ Y := F.preimage q
    have hfac : i' ≫ q' = f := F.map_injective (by simpa [i', q'] using hq)
    have hq' : IsSplitEpi q' := hf.isSplitEpi_of_not_isSplitMono hfac fun _ ↦
      hS.isLeftAlmostSplit_f.not_isSplitMono
        (by simpa [i'] using (inferInstance : IsSplitMono (F.map i')))
    have hqs : IsSplitEpi q := by simpa [q'] using (inferInstance : IsSplitEpi (F.map q'))
    exact (hS.isIrreducibleMorphism_iff_exists_isSplitEpi hY.1 (F.map f)).mpr ⟨q, hqs, hq⟩
  · obtain ⟨Z, W, i, p, h, -, hW, hS⟩ :=
      ModuleCat.exists_isAlmostSplit_of_not_projective R Y.obj hY hp
    obtain ⟨s, hs⟩ := hS.isRightAlmostSplit_g.factors X.obj (F.map f) hse
    let W' : FGModuleCat.{w} A := ⟨W, (ModuleCat.isFG_iff _).mpr hW⟩
    let s' : X ⟶ W' := F.preimage s
    let p' : W' ⟶ Y := F.preimage p
    have hfac : s' ≫ p' = f := F.map_injective (by simpa [s', p'] using hs)
    have hs' : IsSplitMono s' := hf.isSplitMono_of_not_isSplitEpi hfac fun _ ↦
      hS.isRightAlmostSplit_g.not_isSplitEpi
        (by simpa [p'] using (inferInstance : IsSplitEpi (F.map p')))
    have hss : IsSplitMono s := by simpa [s'] using (inferInstance : IsSplitMono (F.map s'))
    exact (hS.isIrreducibleMorphism_iff_exists_isSplitMono hX.1 (F.map f)).mpr ⟨s, hss, hs⟩

/-- **Irreducibility of a morphism of finitely generated indecomposable modules over an Artin
algebra does not depend on the ambient category**: it is irreducible in `FGModuleCat A` exactly
when it is irreducible as a morphism of `A`-modules. -/
theorem isIrreducibleMorphism_hom_iff {X Y : FGModuleCat.{w} A} (hX : Indecomposable X.obj)
    (hY : Indecomposable Y.obj) (f : X ⟶ Y) :
    IsIrreducibleMorphism f.hom ↔ IsIrreducibleMorphism f :=
  ⟨isIrreducibleMorphism_of_hom, isIrreducibleMorphism_hom R hX hY⟩

end FGModuleCat
