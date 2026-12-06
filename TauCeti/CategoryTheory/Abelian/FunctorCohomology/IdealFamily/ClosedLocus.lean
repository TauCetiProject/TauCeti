/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Basic
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.IdealFamily.Basic
import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Elements

/-!
# Closed-locus density for families of ideals

Building on `TauCeti.CategoryTheory.Abelian.FunctorCohomology.IdealFamily.Basic`, we prove the
cohomological density of the closed locus `I.botLocus` for the quotient `I.zerosCoeff G` of a
coefficient functor `G` along a family of ideals `I : IdealFamily ι`:

* `CategoryTheory.IdealFamily.eq_zero_of_whiskerRight_botLocus_comp_eq_zero`: a morphism
  `ℤ[R] ⟶ I.zerosCoeff G` that vanishes on `I.botLocus.preimage y` is zero.
* `CategoryTheory.IdealFamily.injective_precomp_botLocus_zerosCoeff_zero`: degree-0 injectivity of
  restriction to `I.botLocus.preimage y` for an arbitrary `R : C ⥤ Type w`.
* `CategoryTheory.IdealFamily.bijective_precomp_botLocus_zerosCoeff` and
  `CategoryTheory.IdealFamily.isDenseFor_botLocus`: closed-locus density for `I.zerosCoeff G`.

## References

* J. S. Milne, *Étale Cohomology*, Princeton University Press, 1980, Chapter VI.
* Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
  `src/Lib/Cohomology/TorsionTheories.lean`
  (`New.Variety.Theory.isZariskiLocallyTop_ker_toZerosCoeff`,
  `New.Variety.Theory.isCohomDense_botLocus`, `New.Variety.Theory.onZeros`).
-/

public section

open CategoryTheory Abelian

universe t t' w w' v u

namespace CategoryTheory.IdealFamily

variable {C : Type u} [Category.{v} C] {ι : C ⥤ CommRingCat.{w'}} (I : IdealFamily ι)

/-- Any morphism `u : ℤ[R] ⟶ I.zerosCoeff G` whose restriction to `I.botLocus.preimage y`
vanishes is zero. -/
theorem eq_zero_of_whiskerRight_botLocus_comp_eq_zero (G : C ⥤ AddCommGrpCat.{w})
    {R : C ⥤ Type w} (y : R ⟶ (Functor.const C).obj PUnit.{w + 1})
    {u : R ⋙ AddCommGrpCat.free ⟶ I.zerosCoeff G}
    (hu0 : Functor.whiskerRight ((I.botLocus.{w}).preimage y).ι AddCommGrpCat.free ≫ u = 0) :
    u = 0 := by
  refine NatTrans.ext (funext fun c ↦ AddCommGrpCat.hom_ext
    (FreeAddCommGroup.lift.symm.injective (funext fun r ↦ ?_)))
  have hof : u.app c (FreeAddCommGroup.of r) = 0 := by
    obtain ⟨x, hx⟩ := I.toZerosCoeff_app_surjective G c (u.app c (FreeAddCommGroup.of r))
    rw [← hx]
    refine (I.toZerosCoeff_app_eq_zero_iff G x).mpr fun d f hd ↦ ?_
    refine (I.toZerosCoeff_app_bijective G hd).injective ?_
    have hmem : R.map f r ∈ ((I.botLocus.{w}).preimage y).obj d := (I.mem_botLocus_iff _).mpr hd
    have hfx := congrArg (fun w ↦ w.app d (FreeAddCommGroup.of ⟨R.map f r, hmem⟩)) hu0
    have hnat : (I.toZerosCoeff G).app d (G.map f x) =
        u.app d (FreeAddCommGroup.of (R.map f r)) := by
      rw [NatTrans.naturality_apply (I.toZerosCoeff G) f x, hx]
      exact (NatTrans.naturality_apply u f (FreeAddCommGroup.of r)).symm.trans
        (congrArg (u.app d) (FreeAddCommGroup.map_of_apply _))
    have hcomp : (Functor.whiskerRight ((I.botLocus.{w}).preimage y).ι AddCommGrpCat.free ≫ u).app d
        (FreeAddCommGroup.of ⟨R.map f r, hmem⟩) = (I.toZerosCoeff G).app d (G.map f x) := by
      rw [NatTrans.comp_app]
      exact (ConcreteCategory.comp_apply _ _ _).trans
        ((congrArg (u.app d) (FreeAddCommGroup.map_of_apply _)).trans hnat.symm)
    rw [hcomp, NatTrans.app_zero] at hfx
    rw [map_zero]
    exact hfx.trans (AddMonoidHom.zero_apply _)
  rw [NatTrans.app_zero, AddCommGrpCat.hom_zero]
  exact hof.trans (AddMonoidHom.zero_apply (FreeAddCommGroup.of r)).symm

/-- In degree `0`, restriction from any functor `R : C ⥤ Type w` to `I.botLocus.preimage y` is
injective on `Ext⁰(-, I.zerosCoeff G)`. -/
theorem injective_precomp_botLocus_zerosCoeff_zero [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
    (G : C ⥤ AddCommGrpCat.{w}) {R : C ⥤ Type w}
    (y : R ⟶ (Functor.const C).obj PUnit.{w + 1}) :
    Function.Injective ((Ext.mk₀ (Functor.whiskerRight ((I.botLocus.{w}).preimage y).ι
      AddCommGrpCat.free)).precomp (I.zerosCoeff G) (zero_add 0)) := by
  refine (injective_iff_map_eq_zero _).mpr fun a ha ↦ ?_
  obtain ⟨u, rfl⟩ := Ext.addEquiv₀.symm.surjective a
  simp only [Ext.precomp, Ext.bilinearComp_apply_apply, Ext.addEquiv₀_symm_apply,
    Ext.mk₀_comp_mk₀] at ha
  have hu0 : Functor.whiskerRight ((I.botLocus.{w}).preimage y).ι AddCommGrpCat.free ≫ u = 0 :=
    Ext.addEquiv₀.symm.injective (by rw [Ext.addEquiv₀_symm_apply, ha, map_zero])
  rw [I.eq_zero_of_whiskerRight_botLocus_comp_eq_zero G y hu0, map_zero]

/-- Restriction from a functor `R` with projective free abelianization `ℤ[R]` to
`I.botLocus.preimage y` is bijective on `Extⁿ(-, I.zerosCoeff G)` whenever the corresponding
restriction on `Extⁿ(-, G)` is surjective. -/
theorem bijective_precomp_botLocus_zerosCoeff [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
    (G : C ⥤ AddCommGrpCat.{w}) {R : C ⥤ Type w} [Projective (R ⋙ AddCommGrpCat.free)]
    (y : R ⟶ (Functor.const C).obj PUnit.{w + 1})
    [HasExt.{t'} (((I.botLocus.{w}).preimage y).toFunctor.Elements ⥤ AddCommGrpCat.{w})] (n : ℕ)
    (hsurj : Function.Surjective ((Ext.mk₀ (Functor.whiskerRight ((I.botLocus.{w}).preimage y).ι
      AddCommGrpCat.free)).precomp G (zero_add n))) :
    Function.Bijective ((Ext.mk₀ (Functor.whiskerRight ((I.botLocus.{w}).preimage y).ι
      AddCommGrpCat.free)).precomp (I.zerosCoeff G) (zero_add n)) := by
  have hpush : Function.Bijective ((Ext.mk₀ (I.toZerosCoeff G)).postcomp
      (((I.botLocus.{w}).preimage y).toFunctor ⋙ AddCommGrpCat.free) (add_zero n)) :=
    Functor.bijective_postcomp_of_isIso_of_nonempty.{t, t'} ((I.botLocus.{w}).preimage y).toFunctor
      (I.toZerosCoeff G) (fun d hd ↦ (ConcreteCategory.isIso_iff_bijective _).mpr
        (I.toZerosCoeff_app_bijective G ((I.mem_botLocus_iff _).mp hd.property))) n
  refine ⟨?_, fun b ↦ ?_⟩
  · cases n with
    | zero => exact I.injective_precomp_botLocus_zerosCoeff_zero G y
    | succ m =>
      have := Ext.subsingleton_of_projective (R ⋙ AddCommGrpCat.free) (I.zerosCoeff G) m
      exact Function.injective_of_subsingleton _
  · obtain ⟨b', rfl⟩ := hpush.surjective b
    obtain ⟨a', rfl⟩ := hsurj b'
    exact ⟨(Ext.mk₀ (I.toZerosCoeff G)).postcomp (R ⋙ AddCommGrpCat.free) (add_zero n) a',
      (Ext.comp_assoc_of_third_deg_zero _ _ _ (zero_add n)).symm⟩

/-- **Closed-locus density.** If restriction to `I.botLocus` is surjective on `Extⁿ(-, G)` from
every corepresentable functor, then `I.botLocus` is dense for `I.zerosCoeff G`. -/
theorem isDenseFor_botLocus [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
    [∀ X : C ⥤ Type w, HasExt.{t'} (X.Elements ⥤ AddCommGrpCat.{w})]
    (G : C ⥤ AddCommGrpCat.{w})
    (hsurj : ∀ ⦃R : C ⥤ Type w⦄ [R.IsCorepresentable]
      (y : R ⟶ (Functor.const C).obj PUnit.{w + 1}) (n : ℕ),
      Function.Surjective ((Ext.mk₀ (Functor.whiskerRight ((I.botLocus.{w}).preimage y).ι
        AddCommGrpCat.free)).precomp G (zero_add n))) :
    (I.botLocus.{w}).IsDenseFor.{t} (I.zerosCoeff G) := by
  rw [Subfunctor.isDenseFor_iff_forall_subsingleton_ext]
  intro R _ y n
  have hS := ((I.botLocus.{w}).preimage y).shortExact_free
  have hbij := fun m ↦ I.bijective_precomp_botLocus_zerosCoeff.{t, t'} G y m (hsurj y m)
  have hinj := hS.precomp_mk₀_g_injective (I.zerosCoeff G) (n := n) fun m _ ↦ (hbij m).surjective
  refine ⟨fun x x' ↦ hinj ((hbij n).injective ?_)⟩
  simp [Ext.mk₀_comp_mk₀_assoc]

end CategoryTheory.IdealFamily
