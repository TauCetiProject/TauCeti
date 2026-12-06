/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Basic
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.IdealFamily
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Elements

/-!
# Closed-locus density and local vanishing for families of ideals

Building on `TauCeti.CategoryTheory.Abelian.FunctorCohomology.IdealFamily`, we prove the
cohomological density and local-vanishing properties of the closed-locus quotient `I.zerosCoeff G`
for a family of ideals `I : IdealFamily ι`:

* `CategoryTheory.Functor.bijective_postcomp_of_isIso_of_nonempty`: pushforward along `β : G ⟶ G'`
  is bijective on `Extⁿ(ℤ[X], -)` when `β` is an isomorphism at every object where `X` is nonempty.
* `CategoryTheory.IdealFamily.nsmul_zerosCoeff_eq_zero`: `m`-torsion passes to `I.zerosCoeff G`.
* `CategoryTheory.IdealFamily.exists_notMem_map_eq_zero_or_eq_top`: local vanishing of `I.zerosKer`.
* `CategoryTheory.IdealFamily.preimage_botLocus_eq_killingMaps`,
  `CategoryTheory.IdealFamily.bijective_precomp_botLocus_zerosCoeff`, and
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

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- If `β : G ⟶ G'` is an isomorphism at every object where `X : C ⥤ Type w` is nonempty, then
pushforward along `β` induces bijections `Extⁿ(ℤ[X], G) → Extⁿ(ℤ[X], G')` in every degree `n`. -/
theorem Functor.bijective_postcomp_of_isIso_of_nonempty
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
    (X : C ⥤ Type w) [HasExt.{t'} (X.Elements ⥤ AddCommGrpCat.{w})]
    {G G' : C ⥤ AddCommGrpCat.{w}} (β : G ⟶ G')
    (hβ : ∀ c : C, X.obj c → IsIso (β.app c)) (n : ℕ) :
    Function.Bijective ((Ext.mk₀ β).postcomp (X ⋙ AddCommGrpCat.free) (add_zero n)) := by
  have : ∀ a : X.Elements, IsIso (((Functor.Elements.π X).whiskerLeft β).app a) :=
    fun a ↦ hβ a.obj a.val
  have : IsIso ((Functor.Elements.π X).whiskerLeft β) := NatIso.isIso_of_isIso_app _
  have hsq : Functor.extComparison.{t, t'} (Functor.Elements.π X) (𝟙 (Functor.Elements.π X ⋙ G'))
        (Functor.whiskerRight (Functor.tautologicalSection X) AddCommGrpCat.free ≫
          (Functor.associator _ _ _).hom) n ∘
      (Ext.mk₀ β).postcomp (X ⋙ AddCommGrpCat.free) (add_zero n) =
    Functor.extComparison.{t', t'} (𝟭 X.Elements) ((Functor.Elements.π X).whiskerLeft β) (𝟙 _) n ∘
      Functor.extComparison.{t, t'} (Functor.Elements.π X) (𝟙 (Functor.Elements.π X ⋙ G))
        (Functor.whiskerRight (Functor.tautologicalSection X) AddCommGrpCat.free ≫
          (Functor.associator _ _ _).hom) n := funext fun x ↦ by
    simp only [Function.comp_apply, Functor.extComparison_id_apply, Ext.mk₀_id_comp]
    exact Functor.extComparison_comp_mk₀ (Functor.Elements.π X) (by simp) _ x
  rw [← (Functor.bijective_extComparison_tautologicalSection.{t, t'} X G' n).of_comp_iff', hsq]
  exact ((Functor.isExtComparisonBijective_id_of_isIso ((Functor.Elements.π X).whiskerLeft β)
      (𝟙 _)).bijective n).comp (Functor.bijective_extComparison_tautologicalSection.{t, t'} X G n)

namespace IdealFamily

variable {ι : C ⥤ CommRingCat.{w'}} (I : IdealFamily ι)

/-- If every value of `G` is `m`-torsion, then every value of `I.zerosCoeff G` is `m`-torsion. -/
theorem nsmul_zerosCoeff_eq_zero (G : C ⥤ AddCommGrpCat.{w}) (m : ℕ)
    (hm : ∀ (c : C) (x : G.obj c), m • x = 0) (c : C) (y : (I.zerosCoeff G).obj c) :
    m • y = 0 := by
  obtain ⟨x, rfl⟩ := I.toZerosCoeff_app_surjective G c y; rw [← map_nsmul, hm c x, map_zero]

/-- If `G` satisfies local vanishing along `I` at maximal ideals containing `I.ideal c`, then every
section in `I.zerosKer G c` either vanishes or lands where `I = ⊤` on a Zariski neighbourhood of
each maximal ideal `m` of `ι.obj c`. -/
theorem exists_notMem_map_eq_zero_or_eq_top (G : C ⥤ AddCommGrpCat.{w})
    (hvanish : ∀ (c : C) (x : G.obj c),
      (∀ (d : C) (f : c ⟶ d), (I.ideal c).map (ι.map f).hom = ⊥ → G.map f x = 0) →
      ∀ m : Ideal (ι.obj c), m.IsMaximal → I.ideal c ≤ m →
        ∃ a ∉ m, ∀ (d : C) (f : c ⟶ d), IsUnit (ι.map f a) → G.map f x = 0)
    {c : C} {x : G.obj c} (hx : x ∈ I.zerosKer G c) (m : Ideal (ι.obj c)) (hm : m.IsMaximal) :
    ∃ a ∉ m, ∀ (d : C) (f : c ⟶ d), IsUnit (ι.map f a) → G.map f x = 0 ∨ I.ideal d = ⊤ := by
  by_cases hI : I.ideal c ≤ m
  · obtain ⟨a, ha, hzero⟩ := hvanish c x
      (fun d f hf ↦ (I.mem_zerosKer_iff G x).mp hx d f ((I.map_eq f).symm.trans hf)) m hm hI
    exact ⟨a, ha, fun d f hf ↦ Or.inl (hzero d f hf)⟩
  · obtain ⟨a, ha, htop⟩ := I.exists_notMem_eq_top hI
    exact ⟨a, ha, fun d f hf ↦ Or.inr (htop d f hf)⟩

/-- Under any morphism `y : coyoneda.obj (op c) ⟶ const PUnit`, the preimage of `I.botLocus` is
`killingMaps ι (I.ideal c)`. -/
theorem preimage_botLocus_eq_killingMaps (c : C)
    (y : coyoneda.obj (Opposite.op c) ⟶ (Functor.const C).obj PUnit.{v + 1}) :
    (I.botLocus.{v}).preimage y = killingMaps ι (I.ideal c) := by
  ext d f; rw [Subfunctor.preimage_obj, Set.mem_preimage, I.mem_botLocus_iff,
    I.mem_killingMaps_iff_ideal_eq_bot]

/-- Restriction from a corepresentable functor `R` to `I.botLocus.preimage y` is bijective on
`Extⁿ(-, I.zerosCoeff G)` whenever the corresponding restriction on `Extⁿ(-, G)` is surjective. -/
theorem bijective_precomp_botLocus_zerosCoeff [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
    (G : C ⥤ AddCommGrpCat.{w}) {R : C ⥤ Type w} [hR : R.IsCorepresentable]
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
    | zero =>
      obtain ⟨c, ⟨e⟩⟩ := hR
      refine (injective_iff_map_eq_zero _).mpr fun a ha ↦ ?_
      obtain ⟨u, rfl⟩ := Ext.addEquiv₀.symm.surjective a
      obtain ⟨z, rfl⟩ := (e.freeHomAddEquiv (I.zerosCoeff G)).symm.surjective u
      obtain ⟨x, rfl⟩ := I.toZerosCoeff_app_surjective G c z
      simp only [Ext.precomp, Ext.bilinearComp_apply_apply, Ext.addEquiv₀_symm_apply,
        Ext.mk₀_comp_mk₀] at ha
      have hu0 : Functor.whiskerRight ((I.botLocus.{w}).preimage y).ι AddCommGrpCat.free ≫
          (e.freeHomAddEquiv (I.zerosCoeff G)).symm ((I.toZerosCoeff G).app c x) = 0 :=
        Ext.addEquiv₀.symm.injective (by rw [Ext.addEquiv₀_symm_apply, ha, map_zero])
      have hx0 : (I.toZerosCoeff G).app c x = 0 :=
        (I.toZerosCoeff_app_eq_zero_iff G x).mpr fun d f hd ↦ by
          refine (I.toZerosCoeff_app_bijective G hd).injective ?_
          have hmem : e.homEquiv f ∈ ((I.botLocus.{w}).preimage y).obj d :=
            (I.mem_botLocus_iff _).mpr hd
          have hfx := congrArg (fun w ↦ w.app d (FreeAddCommGroup.of ⟨e.homEquiv f, hmem⟩)) hu0
          have hleft : ((Functor.whiskerRight ((I.botLocus.{w}).preimage y).ι
              AddCommGrpCat.free).app d ≫
              ((e.freeHomAddEquiv (I.zerosCoeff G)).symm ((I.toZerosCoeff G).app c x)).app d)
              (FreeAddCommGroup.of ⟨e.homEquiv f, hmem⟩) = (I.toZerosCoeff G).app d (G.map f x) :=
            (ConcreteCategory.comp_apply _ _ _).trans <| by
              have hmap : (Functor.whiskerRight ((I.botLocus.{w}).preimage y).ι
                  AddCommGrpCat.free).app d (FreeAddCommGroup.of ⟨e.homEquiv f, hmem⟩) =
                  FreeAddCommGroup.of (e.homEquiv f) := FreeAddCommGroup.map_of_apply _
              rw [hmap, e.freeHomAddEquiv_symm_apply_app_of, Equiv.symm_apply_apply]
              exact (NatTrans.naturality_apply (I.toZerosCoeff G) f x).symm
          rw [← hleft, ← NatTrans.comp_app, hfx, map_zero]; rfl
      rw [hx0, map_zero, map_zero]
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
  rw [Subfunctor.isDenseFor_iff_forall_subsingleton_ext]; intro R _ y n
  have hS := ((I.botLocus.{w}).preimage y).shortExact_free
  have hbij (m : ℕ) := I.bijective_precomp_botLocus_zerosCoeff.{t, t'} G y m (hsurj y m)
  have hinj := hS.precomp_mk₀_g_injective (I.zerosCoeff G) (n := n) fun m _ ↦ (hbij m).surjective
  exact ⟨fun x x' ↦ hinj ((hbij n).injective (by simp [Ext.mk₀_comp_mk₀_assoc]))⟩

end IdealFamily

end CategoryTheory
