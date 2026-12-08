/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import Mathlib.CategoryTheory.Subfunctor.Image
public import TauCeti.Algebra.Homology.Ext.FiniteLerayHirsch
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.ZariskiDescent

import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import TauCeti.Algebra.Category.Grp.Adjunctions
import TauCeti.Algebra.Homology.Ext.Coproduct
import TauCeti.Algebra.Homology.Ext.EquivFor
import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-!
# Zariski excision for functor cohomology and the finite Leray–Hirsch property

Let `C` be a category equipped with a functor `ι : C ⥤ CommRingCat`. A functor
`N : C ⥤ AddCommGrpCat` is *Zariski-locally zero* (`CategoryTheory.IsZariskiLocallyZero ι N`) if
every section `s ∈ N(c)` vanishes after inverting some element outside any given maximal ideal of
`ι(c)`.

We prove that for every coefficient functor `F` for which every Zariski-locally everything
subfunctor is dense (`Subfunctor.IsDenseFor F`, i.e., `HasZariskiDescent ι F`):

* `CategoryTheory.subsingleton_ext_of_isZariskiLocallyZero`: if `N` is Zariski-locally zero, then
  `Extⁿ(N, F)` vanishes in every degree `n`.
* `CategoryTheory.isExtEquivFor_of_isZariskiLocallyZero`: a morphism `α : M ⟶ N` whose kernel and
  cokernel are Zariski-locally zero induces bijections `Extⁿ(N, F) → Extⁿ(M, F)` in every degree.
* `CategoryTheory.isExtEquivFor_relFreeMap_of_isZariskiLocallyTop`: for a morphism `u : E ⟶ Y` of
  set-valued functors and a subfunctor `U : Subfunctor Y`, if `Subfunctor.range u ⊔ U` and the
  same-class locus `CategoryTheory.Subfunctor.sameClassLocus u U` on `E ×_Y E` are Zariski-locally
  everything, then the induced map `ℤ[E] / ℤ[u⁻¹ U] ⟶ ℤ[Y] / ℤ[U]` is an `Ext`-equivalence for `F`.
* `CategoryTheory.Abelian.TotalExt.isFiniteLerayHirsch_relFree_iff_of_isZariskiLocallyTop`:
  excision for `IsFiniteLerayHirsch` along a Zariski-locally bijective map of pairs.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), files
`src/Lib/Cohomology/Etale/RelativeChains.lean` (`New.Variety.cohomology_eq_zero_of_locallyZero`,
`New.Variety.isCohomEquiv_of_locallyZero`) and `src/Lib/PadicComparison/Duality/GoodPairs.lean`
(`New.Variety.sameClassLocus`, `New.Variety.isZariskiLocallyTop_sameClassLocus_of_injective`,
`New.Variety.ComparedTheory.isFiniteLerayHirsch_iff_of_locally_bijective`).
-/

public section

open CategoryTheory Limits Abelian

universe t t' w w' v u v' u' uI

namespace CategoryTheory

section ZariskiLocallyZero

variable {C : Type u} [Category.{v} C] (ι : C ⥤ CommRingCat.{w'})

/-- A functor `N : C ⥤ AddCommGrpCat` is *Zariski-locally zero* for `ι : C ⥤ CommRingCat` if
every section `s ∈ N(c)` vanishes after inverting some element outside any given maximal ideal of
`ι(c)`. -/
def IsZariskiLocallyZero (N : C ⥤ AddCommGrpCat.{w}) : Prop :=
  ∀ (c : C) (s : N.obj c) (m : Ideal (ι.obj c)), m.IsMaximal →
    ∃ a ∉ m, ∀ (d : C) (f : c ⟶ d), IsUnit (ι.map f a) → N.map f s = 0

/-- The subgroup of sections of `N(c)` that vanish Zariski-locally for `ι`. -/
def zariskiLocallyZeroSubgroup (N : C ⥤ AddCommGrpCat.{w}) (c : C) : AddSubgroup (N.obj c) where
  carrier := {s | ∀ (m : Ideal (ι.obj c)), m.IsMaximal →
    ∃ a ∉ m, ∀ (d : C) (f : c ⟶ d), IsUnit (ι.map f a) → N.map f s = 0}
  zero_mem' m hm := ⟨1, fun h ↦ hm.ne_top (Ideal.eq_top_of_isUnit_mem m h isUnit_one),
    fun _ f _ ↦ map_zero (N.map f).hom⟩
  add_mem' {s₁ s₂} h₁ h₂ m hm := by
    obtain ⟨a₁, ha₁, hs₁⟩ := h₁ m hm
    obtain ⟨a₂, ha₂, hs₂⟩ := h₂ m hm
    refine ⟨a₁ * a₂, hm.isPrime.mul_notMem ha₁ ha₂, fun d f hf ↦ ?_⟩
    rw [map_mul] at hf
    rw [map_add, hs₁ d f (isUnit_of_mul_isUnit_left hf),
      hs₂ d f (isUnit_of_mul_isUnit_right hf), add_zero]
  neg_mem' {s} hs m hm := by
    obtain ⟨a, ha, h⟩ := hs m hm
    exact ⟨a, ha, fun d f hf ↦ by rw [map_neg, h d f hf, neg_zero]⟩

/-- `N` is Zariski-locally zero iff every section at every object lies in
`zariskiLocallyZeroSubgroup ι N c`. -/
theorem isZariskiLocallyZero_iff (N : C ⥤ AddCommGrpCat.{w}) :
    IsZariskiLocallyZero ι N ↔ ∀ (c : C) (s : N.obj c), s ∈ zariskiLocallyZeroSubgroup ι N c :=
  Iff.rfl

/-- A subobject of a Zariski-locally zero functor is Zariski-locally zero. -/
theorem IsZariskiLocallyZero.of_mono {M N : C ⥤ AddCommGrpCat.{w}} (p : M ⟶ N) [Mono p]
    (hN : IsZariskiLocallyZero ι N) : IsZariskiLocallyZero ι M := by
  intro c s m hm
  obtain ⟨a, ha, h⟩ := hN c (p.app c s) m hm
  refine ⟨a, ha, fun d f hf ↦ (AddCommGrpCat.mono_iff_injective (p.app d)).mp inferInstance ?_⟩
  rw [NatTrans.naturality_apply p f s, h d f hf, map_zero]

/-- A quotient of a Zariski-locally zero functor is Zariski-locally zero. -/
theorem IsZariskiLocallyZero.of_epi {M N : C ⥤ AddCommGrpCat.{w}} (p : M ⟶ N) [Epi p]
    (hM : IsZariskiLocallyZero ι M) : IsZariskiLocallyZero ι N := by
  intro c s m hm
  obtain ⟨t, rfl⟩ := (AddCommGrpCat.epi_iff_surjective (p.app c)).mp inferInstance s
  obtain ⟨a, ha, h⟩ := hM c t m hm
  exact ⟨a, ha, fun d f hf ↦ by rw [← NatTrans.naturality_apply p f t, h d f hf, map_zero]⟩

/-- A coproduct of Zariski-locally zero functors is Zariski-locally zero. -/
theorem IsZariskiLocallyZero.coproduct {J : Type w} {M : J → C ⥤ AddCommGrpCat.{w}}
    [HasCoproduct M] (hM : ∀ j, IsZariskiLocallyZero ι (M j)) :
    IsZariskiLocallyZero ι (∐ M) := by
  rw [isZariskiLocallyZero_iff]
  intro c s
  let H := zariskiLocallyZeroSubgroup ι (∐ M) c
  let q : (∐ M).obj c ⟶ AddCommGrpCat.of ((∐ M).obj c ⧸ H) :=
    AddCommGrpCat.ofHom (QuotientAddGroup.mk' H)
  have hcolim := isColimitOfPreserves ((evaluation C AddCommGrpCat.{w}).obj c)
    (colimit.isColimit (Discrete.functor M))
  have hq : q = 0 := hcolim.hom_ext fun ⟨j⟩ ↦ by
    ext x
    simp only [Functor.mapCocone_ι_app, evaluation_obj_map, colimit.cocone_ι,
      AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply, AddCommGrpCat.hom_zero,
      AddMonoidHom.zero_apply, q]
    refine (QuotientAddGroup.eq_zero_iff _).mpr fun m hm ↦ ?_
    obtain ⟨a, ha, h⟩ := hM j c x m hm
    refine ⟨a, ha, fun d f hf ↦ ?_⟩
    have hnat := NatTrans.naturality_apply (Sigma.ι M j) f x
    dsimp only [Discrete.functor_obj, evaluation_obj_obj] at hnat ⊢
    rw [← hnat, h d f hf, map_zero]
  have hqs : QuotientAddGroup.mk' H s = 0 := by
    have := congrArg (fun g ↦ g s) hq
    simpa [q] using this
  exact (QuotientAddGroup.eq_zero_iff s).mp hqs

/-- If a subfunctor `U : Subfunctor Y` is Zariski-locally everything, then the relative free
abelian functor `ℤ[Y] / ℤ[U]` is Zariski-locally zero. -/
theorem IsZariskiLocallyZero.cokernel_free {Y : C ⥤ Type w} {U : Subfunctor Y}
    (hU : U.IsZariskiLocallyTop ι) :
    IsZariskiLocallyZero ι (cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free)) := by
  rw [isZariskiLocallyZero_iff]
  intro c s
  let Q := cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free)
  let π : Y ⋙ AddCommGrpCat.free ⟶ Q := cokernel.π _
  let H := zariskiLocallyZeroSubgroup ι Q c
  let q : Q.obj c ⟶ AddCommGrpCat.of (Q.obj c ⧸ H) :=
    AddCommGrpCat.ofHom (QuotientAddGroup.mk' H)
  have hπq : π.app c ≫ q = 0 := AddCommGrpCat.free_hom_ext fun y ↦ by
    rw [ConcreteCategory.comp_apply, AddCommGrpCat.zero_apply]
    refine (QuotientAddGroup.eq_zero_iff _).mpr fun m hm ↦ ?_
    obtain ⟨a, ha, h⟩ := (Subfunctor.isZariskiLocallyTop_iff ι U).mp hU c y m hm
    refine ⟨a, ha, fun d f hf ↦ ?_⟩
    rw [← NatTrans.naturality_apply π f (AddCommGrpCat.freeMk y), Functor.comp_map,
      AddCommGrpCat.free_map_apply]
    have hcond := congrArg (fun g ↦ g.app d (AddCommGrpCat.freeMk ⟨Y.map f y, h d f hf⟩))
      (cokernel.condition (Functor.whiskerRight U.ι AddCommGrpCat.free))
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, ConcreteCategory.comp_apply,
      Subfunctor.ι_app, NatTrans.app_zero, AddCommGrpCat.zero_apply] at hcond
    rw [AddCommGrpCat.free_map_apply] at hcond
    simpa only [TypeCat.hom_ofHom, TypeCat.Fun.coe_mk] using hcond
  have hq : q = 0 := (cancel_epi (π.app c)).mp (by rw [hπq, comp_zero])
  have hqs : QuotientAddGroup.mk' H s = 0 := by
    have := congrArg (fun g ↦ g s) hq
    simpa [q] using this
  exact (QuotientAddGroup.eq_zero_iff s).mp hqs

/-- The subfunctor of `uliftCoyoneda.obj (op c)` consisting of morphisms `f : c ⟶ d` that kill
a section `s : N.obj c`. -/
def Functor.annihilatorSubfunctor {N : C ⥤ AddCommGrpCat.{max u v w}} (c : C) (s : N.obj c) :
    Subfunctor (uliftCoyoneda.{max u w}.obj (Opposite.op c)) where
  obj d := {f : ULift (c ⟶ d) | N.map f.down s = 0}
  map {d d'} g f hf := by
    have hfd : N.map f.down s = 0 := hf
    have hcomp : N.map (f.down ≫ g) s = 0 := by
      rw [Functor.map_comp, ConcreteCategory.comp_apply, hfd, map_zero]
    exact hcomp

/-- If `N` is Zariski-locally zero for `ι`, then the annihilator subfunctor of every section
`s : N.obj c` is Zariski-locally everything. -/
theorem Functor.isZariskiLocallyTop_annihilatorSubfunctor {N : C ⥤ AddCommGrpCat.{max u v w}}
    (hN : IsZariskiLocallyZero ι N) (c : C) (s : N.obj c) :
    (Functor.annihilatorSubfunctor c s).IsZariskiLocallyTop ι :=
  (Subfunctor.isZariskiLocallyTop_iff ι _).mpr fun d f m hm ↦ by
    obtain ⟨a, ha, h⟩ := hN d (N.map f.down s) m hm
    refine ⟨a, ha, fun d' g hg ↦ ?_⟩
    have hcomp : N.map (f.down ≫ g) s = 0 := by
      rw [Functor.map_comp, ConcreteCategory.comp_apply]
      exact h d' g hg
    exact hcomp

/-- Every Zariski-locally zero functor `N` admits an epimorphism from a coproduct of relative free
abelian functors `ℤ[h_c] / ℤ[U]` with each `U` Zariski-locally everything. -/
theorem exists_epi_coproduct_cokernel_of_isZariskiLocallyZero {N : C ⥤ AddCommGrpCat.{max u v w}}
    (hN : IsZariskiLocallyZero ι N) :
    ∃ (J : Type (max u v w)) (c : J → C)
      (U : ∀ j, Subfunctor (uliftCoyoneda.{max u w}.obj (Opposite.op (c j))))
      (π : (∐ fun j ↦ cokernel (Functor.whiskerRight (U j).ι AddCommGrpCat.free)) ⟶ N),
      Epi π ∧ ∀ j, (U j).IsZariskiLocallyTop ι := by
  let J := Σ c : C, N.obj c
  let R (i : J) : C ⥤ Type (max u v w) := uliftCoyoneda.{max u w}.obj (Opposite.op i.fst)
  let e (i : J) : (R i).CorepresentableBy i.fst :=
    Functor.corepresentableByUliftFunctorEquiv.symm
      (Functor.CorepresentableBy.coyoneda (Opposite.op i.fst))
  let U (i : J) : Subfunctor (R i) := Functor.annihilatorSubfunctor i.fst i.snd
  let Q (i : J) : C ⥤ AddCommGrpCat.{max u v w} :=
    cokernel (Functor.whiskerRight (U i).ι AddCommGrpCat.free)
  let q (i : J) : Q i ⟶ N :=
    cokernel.desc _ (((e i).freeHomAddEquiv N).symm i.snd) <| by
      refine AddCommGrpCat.free_natTrans_ext fun d f ↦ ?_
      simp only [NatTrans.comp_app, Functor.whiskerRight_app, ConcreteCategory.comp_apply,
        Subfunctor.ι_app, NatTrans.app_zero, AddCommGrpCat.zero_apply]
      rw [AddCommGrpCat.free_map_apply, AddCommGrpCat.freeMk_eq_of,
        (e i).freeHomAddEquiv_symm_apply_app_of]
      exact f.property
  let π : (∐ Q) ⟶ N := Sigma.desc q
  have hπ_app (c : C) : Epi (π.app c) :=
    (AddCommGrpCat.epi_iff_surjective _).mpr fun s ↦ by
      let i : J := ⟨c, s⟩
      let πi : R i ⋙ AddCommGrpCat.free ⟶ Q i :=
        cokernel.π (Functor.whiskerRight (U i).ι AddCommGrpCat.free)
      let x : (Q i).obj c := πi.app c (AddCommGrpCat.freeMk ((e i).homEquiv (𝟙 c)))
      refine ⟨(Sigma.ι Q i).app c x, ?_⟩
      have happ := congrArg (fun g ↦ g.app c x) (Sigma.ι_comp_desc q i)
      simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at happ
      rw [happ]
      have hq_desc : πi ≫ q i = ((e i).freeHomAddEquiv N).symm s := cokernel.π_desc _ _ _
      have hdesc := congrArg (fun g ↦ g.app c (AddCommGrpCat.freeMk ((e i).homEquiv (𝟙 c))))
        hq_desc
      dsimp only [x]
      rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, hdesc,
        AddCommGrpCat.freeMk_eq_of, ← (e i).freeHomAddEquiv_apply, AddEquiv.apply_symm_apply]
  exact ⟨J, Sigma.fst, U, π, NatTrans.epi_of_epi_app π,
    fun i ↦ Functor.isZariskiLocallyTop_annihilatorSubfunctor ι hN i.fst i.snd⟩

/-- If `N` is Zariski-locally zero for `ι` and every Zariski-locally everything subfunctor is
dense for `F`, then `Extⁿ(N, F)` vanishes in every degree `n`. -/
theorem subsingleton_ext_of_isZariskiLocallyZero
    [HasExt.{t} (C ⥤ AddCommGrpCat.{max u v w})]
    [EnoughInjectives (C ⥤ AddCommGrpCat.{max u v w})]
    {F : C ⥤ AddCommGrpCat.{max u v w}}
    (hF : ∀ ⦃Y : C ⥤ Type (max u v w)⦄ (U : Subfunctor Y),
      U.IsZariskiLocallyTop ι → U.IsDenseFor.{t} F)
    {N : C ⥤ AddCommGrpCat.{max u v w}} (hN : IsZariskiLocallyZero ι N) (n : ℕ) :
    Subsingleton (Ext.{t} N F n) := by
  induction n using Nat.strong_induction_on generalizing N with
  | _ n ih =>
    obtain ⟨J, c, U, π, hπ, hU⟩ := exists_epi_coproduct_cokernel_of_isZariskiLocallyZero ι hN
    let Q (j : J) := cokernel (Functor.whiskerRight (U j).ι AddCommGrpCat.free)
    have hP_zero : IsZariskiLocallyZero ι (∐ Q) :=
      IsZariskiLocallyZero.coproduct ι fun j ↦ IsZariskiLocallyZero.cokernel_free ι (hU j)
    have hK_zero : IsZariskiLocallyZero ι (kernel π) := hP_zero.of_mono ι (kernel.ι π)
    have hQ_sub (j : J) : Subsingleton (Ext.{t} (Q j) F n) := by
      have : (uliftCoyoneda.{max u w}.obj (Opposite.op (c j))).IsCorepresentable :=
        (Functor.corepresentableByUliftFunctorEquiv.symm
          (Functor.CorepresentableBy.coyoneda (Opposite.op (c j)))).isCorepresentable
      exact (Subfunctor.isDenseFor_iff_forall_subsingleton_ext (U j)).mp
        (hF (U j) (hU j)) (𝟙 _) n
    have : Subsingleton (Ext.{t} (ShortComplex.kernelSequence π).X₂ F n) :=
      (Ext.coproductAddEquiv (colimit.isColimit (Discrete.functor Q)) F n).injective.subsingleton
    have hS := TauCeti.kernelSequence_shortExact π
    have hinj := hS.precomp_mk₀_g_injective F (n := n) fun m hm y ↦
      ⟨0, @Subsingleton.elim _ (ih m (by lia) hK_zero) _ _⟩
    exact hinj.subsingleton

/-- If the kernel and cokernel of `α : M ⟶ N` are Zariski-locally zero for `ι`, then `α` is an
`Ext`-equivalence for every coefficient functor `F` for which every Zariski-locally everything
subfunctor is dense. -/
theorem isExtEquivFor_of_isZariskiLocallyZero
    [HasExt.{t} (C ⥤ AddCommGrpCat.{max u v w})]
    [EnoughInjectives (C ⥤ AddCommGrpCat.{max u v w})]
    {F : C ⥤ AddCommGrpCat.{max u v w}}
    (hF : ∀ ⦃Y : C ⥤ Type (max u v w)⦄ (U : Subfunctor Y),
      U.IsZariskiLocallyTop ι → U.IsDenseFor.{t} F)
    {M N : C ⥤ AddCommGrpCat.{max u v w}} (α : M ⟶ N)
    (hker : IsZariskiLocallyZero ι (kernel α))
    (hcoker : IsZariskiLocallyZero ι (cokernel α)) :
    IsExtEquivFor.{t} F α := by
  have hker_sub (n : ℕ) : Subsingleton (Ext.{t} (kernel α) F n) :=
    subsingleton_ext_of_isZariskiLocallyZero ι hF hker n
  have hcok_sub (n : ℕ) : Subsingleton (Ext.{t} (cokernel α) F n) :=
    subsingleton_ext_of_isZariskiLocallyZero ι hF hcoker n
  have hK_iso : kernel α ≅ kernel (factorThruImage α) :=
    (kernel.mapIso α (factorThruImage α ≫ Limits.image.ι α) (Iso.refl M) (Iso.refl N)
      (by simp)).trans (kernelCompMono (factorThruImage α) (Limits.image.ι α))
  have hK_sub (n : ℕ) : Subsingleton (Ext.{t} (kernel (factorThruImage α)) F n) := by
    have := hker_sub n
    exact ((isExtEquivFor_of_isIso hK_iso.hom).bijective n).injective.subsingleton
  have hS₁ := TauCeti.kernelSequence_shortExact (factorThruImage α)
  have h₁ : IsExtEquivFor.{t} F (factorThruImage α) :=
    (isExtEquivFor_iff (factorThruImage α)).mpr fun n ↦
      ⟨hS₁.precomp_mk₀_g_injective F fun m _ y ↦ ⟨0, @Subsingleton.elim _ (hK_sub m) _ _⟩,
        fun x ↦ Ext.contravariant_sequence_exact₂ hS₁ F x (@Subsingleton.elim _ (hK_sub n) _ _)⟩
  have h₂ : IsExtEquivFor.{t} F (Limits.image.ι α) :=
    (isExtEquivFor_iff_of_shortExact (ShortComplex.shortExact_image_ι_cokernel_π α)).mpr hcok_sub
  rw [← Limits.image.fac α]
  exact h₁.comp h₂

end ZariskiLocallyZero

section Excision

variable {C : Type u} [Category.{v} C]

/-- The morphism of relative free abelian functors `ℤ[E] / ℤ[u⁻¹ U] ⟶ ℤ[Y] / ℤ[U]` induced by a
morphism `u : E ⟶ Y` and a subfunctor `U : Subfunctor Y`. -/
noncomputable def Subfunctor.relFreeMap {E Y : C ⥤ Type w} (u : E ⟶ Y) (U : Subfunctor Y) :
    cokernel (Functor.whiskerRight (U.preimage u).ι AddCommGrpCat.free) ⟶
      cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free) :=
  cokernel.desc _ (Functor.whiskerRight u AddCommGrpCat.free ≫
    cokernel.π (Functor.whiskerRight U.ι AddCommGrpCat.free)) <| by
    rw [← Category.assoc, ← Functor.whiskerRight_comp]
    let u' : (U.preimage u).toFunctor ⟶ U.toFunctor :=
      { app c := TypeCat.ofHom fun x ↦ ⟨u.app c x.val, x.property⟩ }
    have hcomp : (U.preimage u).ι ≫ u = u' ≫ U.ι := rfl
    rw [hcomp, Functor.whiskerRight_comp, Category.assoc, cokernel.condition, comp_zero]

/-- Compatibility of `Subfunctor.relFreeMap` with the cokernel projections. -/
@[reassoc]
theorem Subfunctor.cokernel_π_relFreeMap {E Y : C ⥤ Type w} (u : E ⟶ Y) (U : Subfunctor Y) :
    cokernel.π (Functor.whiskerRight (U.preimage u).ι AddCommGrpCat.free) ≫
        Subfunctor.relFreeMap u U =
      Functor.whiskerRight u AddCommGrpCat.free ≫
        cokernel.π (Functor.whiskerRight U.ι AddCommGrpCat.free) :=
  cokernel.π_desc _ _ _

/-- The self-fiber-product functor `E ×_Y E` of a morphism `u : E ⟶ Y` of set-valued functors. -/
@[expose]
def Functor.selfPullback {E Y : C ⥤ Type w} (u : E ⟶ Y) : C ⥤ Type w where
  obj c := {p : E.obj c × E.obj c // u.app c p.fst = u.app c p.snd}
  map f := TypeCat.ofHom fun p ↦ ⟨(E.map f p.val.fst, E.map f p.val.snd), by
    have h₁ := NatTrans.naturality_apply u f p.val.fst
    have h₂ := NatTrans.naturality_apply u f p.val.snd
    rw [h₁, h₂, p.property]⟩

/-- The subfunctor of `E ×_Y E` consisting of pairs `(a, b)` with the same image under `u` that
have the same class modulo `u⁻¹ U` (either `a = b`, or both lie in `u⁻¹ U`). -/
def Subfunctor.sameClassLocus {E Y : C ⥤ Type w} (u : E ⟶ Y) (U : Subfunctor Y) :
    Subfunctor (Functor.selfPullback u) where
  obj c := {p | p.val.fst = p.val.snd ∨
    (p.val.fst ∈ (U.preimage u).obj c ∧ p.val.snd ∈ (U.preimage u).obj c)}
  map f _ hp := hp.imp (congrArg (E.map f)) fun ⟨h₁, h₂⟩ ↦
    ⟨(U.preimage u).map f h₁, (U.preimage u).map f h₂⟩

/-- If `u : E ⟶ Y` is componentwise injective, then `Subfunctor.sameClassLocus u U` is
Zariski-locally everything. -/
theorem Subfunctor.isZariskiLocallyTop_sameClassLocus_of_injective (ι : C ⥤ CommRingCat.{w'})
    {E Y : C ⥤ Type w} (u : E ⟶ Y) (U : Subfunctor Y)
    (hu : ∀ c : C, Function.Injective (u.app c)) :
    (Subfunctor.sameClassLocus u U).IsZariskiLocallyTop ι :=
  (Subfunctor.isZariskiLocallyTop_iff ι _).mpr fun c p m hm ↦
    ⟨1, fun h ↦ hm.ne_top (Ideal.eq_top_of_isUnit_mem m h isUnit_one), fun _ f _ ↦
      Or.inl (congrArg (E.map f) (hu c p.property))⟩

/-- If `Subfunctor.range u ⊔ U` is Zariski-locally everything, then the cokernel of
`Subfunctor.relFreeMap u U` is Zariski-locally zero. -/
theorem isZariskiLocallyZero_cokernel_relFreeMap (ι : C ⥤ CommRingCat.{w'})
    {E Y : C ⥤ Type w} (u : E ⟶ Y) (U : Subfunctor Y)
    (hsurj : (Subfunctor.range u ⊔ U).IsZariskiLocallyTop ι) :
    IsZariskiLocallyZero ι (cokernel (Subfunctor.relFreeMap u U)) := by
  rw [isZariskiLocallyZero_iff]
  intro c s
  let πY := cokernel.π (Functor.whiskerRight U.ι AddCommGrpCat.free)
  let πC := cokernel.π (Subfunctor.relFreeMap u U)
  let H := zariskiLocallyZeroSubgroup ι (cokernel (Subfunctor.relFreeMap u U)) c
  let q : (cokernel (Subfunctor.relFreeMap u U)).obj c ⟶
      AddCommGrpCat.of ((cokernel (Subfunctor.relFreeMap u U)).obj c ⧸ H) :=
    AddCommGrpCat.ofHom (QuotientAddGroup.mk' H)
  have hcomp : πY.app c ≫ πC.app c ≫ q = 0 := AddCommGrpCat.free_hom_ext fun y ↦ by
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, AddCommGrpCat.zero_apply]
    refine (QuotientAddGroup.eq_zero_iff _).mpr fun m hm ↦ ?_
    obtain ⟨a, ha, h⟩ := (Subfunctor.isZariskiLocallyTop_iff ι _).mp hsurj c y m hm
    refine ⟨a, ha, fun d f hf ↦ ?_⟩
    rw [← NatTrans.naturality_apply πC f, ← NatTrans.naturality_apply πY f (AddCommGrpCat.freeMk y),
      Functor.comp_map, AddCommGrpCat.free_map_apply]
    rcases h d f hf with ⟨x, hx⟩ | hU
    · let πE := cokernel.π (Functor.whiskerRight (U.preimage u).ι AddCommGrpCat.free)
      have hfac := congrArg (fun g ↦ g.app d (AddCommGrpCat.freeMk x))
        (Subfunctor.cokernel_π_relFreeMap u U)
      have hcond := congrArg (fun g ↦ g.app d (πE.app d (AddCommGrpCat.freeMk x)))
        (cokernel.condition (Subfunctor.relFreeMap u U))
      simp only [NatTrans.comp_app, Functor.whiskerRight_app, ConcreteCategory.comp_apply,
        NatTrans.app_zero, AddCommGrpCat.zero_apply] at hfac hcond
      rw [AddCommGrpCat.free_map_apply] at hfac
      rw [← hx, ← hfac]
      exact hcond
    · have hcond := congrArg (fun g ↦ g.app d (AddCommGrpCat.freeMk ⟨Y.map f y, hU⟩))
        (cokernel.condition (Functor.whiskerRight U.ι AddCommGrpCat.free))
      simp only [NatTrans.comp_app, Functor.whiskerRight_app, ConcreteCategory.comp_apply,
        Subfunctor.ι_app, NatTrans.app_zero, AddCommGrpCat.zero_apply] at hcond
      rw [AddCommGrpCat.free_map_apply] at hcond
      simp only [TypeCat.hom_ofHom, TypeCat.Fun.coe_mk] at hcond
      rw [hcond, map_zero]
  have hq : q = 0 := (cancel_epi (πC.app c)).mp ((cancel_epi (πY.app c)).mp (by
    rw [hcomp, comp_zero, comp_zero]))
  have hqs : QuotientAddGroup.mk' H s = 0 := by
    have := congrArg (fun g ↦ g s) hq
    simpa [q] using this
  exact (QuotientAddGroup.eq_zero_iff s).mp hqs

/-- If `Subfunctor.sameClassLocus u U` is Zariski-locally everything, then two generators of
`ℤ[E(c)] / ℤ[(u⁻¹ U)(c)]` with the same image under `u` have Zariski-locally zero difference. -/
theorem sub_mem_zariskiLocallyZeroSubgroup_of_sameClassLocus (ι : C ⥤ CommRingCat.{w'})
    {E Y : C ⥤ Type w} (u : E ⟶ Y) (U : Subfunctor Y)
    (hinj : (Subfunctor.sameClassLocus u U).IsZariskiLocallyTop ι)
    {c : C} {x₁ x₂ : E.obj c} (hux : u.app c x₁ = u.app c x₂) :
    (cokernel.π (Functor.whiskerRight (U.preimage u).ι AddCommGrpCat.free)).app c
        (AddCommGrpCat.freeMk x₁) -
      (cokernel.π (Functor.whiskerRight (U.preimage u).ι AddCommGrpCat.free)).app c
        (AddCommGrpCat.freeMk x₂) ∈
      zariskiLocallyZeroSubgroup ι
        (cokernel (Functor.whiskerRight (U.preimage u).ι AddCommGrpCat.free)) c := by
  let πE := cokernel.π (Functor.whiskerRight (U.preimage u).ι AddCommGrpCat.free)
  intro m hm
  obtain ⟨a, ha, h⟩ := (Subfunctor.isZariskiLocallyTop_iff ι _).mp hinj c ⟨(x₁, x₂), hux⟩ m hm
  refine ⟨a, ha, fun d f hf ↦ ?_⟩
  rw [map_sub, ← NatTrans.naturality_apply πE f (AddCommGrpCat.freeMk x₁),
    ← NatTrans.naturality_apply πE f (AddCommGrpCat.freeMk x₂), Functor.comp_map,
    AddCommGrpCat.free_map_apply, AddCommGrpCat.free_map_apply]
  rcases h d f hf with heq | ⟨h₁, h₂⟩
  · have heq' : E.map f x₁ = E.map f x₂ := heq
    rw [heq', sub_self]
  · have h₁' : E.map f x₁ ∈ (U.preimage u).obj d := h₁
    have h₂' : E.map f x₂ ∈ (U.preimage u).obj d := h₂
    have hcond₁ := congrArg (fun g ↦ g.app d (AddCommGrpCat.freeMk ⟨E.map f x₁, h₁'⟩))
      (cokernel.condition (Functor.whiskerRight (U.preimage u).ι AddCommGrpCat.free))
    have hcond₂ := congrArg (fun g ↦ g.app d (AddCommGrpCat.freeMk ⟨E.map f x₂, h₂'⟩))
      (cokernel.condition (Functor.whiskerRight (U.preimage u).ι AddCommGrpCat.free))
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, ConcreteCategory.comp_apply,
      Subfunctor.ι_app, NatTrans.app_zero, AddCommGrpCat.zero_apply] at hcond₁ hcond₂
    rw [AddCommGrpCat.free_map_apply] at hcond₁ hcond₂
    simp only [TypeCat.hom_ofHom, TypeCat.Fun.coe_mk] at hcond₁ hcond₂
    rw [hcond₁, hcond₂, sub_self]

/-- If `Subfunctor.sameClassLocus u U` is Zariski-locally everything, then the quotient of
`(ℤ[E] / ℤ[u⁻¹ U])(c)` by its Zariski-locally zero subgroup factors through `(ℤ[Y] / ℤ[U])(c)`. -/
theorem exists_factor_relFreeMap_mod_zariskiLocallyZero (ι : C ⥤ CommRingCat.{w'})
    {E Y : C ⥤ Type w} (u : E ⟶ Y) (U : Subfunctor Y)
    (hinj : (Subfunctor.sameClassLocus u U).IsZariskiLocallyTop ι) (c : C) :
    ∃ ψ' : (cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free)).obj c ⟶
        AddCommGrpCat.of
          ((cokernel (Functor.whiskerRight (U.preimage u).ι AddCommGrpCat.free)).obj c ⧸
            zariskiLocallyZeroSubgroup ι
              (cokernel (Functor.whiskerRight (U.preimage u).ι AddCommGrpCat.free)) c),
      (Subfunctor.relFreeMap u U).app c ≫ ψ' =
        AddCommGrpCat.ofHom (QuotientAddGroup.mk' (zariskiLocallyZeroSubgroup ι
          (cokernel (Functor.whiskerRight (U.preimage u).ι AddCommGrpCat.free)) c)) := by
  classical
  let QE := cokernel (Functor.whiskerRight (U.preimage u).ι AddCommGrpCat.free)
  let πE : E ⋙ AddCommGrpCat.free ⟶ QE := cokernel.π _
  let πY := cokernel.π (Functor.whiskerRight U.ι AddCommGrpCat.free)
  let H := zariskiLocallyZeroSubgroup ι QE c
  let q : QE.obj c ⟶ AddCommGrpCat.of (QE.obj c ⧸ H) := AddCommGrpCat.ofHom (QuotientAddGroup.mk' H)
  let ψfun (y : Y.obj c) : AddCommGrpCat.of (QE.obj c ⧸ H) :=
    if h : ∃ x : E.obj c, u.app c x = y then q (πE.app c (AddCommGrpCat.freeMk h.choose)) else 0
  let ψ : (Y ⋙ AddCommGrpCat.free).obj c ⟶ AddCommGrpCat.of (QE.obj c ⧸ H) :=
    AddCommGrpCat.freeDesc ψfun
  have hψU : (Functor.whiskerRight U.ι AddCommGrpCat.free).app c ≫ ψ = 0 :=
    AddCommGrpCat.free_hom_ext fun y ↦ by
      rw [ConcreteCategory.comp_apply, Functor.whiskerRight_app, AddCommGrpCat.free_map_apply,
        Subfunctor.ι_app, AddCommGrpCat.zero_apply, AddCommGrpCat.freeDesc_apply]
      dsimp only [ψfun]
      split_ifs with h
      · have hxU : h.choose ∈ (U.preimage u).obj c := by
          rw [Subfunctor.preimage_obj, Set.mem_preimage, h.choose_spec]; exact y.property
        have hcond := congrArg (fun g ↦ g.app c (AddCommGrpCat.freeMk ⟨h.choose, hxU⟩))
          (cokernel.condition (Functor.whiskerRight (U.preimage u).ι AddCommGrpCat.free))
        simp only [NatTrans.comp_app, Functor.whiskerRight_app, ConcreteCategory.comp_apply,
          Subfunctor.ι_app, NatTrans.app_zero, AddCommGrpCat.zero_apply] at hcond
        rw [AddCommGrpCat.free_map_apply] at hcond
        simp only [TypeCat.hom_ofHom, TypeCat.Fun.coe_mk] at hcond
        rw [hcond, map_zero]
      · rfl
  let ev := (evaluation C AddCommGrpCat.{w}).obj c
  refine ⟨(PreservesCokernel.iso ev (Functor.whiskerRight U.ι AddCommGrpCat.free)).hom ≫
      cokernel.desc ((Functor.whiskerRight U.ι AddCommGrpCat.free).app c) ψ hψU,
    (cancel_epi (πE.app c)).mp <| AddCommGrpCat.free_hom_ext fun x ↦ ?_⟩
  have hπiso : πY.app c ≫
      (PreservesCokernel.iso ev (Functor.whiskerRight U.ι AddCommGrpCat.free)).hom =
      cokernel.π ((Functor.whiskerRight U.ι AddCommGrpCat.free).app c) := by
    rw [← Iso.eq_comp_inv, PreservesCokernel.iso_inv]; exact (π_comp_cokernelComparison _ ev).symm
  have hdesc := congrArg (fun g ↦ g.app c (AddCommGrpCat.freeMk x))
    (Subfunctor.cokernel_π_relFreeMap u U)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, ConcreteCategory.comp_apply] at hdesc
  rw [AddCommGrpCat.free_map_apply] at hdesc
  simp only [ConcreteCategory.comp_apply]
  rw [hdesc, ← ConcreteCategory.comp_apply (πY.app c), hπiso, ← ConcreteCategory.comp_apply,
    cokernel.π_desc, AddCommGrpCat.freeDesc_apply]
  dsimp only [ψfun]; split_ifs with hex
  · rw [← sub_eq_zero, ← map_sub]; exact (QuotientAddGroup.eq_zero_iff _).mpr
      (sub_mem_zariskiLocallyZeroSubgroup_of_sameClassLocus ι u U hinj hex.choose_spec)
  · exact absurd ⟨x, rfl⟩ hex

/-- If `Subfunctor.sameClassLocus u U` is Zariski-locally everything, then the kernel of
`Subfunctor.relFreeMap u U` is Zariski-locally zero. -/
theorem isZariskiLocallyZero_kernel_relFreeMap (ι : C ⥤ CommRingCat.{w'})
    {E Y : C ⥤ Type w} (u : E ⟶ Y) (U : Subfunctor Y)
    (hinj : (Subfunctor.sameClassLocus u U).IsZariskiLocallyTop ι) :
    IsZariskiLocallyZero ι (kernel (Subfunctor.relFreeMap u U)) := by
  intro c k
  obtain ⟨ψ', hfac⟩ := exists_factor_relFreeMap_mod_zariskiLocallyZero ι u U hinj c
  have hker := congrArg (fun g ↦ g.app c k) (kernel.condition (Subfunctor.relFreeMap u U))
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, NatTrans.app_zero,
    AddCommGrpCat.zero_apply] at hker
  have hqzero : (AddCommGrpCat.ofHom (QuotientAddGroup.mk' (zariskiLocallyZeroSubgroup ι
      (cokernel (Functor.whiskerRight (U.preimage u).ι AddCommGrpCat.free)) c)))
      ((kernel.ι (Subfunctor.relFreeMap u U)).app c k) = 0 := by
    rw [← hfac, ConcreteCategory.comp_apply, hker, map_zero]
  have hkH := (QuotientAddGroup.eq_zero_iff _).mp hqzero
  intro m hm
  obtain ⟨a, ha, h⟩ := hkH m hm
  refine ⟨a, ha, fun d f hf ↦ (AddCommGrpCat.mono_iff_injective
    ((kernel.ι (Subfunctor.relFreeMap u U)).app d)).mp inferInstance ?_⟩
  rw [NatTrans.naturality_apply (kernel.ι (Subfunctor.relFreeMap u U)) f k, h d f hf, map_zero]

/-- **Zariski excision for relative functor cohomology.** If `Subfunctor.range u ⊔ U` and
`Subfunctor.sameClassLocus u U` are Zariski-locally everything, then `Subfunctor.relFreeMap u U`
is an `Ext`-equivalence for every coefficient functor `F` for which every Zariski-locally
everything subfunctor is dense. -/
theorem isExtEquivFor_relFreeMap_of_isZariskiLocallyTop (ι : C ⥤ CommRingCat.{w'})
    [HasExt.{t} (C ⥤ AddCommGrpCat.{max u v w})]
    [EnoughInjectives (C ⥤ AddCommGrpCat.{max u v w})]
    {F : C ⥤ AddCommGrpCat.{max u v w}}
    (hF : ∀ ⦃Y : C ⥤ Type (max u v w)⦄ (U : Subfunctor Y),
      U.IsZariskiLocallyTop ι → U.IsDenseFor.{t} F)
    {E Y : C ⥤ Type (max u v w)} (u : E ⟶ Y) (U : Subfunctor Y)
    (hsurj : (Subfunctor.range u ⊔ U).IsZariskiLocallyTop ι)
    (hinj : (Subfunctor.sameClassLocus u U).IsZariskiLocallyTop ι) :
    IsExtEquivFor.{t} F (Subfunctor.relFreeMap u U) :=
  isExtEquivFor_of_isZariskiLocallyZero ι hF (Subfunctor.relFreeMap u U)
    (isZariskiLocallyZero_kernel_relFreeMap ι u U hinj)
    (isZariskiLocallyZero_cokernel_relFreeMap ι u U hsurj)

/-- **Excision for the finite Leray–Hirsch property.** Along a functor `g : C' ⥤ C` and a
Zariski-locally bijective map of pairs `(E, u⁻¹ U) ⟶ (Y, U)`, if every Zariski-locally everything
subfunctor is dense for `L` (along `ι`) and for `F` (along `g ⋙ ι`), then `IsFiniteLerayHirsch`
holds for `ℤ[E] / ℤ[u⁻¹ U]` if and only if it holds for `ℤ[Y] / ℤ[U]`. -/
theorem Abelian.TotalExt.isFiniteLerayHirsch_relFree_iff_of_isZariskiLocallyTop
    {C' : Type u'} [Category.{v'} C'] (g : C' ⥤ C) (ι : C ⥤ CommRingCat.{w'})
    [HasExt.{t} (C ⥤ AddCommGrpCat.{max u v u' v' w})]
    [EnoughInjectives (C ⥤ AddCommGrpCat.{max u v u' v' w})]
    [HasExt.{t'} (C' ⥤ AddCommGrpCat.{max u v u' v' w})]
    [EnoughInjectives (C' ⥤ AddCommGrpCat.{max u v u' v' w})]
    {I : Type uI} {L : C ⥤ AddCommGrpCat.{max u v u' v' w}}
    {F : C' ⥤ AddCommGrpCat.{max u v u' v' w}}
    (hL : ∀ ⦃Y : C ⥤ Type (max u v u' v' w)⦄ (U : Subfunctor Y),
      U.IsZariskiLocallyTop ι → U.IsDenseFor.{t} L)
    (hF : ∀ ⦃Y : C' ⥤ Type (max u v u' v' w)⦄ (U : Subfunctor Y),
      U.IsZariskiLocallyTop (g ⋙ ι) → U.IsDenseFor.{t'} F)
    (θ : I → TotalExt.{t'} (g ⋙ L) F)
    {E Y : C ⥤ Type (max u v u' v' w)} (u : E ⟶ Y) (U : Subfunctor Y)
    (hsurj : (Subfunctor.range u ⊔ U).IsZariskiLocallyTop ι)
    (hinj : (Subfunctor.sameClassLocus u U).IsZariskiLocallyTop ι) :
    TotalExt.IsFiniteLerayHirsch ((Functor.whiskeringLeft C' C _).obj g) θ
        (cokernel (Functor.whiskerRight (U.preimage u).ι AddCommGrpCat.free)) ↔
      TotalExt.IsFiniteLerayHirsch ((Functor.whiskeringLeft C' C _).obj g) θ
        (cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free)) := by
  let Φ := (Functor.whiskeringLeft C' C AddCommGrpCat.{max u v u' v' w}).obj g
  have hLbij : Function.Bijective
      (TotalExt.comp (Z := L) (TotalExt.mk₀.{t} (Subfunctor.relFreeMap u U))) :=
    (isExtEquivFor_iff_bijective_totalExt_mk₀_comp (Subfunctor.relFreeMap u U)).mp
      (isExtEquivFor_relFreeMap_of_isZariskiLocallyTop.{t, max u' v' w, w', v, u}
        ι hL u U hsurj hinj)
  have hFbij : Function.Bijective
      (TotalExt.comp (Z := F) (TotalExt.mk₀.{t'} (Φ.map (Subfunctor.relFreeMap u U)))) := by
    have hker : IsZariskiLocallyZero (g ⋙ ι) (kernel (Φ.map (Subfunctor.relFreeMap u U))) := by
      have hk := isZariskiLocallyZero_kernel_relFreeMap ι u U hinj
      intro c' s m hm
      obtain ⟨a, ha, h⟩ := hk (g.obj c')
        ((PreservesKernel.iso Φ (Subfunctor.relFreeMap u U)).inv.app c' s) m hm
      refine ⟨a, ha, fun d' f hf ↦
        (AddCommGrpCat.mono_iff_injective
          ((PreservesKernel.iso Φ (Subfunctor.relFreeMap u U)).inv.app d')).mp inferInstance ?_⟩
      rw [NatTrans.naturality_apply (PreservesKernel.iso Φ _).inv f s]
      dsimp only [Φ, Functor.whiskeringLeft_obj_obj, Functor.comp_map]
      rw [h (g.obj d') (g.map f) hf, map_zero]
    have hcok : IsZariskiLocallyZero (g ⋙ ι) (cokernel (Φ.map (Subfunctor.relFreeMap u U))) := by
      have hc := isZariskiLocallyZero_cokernel_relFreeMap ι u U hsurj
      intro c' s m hm
      obtain ⟨a, ha, h⟩ := hc (g.obj c')
        ((PreservesCokernel.iso Φ (Subfunctor.relFreeMap u U)).inv.app c' s) m hm
      refine ⟨a, ha, fun d' f hf ↦
        (AddCommGrpCat.mono_iff_injective
          ((PreservesCokernel.iso Φ (Subfunctor.relFreeMap u U)).inv.app d')).mp inferInstance ?_⟩
      rw [NatTrans.naturality_apply (PreservesCokernel.iso Φ _).inv f s]
      dsimp only [Φ, Functor.whiskeringLeft_obj_obj, Functor.comp_map]
      rw [h (g.obj d') (g.map f) hf, map_zero]
    exact (isExtEquivFor_iff_bijective_totalExt_mk₀_comp _).mp
      (isExtEquivFor_of_isZariskiLocallyZero.{t', max u v w, w', v', u'}
        (g ⋙ ι) hF _ hker hcok)
  exact (TotalExt.isFiniteLerayHirsch_iff_of_bijective Φ θ
    (TotalExt.mk₀.{t} (Subfunctor.relFreeMap u U)) hLbij
    (by rwa [TotalExt.map_mk₀])).symm

end Excision

end CategoryTheory
