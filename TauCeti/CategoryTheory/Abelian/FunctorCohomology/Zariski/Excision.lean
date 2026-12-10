/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import TauCeti.Algebra.Homology.Ext.FiniteLerayHirsch
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Zariski.Descent
public import TauCeti.CategoryTheory.Subfunctor.Annihilator
public import TauCeti.CategoryTheory.Subfunctor.Pullback

import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Subfunctor.Equalizer
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Dense

/-!
# Zariski excision for functor cohomology and the finite Leray–Hirsch property

Let `C` be a category equipped with a functor `ι : C ⥤ CommRingCat`. A functor
`N : C ⥤ AddCommGrpCat` is *Zariski-locally zero* (`CategoryTheory.IsZariskiLocallyZero ι N`) if
every section `s ∈ N(c)` vanishes after inverting some element outside any given maximal ideal of
`ι(c)`.

We prove that for every coefficient functor `F` with Zariski descent
(`CategoryTheory.HasZariskiDescent ι F`):

* `CategoryTheory.subsingleton_ext_of_isZariskiLocallyZero`: if `N` is Zariski-locally zero, then
  `Extⁿ(N, F)` vanishes in every degree `n`.
* `CategoryTheory.isExtEquivFor_of_isZariskiLocallyZero`: a morphism `α : M ⟶ N` whose kernel and
  cokernel are Zariski-locally zero induces bijections `Extⁿ(N, F) → Extⁿ(M, F)` in every degree.
* `CategoryTheory.isExtEquivFor_relFreeMap_of_isZariskiLocallyTop`: for a morphism `u : E ⟶ Y` of
  set-valued functors and a subfunctor `U : Subfunctor Y`, if `Subfunctor.range u ⊔ U` and the
  same-class locus `CategoryTheory.Subfunctor.sameClassLocus u U` on the kernel pair
  `u.kernelPair` are Zariski-locally everything, then the induced map
  `ℤ[E] / ℤ[u⁻¹ U] ⟶ ℤ[Y] / ℤ[U]` is an `Ext`-equivalence for `F`.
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

/-- The subgroup of sections of `N(c)` whose annihilator subfunctor is Zariski-locally everything
for `ι`. -/
def zariskiLocallyZeroSubgroup (N : C ⥤ AddCommGrpCat.{w}) (c : C) : AddSubgroup (N.obj c) where
  carrier := {s | (N.annihilatorSubfunctor.{0} s).IsZariskiLocallyTop ι}
  zero_mem' :=
    Subfunctor.isZariskiLocallyTop_top.mono (Functor.annihilatorSubfunctor_zero N c).ge
  add_mem' ha hb := (ha.inf hb).mono (Functor.inf_le_annihilatorSubfunctor_add N _ _)
  neg_mem' ha := ha.mono (Functor.annihilatorSubfunctor_neg N _).ge

/-- Membership in `zariskiLocallyZeroSubgroup ι N c`. -/
@[simp]
theorem mem_zariskiLocallyZeroSubgroup_iff (N : C ⥤ AddCommGrpCat.{w}) (c : C) (s : N.obj c) :
    s ∈ zariskiLocallyZeroSubgroup ι N c ↔ (N.annihilatorSubfunctor.{0} s).IsZariskiLocallyTop ι :=
  Iff.rfl

/-- If `N` is Zariski-locally zero for `ι`, then the annihilator subfunctor of every section
`s : N.obj c` is Zariski-locally everything. -/
theorem IsZariskiLocallyZero.isZariskiLocallyTop_annihilatorSubfunctor
    {ι : C ⥤ CommRingCat.{w'}} {N : C ⥤ AddCommGrpCat.{w}}
    (hN : IsZariskiLocallyZero ι N) (c : C) (s : N.obj c) :
    (N.annihilatorSubfunctor.{t} s).IsZariskiLocallyTop ι :=
  (Subfunctor.isZariskiLocallyTop_iff ι _).mpr fun d f m hm ↦ by
    obtain ⟨a, ha, h⟩ := hN d (N.map f.down s) m hm
    refine ⟨a, ha, fun d' g hg ↦ (N.mem_annihilatorSubfunctor_iff s _).mpr ?_⟩
    have hmap : ((uliftCoyoneda.{t}.obj (Opposite.op c)).map g f).down = f.down ≫ g := rfl
    rw [hmap, Functor.map_comp, ConcreteCategory.comp_apply]
    exact h d' g hg

/-- `N` is Zariski-locally zero iff every section at every object lies in
`zariskiLocallyZeroSubgroup ι N c`. -/
theorem isZariskiLocallyZero_iff (N : C ⥤ AddCommGrpCat.{w}) :
    IsZariskiLocallyZero ι N ↔ ∀ (c : C) (s : N.obj c), s ∈ zariskiLocallyZeroSubgroup ι N c := by
  refine ⟨fun hN c s ↦ hN.isZariskiLocallyTop_annihilatorSubfunctor c s, fun h c s m hm ↦ ?_⟩
  obtain ⟨a, ha, hf⟩ := (Subfunctor.isZariskiLocallyTop_iff ι _).mp (h c s) c ⟨𝟙 c⟩ m hm
  refine ⟨a, ha, fun d f hfa ↦ ?_⟩
  have h0 := (N.mem_annihilatorSubfunctor_iff s _).mp (hf d f hfa)
  have hmap : ((uliftCoyoneda.{0}.obj (Opposite.op c)).map f ⟨𝟙 c⟩).down = 𝟙 c ≫ f := rfl
  rwa [hmap, Category.id_comp] at h0

/-- If the quotient map `N(c) ⟶ N(c) ⧸ zariskiLocallyZeroSubgroup ι N c` is zero for every `c`,
then `N` is Zariski-locally zero. -/
private theorem isZariskiLocallyZero_of_forall_mk'_eq_zero {N : C ⥤ AddCommGrpCat.{w}}
    (h : ∀ c, AddCommGrpCat.ofHom (QuotientAddGroup.mk' (zariskiLocallyZeroSubgroup ι N c)) = 0) :
    IsZariskiLocallyZero ι N := by
  rw [isZariskiLocallyZero_iff]
  intro c s
  refine (QuotientAddGroup.eq_zero_iff s).mp ?_
  have hs := DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (h c)) s
  simp only [AddCommGrpCat.hom_ofHom, AddCommGrpCat.hom_zero, AddMonoidHom.zero_apply] at hs
  exact hs

/-- A subobject of a Zariski-locally zero functor is Zariski-locally zero. -/
theorem IsZariskiLocallyZero.of_mono {ι : C ⥤ CommRingCat.{w'}} {M N : C ⥤ AddCommGrpCat.{w}}
    (p : M ⟶ N) [Mono p] (hN : IsZariskiLocallyZero ι N) : IsZariskiLocallyZero ι M :=
  (isZariskiLocallyZero_iff ι M).mpr fun c s ↦ by
    rw [mem_zariskiLocallyZeroSubgroup_iff, ← p.annihilatorSubfunctor_app_of_mono s]
    exact hN.isZariskiLocallyTop_annihilatorSubfunctor c (p.app c s)

/-- A quotient of a Zariski-locally zero functor is Zariski-locally zero. -/
theorem IsZariskiLocallyZero.of_epi {ι : C ⥤ CommRingCat.{w'}} {M N : C ⥤ AddCommGrpCat.{w}}
    (p : M ⟶ N) [Epi p] (hM : IsZariskiLocallyZero ι M) : IsZariskiLocallyZero ι N :=
  (isZariskiLocallyZero_iff ι N).mpr fun c s ↦ by
    obtain ⟨t, rfl⟩ := (AddCommGrpCat.epi_iff_surjective (p.app c)).mp inferInstance s
    exact (hM.isZariskiLocallyTop_annihilatorSubfunctor c t).mono (p.annihilatorSubfunctor_le_app t)

/-- Restricting along `g : C' ⥤ C` preserves being Zariski-locally zero. -/
theorem IsZariskiLocallyZero.whiskerLeft {ι : C ⥤ CommRingCat.{w'}}
    {C' : Type u'} [Category.{v'} C'] (g : C' ⥤ C) {N : C ⥤ AddCommGrpCat.{w}}
    (hN : IsZariskiLocallyZero ι N) :
    IsZariskiLocallyZero (g ⋙ ι) (g ⋙ N) := fun c' s m hm ↦ by
  obtain ⟨a, ha, h⟩ := hN (g.obj c') s m hm
  exact ⟨a, ha, fun d' f hf ↦ h (g.obj d') (g.map f) hf⟩

/-- If `N` is Zariski-locally zero for `ι` and `F` has Zariski descent, then `Extⁿ(N, F)` vanishes
in every degree `n`. -/
theorem subsingleton_ext_of_isZariskiLocallyZero
    [HasExt.{t} (C ⥤ AddCommGrpCat.{max u v w})]
    {F : C ⥤ AddCommGrpCat.{max u v w}} (hF : HasZariskiDescent.{t} ι F)
    {N : C ⥤ AddCommGrpCat.{max u v w}} (hN : IsZariskiLocallyZero ι N) (n : ℕ) :
    Subsingleton (Ext.{t} N F n) :=
  subsingleton_ext_of_forall_isDenseFor_annihilatorSubfunctor
    (fun d s ↦ (hasZariskiDescent_iff ι F).mp hF _
      (hN.isZariskiLocallyTop_annihilatorSubfunctor d s)) n

/-- If the kernel and cokernel of `α : M ⟶ N` are Zariski-locally zero for `ι`, then `α` is an
`Ext`-equivalence for every coefficient functor `F` with Zariski descent. -/
theorem isExtEquivFor_of_isZariskiLocallyZero
    [HasExt.{t} (C ⥤ AddCommGrpCat.{max u v w})]
    {F : C ⥤ AddCommGrpCat.{max u v w}} (hF : HasZariskiDescent.{t} ι F)
    {M N : C ⥤ AddCommGrpCat.{max u v w}} (α : M ⟶ N)
    (hker : IsZariskiLocallyZero ι (kernel α))
    (hcoker : IsZariskiLocallyZero ι (cokernel α)) :
    IsExtEquivFor.{t} F α := by
  have hker_sub (n : ℕ) : Subsingleton (Ext.{t} (kernel α) F n) :=
    subsingleton_ext_of_isZariskiLocallyZero ι hF hker n
  have hcok_sub (n : ℕ) : Subsingleton (Ext.{t} (cokernel α) F n) :=
    subsingleton_ext_of_isZariskiLocallyZero ι hF hcoker n
  have hK_sub (n : ℕ) : Subsingleton (Ext.{t} (kernel (factorThruImage α)) F n) := by
    have := hker_sub n
    exact ((isExtEquivFor_of_isIso (kernelFactorThruImage α).inv).bijective n).injective
      |>.subsingleton
  have h₁ : IsExtEquivFor.{t} F (factorThruImage α) :=
    isExtEquivFor_g_of_shortExact (TauCeti.kernelSequence_shortExact (factorThruImage α)) hK_sub
  have h₂ : IsExtEquivFor.{t} F (Limits.image.ι α) :=
    (isExtEquivFor_iff_of_shortExact (ShortComplex.shortExact_image_ι_cokernel_π α)).mpr hcok_sub
  rw [← Limits.image.fac α]
  exact h₁.comp h₂

end ZariskiLocallyZero

section Excision

variable {C : Type u} [Category.{v} C]

/-- The subfunctor of the kernel pair `u.kernelPair` consisting of pairs `(a, b)` with the same
image under `u` that have the same class modulo `u⁻¹ U` (either `a = b`, or both lie in `u⁻¹ U`). -/
def Subfunctor.sameClassLocus {E Y : C ⥤ Type w} (u : E ⟶ Y) (U : Subfunctor Y) :
    Subfunctor u.kernelPair :=
  let p₁ : u.kernelPair ⟶ E := { app _ := TypeCat.ofHom fun p ↦ p.val.fst }
  let p₂ : u.kernelPair ⟶ E := { app _ := TypeCat.ofHom fun p ↦ p.val.snd }
  Subfunctor.equalizer ((⊤ : Subfunctor u.kernelPair).ι ≫ p₁)
      ((⊤ : Subfunctor u.kernelPair).ι ≫ p₂) ⊔ U.preimage (p₁ ≫ u)

/-- Membership in `Subfunctor.sameClassLocus u U`. -/
@[simp]
theorem Subfunctor.mem_sameClassLocus_iff {E Y : C ⥤ Type w} (u : E ⟶ Y) (U : Subfunctor Y)
    {c : C} (p : u.kernelPair.obj c) :
    p ∈ (Subfunctor.sameClassLocus u U).obj c ↔
      p.val.fst = p.val.snd ∨ (u.app c p.val.fst ∈ U.obj c ∧ u.app c p.val.snd ∈ U.obj c) := by
  let p₁ : u.kernelPair ⟶ E := { app _ := TypeCat.ofHom fun p ↦ p.val.fst }
  let p₂ : u.kernelPair ⟶ E := { app _ := TypeCat.ofHom fun p ↦ p.val.snd }
  have heq : p ∈ (Subfunctor.equalizer ((⊤ : Subfunctor u.kernelPair).ι ≫ p₁)
      ((⊤ : Subfunctor u.kernelPair).ι ≫ p₂)).obj c ↔ p.val.fst = p.val.snd :=
    Subfunctor.mem_equalizer_iff ((⊤ : Subfunctor u.kernelPair).ι ≫ p₁)
      ((⊤ : Subfunctor u.kernelPair).ι ≫ p₂) ⟨p, trivial⟩
  have hpre : p ∈ (U.preimage (p₁ ≫ u)).obj c ↔
      u.app c p.val.fst ∈ U.obj c ∧ u.app c p.val.snd ∈ U.obj c := by
    simp only [Subfunctor.preimage_obj, Set.mem_preimage, NatTrans.comp_app,
      ConcreteCategory.comp_apply, p₁, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk]
    exact ⟨fun h ↦ ⟨h, p.property ▸ h⟩, And.left⟩
  simpa only [Subfunctor.sameClassLocus, Subfunctor.max_obj, Set.mem_union] using
    or_congr heq hpre

/-- If `u : E ⟶ Y` is componentwise injective, then `Subfunctor.sameClassLocus u U` is
Zariski-locally everything. -/
theorem Subfunctor.isZariskiLocallyTop_sameClassLocus_of_injective (ι : C ⥤ CommRingCat.{w'})
    {E Y : C ⥤ Type w} (u : E ⟶ Y) (U : Subfunctor Y)
    (hu : ∀ c : C, Function.Injective (u.app c)) :
    (Subfunctor.sameClassLocus u U).IsZariskiLocallyTop ι :=
  Subfunctor.isZariskiLocallyTop_top.mono fun c p _ ↦
    (Subfunctor.mem_sameClassLocus_iff u U p).2 (Or.inl (hu c p.property))

/-- If `Subfunctor.range u ⊔ U` is Zariski-locally everything, then the cokernel of
`Subfunctor.relFreeMap u U` is Zariski-locally zero. -/
theorem isZariskiLocallyZero_cokernel_relFreeMap (ι : C ⥤ CommRingCat.{w'})
    {E Y : C ⥤ Type w} (u : E ⟶ Y) (U : Subfunctor Y)
    (hsurj : (Subfunctor.range u ⊔ U).IsZariskiLocallyTop ι) :
    IsZariskiLocallyZero ι (cokernel (Subfunctor.relFreeMap u U)) :=
  isZariskiLocallyZero_of_forall_mk'_eq_zero ι fun c ↦ by
    let πY := cokernel.π (Functor.whiskerRight U.ι AddCommGrpCat.free)
    let πC := cokernel.π (Subfunctor.relFreeMap u U)
    refine (cancel_epi (πC.app c)).mp ((cancel_epi (πY.app c)).mp ?_)
    rw [comp_zero, comp_zero]
    refine AddCommGrpCat.free_hom_ext fun y ↦ ?_
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, AddCommGrpCat.zero_apply]
    refine (QuotientAddGroup.eq_zero_iff _).mpr
      ((mem_zariskiLocallyZeroSubgroup_iff ι _ _ _).mpr
        ((Subfunctor.isZariskiLocallyTop_iff ι _).mpr fun d₀ f₀ m hm ↦ ?_))
    obtain ⟨a, ha, h⟩ := (Subfunctor.isZariskiLocallyTop_iff ι _).mp hsurj d₀ (Y.map f₀.down y) m hm
    refine ⟨a, ha, fun d f hf ↦ ?_⟩
    rw [Functor.mem_annihilatorSubfunctor_iff]
    have hmap : ((uliftCoyoneda.{0}.obj (Opposite.op c)).map f f₀).down = f₀.down ≫ f := rfl
    rw [hmap, ← NatTrans.naturality_apply πC,
      ← NatTrans.naturality_apply πY _ (AddCommGrpCat.freeMk y), Functor.comp_map,
      AddCommGrpCat.free_map_apply, Functor.map_comp, ConcreteCategory.comp_apply]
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
    · rw [U.cokernel_π_free_app_freeMk_of_mem hU, map_zero]

/-- If `Subfunctor.sameClassLocus u U` is Zariski-locally everything, then two generators of
`ℤ[E(c)] / ℤ[(u⁻¹ U)(c)]` with the same image under `u` have Zariski-locally zero difference. -/
private theorem sub_mem_zariskiLocallyZeroSubgroup_of_sameClassLocus (ι : C ⥤ CommRingCat.{w'})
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
  rw [mem_zariskiLocallyZeroSubgroup_iff, Subfunctor.isZariskiLocallyTop_iff]
  intro d₀ f₀ m hm
  let p : u.kernelPair.obj c := ⟨(x₁, x₂), hux⟩
  obtain ⟨a, ha, h⟩ :=
    (Subfunctor.isZariskiLocallyTop_iff ι _).mp hinj d₀ (u.kernelPair.map f₀.down p) m hm
  refine ⟨a, ha, fun d f hf ↦ ?_⟩
  rw [Functor.mem_annihilatorSubfunctor_iff]
  have hmap : ((uliftCoyoneda.{0}.obj (Opposite.op c)).map f f₀).down = f₀.down ≫ f := rfl
  rw [hmap, map_sub, ← NatTrans.naturality_apply πE _ (AddCommGrpCat.freeMk x₁),
    ← NatTrans.naturality_apply πE _ (AddCommGrpCat.freeMk x₂), Functor.comp_map,
    AddCommGrpCat.free_map_apply, AddCommGrpCat.free_map_apply]
  have hp := (Subfunctor.mem_sameClassLocus_iff u U _).mp (h d f hf)
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp] at hp
  rcases hp with heq | ⟨h₁, h₂⟩
  · simp only [NatTrans.kernelPair_map_apply] at heq
    rw [heq, sub_self]
  · simp only [NatTrans.kernelPair_map_apply] at h₁ h₂
    rw [(U.preimage u).cokernel_π_free_app_freeMk_of_mem h₁,
      (U.preimage u).cokernel_π_free_app_freeMk_of_mem h₂, sub_self]

/-- If `Subfunctor.sameClassLocus u U` is Zariski-locally everything, then the quotient of
`(ℤ[E] / ℤ[u⁻¹ U])(c)` by its Zariski-locally zero subgroup factors through `(ℤ[Y] / ℤ[U])(c)`. -/
private theorem exists_factor_relFreeMap_mod_zariskiLocallyZero (ι : C ⥤ CommRingCat.{w'})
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
        rw [(U.preimage u).cokernel_π_free_app_freeMk_of_mem hxU, map_zero]
      · rfl
  let ev := (evaluation C AddCommGrpCat.{w}).obj c
  refine ⟨(PreservesCokernel.iso ev (Functor.whiskerRight U.ι AddCommGrpCat.free)).hom ≫
      cokernel.desc (ev.map (Functor.whiskerRight U.ι AddCommGrpCat.free)) ψ hψU,
    (cancel_epi (πE.app c)).mp <| AddCommGrpCat.free_hom_ext fun x ↦ ?_⟩
  have hdesc := congrArg (fun g ↦ g.app c (AddCommGrpCat.freeMk x))
    (Subfunctor.cokernel_π_relFreeMap u U)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, ConcreteCategory.comp_apply] at hdesc
  rw [AddCommGrpCat.free_map_apply] at hdesc
  simp only [ConcreteCategory.comp_apply]
  rw [hdesc, ← ConcreteCategory.comp_apply (πY.app c),
    ← evaluation_obj_map (C := C) (D := AddCommGrpCat.{w}) c πY,
    PreservesCokernel.π_iso_hom ev (Functor.whiskerRight U.ι AddCommGrpCat.free),
    ← ConcreteCategory.comp_apply, cokernel.π_desc, AddCommGrpCat.freeDesc_apply]
  dsimp only [ψfun]; split_ifs with hex
  · rw [← sub_eq_zero, ← map_sub]; exact (QuotientAddGroup.eq_zero_iff _).mpr
      (sub_mem_zariskiLocallyZeroSubgroup_of_sameClassLocus ι u U hinj hex.choose_spec)
  · exact absurd ⟨x, rfl⟩ hex

/-- If `Subfunctor.sameClassLocus u U` is Zariski-locally everything, then the kernel of
`Subfunctor.relFreeMap u U` is Zariski-locally zero. -/
theorem isZariskiLocallyZero_kernel_relFreeMap (ι : C ⥤ CommRingCat.{w'})
    {E Y : C ⥤ Type w} (u : E ⟶ Y) (U : Subfunctor Y)
    (hinj : (Subfunctor.sameClassLocus u U).IsZariskiLocallyTop ι) :
    IsZariskiLocallyZero ι (kernel (Subfunctor.relFreeMap u U)) :=
  (isZariskiLocallyZero_iff ι _).mpr fun c k ↦ by
    obtain ⟨ψ', hfac⟩ := exists_factor_relFreeMap_mod_zariskiLocallyZero ι u U hinj c
    have hker := congrArg (fun g ↦ g.app c k) (kernel.condition (Subfunctor.relFreeMap u U))
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, NatTrans.app_zero,
      AddCommGrpCat.zero_apply] at hker
    have hqzero : (AddCommGrpCat.ofHom (QuotientAddGroup.mk' (zariskiLocallyZeroSubgroup ι
        (cokernel (Functor.whiskerRight (U.preimage u).ι AddCommGrpCat.free)) c)))
        ((kernel.ι (Subfunctor.relFreeMap u U)).app c k) = 0 := by
      rw [← hfac, ConcreteCategory.comp_apply, hker, map_zero]
    rw [mem_zariskiLocallyZeroSubgroup_iff,
      ← (kernel.ι (Subfunctor.relFreeMap u U)).annihilatorSubfunctor_app_of_mono k]
    exact (mem_zariskiLocallyZeroSubgroup_iff ι _ _ _).mp
      ((QuotientAddGroup.eq_zero_iff _).mp hqzero)

/-- **Zariski excision for relative functor cohomology.** If `Subfunctor.range u ⊔ U` and
`Subfunctor.sameClassLocus u U` are Zariski-locally everything, then `Subfunctor.relFreeMap u U`
is an `Ext`-equivalence for every coefficient functor `F` with Zariski descent. -/
theorem isExtEquivFor_relFreeMap_of_isZariskiLocallyTop (ι : C ⥤ CommRingCat.{w'})
    [HasExt.{t} (C ⥤ AddCommGrpCat.{max u v w})]
    {F : C ⥤ AddCommGrpCat.{max u v w}} (hF : HasZariskiDescent.{t} ι F)
    {E Y : C ⥤ Type (max u v w)} (u : E ⟶ Y) (U : Subfunctor Y)
    (hsurj : (Subfunctor.range u ⊔ U).IsZariskiLocallyTop ι)
    (hinj : (Subfunctor.sameClassLocus u U).IsZariskiLocallyTop ι) :
    IsExtEquivFor.{t} F (Subfunctor.relFreeMap u U) :=
  isExtEquivFor_of_isZariskiLocallyZero ι hF (Subfunctor.relFreeMap u U)
    (isZariskiLocallyZero_kernel_relFreeMap ι u U hinj)
    (isZariskiLocallyZero_cokernel_relFreeMap ι u U hsurj)

/-- **Excision for the finite Leray–Hirsch property.** Along a functor `g : C' ⥤ C` and a
Zariski-locally bijective map of pairs `(E, u⁻¹ U) ⟶ (Y, U)`, if `L` has Zariski descent along `ι`
and `F` has Zariski descent along `g ⋙ ι`, then `IsFiniteLerayHirsch` holds for
`ℤ[E] / ℤ[u⁻¹ U]` if and only if it holds for `ℤ[Y] / ℤ[U]`. -/
theorem Abelian.TotalExt.isFiniteLerayHirsch_relFree_iff_of_isZariskiLocallyTop
    {C' : Type u'} [Category.{v'} C'] (g : C' ⥤ C) (ι : C ⥤ CommRingCat.{w'})
    [HasExt.{t} (C ⥤ AddCommGrpCat.{max u v u' v' w})]
    [HasExt.{t'} (C' ⥤ AddCommGrpCat.{max u v u' v' w})]
    {I : Type uI} {L : C ⥤ AddCommGrpCat.{max u v u' v' w}}
    {F : C' ⥤ AddCommGrpCat.{max u v u' v' w}}
    (hL : HasZariskiDescent.{t} ι L)
    (hF : HasZariskiDescent.{t'} (g ⋙ ι) F)
    (θ : I → TotalExt.{t'} (g ⋙ L) F)
    {E Y : C ⥤ Type (max u v u' v' w)} (u : E ⟶ Y) (U : Subfunctor Y)
    (hsurj : (Subfunctor.range u ⊔ U).IsZariskiLocallyTop ι)
    (hinj : (Subfunctor.sameClassLocus u U).IsZariskiLocallyTop ι) :
    TotalExt.IsFiniteLerayHirsch ((Functor.whiskeringLeft C' C _).obj g) θ
        (cokernel (Functor.whiskerRight (U.preimage u).ι AddCommGrpCat.free)) ↔
      TotalExt.IsFiniteLerayHirsch ((Functor.whiskeringLeft C' C _).obj g) θ
        (cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free)) := by
  let Φ := (Functor.whiskeringLeft C' C AddCommGrpCat.{max u v u' v' w}).obj g
  -- Explicit universes are required because Lean cannot solve `max u v ?w = max u v u' v' w`.
  have hLbij : Function.Bijective
      (TotalExt.comp (Z := L) (TotalExt.mk₀.{t} (Subfunctor.relFreeMap u U))) :=
    (isExtEquivFor_iff_bijective_totalExt_mk₀_comp (Subfunctor.relFreeMap u U)).mp
      (isExtEquivFor_relFreeMap_of_isZariskiLocallyTop.{t, max u' v' w, w', v, u}
        ι hL u U hsurj hinj)
  have hker : IsZariskiLocallyZero (g ⋙ ι) (kernel (Φ.map (Subfunctor.relFreeMap u U))) :=
    ((isZariskiLocallyZero_kernel_relFreeMap ι u U hinj).whiskerLeft g).of_mono
      (PreservesKernel.iso Φ (Subfunctor.relFreeMap u U)).inv
  have hcok : IsZariskiLocallyZero (g ⋙ ι) (cokernel (Φ.map (Subfunctor.relFreeMap u U))) :=
    ((isZariskiLocallyZero_cokernel_relFreeMap ι u U hsurj).whiskerLeft g).of_mono
      (PreservesCokernel.iso Φ (Subfunctor.relFreeMap u U)).inv
  have hFbij : Function.Bijective
      (TotalExt.comp (Z := F) (TotalExt.mk₀.{t'} (Φ.map (Subfunctor.relFreeMap u U)))) :=
    (isExtEquivFor_iff_bijective_totalExt_mk₀_comp _).mp
      (isExtEquivFor_of_isZariskiLocallyZero.{t', max u v w, w', v', u'}
        (g ⋙ ι) hF _ hker hcok)
  exact (TotalExt.isFiniteLerayHirsch_iff_of_bijective Φ θ
    (TotalExt.mk₀.{t} (Subfunctor.relFreeMap u U)) hLbij
    (by rwa [TotalExt.map_mk₀])).symm

end Excision

end CategoryTheory
