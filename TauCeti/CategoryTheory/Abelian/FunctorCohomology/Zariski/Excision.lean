/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import TauCeti.Algebra.Category.CommAlgCat.StandardEtale.RootPairs
public import TauCeti.Algebra.Homology.Ext.FiniteLerayHirsch
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.UliftCoeff
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Zariski.Descent
public import TauCeti.CategoryTheory.Subfunctor.Annihilator
public import TauCeti.CategoryTheory.Subfunctor.Pullback

import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import TauCeti.Algebra.Category.Grp.Preadditive
import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Dense
import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Excision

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
* Reusable Zariski-descent criteria for `IsZariskiLocallyZero`:
  `CategoryTheory.mem_zariskiLocallyZeroSubgroup_of_isZariskiLocallyTop`,
  `CategoryTheory.isZariskiLocallyZero_cokernel_of_epi_free` (Zariski-local vanishing of
  `cokernel α` when an epimorphism `π : ℤ[Y] ⟶ N` sends generators from a Zariski-locally top
  subfunctor of `Y` into the range of `α`), and
  `CategoryTheory.isZariskiLocallyZero_kernel_of_factor` (Zariski-local vanishing of `kernel α`
  when the quotient map to `M(c) ⧸ zariskiLocallyZeroSubgroup ι M c` factors through `α.app c`),
  with the pointwise forms `CategoryTheory.isZariskiLocallyZero_kernel_of_app_eq_zero` and
  `CategoryTheory.isZariskiLocallyZero_cokernel_of_mem_range`.
* `CategoryTheory.isExtEquivFor_relFreeMap_of_isZariskiLocallyTop`: for a morphism `u : E ⟶ Y` of
  set-valued functors and a subfunctor `U : Subfunctor Y`, if `Subfunctor.range u ⊔ U` and the
  same-class locus `CategoryTheory.Subfunctor.sameClassLocus u U` on the fibre pair
  `fiberPairFunctor u` are Zariski-locally everything, then the induced map
  `ℤ[E] / ℤ[u⁻¹ U] ⟶ ℤ[Y] / ℤ[U]` is an `Ext`-equivalence for `F`.
* `CategoryTheory.isExtEquivFor_uliftCoeff_whiskerLeft_relativeFreeMap`: the same for the map
  restricted along a functor `G : C ⥤ C'` and with coefficients raised to the universe of `C`
  (`CategoryTheory.Functor.uliftCoeff`), when the raised coefficients have Zariski descent along
  `G ⋙ ι`. This is the form used for functors on a large index category such as Hodge pairs, whose
  natural coefficients and presheaves live one universe too low.
* `CategoryTheory.isExtEquivFor_uliftCoeff_whiskerRight_ι`: density with raised coefficients:
  for `U` Zariski-locally everything, `ℤ[U] ⟶ ℤ[Y]` with raised coefficients is an
  `Ext`-equivalence for every coefficient functor whose raise has Zariski descent.
  `CategoryTheory.isExtEquivFor_uliftCoeff_whiskerRight_of_range` is the same for a monomorphism
  whose range is Zariski-locally everything.
* `CategoryTheory.Abelian.TotalExt.isFiniteLerayHirsch_relFree_iff_of_isZariskiLocallyTop`:
  excision for `IsFiniteLerayHirsch` along a Zariski-locally bijective map of pairs.

* `CategoryTheory.Abelian.TotalExt.isFiniteLerayHirsch_relFree_basicOpen_iff_prodLine`:
  for a standard étale pair over absolutely integrally closed algebras and coefficients
  with Zariski descent, the relative finite Leray–Hirsch property agrees on the polynomial
  basic open and the projective-line product when their boundaries contain the unit and
  infinity loci respectively and have the same inverse image on root pairs.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), files
`src/Lib/Cohomology/Etale/RelativeChains.lean` (`New.Variety.cohomology_eq_zero_of_locallyZero`,
`New.Variety.isCohomEquiv_of_locallyZero`) and `src/Lib/PadicComparison/Duality/GoodPairs.lean`
(`New.Variety.sameClassLocus`, `New.Variety.isZariskiLocallyTop_sameClassLocus_of_injective`,
`New.Variety.ComparedTheory.isFiniteLerayHirsch_iff_of_locally_bijective`, and the two excision
steps of `New.Variety.ComparedTheory.isFiniteLerayHirsch_standard_etale`).
-/

public section

open CategoryTheory Limits Abelian

universe t t' w w' w'' v u v' u' uI

namespace CategoryTheory

section ZariskiLocallyZero

variable {C : Type u} [Category.{v} C] (ι : C ⥤ CommRingCat.{w'})

/-- A functor `N : C ⥤ AddCommGrpCat` is *Zariski-locally zero* for `ι : C ⥤ CommRingCat` if
every section `s ∈ N(c)` vanishes after inverting some element outside any given maximal ideal of
`ι(c)`. -/
def IsZariskiLocallyZero (N : C ⥤ AddCommGrpCat.{w}) : Prop :=
  ∀ (c : C) (s : N.obj c) (m : Ideal (ι.obj c)), m.IsMaximal →
    ∃ a ∉ m, ∀ (d : C) (f : c ⟶ d), IsUnit (ι.map f a) → N.map f s = 0

/-- Unfolding `IsZariskiLocallyZero ι N` to its definition. -/
theorem isZariskiLocallyZero_def (N : C ⥤ AddCommGrpCat.{w}) :
    IsZariskiLocallyZero ι N ↔
      ∀ (c : C) (s : N.obj c) (m : Ideal (ι.obj c)), m.IsMaximal →
        ∃ a ∉ m, ∀ (d : C) (f : c ⟶ d), IsUnit (ι.map f a) → N.map f s = 0 :=
  Iff.rfl

/-- The subgroup of sections of `N(c)` whose annihilator subfunctor is Zariski-locally everything
for `ι`. -/
def zariskiLocallyZeroSubgroup (N : C ⥤ AddCommGrpCat.{w}) (c : C) : AddSubgroup (N.obj c) :=
  N.annihilatorSubgroup.{0} c (fun U ↦ U.IsZariskiLocallyTop ι) Subfunctor.isZariskiLocallyTop_top
    (fun _ _ ha hb ↦ ha.inf hb) (fun _ _ hle hU ↦ hU.mono hle)

/-- Membership in `zariskiLocallyZeroSubgroup ι N c`. -/
@[simp]
theorem mem_zariskiLocallyZeroSubgroup_iff (N : C ⥤ AddCommGrpCat.{w}) (c : C) (s : N.obj c) :
    s ∈ zariskiLocallyZeroSubgroup ι N c ↔ (N.annihilatorSubfunctor.{0} s).IsZariskiLocallyTop ι :=
  Functor.mem_annihilatorSubgroup_iff ..

/-- If `N` is Zariski-locally zero for `ι`, then the annihilator subfunctor of every section
`s : N.obj c` is Zariski-locally everything. -/
theorem IsZariskiLocallyZero.isZariskiLocallyTop_annihilatorSubfunctor
    {ι : C ⥤ CommRingCat.{w'}} {N : C ⥤ AddCommGrpCat.{w}}
    (hN : IsZariskiLocallyZero ι N) (c : C) (s : N.obj c) :
    (N.annihilatorSubfunctor.{t} s).IsZariskiLocallyTop ι :=
  (Subfunctor.isZariskiLocallyTop_iff ι _).mpr fun d f m hm ↦ by
    obtain ⟨a, ha, h⟩ := hN d (N.map f.down s) m hm
    refine ⟨a, ha, fun d' g hg ↦ (N.mem_annihilatorSubfunctor_iff s _).mpr ?_⟩
    rw [uliftCoyoneda_obj_map_down, Functor.map_comp, ConcreteCategory.comp_apply]
    exact h d' g hg

/-- `N` is Zariski-locally zero iff every section at every object lies in
`zariskiLocallyZeroSubgroup ι N c`. -/
theorem isZariskiLocallyZero_iff (N : C ⥤ AddCommGrpCat.{w}) :
    IsZariskiLocallyZero ι N ↔ ∀ (c : C) (s : N.obj c), s ∈ zariskiLocallyZeroSubgroup ι N c := by
  refine ⟨fun hN c s ↦ (mem_zariskiLocallyZeroSubgroup_iff ..).mpr
    (hN.isZariskiLocallyTop_annihilatorSubfunctor c s), fun h c s m hm ↦ ?_⟩
  obtain ⟨a, ha, hf⟩ := (Subfunctor.isZariskiLocallyTop_iff ι _).mp
    ((mem_zariskiLocallyZeroSubgroup_iff ..).mp (h c s)) c ⟨𝟙 c⟩ m hm
  refine ⟨a, ha, fun d f hfa ↦ ?_⟩
  have h0 := (N.mem_annihilatorSubfunctor_iff s _).mp (hf d f hfa)
  rwa [uliftCoyoneda_obj_map_down, Category.id_comp] at h0

/-- If the quotient map `N(c) ⟶ N(c) ⧸ zariskiLocallyZeroSubgroup ι N c` is zero for every `c`,
then `N` is Zariski-locally zero. -/
private theorem isZariskiLocallyZero_of_forall_mk'_eq_zero {N : C ⥤ AddCommGrpCat.{w}}
    (h : ∀ c, AddCommGrpCat.ofHom (QuotientAddGroup.mk' (zariskiLocallyZeroSubgroup ι N c)) = 0) :
    IsZariskiLocallyZero ι N := by
  rw [isZariskiLocallyZero_iff]
  intro c s
  refine (QuotientAddGroup.eq_zero_iff s).mp ?_
  have hs := DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (h c)) s
  simp only [AddCommGrpCat.hom_ofHom, AddCommGrpCat.hom_zero, zero_apply] at hs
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
    exact (mem_zariskiLocallyZeroSubgroup_iff ..).mpr <|
      (hM.isZariskiLocallyTop_annihilatorSubfunctor c t).mono (p.annihilatorSubfunctor_le_app t)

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
    IsExtEquivFor.{t} F α :=
  isExtEquivFor_of_subsingleton_ext_kernel_cokernel α
    (subsingleton_ext_of_isZariskiLocallyZero ι hF hker)
    (subsingleton_ext_of_isZariskiLocallyZero ι hF hcoker)

/-- If a subfunctor `S : Subfunctor W` is Zariski-locally everything for `ι`, and a section
`s : N.obj c` vanishes after every morphism `g : c ⟶ d` carrying a chosen `x : W.obj c` into
`S.obj d`, then `s` lies in `zariskiLocallyZeroSubgroup ι N c`. -/
theorem mem_zariskiLocallyZeroSubgroup_of_isZariskiLocallyTop {W : C ⥤ Type w''}
    {N : C ⥤ AddCommGrpCat.{w}} {S : Subfunctor W} (hS : S.IsZariskiLocallyTop ι)
    {c : C} (x : W.obj c) (s : N.obj c)
    (hzero : ∀ (d : C) (g : c ⟶ d), W.map g x ∈ S.obj d → N.map g s = 0) :
    s ∈ zariskiLocallyZeroSubgroup ι N c := by
  rw [mem_zariskiLocallyZeroSubgroup_iff, Subfunctor.isZariskiLocallyTop_iff]
  intro d₀ f₀ m hm
  obtain ⟨a, ha, h⟩ := (Subfunctor.isZariskiLocallyTop_iff ι _).mp hS d₀ (W.map f₀.down x) m hm
  refine ⟨a, ha, fun d g hg ↦ ?_⟩
  rw [Functor.mem_annihilatorSubfunctor_iff, uliftCoyoneda_obj_map_down]
  exact hzero d (f₀.down ≫ g)
    (by rw [Functor.map_comp, ConcreteCategory.comp_apply]; exact h d g hg)

/-- If `π : Y ⋙ AddCommGrpCat.free ⟶ N` is an epimorphism and a Zariski-locally everything
subfunctor `S : Subfunctor Y` consists of generators whose images under `π` lie in the range of `α`,
then `cokernel α` is Zariski-locally zero. -/
theorem isZariskiLocallyZero_cokernel_of_epi_free {Y : C ⥤ Type w}
    {M N : C ⥤ AddCommGrpCat.{w}} (α : M ⟶ N) (π : Y ⋙ AddCommGrpCat.free ⟶ N) [Epi π]
    (S : Subfunctor Y) (hS : S.IsZariskiLocallyTop ι)
    (hmem : ∀ (d : C) (y : Y.obj d), y ∈ S.obj d →
      π.app d (AddCommGrpCat.freeMk y) ∈ Set.range (α.app d)) :
    IsZariskiLocallyZero ι (cokernel α) :=
  isZariskiLocallyZero_of_forall_mk'_eq_zero ι fun c ↦ by
    refine (cancel_epi ((cokernel.π α).app c)).mp ((cancel_epi (π.app c)).mp ?_)
    rw [comp_zero, comp_zero]
    refine AddCommGrpCat.free_hom_ext fun y ↦ ?_
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, AddCommGrpCat.zero_apply]
    refine (QuotientAddGroup.eq_zero_iff _).mpr
      (mem_zariskiLocallyZeroSubgroup_of_isZariskiLocallyTop ι hS y _ fun d g hg ↦ ?_)
    rw [← NatTrans.naturality_apply (cokernel.π α), ← NatTrans.naturality_apply π,
      Functor.comp_map, AddCommGrpCat.free_map_apply]
    obtain ⟨z, hz⟩ := hmem d (Y.map g y) hg
    rw [← hz]
    exact NatTrans.app_apply_eq_zero_of_comp_eq_zero (cokernel.condition α) d z

/-- If at every object `c` the quotient map `M(c) ⟶ M(c) ⧸ zariskiLocallyZeroSubgroup ι M c`
factors through `α.app c : M(c) ⟶ N(c)`, then `kernel α` is Zariski-locally zero. -/
theorem isZariskiLocallyZero_kernel_of_factor {M N : C ⥤ AddCommGrpCat.{w}} (α : M ⟶ N)
    (h : ∀ c, ∃ ψ : N.obj c ⟶ AddCommGrpCat.of (M.obj c ⧸ zariskiLocallyZeroSubgroup ι M c),
      α.app c ≫ ψ =
        AddCommGrpCat.ofHom (QuotientAddGroup.mk' (zariskiLocallyZeroSubgroup ι M c))) :
    IsZariskiLocallyZero ι (kernel α) :=
  (isZariskiLocallyZero_iff ι _).mpr fun c k ↦ by
    obtain ⟨ψ, hfac⟩ := h c
    exact (mem_zariskiLocallyZeroSubgroup_iff ι _ c k).2 <|
      NatTrans.annihilatorSubfunctor_kernel_of_factor α (fun U ↦ U.IsZariskiLocallyTop ι)
        (mem_zariskiLocallyZeroSubgroup_iff ι M c) hfac k

/-- If every section of `M` killed by `α : M ⟶ N` vanishes after inverting some element outside any
given maximal ideal, then `kernel α` is Zariski-locally zero. -/
theorem isZariskiLocallyZero_kernel_of_app_eq_zero {M N : C ⥤ AddCommGrpCat.{w}} (α : M ⟶ N)
    (h : ∀ (c : C) (x : M.obj c), α.app c x = 0 → ∀ m : Ideal (ι.obj c), m.IsMaximal →
      ∃ a ∉ m, ∀ (d : C) (f : c ⟶ d), IsUnit (ι.map f a) → M.map f x = 0) :
    IsZariskiLocallyZero ι (kernel α) := fun c k m hm ↦ by
  obtain ⟨a, ha, hx⟩ := h c ((kernel.ι α).app c k)
    (NatTrans.app_apply_eq_zero_of_comp_eq_zero (kernel.condition α) c k) m hm
  refine ⟨a, ha, fun d f hf ↦ (AddCommGrpCat.mono_iff_injective ((kernel.ι α).app d)).1
    inferInstance ?_⟩
  rw [NatTrans.naturality_apply, hx d f hf, map_zero]

/-- If every section of `N` lands in the range of `α : M ⟶ N` after inverting some element outside
any given maximal ideal, then `cokernel α` is Zariski-locally zero. -/
theorem isZariskiLocallyZero_cokernel_of_mem_range {M N : C ⥤ AddCommGrpCat.{w}} (α : M ⟶ N)
    (h : ∀ (c : C) (y : N.obj c) (m : Ideal (ι.obj c)), m.IsMaximal →
      ∃ a ∉ m, ∀ (d : C) (f : c ⟶ d), IsUnit (ι.map f a) → N.map f y ∈ Set.range (α.app d)) :
    IsZariskiLocallyZero ι (cokernel α) := fun c s m hm ↦ by
  obtain ⟨y, rfl⟩ := (AddCommGrpCat.epi_iff_surjective ((cokernel.π α).app c)).1 inferInstance s
  obtain ⟨a, ha, hy⟩ := h c y m hm
  refine ⟨a, ha, fun d f hf ↦ ?_⟩
  obtain ⟨z, hz⟩ := hy d f hf
  rw [← NatTrans.naturality_apply, ← hz]
  exact NatTrans.app_apply_eq_zero_of_comp_eq_zero (cokernel.condition α) d z

end ZariskiLocallyZero

section Excision

variable {C : Type u} [Category.{v} C]

/-- If `Subfunctor.range u ⊔ U` is Zariski-locally everything, then the cokernel of
`Subfunctor.relFreeMap u U` is Zariski-locally zero. -/
theorem isZariskiLocallyZero_cokernel_relFreeMap (ι : C ⥤ CommRingCat.{w'})
    {E Y : C ⥤ Type w} (u : E ⟶ Y) (U : Subfunctor Y)
    (hsurj : (Subfunctor.range u ⊔ U).IsZariskiLocallyTop ι) :
    IsZariskiLocallyZero ι (cokernel (Subfunctor.relFreeMap u U)) :=
  isZariskiLocallyZero_cokernel_of_epi_free ι (Subfunctor.relFreeMap u U)
    (cokernel.π (Functor.whiskerRight U.ι AddCommGrpCat.free)) (Subfunctor.range u ⊔ U) hsurj
    fun d y hy ↦ by
      rcases hy with ⟨x, rfl⟩ | hU
      · exact ⟨_, Subfunctor.relFreeMap_app_cokernel_π_freeMk u U x⟩
      · exact ⟨0, by rw [map_zero, U.cokernel_π_free_app_freeMk_of_mem hU]⟩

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
        (cokernel (Functor.whiskerRight (U.preimage u).ι AddCommGrpCat.free)) c :=
  mem_zariskiLocallyZeroSubgroup_of_isZariskiLocallyTop ι hinj
    (⟨(x₁, x₂), hux⟩ : (fiberPairFunctor u).obj c) _ fun d f hf ↦ by
      rw [map_sub, (U.preimage u).cokernel_map_cokernel_π_freeMk,
        (U.preimage u).cokernel_map_cokernel_π_freeMk]
      have hp := (Subfunctor.mem_sameClassLocus_iff u U _).mp hf
      have hfst := fiberPairFunctor_map_val_fst u f ⟨(x₁, x₂), hux⟩
      have hsnd := fiberPairFunctor_map_val_snd u f ⟨(x₁, x₂), hux⟩
      rw [hfst, hsnd] at hp
      rcases hp with heq | ⟨h₁, h₂⟩
      · rw [heq, sub_self]
      · rw [(U.preimage u).cokernel_π_free_app_freeMk_of_mem h₁,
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
  let QE := cokernel (Functor.whiskerRight (U.preimage u).ι AddCommGrpCat.free)
  let πE : E ⋙ AddCommGrpCat.free ⟶ QE := cokernel.π _
  let πY := cokernel.π (Functor.whiskerRight U.ι AddCommGrpCat.free)
  obtain ⟨ψ, hfac, hzero⟩ := AddCommGrpCat.exists_freeDesc_mod (u.app c) _ (πE.app c)
    fun w₀ w₁ hw ↦ sub_mem_zariskiLocallyZeroSubgroup_of_sameClassLocus ι u U hinj hw
  have hψU : (Functor.whiskerRight U.ι AddCommGrpCat.free).app c ≫ ψ = 0 :=
    AddCommGrpCat.free_hom_ext fun y ↦ by
      rw [ConcreteCategory.comp_apply, Functor.whiskerRight_app, AddCommGrpCat.free_map_apply,
        Subfunctor.ι_app, TypeCat.ofHom_apply, AddCommGrpCat.zero_apply]
      by_cases hex : ∃ x : E.obj c, u.app c x = y.val
      · obtain ⟨x, hx⟩ := hex
        have hxU : x ∈ (U.preimage u).obj c := by
          rw [Subfunctor.preimage_obj, Set.mem_preimage, hx]; exact y.property
        have hstep := ConcreteCategory.congr_hom hfac (AddCommGrpCat.freeMk x)
        rw [ConcreteCategory.comp_apply, AddCommGrpCat.free_map_apply,
          ConcreteCategory.comp_apply, AddCommGrpCat.ofHom_apply] at hstep
        rw [← hx, hstep, (U.preimage u).cokernel_π_free_app_freeMk_of_mem hxU, map_zero]
      · exact hzero y.val hex
  let ev := (evaluation C AddCommGrpCat.{w}).obj c
  refine ⟨(PreservesCokernel.iso ev (Functor.whiskerRight U.ι AddCommGrpCat.free)).hom ≫
      cokernel.desc (ev.map (Functor.whiskerRight U.ι AddCommGrpCat.free)) ψ hψU,
    (cancel_epi (πE.app c)).mp ?_⟩
  have hrel : πE.app c ≫ (Subfunctor.relFreeMap u U).app c =
      (Functor.whiskerRight u AddCommGrpCat.free).app c ≫ πY.app c := by
    simpa only [NatTrans.comp_app] using NatTrans.congr_app (Subfunctor.cokernel_π_relFreeMap u U) c
  rw [← Category.assoc, hrel, Category.assoc, ← Category.assoc (πY.app c),
    ← evaluation_obj_map (C := C) (D := AddCommGrpCat.{w}) c πY,
    PreservesCokernel.π_iso_hom ev (Functor.whiskerRight U.ι AddCommGrpCat.free),
    cokernel.π_desc]
  -- `(Functor.whiskerRight u AddCommGrpCat.free).app c` is `AddCommGrpCat.free.map (u.app c)`.
  exact hfac

/-- If `Subfunctor.sameClassLocus u U` is Zariski-locally everything, then the kernel of
`Subfunctor.relFreeMap u U` is Zariski-locally zero. -/
theorem isZariskiLocallyZero_kernel_relFreeMap (ι : C ⥤ CommRingCat.{w'})
    {E Y : C ⥤ Type w} (u : E ⟶ Y) (U : Subfunctor Y)
    (hinj : (Subfunctor.sameClassLocus u U).IsZariskiLocallyTop ι) :
    IsZariskiLocallyZero ι (kernel (Subfunctor.relFreeMap u U)) :=
  isZariskiLocallyZero_kernel_of_factor ι (Subfunctor.relFreeMap u U)
    (exists_factor_relFreeMap_mod_zariskiLocallyZero ι u U hinj)

/-- **Zariski excision for relative functor cohomology.** If `Subfunctor.range u ⊔ U` and
`Subfunctor.sameClassLocus u U` are Zariski-locally everything, then `Subfunctor.relFreeMap u U`
is an `Ext`-equivalence for every coefficient functor `F` with Zariski descent. This is the map of
`Subfunctor.IsDenseFor.isExtEquivFor_relativeFreeMap` (`relativeFreeMap_preimage_eq_relFreeMap`). -/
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

/-- **Excision with raised coefficients.** Let `G : C ⥤ C'` be a functor, `ι` a functor from `C'`
to commutative rings, and `F` a coefficient functor on `C` whose raise to the universe of `C` has
Zariski descent along `G ⋙ ι`. Let `p : V' ⟶ V` be a map of functors on `C'` and `U` a subfunctor
of `V` such that `range p ⊔ U` and `sameClassLocus p U` are Zariski-locally everything. Then
`ℤ[V'] / ℤ[p⁻¹ U] ⟶ ℤ[V] / ℤ[U]`, restricted along `G` and with raised coefficients, is an
`Ext`-equivalence for the raised `F`. -/
theorem isExtEquivFor_uliftCoeff_whiskerLeft_relativeFreeMap {C' : Type u'} [Category.{v'} C']
    (G : C ⥤ C') (ι : C' ⥤ CommRingCat.{w'}) [HasExt.{t} (C ⥤ AddCommGrpCat.{max u v w})]
    {F : C ⥤ AddCommGrpCat.{w}}
    (hF : HasZariskiDescent.{t} (G ⋙ ι) ((Functor.uliftCoeff.{max u v} C).obj F))
    {V' V : C' ⥤ Type w} (p : V' ⟶ V) (U : Subfunctor V)
    (hsurj : (Subfunctor.range p ⊔ U).IsZariskiLocallyTop ι)
    (hinj : (Subfunctor.sameClassLocus p U).IsZariskiLocallyTop ι) :
    IsExtEquivFor.{t} ((Functor.uliftCoeff.{max u v} C).obj F)
      ((Functor.uliftCoeff.{max u v} C).map (Functor.whiskerLeft G
        ((U.preimage p).relativeFreeMap U p le_rfl))) := by
  have hw := Subfunctor.whiskerLeft_relativeFreeMap_comp_whiskerLeftCokernelFreeIso_hom G
    (U.preimage p) U p le_rfl
  rw [← Iso.eq_comp_inv] at hw
  rw [hw, Functor.map_comp, Functor.map_comp, (isExtEquivFor_of_isIso
      ((Functor.uliftCoeff.{max u v} C).map (U.whiskerLeftCokernelFreeIso G).inv)).comp_iff_left,
    (isExtEquivFor_of_isIso ((Functor.uliftCoeff.{max u v} C).map
      ((U.preimage p).whiskerLeftCokernelFreeIso G).hom)).comp_iff_right,
    Subfunctor.isExtEquivFor_uliftCoeff_map_relativeFreeMap_iff]
  -- The raised restricted pair is `(pp⁻¹ UU, UU)`, for `pp` the raised restriction of `p`.
  let pp := Functor.whiskerRight (Functor.whiskerLeft G p) uliftFunctor.{max u v}
  let UU := (U.whiskerLeft G).ulift.{max u v}
  have hsurj' : (Subfunctor.range pp ⊔ UU).IsZariskiLocallyTop (G ⋙ ι) := by
    have h := (hsurj.whiskerLeft G).ulift.{max u v}
    rwa [Subfunctor.whiskerLeft_sup, Subfunctor.whiskerLeft_range, Subfunctor.ulift_sup,
      Subfunctor.ulift_range] at h
  -- A pair of raised points with the same image under `pp` is a raised pair with the same image
  -- under `p`, and membership in both same-class loci is read off from `mem_sameClassLocus_iff`.
  have hinj' : (Subfunctor.sameClassLocus pp UU).IsZariskiLocallyTop (G ⋙ ι) :=
      (Subfunctor.isZariskiLocallyTop_iff _ _).2 fun A q m hm ↦ by
    obtain ⟨a, ha, h⟩ := (Subfunctor.isZariskiLocallyTop_iff _ _).1 hinj (G.obj A)
      ⟨(q.val.1.down, q.val.2.down), congrArg ULift.down q.property⟩ m hm
    refine ⟨a, ha, fun B f hf ↦ ?_⟩
    have hq := (Subfunctor.mem_sameClassLocus_iff _ _ _).1 (h (G.obj B) (G.map f) hf)
    exact (Subfunctor.mem_sameClassLocus_iff _ _ _).2 (hq.imp ULift.ext fun h ↦
      ⟨(Subfunctor.mem_ulift_obj_iff _ _).2 ((Subfunctor.mem_whiskerLeft_obj_iff _ _ _).2 h.1),
        (Subfunctor.mem_ulift_obj_iff _ _).2 ((Subfunctor.mem_whiskerLeft_obj_iff _ _ _).2 h.2)⟩)
  have key := isExtEquivFor_relFreeMap_of_isZariskiLocallyTop (G ⋙ ι) hF pp UU hsurj' hinj'
  rw [← Subfunctor.relativeFreeMap_preimage_eq_relFreeMap] at key
  -- `key` is stated for `pp⁻¹ UU`, which occurs in the type of the map; transport it along `e`.
  have e : ((U.preimage p).whiskerLeft G).ulift.{max u v} = UU.preimage pp := by
    rw [Subfunctor.whiskerLeft_preimage, Subfunctor.ulift_preimage]
  have key' : ∀ (U₁ : Subfunctor ((G ⋙ V') ⋙ uliftFunctor.{max u v})) (_ : U₁ = UU.preimage pp)
      (h₁ : U₁ ≤ UU.preimage pp), IsExtEquivFor.{t} ((Functor.uliftCoeff.{max u v} C).obj F)
        (U₁.relativeFreeMap UU pp h₁) := by
    rintro _ rfl _
    exact key
  exact key' _ e _

/-- **Density with raised coefficients.** Let `ι` be a functor from `C` to commutative rings and
`F` a coefficient functor on `C` whose raise to the universe of `C` has Zariski descent along `ι`.
If a subfunctor `U` of `Y` is Zariski-locally everything, then `ℤ[U] ⟶ ℤ[Y]` with raised
coefficients is an `Ext`-equivalence for the raised `F`. -/
theorem isExtEquivFor_uliftCoeff_whiskerRight_ι (ι : C ⥤ CommRingCat.{w'})
    [HasExt.{t} (C ⥤ AddCommGrpCat.{max u v w})] {F : C ⥤ AddCommGrpCat.{w}}
    (hF : HasZariskiDescent.{t} ι ((Functor.uliftCoeff.{max u v} C).obj F))
    {Y : C ⥤ Type w} {U : Subfunctor Y} (hU : U.IsZariskiLocallyTop ι) :
    IsExtEquivFor.{t} ((Functor.uliftCoeff.{max u v} C).obj F)
      ((Functor.uliftCoeff.{max u v} C).map (Functor.whiskerRight U.ι AddCommGrpCat.free)) := by
  rw [hasZariskiDescent_iff] at hF
  have h := Subfunctor.IsDenseFor.isExtEquivFor (hF U.ulift.{max u v} hU.ulift)
  -- `ℤ[U] ⟶ ℤ[Y]` raised is `ℤ[U.ulift] ⟶ ℤ[Y ⋙ uliftFunctor]` up to isomorphisms
  rw [← IsExtEquivFor.comp_iff_left _
      (isExtEquivFor_of_isIso (Functor.uliftCoeffFreeIso.{max u v} Y).hom),
    Subfunctor.uliftCoeff_map_whiskerRight_ι_comp_uliftCoeffFreeIso_hom,
    (isExtEquivFor_of_isIso (Subfunctor.uliftCoeffFreeSubIso.{max u v} U).hom).comp_iff_right]
  exact h

/-- **Density with raised coefficients, along a monomorphism.** If the range of a monomorphism
`u : Y' ⟶ Y` is Zariski-locally everything, then `ℤ[Y'] ⟶ ℤ[Y]` with raised coefficients is an
`Ext`-equivalence for the raised `F`. This is `isExtEquivFor_uliftCoeff_whiskerRight_ι` for a `Y'`
that is not given as a subfunctor of `Y`. -/
theorem isExtEquivFor_uliftCoeff_whiskerRight_of_range (ι : C ⥤ CommRingCat.{w'})
    [HasExt.{t} (C ⥤ AddCommGrpCat.{max u v w})] {F : C ⥤ AddCommGrpCat.{w}}
    (hF : HasZariskiDescent.{t} ι ((Functor.uliftCoeff.{max u v} C).obj F))
    {Y' Y : C ⥤ Type w} (u : Y' ⟶ Y) [Mono u] (hu : (Subfunctor.range u).IsZariskiLocallyTop ι) :
    IsExtEquivFor.{t} ((Functor.uliftCoeff.{max u v} C).obj F)
      ((Functor.uliftCoeff.{max u v} C).map (Functor.whiskerRight u AddCommGrpCat.free)) :=
  (isExtEquivFor_map_iff_of_range_eq ((Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free ⋙
    Functor.uliftCoeff.{max u v} C) u rfl).2 (isExtEquivFor_uliftCoeff_whiskerRight_ι ι hF hu)

/-- **Excision for the finite Leray–Hirsch property along a Zariski-local isomorphism.** Along a
functor `g : C' ⥤ C` and a morphism `α : M ⟶ N` whose kernel and cokernel are Zariski-locally zero
for `ι`, if `L` has Zariski descent along `ι` and `F` has Zariski descent along `g ⋙ ι`, then
`IsFiniteLerayHirsch` holds for `M` if and only if it holds for `N`. -/
theorem Abelian.TotalExt.isFiniteLerayHirsch_iff_of_isZariskiLocallyZero
    {C' : Type u'} [Category.{v'} C'] (g : C' ⥤ C) (ι : C ⥤ CommRingCat.{w'})
    [HasExt.{t} (C ⥤ AddCommGrpCat.{max u v u' v' w})]
    [HasExt.{t'} (C' ⥤ AddCommGrpCat.{max u v u' v' w})]
    {I : Type uI} {L : C ⥤ AddCommGrpCat.{max u v u' v' w}}
    {F : C' ⥤ AddCommGrpCat.{max u v u' v' w}}
    (hL : HasZariskiDescent.{t} ι L)
    (hF : HasZariskiDescent.{t'} (g ⋙ ι) F)
    (θ : I → TotalExt.{t'} (g ⋙ L) F)
    {M N : C ⥤ AddCommGrpCat.{max u v u' v' w}} (α : M ⟶ N)
    (hker : IsZariskiLocallyZero ι (kernel α))
    (hcoker : IsZariskiLocallyZero ι (cokernel α)) :
    TotalExt.IsFiniteLerayHirsch ((Functor.whiskeringLeft C' C _).obj g) θ M ↔
      TotalExt.IsFiniteLerayHirsch ((Functor.whiskeringLeft C' C _).obj g) θ N := by
  let Φ := (Functor.whiskeringLeft C' C AddCommGrpCat.{max u v u' v' w}).obj g
  -- Explicit universes are required because Lean cannot solve `max u v ?w = max u v u' v' w`.
  have hLbij : Function.Bijective (TotalExt.comp (Z := L) (TotalExt.mk₀.{t} α)) :=
    (isExtEquivFor_iff_bijective_totalExt_mk₀_comp α).mp
      (isExtEquivFor_of_isZariskiLocallyZero.{t, max u' v' w, w', v, u} ι hL α hker hcoker)
  have hker' : IsZariskiLocallyZero (g ⋙ ι) (kernel (Φ.map α)) :=
    (hker.whiskerLeft g).of_mono (PreservesKernel.iso Φ α).inv
  have hcok' : IsZariskiLocallyZero (g ⋙ ι) (cokernel (Φ.map α)) :=
    (hcoker.whiskerLeft g).of_mono (PreservesCokernel.iso Φ α).inv
  have hFbij : Function.Bijective (TotalExt.comp (Z := F) (TotalExt.mk₀.{t'} (Φ.map α))) :=
    (isExtEquivFor_iff_bijective_totalExt_mk₀_comp _).mp
      (isExtEquivFor_of_isZariskiLocallyZero.{t', max u v w, w', v', u'} (g ⋙ ι) hF _ hker' hcok')
  exact (TotalExt.isFiniteLerayHirsch_iff_of_bijective Φ θ (TotalExt.mk₀.{t} α) hLbij
    (by rwa [TotalExt.map_mk₀])).symm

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
        (cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free)) :=
  Abelian.TotalExt.isFiniteLerayHirsch_iff_of_isZariskiLocallyZero.{t, t', w, w', v, u, v', u', uI}
    g ι hL hF θ
    (Subfunctor.relFreeMap u U)
    (isZariskiLocallyZero_kernel_relFreeMap ι u U hinj)
    (isZariskiLocallyZero_cokernel_relFreeMap ι u U hsurj)

end Excision

end CategoryTheory

open MonoidalCategory
open TauCeti (IsAbsolutelyIntegrallyClosed projLine)
open TauCeti.CommAlgCat (basicOpen rootPairs rootPairsToProdLine rootPairsToProdLine_app_injective
  isZariskiLocallyTop_range_rootPairs_snd_sup isZariskiLocallyTop_range_rootPairsToProdLine_sup
  isZariskiLocallyTop_sameClassLocus_rootPairs_snd)

universe a

namespace CategoryTheory.Abelian.TotalExt

/-- For a standard étale pair `(f, g)` and a functor `G` to absolutely integrally closed algebras,
the relative finite Leray–Hirsch property transfers between the basic open of `g` in `Spec R[X]`
and the product of the standard étale chart with `ℙ¹`. The coefficients on the base and along
`H` satisfy Zariski descent. The boundaries `U` and `V` contain the `f`-unit locus and infinity
chart respectively and have the same inverse image on the root pairs. -/
theorem isFiniteLerayHirsch_relFree_basicOpen_iff_prodLine
    {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
    {A R : Type a} [CommRing A] [CommRing R] [Algebra A R]
    (G : C ⥤ CommAlgCat.{a} A) (P : StandardEtalePair R)
    (hG : ∀ c, IsAbsolutelyIntegrallyClosed (G.obj c)) (H : C' ⥤ C)
    [HasExt.{t} (C ⥤ AddCommGrpCat.{max a u v u' v' w})]
    [HasExt.{t'} (C' ⥤ AddCommGrpCat.{max a u v u' v' w})]
    {I : Type uI} {L : C ⥤ AddCommGrpCat.{max a u v u' v' w}}
    {F : C' ⥤ AddCommGrpCat.{max a u v u' v' w}}
    (hL : HasZariskiDescent.{t} (G ⋙ forget₂ (CommAlgCat.{a} A) CommRingCat.{a}) L)
    (hF : HasZariskiDescent.{t'} (H ⋙ G ⋙ forget₂ (CommAlgCat.{a} A) CommRingCat.{a}) F)
    (θ : I → TotalExt.{t'} (H ⋙ L) F)
    {U : Subfunctor (basicOpen.{max a u v u' v' w} G P.g).toFunctor}
    {V : Subfunctor ((basicOpen.{max a u v u' v' w} G (AdjoinRoot.mk P.f P.g)).toFunctor ⊗
      (G ⋙ forget₂ (CommAlgCat.{a} A) CommRingCat.{a} ⋙ projLine ⋙
        uliftFunctor.{max a u v u' v' w}))}
    (hU : (basicOpen.{max a u v u' v' w} G P.f).preimage (basicOpen G P.g).ι ≤ U)
    (hV : projLine.sndInftyChart (G ⋙ forget₂ (CommAlgCat.{a} A) CommRingCat.{a}) _ ≤ V)
    (hUV : U.preimage ((rootPairs G P).ι ≫ CartesianMonoidalCategory.snd _ _) =
      V.preimage (rootPairsToProdLine G P)) :
    IsFiniteLerayHirsch ((Functor.whiskeringLeft C' C _).obj H) θ
        (cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free)) ↔
      IsFiniteLerayHirsch ((Functor.whiskeringLeft C' C _).obj H) θ
        (cokernel (Functor.whiskerRight V.ι AddCommGrpCat.free)) := by
  have hmono : Mono (rootPairsToProdLine.{max a u v u' v' w} G P) :=
    (NatTrans.mono_iff_mono_app _).2 fun c ↦
      (CategoryTheory.mono_iff_injective _).2 (rootPairsToProdLine_app_injective G P c)
  have h₁ := isFiniteLerayHirsch_relFree_iff_of_isZariskiLocallyTop.{t, t', max a w, a, v, u,
    v', u', uI} H (G ⋙ forget₂ (CommAlgCat.{a} A) CommRingCat.{a}) hL hF θ
    ((rootPairs G P).ι ≫ CartesianMonoidalCategory.snd _ _) U
    ((isZariskiLocallyTop_range_rootPairs_snd_sup P hG).mono (sup_le_sup_left hU _))
    (isZariskiLocallyTop_sameClassLocus_rootPairs_snd P hU)
  have h₂ := isFiniteLerayHirsch_relFree_iff_of_isZariskiLocallyTop.{t, t', max a w, a, v, u,
    v', u', uI} H (G ⋙ forget₂ (CommAlgCat.{a} A) CommRingCat.{a}) hL hF θ
    (rootPairsToProdLine G P) V
    ((isZariskiLocallyTop_range_rootPairsToProdLine_sup P).mono (sup_le_sup_left hV _))
    (by rw [Subfunctor.sameClassLocus_eq_top_of_mono]; exact Subfunctor.isZariskiLocallyTop_top)
  rw [← hUV] at h₂
  exact h₁.symm.trans h₂

end CategoryTheory.Abelian.TotalExt
