/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Transfer
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Zariski.Excision
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Basic

/-!
# Zariski descent for the transfer quotient and injectivity of pullback

Given a family of morphisms `f : J → (V' ⟶ V'')` of functors `C ⥤ Type w` over `V` (so
`f i ≫ p' = p` for `p : V' ⟶ V` and `p' : V'' ⟶ V`), `CategoryTheory.transferQuot` builds
the transfer quotient of `ℤ[V']` by the differences of permuted pairs, together with the descent
map `transferDescent f p : transferQuot f p ⟶ ℤ[V]` and the norm map
`transferNorm f p : transferQuot f p ⟶ ℤ[V'']` satisfying
`transferNorm f p ≫ ℤ[p'] = |J| • transferDescent f p`.

For a category `C` equipped with a ring functor `ι : C ⥤ CommRingCat`, we prove that if the image
`Subfunctor.range p` and the permuted-pairs subfunctor `permutedPairs f p` are Zariski-locally
everything (`CategoryTheory.Subfunctor.IsZariskiLocallyTop ι`), then:

* `CategoryTheory.isZariskiLocallyZero_cokernel_transferDescent` and
  `CategoryTheory.isZariskiLocallyZero_kernel_transferDescent`: the cokernel and kernel of
  `transferDescent f p` are Zariski-locally zero.
* `CategoryTheory.isExtEquivFor_transferDescent_of_isZariskiLocallyTop`: for every coefficient
  functor `F` with Zariski descent (`CategoryTheory.HasZariskiDescent ι F`),
  `transferDescent f p` is an `Ext`-equivalence for `F`.
* `CategoryTheory.precomp_free_injective_of_transfer`,
  `CategoryTheory.precomp_free_injective_of_transfer_isUnit_card`, and
  `CategoryTheory.precomp_free_injective_of_isZariskiLocallyTop`: when `J` is finite and
  multiplication by `Fintype.card J` is injective on `Extⁿ(ℤ[V], F)` (in particular when
  `Extⁿ(ℤ[V], F)` is a module over a ring `R` in which `(Fintype.card J : R)` is a unit),
  pullback along `ℤ[p']` is injective on `Extⁿ(-, F)`.

## References

* A. Suslin and V. Voevodsky, *Singular homology of abstract algebraic varieties*, Invent. Math.
  123 (1996), 61–94, §§4–6.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), files
`src/Lib/Cohomology/Etale/RelativeChains.lean` (`New.Variety.exists_transfer_map`) and
`src/Lib/Cohomology/PointClass/ProjectiveSpace.lean`
(`New.Variety.injective_H_map_of_comp_eq_nsmul`).
-/

public section

open CategoryTheory Limits Abelian

universe t w w' v u

namespace CategoryTheory

section ZariskiTransfer

variable {C : Type u} [Category.{v} C] (ι : C ⥤ CommRingCat.{w'})
variable {V V' V'' : C ⥤ Type w} {J : Type*} (f : J → (V' ⟶ V'')) (p : V' ⟶ V)

/-- If `Subfunctor.range p` is Zariski-locally everything, then the cokernel of
`transferDescent f p` is Zariski-locally zero. -/
theorem isZariskiLocallyZero_cokernel_transferDescent
    (hsurj : (Subfunctor.range p).IsZariskiLocallyTop ι) :
    IsZariskiLocallyZero ι (cokernel (transferDescent f p)) := by
  rw [isZariskiLocallyZero_iff]
  intro c s
  have hq : AddCommGrpCat.ofHom
      (QuotientAddGroup.mk' (zariskiLocallyZeroSubgroup ι (cokernel (transferDescent f p)) c)) =
      0 := by
    let π := cokernel.π (transferDescent f p)
    refine (cancel_epi (π.app c)).mp ?_
    rw [comp_zero]
    refine AddCommGrpCat.free_hom_ext fun y ↦ ?_
    rw [ConcreteCategory.comp_apply, AddCommGrpCat.zero_apply]
    refine (QuotientAddGroup.eq_zero_iff _).mpr
      ((mem_zariskiLocallyZeroSubgroup_iff ι _ _ _).mpr
        ((Subfunctor.isZariskiLocallyTop_iff ι _).mpr fun d₀ f₀ m hm ↦ ?_))
    obtain ⟨a, ha, h⟩ :=
      (Subfunctor.isZariskiLocallyTop_iff ι _).mp hsurj d₀ (V.map f₀.down y) m hm
    refine ⟨a, ha, fun d g hg ↦ ?_⟩
    rw [Functor.mem_annihilatorSubfunctor_iff, uliftCoyoneda_obj_map_down,
      ← NatTrans.naturality_apply π]
    obtain ⟨z, hz⟩ := mem_range_transferDescent_of_mem_range f p (h d g hg)
    have hmap : (V ⋙ AddCommGrpCat.free).map (f₀.down ≫ g) (AddCommGrpCat.freeMk y) =
        (transferDescent f p).app d z := by
      rw [Functor.comp_map, AddCommGrpCat.free_map_apply, AddCommGrpCat.freeMk_eq_of,
        Functor.map_comp, ConcreteCategory.comp_apply, ← hz]
    rw [hmap]
    have hcond :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (cokernel.condition (transferDescent f p)) d) z
    simpa only [NatTrans.comp_app, ConcreteCategory.comp_apply, NatTrans.app_zero,
      AddCommGrpCat.zero_apply] using hcond
  refine (QuotientAddGroup.eq_zero_iff s).mp ?_
  have hs := DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom hq) s
  simp only [AddCommGrpCat.hom_ofHom, AddCommGrpCat.hom_zero, AddMonoidHom.zero_apply] at hs
  exact hs

/-- If `permutedPairs f p` is Zariski-locally everything, then two generators of `ℤ[V'(c)]` with
the same image under `p` have difference in `zariskiLocallyZeroSubgroup` after `transferProj`. -/
theorem transferProj_sub_mem_zariskiLocallyZeroSubgroup
    (hperm : (permutedPairs f p).IsZariskiLocallyTop ι)
    {c : C} {w₀ w₁ : V'.obj c} (hw : p.app c w₀ = p.app c w₁) :
    (transferProj f p).app c (AddCommGrpCat.freeMk w₀ - AddCommGrpCat.freeMk w₁) ∈
      zariskiLocallyZeroSubgroup ι (transferQuot f p) c := by
  rw [mem_zariskiLocallyZeroSubgroup_iff, Subfunctor.isZariskiLocallyTop_iff]
  intro d₀ f₀ m hm
  let pair : (fiberPairFunctor p).obj c := ⟨(w₀, w₁), hw⟩
  obtain ⟨a, ha, h⟩ :=
    (Subfunctor.isZariskiLocallyTop_iff ι _).mp hperm d₀ ((fiberPairFunctor p).map f₀.down pair)
      m hm
  refine ⟨a, ha, fun d g hg ↦ ?_⟩
  rw [Functor.mem_annihilatorSubfunctor_iff, uliftCoyoneda_obj_map_down]
  have hmem : (fiberPairFunctor p).map (f₀.down ≫ g) pair ∈ (permutedPairs f p).obj d := by
    rw [Functor.map_comp, ConcreteCategory.comp_apply]
    exact h d g hg
  rw [AddCommGrpCat.freeMk_eq_of, AddCommGrpCat.freeMk_eq_of]
  exact transferProj_sub_map_eq_zero_of_mem_permutedPairs f p pair (f₀.down ≫ g) hmem

/-- If `permutedPairs f p` is Zariski-locally everything, then the kernel of `transferDescent f p`
is Zariski-locally zero. -/
theorem isZariskiLocallyZero_kernel_transferDescent
    (hperm : (permutedPairs f p).IsZariskiLocallyTop ι) :
    IsZariskiLocallyZero ι (kernel (transferDescent f p)) := by
  classical
  rw [isZariskiLocallyZero_iff]
  intro c k
  let Q := transferQuot f p
  let H := zariskiLocallyZeroSubgroup ι Q c
  let q : Q.obj c ⟶ AddCommGrpCat.of (Q.obj c ⧸ H) := AddCommGrpCat.ofHom (QuotientAddGroup.mk' H)
  let ψfun (y : V.obj c) : AddCommGrpCat.of (Q.obj c ⧸ H) :=
    if h : ∃ w : V'.obj c, p.app c w = y then
      q ((transferProj f p).app c (AddCommGrpCat.freeMk h.choose))
    else 0
  let ψ : (V ⋙ AddCommGrpCat.free).obj c ⟶ AddCommGrpCat.of (Q.obj c ⧸ H) :=
    AddCommGrpCat.freeDesc ψfun
  have hfac : (transferDescent f p).app c ≫ ψ = q := by
    refine (cancel_epi ((transferProj f p).app c)).mp (AddCommGrpCat.free_hom_ext fun w ↦ ?_)
    have hcomp := ConcreteCategory.congr_hom
      (NatTrans.congr_app (transferProj_comp_transferDescent f p) c) (AddCommGrpCat.freeMk w)
    simp only [ConcreteCategory.comp_apply, NatTrans.comp_app] at hcomp ⊢
    rw [hcomp, Functor.whiskerRight_app, AddCommGrpCat.free_map_apply, AddCommGrpCat.freeDesc_apply]
    dsimp only [ψfun]
    split_ifs with hex
    · rw [← sub_eq_zero, ← map_sub]
      refine (QuotientAddGroup.eq_zero_iff _).mpr ?_
      rw [← map_sub]
      exact transferProj_sub_mem_zariskiLocallyZeroSubgroup ι f p hperm hex.choose_spec
    · exact absurd ⟨w, rfl⟩ hex
  have hker := ConcreteCategory.congr_hom (NatTrans.congr_app (kernel.condition _) c) k
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, NatTrans.app_zero,
    AddCommGrpCat.zero_apply] at hker
  have hqzero : q ((kernel.ι (transferDescent f p)).app c k) = 0 := by
    rw [← hfac, ConcreteCategory.comp_apply, hker, map_zero]
  rw [mem_zariskiLocallyZeroSubgroup_iff,
    ← (kernel.ι (transferDescent f p)).annihilatorSubfunctor_app_of_mono k]
  exact (mem_zariskiLocallyZeroSubgroup_iff ι _ _ _).mp ((QuotientAddGroup.eq_zero_iff _).mp hqzero)

/-- **Zariski descent for the transfer map.** If `Subfunctor.range p` and `permutedPairs f p` are
Zariski-locally everything for `ι`, then `transferDescent f p` is an `Ext`-equivalence for every
coefficient functor `F` with Zariski descent. -/
theorem isExtEquivFor_transferDescent_of_isZariskiLocallyTop
    [HasExt.{t} (C ⥤ AddCommGrpCat.{max u v w})]
    {F : C ⥤ AddCommGrpCat.{max u v w}} (hF : HasZariskiDescent.{t} ι F)
    {V V' V'' : C ⥤ Type (max u v w)} {J : Type*} (f : J → (V' ⟶ V'')) (p : V' ⟶ V)
    (hsurj : (Subfunctor.range p).IsZariskiLocallyTop ι)
    (hperm : (permutedPairs f p).IsZariskiLocallyTop ι) :
    IsExtEquivFor.{t} F (transferDescent f p) :=
  isExtEquivFor_of_isZariskiLocallyZero ι hF (transferDescent f p)
    (isZariskiLocallyZero_kernel_transferDescent ι f p hperm)
    (isZariskiLocallyZero_cokernel_transferDescent ι f p hsurj)

end ZariskiTransfer

section TransferInjectivity

variable {C : Type u} [Category.{v} C]

/-- If `transferDescent f p` is an `Ext`-equivalence for `F` and `Fintype.card J • ·` is injective
on `Extⁿ(ℤ[V], F)`, then pullback along `ℤ[p']` is injective on `Extⁿ(-, F)`. -/
theorem precomp_free_injective_of_transfer [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
    {F : C ⥤ AddCommGrpCat.{w}} {V V' V'' : C ⥤ Type w} {J : Type*} [Fintype J]
    (f : J → (V' ⟶ V'')) (p : V' ⟶ V) {p' : V'' ⟶ V} (hf : ∀ i : J, f i ≫ p' = p)
    (hl : IsExtEquivFor.{t} F (transferDescent f p)) (n : ℕ)
    (hcard : Function.Injective
      (fun x : Ext.{t} (V ⋙ AddCommGrpCat.free) F n ↦ Fintype.card J • x)) :
    Function.Injective (fun x : Ext.{t} (V ⋙ AddCommGrpCat.free) F n ↦
      (Ext.mk₀ (Functor.whiskerRight p' AddCommGrpCat.free)).comp x (zero_add n)) := by
  intro x y hxy
  dsimp only at hxy
  have hnsmul : Fintype.card J • (Ext.mk₀ (transferDescent f p)).comp x (zero_add n) =
      Fintype.card J • (Ext.mk₀ (transferDescent f p)).comp y (zero_add n) := by
    rw [← precomp_transferNorm_comp_free f p hf F n x,
      ← precomp_transferNorm_comp_free f p hf F n y, hxy]
  have hsmul_comm (z : Ext.{t} (V ⋙ AddCommGrpCat.free) F n) :
      (Ext.mk₀ (transferDescent f p)).comp (Fintype.card J • z) (zero_add n) =
        Fintype.card J • (Ext.mk₀ (transferDescent f p)).comp z (zero_add n) :=
    map_nsmul ((Ext.bilinearComp _ _ _ 0 n n (zero_add n)) (Ext.mk₀ (transferDescent f p)))
      (Fintype.card J) z
  rw [← hsmul_comm x, ← hsmul_comm y] at hnsmul
  exact hcard ((hl.bijective n).injective hnsmul)

/-- Module-valued specialization of `precomp_free_injective_of_transfer`: if `Extⁿ(ℤ[V], F)` is a
module over a ring `R` in which `(Fintype.card J : R)` is a unit, then pullback along `ℤ[p']` is
injective on `Extⁿ(-, F)`. -/
theorem precomp_free_injective_of_transfer_isUnit_card [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
    {F : C ⥤ AddCommGrpCat.{w}} {V V' V'' : C ⥤ Type w} {J : Type*} [Fintype J]
    (f : J → (V' ⟶ V'')) (p : V' ⟶ V) {p' : V'' ⟶ V} (hf : ∀ i : J, f i ≫ p' = p)
    (hl : IsExtEquivFor.{t} F (transferDescent f p)) (n : ℕ)
    (R : Type*) [Semiring R] [Module R (Ext.{t} (V ⋙ AddCommGrpCat.free) F n)]
    (hcard : IsUnit (Fintype.card J : R)) :
    Function.Injective (fun x : Ext.{t} (V ⋙ AddCommGrpCat.free) F n ↦
      (Ext.mk₀ (Functor.whiskerRight p' AddCommGrpCat.free)).comp x (zero_add n)) := by
  refine precomp_free_injective_of_transfer f p hf hl n fun x y hxy ↦ ?_
  obtain ⟨u, hu⟩ := hcard
  have h' : (u : R) • x = (u : R) • y := by
    rw [hu, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
    exact hxy
  calc x = (1 : R) • x := (one_smul R x).symm
    _ = ((↑u⁻¹ : R) * (u : R)) • x := by rw [Units.inv_mul]
    _ = (↑u⁻¹ : R) • ((u : R) • x) := mul_smul _ _ _
    _ = (↑u⁻¹ : R) • ((u : R) • y) := by rw [h']
    _ = ((↑u⁻¹ : R) * (u : R)) • y := (mul_smul _ _ _).symm
    _ = y := by rw [Units.inv_mul, one_smul]

/-- **Injectivity of pullback via Zariski transfer.** If `F` has Zariski descent for `ι`,
`Subfunctor.range p` and `permutedPairs f p` are Zariski-locally everything, and
`Fintype.card J • ·` is injective on `Extⁿ(ℤ[V], F)`, then pullback along `ℤ[p']` is injective
on `Extⁿ(-, F)`. -/
theorem precomp_free_injective_of_isZariskiLocallyTop (ι : C ⥤ CommRingCat.{w'})
    [HasExt.{t} (C ⥤ AddCommGrpCat.{max u v w})]
    {F : C ⥤ AddCommGrpCat.{max u v w}} (hF : HasZariskiDescent.{t} ι F)
    {V V' V'' : C ⥤ Type (max u v w)} {J : Type*} [Fintype J]
    (f : J → (V' ⟶ V'')) (p : V' ⟶ V) {p' : V'' ⟶ V} (hf : ∀ i : J, f i ≫ p' = p)
    (hsurj : (Subfunctor.range p).IsZariskiLocallyTop ι)
    (hperm : (permutedPairs f p).IsZariskiLocallyTop ι) (n : ℕ)
    (hcard : Function.Injective
      (fun x : Ext.{t} (V ⋙ AddCommGrpCat.free) F n ↦ Fintype.card J • x)) :
    Function.Injective (fun x : Ext.{t} (V ⋙ AddCommGrpCat.free) F n ↦
      (Ext.mk₀ (Functor.whiskerRight p' AddCommGrpCat.free)).comp x (zero_add n)) :=
  precomp_free_injective_of_transfer f p hf
    (isExtEquivFor_transferDescent_of_isZariskiLocallyTop ι hF f p hsurj hperm) n hcard

end TransferInjectivity

end CategoryTheory
