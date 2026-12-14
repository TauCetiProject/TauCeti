/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import TauCeti.Algebra.Category.Grp.FunctorTensor
public import TauCeti.Algebra.Category.Grp.KummerSequence
public import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed

import Mathlib.Algebra.Module.ZMod
import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed.RootsOfUnity
import TauCeti.RingTheory.RootsOfUnity.Rat

/-!
# Tensoring torsion functors with a cyclotomic section of the Tate module

Given a functor `ι : C ⥤ CommRingCat.{w}` and a compatible family `ε` of cyclotomic systems of
roots of unity of order `n`, `CategoryTheory.Functor.tateSectionOfCyclotomic` packages `ε` as a
compatible global section of the integral Tate module functor
`𝕋 = (ι ⋙ CommRingCat.additiveUnits).tateFunctor`.

For an `n`-torsion functor `S : C ⥤ AddCommGrpCat.{w}`, this file establishes conditional
injectivity and local surjectivity of the natural transformation `S ⟶ S ⊗ 𝕋` (`s ↦ s ⊗ₜ[ℤ] ε`):

* injectivity at an object `c` whenever `ι.obj c` admits a ring homomorphism into a domain `K`
  with `(n : K) ≠ 0`;
* local surjectivity at a submonoid `M` of `ι.obj c` (and in particular at a prime ideal `m` of
  `ι.obj c`) whenever `Localization M` (respectively `Localization.AtPrime m`) is a domain in which
  `n` is nonzero.

Under additional categorical hypotheses (such as a Zariski-local isomorphism criterion and Zariski
descent for coefficient functors), these conditional results are intended to yield an
`Ext`-equivalence identifying Tate twists of torsion coefficients.

## Main definitions and results

* `CategoryTheory.Functor.tateSectionOfCyclotomic`: packages a compatible family `ε` of cyclotomic
  systems of roots of unity as a compatible section of
  `(ι ⋙ CommRingCat.additiveUnits).tateFunctor`.
* `CategoryTheory.Functor.tensorSectionNatTrans_tateSectionOfCyclotomic_app_app_injective`: if
  `S.obj c` is killed by `n` and `ι.obj c` maps to a domain `K` with `(n : K) ≠ 0`, then
  `s ↦ s ⊗ₜ[ℤ] ε c` is injective at `c`.
* `CategoryTheory.Functor.exists_mem_submonoid_tateFunctor_map_eq_zsmul_add_nsmul`: locally at a
  submonoid `M` of `ι.obj c` whose localization is a domain with `n ≠ 0`, every element of the Tate
  module pushes forward to a `ℤ`-multiple of `tateSectionOfCyclotomic` modulo `n`.
* `exists_mem_submonoid_mem_range_tensorSectionNatTrans_tateSectionOfCyclotomic_app_app` (in
  `CategoryTheory.Functor`): local surjectivity at any submonoid `M` of `ι.obj c` whose
  localization is a domain with `n ≠ 0` (and its prime-ideal specialization
  `exists_notMem_mem_range_tensorSectionNatTrans_tateSectionOfCyclotomic_app_app`).
* `CategoryTheory.NatTrans.exists_monoidHom_rat_isRoot_cyclotomic`: constructs `ε` from an
  absolutely integrally closed base ring `A` and a natural transformation
  `(Functor.const C).obj A ⟶ ι`.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/Cohomology/ProjectiveLine/ChernClass.lean` (`New.Variety.tateGen`,
`New.Variety.isCohomEquiv_tensorPoint_tateGen`).
-/

public section

open CategoryTheory TensorProduct Multiplicative

universe w v u

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C]

section CyclotomicTate

variable (ι : C ⥤ CommRingCat.{w}) {n : ℕ}
  (ε : ∀ c : C, Multiplicative ℚ →* (ι.obj c)ˣ)
  (hε_nat : ∀ {c d : C} (f : c ⟶ d),
    (Units.map (ι.map f).hom.toMonoidHom).comp (ε c) = ε d)
  (hε_root : ∀ c : C,
    (Polynomial.cyclotomic n (ι.obj c)).IsRoot ((ε c) (ofAdd (n : ℚ)⁻¹) : ι.obj c))

/-- A compatible family of cyclotomic systems of roots of unity in `ι` yields a section of the
integral Tate module functor `(ι ⋙ CommRingCat.additiveUnits).tateFunctor`. -/
def tateSectionOfCyclotomic (c : C) : (ι ⋙ CommRingCat.additiveUnits).tateFunctor.obj c :=
  (ι.tateFunctorAdditiveUnitsEquiv c).symm
    (_root_.Additive.ofMul ⟨ε c, TauCeti.apply_ofAdd_one_eq_one_of_isRoot_cyclotomic (hε_root c)⟩)

/-- The underlying additive homomorphism of `ι.tateSectionOfCyclotomic ε hε_root c` is
`(ε c).toAdditiveRight`. -/
@[simp]
theorem tateSectionOfCyclotomic_val (c : C) :
    (ι.tateSectionOfCyclotomic ε hε_root c).val = (ε c).toAdditiveRight :=
  ι.tateFunctorAdditiveUnitsEquiv_symm_apply_val c _

/-- Applying `tateFunctorAdditiveUnitsEquiv` to `tateSectionOfCyclotomic` recovers `ε c`. -/
theorem tateFunctorAdditiveUnitsEquiv_tateSectionOfCyclotomic_val (c : C) :
    (ι.tateFunctorAdditiveUnitsEquiv c (ι.tateSectionOfCyclotomic ε hε_root c)).toMul.val =
      ε c :=
  ι.tateFunctorAdditiveUnitsEquiv_apply_symm_val c _

include hε_nat in
/-- If `ε` is compatible along `ι` (`hε_nat`), then `tateSectionOfCyclotomic` is a compatible
family of sections of the Tate module functor. -/
theorem tateSectionOfCyclotomic_naturality {c d : C} (f : c ⟶ d) :
    (ι ⋙ CommRingCat.additiveUnits).tateFunctor.map f
      (ι.tateSectionOfCyclotomic ε hε_root c) = ι.tateSectionOfCyclotomic ε hε_root d := by
  refine ι.tateFunctorAdditiveUnitsEquiv_ext ?_
  rw [ι.tateFunctorAdditiveUnitsEquiv_map_val,
    ι.tateFunctorAdditiveUnitsEquiv_tateSectionOfCyclotomic_val,
    ι.tateFunctorAdditiveUnitsEquiv_tateSectionOfCyclotomic_val, hε_nat f]

/-- If `S.obj c` is killed by `n` and `ι.obj c` admits a ring homomorphism `ψ` to a domain `K` with
`(n : K) ≠ 0`, then `s ↦ s ⊗ₜ[ℤ] ε c` is injective at `c`. -/
theorem tensorSectionNatTrans_tateSectionOfCyclotomic_app_app_injective
    {S : C ⥤ AddCommGrpCat.{w}} {c : C}
    (hS : ∀ s : S.obj c, n • s = 0) {K : Type*} [CommRing K] [IsDomain K] [NeZero (n : K)]
    (ψ : ι.obj c →+* K) :
    Function.Injective (((tensorSectionNatTrans (ι.tateSectionOfCyclotomic ε hε_root)
      (ι.tateSectionOfCyclotomic_naturality ε hε_nat hε_root)).app S).app c) := by
  have : NeZero n := .of_neZero_natCast K
  let : Module (ZMod n) (S.obj c) := AddCommGroup.zmodModule hS
  let logMap : (ι ⋙ CommRingCat.additiveUnits).tateFunctor.obj c →+ ZMod n :=
    (ψ.ratRootLog (ε c) (hε_root c)).comp (ι.tateFunctorAdditiveUnitsEquiv c).toAddMonoidHom
  let pairing : S.obj c →ₗ[ℤ]
      (ι ⋙ CommRingCat.additiveUnits).tateFunctor.obj c →ₗ[ℤ] S.obj c :=
    (logMap.toIntLinearMap.smulRight (1 : S.obj c →ₗ[ℤ] S.obj c)).flip
  refine Function.LeftInverse.injective (g := TensorProduct.lift pairing) fun s ↦ ?_
  have hself : logMap (ι.tateSectionOfCyclotomic ε hε_root c) = 1 := by
    rw [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, tateSectionOfCyclotomic,
      (ι.tateFunctorAdditiveUnitsEquiv c).apply_symm_apply, ψ.ratRootLog_self]
  rw [tensorSectionNatTrans_app_app_apply, TensorProduct.lift.tmul]
  simp [pairing, hself]

include hε_nat in
/-- Locally at a submonoid `M` of `ι.obj c` whose localization is a domain with `n ≠ 0`, every
element `t` of `(ι ⋙ CommRingCat.additiveUnits).tateFunctor.obj c` pushes forward along morphisms
inverting some `a ∈ M` to a `ℤ`-multiple of `tateSectionOfCyclotomic` modulo `n`. -/
theorem exists_mem_submonoid_tateFunctor_map_eq_zsmul_add_nsmul {c : C}
    (t : (ι ⋙ CommRingCat.additiveUnits).tateFunctor.obj c)
    (M : Submonoid (ι.obj c)) [IsDomain (Localization M)] [NeZero (n : Localization M)] :
    ∃ (i : ℤ) (a : ι.obj c), a ∈ M ∧ ∀ (d : C) (f : c ⟶ d), IsUnit (ι.map f a) →
      ∃ τ : (ι ⋙ CommRingCat.additiveUnits).tateFunctor.obj d,
        (ι ⋙ CommRingCat.additiveUnits).tateFunctor.map f t =
          i • ι.tateSectionOfCyclotomic ε hε_root d + n • τ := by
  have ht₁ : (ι.tateFunctorAdditiveUnitsEquiv c t).toMul.val (ofAdd 1) = 1 :=
    MonoidHom.mem_ker.mp (ι.tateFunctorAdditiveUnitsEquiv c t).toMul.property
  obtain ⟨i, a, ha, hpow⟩ := M.exists_mem_submonoid_and_exists_pow_eq (hε_root c) ht₁
  refine ⟨i, a, ha, fun d f hfa ↦ ?_⟩
  obtain ⟨τ, hτ₁, hτ_pow⟩ := hpow (ι.map f).hom hfa
  refine ⟨(ι.tateFunctorAdditiveUnitsEquiv d).symm
      (_root_.Additive.ofMul ⟨τ, MonoidHom.mem_ker.mpr hτ₁⟩),
    ι.tateFunctorAdditiveUnitsEquiv_ext ?_⟩
  rw [ι.tateFunctorAdditiveUnitsEquiv_map_val, ι.tateFunctorAdditiveUnitsEquiv_add_val,
    ι.tateFunctorAdditiveUnitsEquiv_zsmul_val, ι.tateFunctorAdditiveUnitsEquiv_nsmul_val,
    ι.tateFunctorAdditiveUnitsEquiv_tateSectionOfCyclotomic_val,
    ι.tateFunctorAdditiveUnitsEquiv_apply_symm_val]
  refine MonoidHom.ext fun q ↦ ?_
  have hq := congrArg (fun g : Multiplicative ℚ →* (ι.obj d)ˣ ↦ g q) hτ_pow.symm
  have hεq := congrArg (fun g : Multiplicative ℚ →* (ι.obj d)ˣ ↦ g q) (hε_nat f)
  simp only [MonoidHom.comp_apply, MonoidHom.mul_apply, MonoidHom.inv_apply,
    MonoidHom.zpow_apply, MonoidHom.pow_apply, _root_.map_mul, _root_.map_inv, _root_.map_zpow,
    toMul_ofMul] at hq hεq ⊢
  rwa [hεq, mul_inv_eq_iff_eq_mul, mul_comm] at hq

/-- Local surjectivity of `S ⟶ S ⊗ 𝕋` along `ε`: if `S.obj c` is killed by `n` and `M` is a
submonoid of `ι.obj c` whose localization is a domain with `n ≠ 0`, then every element `x` of
`(S ⊗ 𝕋).obj c` lands in the image of `S ⟶ S ⊗ 𝕋` along every morphism inverting some `a ∈ M`. -/
theorem exists_mem_submonoid_mem_range_tensorSectionNatTrans_tateSectionOfCyclotomic_app_app
    {S : C ⥤ AddCommGrpCat.{w}} {c : C} (hS : ∀ s : S.obj c, n • s = 0)
    (x : (((objectwiseTensor C).obj S).obj (ι ⋙ CommRingCat.additiveUnits).tateFunctor).obj c)
    (M : Submonoid (ι.obj c)) [IsDomain (Localization M)] [NeZero (n : Localization M)] :
    ∃ a ∈ M, ∀ (d : C) (f : c ⟶ d), IsUnit (ι.map f a) →
      (((objectwiseTensor C).obj S).obj (ι ⋙ CommRingCat.additiveUnits).tateFunctor).map f x ∈
        Set.range (((tensorSectionNatTrans (ι.tateSectionOfCyclotomic ε hε_root)
          (ι.tateSectionOfCyclotomic_naturality ε hε_nat hε_root)).app S).app d) := by
  induction x using TensorProduct.inductionOn with
  | tmul s t =>
    obtain ⟨i, a, ha, hdiff⟩ :=
      ι.exists_mem_submonoid_tateFunctor_map_eq_zsmul_add_nsmul ε hε_nat hε_root t M
    refine ⟨a, ha, fun d f hfa ↦ ?_⟩
    obtain ⟨τ, hτ⟩ := hdiff d f hfa
    refine ⟨i • S.map f s, ?_⟩
    have hnt : S.map f s ⊗ₜ[ℤ] (n • τ) = 0 := by
      rw [← natCast_zsmul, ← smul_tmul, natCast_zsmul, ← _root_.map_nsmul, hS s, _root_.map_zero,
        zero_tmul]
    rw [tensorSectionNatTrans_app_app_apply, objectwiseTensor.obj_obj_map_tmul, hτ, tmul_add,
      hnt, add_zero, smul_tmul]
  | add x y ihx ihy =>
    obtain ⟨a, ha, hax⟩ := ihx
    obtain ⟨b, hb, hby⟩ := ihy
    refine ⟨a * b, M.mul_mem ha hb, fun d f hfab ↦ ?_⟩
    rw [_root_.map_mul] at hfab
    obtain ⟨sx, hsx⟩ := hax d f (isUnit_of_mul_isUnit_left hfab)
    obtain ⟨sy, hsy⟩ := hby d f (isUnit_of_mul_isUnit_right hfab)
    exact ⟨sx + sy,
      (_root_.map_add _ sx sy).trans
        ((congrArg₂ (· + ·) hsx hsy).trans (_root_.map_add _ x y).symm)⟩

/-- Zariski-local surjectivity of `S ⟶ S ⊗ 𝕋` along `ε`: if `S.obj c` is killed by `n` and `m` is
a prime ideal of `ι.obj c` whose localization is a domain with `n ≠ 0`, then every element `x` of
`(S ⊗ 𝕋).obj c` lands in the image of `S ⟶ S ⊗ 𝕋` along every morphism inverting some `a ∉ m`. -/
theorem exists_notMem_mem_range_tensorSectionNatTrans_tateSectionOfCyclotomic_app_app
    {S : C ⥤ AddCommGrpCat.{w}} {c : C} (hS : ∀ s : S.obj c, n • s = 0)
    (x : (((objectwiseTensor C).obj S).obj (ι ⋙ CommRingCat.additiveUnits).tateFunctor).obj c)
    (m : Ideal (ι.obj c)) [m.IsPrime]
    [IsDomain (Localization.AtPrime m)] [NeZero (n : Localization.AtPrime m)] :
    ∃ a ∉ m, ∀ (d : C) (f : c ⟶ d), IsUnit (ι.map f a) →
      (((objectwiseTensor C).obj S).obj (ι ⋙ CommRingCat.additiveUnits).tateFunctor).map f x ∈
        Set.range (((tensorSectionNatTrans (ι.tateSectionOfCyclotomic ε hε_root)
          (ι.tateSectionOfCyclotomic_naturality ε hε_nat hε_root)).app S).app d) :=
  ι.exists_mem_submonoid_mem_range_tensorSectionNatTrans_tateSectionOfCyclotomic_app_app
    ε hε_nat hε_root hS x m.primeCompl

end CyclotomicTate

end CategoryTheory.Functor

namespace CategoryTheory.NatTrans

variable {C : Type u} [Category.{v} C]

/-- Over an absolutely integrally closed ring `A`, every functor `ι : C ⥤ CommRingCat.{w}` with
a natural transformation `(Functor.const C).obj A ⟶ ι` admits a compatible family of cyclotomic
systems of roots of unity of order `n ≠ 0`. -/
theorem exists_monoidHom_rat_isRoot_cyclotomic
    {A : CommRingCat.{w}} [TauCeti.IsAbsolutelyIntegrallyClosed A]
    {ι : C ⥤ CommRingCat.{w}} (α : (Functor.const C).obj A ⟶ ι) {n : ℕ} (hn : n ≠ 0) :
    ∃ ε : ∀ c : C, Multiplicative ℚ →* (ι.obj c)ˣ,
      (∀ {c d : C} (f : c ⟶ d),
        (Units.map (ι.map f).hom.toMonoidHom).comp (ε c) = ε d) ∧
      (∀ c : C,
        (Polynomial.cyclotomic n (ι.obj c)).IsRoot ((ε c) (ofAdd (n : ℚ)⁻¹) : ι.obj c)) := by
  obtain ⟨χ, -, hχ⟩ :=
    TauCeti.IsAbsolutelyIntegrallyClosed.exists_monoidHom_rat_isRoot_cyclotomic (A := A) hn
  refine ⟨fun c ↦ (Units.map (α.app c).hom.toMonoidHom).comp χ, ?_, ?_⟩
  · intro c d f
    ext q
    have hnat : α.app c ≫ ι.map f = α.app d := by simpa using (α.naturality f).symm
    simp [MonoidHom.comp_apply, Units.coe_map, ← CommRingCat.comp_apply, hnat]
  · intro c
    simpa [Polynomial.map_cyclotomic] using hχ.map (α.app c).hom

end CategoryTheory.NatTrans
