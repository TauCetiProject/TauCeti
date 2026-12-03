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

For an `n`-torsion functor `S : C ⥤ AddCommGrpCat.{w}` and a compatible cyclotomic section `ε` of
the integral Tate module `𝕋 = (ι ⋙ CommRingCat.additiveUnits).tateFunctor`, the injectivity and
Zariski-local surjectivity results in this file show that `s ↦ s ⊗ₜ[ℤ] ε` is a Zariski-local
isomorphism `S ⟶ S ⊗ 𝕋`. For coefficient functors satisfying Zariski descent, this yields an
`Ext`-equivalence used to identify Tate twists of torsion coefficients.

## Main definitions and results

* `CategoryTheory.tateFunctorAdditiveUnitsEquiv`: identifies
  `(ι ⋙ CommRingCat.additiveUnits).tateFunctor.obj c` with compatible systems of units
  `Multiplicative ℚ →* (ι.obj c)ˣ` sending `ofAdd 1` to `1`.
* `CategoryTheory.tateSectionOfCyclotomic`: packages a compatible family `ε` of cyclotomic systems
  of roots of unity as a compatible section of `(ι ⋙ CommRingCat.additiveUnits).tateFunctor`.
* `CategoryTheory.tensorSectionNatTrans_app_app_injective`: if `S.obj c` is killed by `n` and
  `ι.obj c` maps to a domain `K` with `(n : K) ≠ 0`, then `s ↦ s ⊗ₜ[ℤ] ε c` is injective at `c`.
* `CategoryTheory.exists_mem_submonoid_mem_range_tensorSectionNatTrans_app_app`: local surjectivity
  at any submonoid `M` of `ι.obj c` whose localization is a domain with `n ≠ 0` (and its
  prime-ideal specialization `exists_notMem_mem_range_tensorSectionNatTrans_app_app`).
* `CategoryTheory.exists_cyclotomicTateSection`: constructs `ε` from an absolutely integrally
  closed base ring `A` and a natural transformation `(Functor.const C).obj A ⟶ ι`.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/Cohomology/ProjectiveLine/ChernClass.lean` (`New.Variety.tateGen`,
`New.Variety.isCohomEquiv_tensorPoint_tateGen`).
-/

public section

open CategoryTheory TensorProduct Multiplicative

universe w v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- Equivalence identifying elements of the Tate module functor
`(ι ⋙ CommRingCat.additiveUnits).tateFunctor.obj c` with compatible systems of units
`Multiplicative ℚ →* (ι.obj c)ˣ` sending `ofAdd 1` to `1`. -/
def tateFunctorAdditiveUnitsEquiv (ι : C ⥤ CommRingCat.{w}) (c : C) :
    (ι ⋙ CommRingCat.additiveUnits).tateFunctor.obj c ≃+
      Additive (MonoidHom.eval (ofAdd (1 : ℚ)) :
        (Multiplicative ℚ →* (ι.obj c)ˣ) →* (ι.obj c)ˣ).ker where
  toFun χ := Additive.ofMul ⟨χ.val.toMultiplicative,
    MonoidHom.mem_ker.mpr (congrArg Additive.toMul (AddMonoidHom.mem_ker.mp χ.property))⟩
  invFun χ := ⟨χ.toMul.val.toAdditive,
    AddMonoidHom.mem_ker.mpr (congrArg Additive.ofMul χ.toMul.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- The underlying homomorphism of `tateFunctorAdditiveUnitsEquiv ι c χ` is
`χ.val.toMultiplicative`. -/
@[simp]
theorem tateFunctorAdditiveUnitsEquiv_apply_val (ι : C ⥤ CommRingCat.{w}) (c : C)
    (χ : (ι ⋙ CommRingCat.additiveUnits).tateFunctor.obj c) :
    (tateFunctorAdditiveUnitsEquiv ι c χ).toMul.val = χ.val.toMultiplicative :=
  (rfl)

/-- The underlying homomorphism of `(tateFunctorAdditiveUnitsEquiv ι c).symm χ` is
`χ.toMul.val.toAdditive`. -/
@[simp]
theorem tateFunctorAdditiveUnitsEquiv_symm_apply_val (ι : C ⥤ CommRingCat.{w}) (c : C)
    (χ : Additive (MonoidHom.eval (ofAdd (1 : ℚ)) :
      (Multiplicative ℚ →* (ι.obj c)ˣ) →* (ι.obj c)ˣ).ker) :
    ((tateFunctorAdditiveUnitsEquiv ι c).symm χ).val = χ.toMul.val.toAdditive :=
  (rfl)

/-- Naturality of `tateFunctorAdditiveUnitsEquiv` along morphisms `f : c ⟶ d`. -/
theorem tateFunctorAdditiveUnitsEquiv_map_val (ι : C ⥤ CommRingCat.{w}) {c d : C} (f : c ⟶ d)
    (χ : (ι ⋙ CommRingCat.additiveUnits).tateFunctor.obj c) :
    (tateFunctorAdditiveUnitsEquiv ι d
      ((ι ⋙ CommRingCat.additiveUnits).tateFunctor.map f χ)).toMul.val =
      (Units.map (ι.map f).hom.toMonoidHom).comp
        (tateFunctorAdditiveUnitsEquiv ι c χ).toMul.val := by
  refine MonoidHom.ext fun q ↦ ?_
  rw [tateFunctorAdditiveUnitsEquiv_apply_val, MonoidHom.comp_apply,
    tateFunctorAdditiveUnitsEquiv_apply_val, Functor.tateFunctor_map_apply_val]
  rfl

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
  (tateFunctorAdditiveUnitsEquiv ι c).symm
    (Additive.ofMul ⟨ε c, TauCeti.apply_ofAdd_one_eq_one_of_isRoot_cyclotomic (hε_root c)⟩)

/-- The underlying additive homomorphism of `tateSectionOfCyclotomic ι ε hε_root c` is
`(ε c).toAdditive`. -/
@[simp]
theorem tateSectionOfCyclotomic_val (c : C) :
    (tateSectionOfCyclotomic ι ε hε_root c).val = (ε c).toAdditive :=
  (rfl)

/-- Applying `tateFunctorAdditiveUnitsEquiv` to `tateSectionOfCyclotomic` recovers `ε c`. -/
theorem tateFunctorAdditiveUnitsEquiv_tateSectionOfCyclotomic_val (c : C) :
    (tateFunctorAdditiveUnitsEquiv ι c (tateSectionOfCyclotomic ι ε hε_root c)).toMul.val =
      ε c :=
  (rfl)

include hε_nat in
/-- If `ε` is compatible along `ι` (`hε_nat`), then `tateSectionOfCyclotomic` is a compatible
family of sections of the Tate module functor. -/
theorem tateSectionOfCyclotomic_naturality {c d : C} (f : c ⟶ d) :
    (ι ⋙ CommRingCat.additiveUnits).tateFunctor.map f
      (tateSectionOfCyclotomic ι ε hε_root c) = tateSectionOfCyclotomic ι ε hε_root d := by
  refine (tateFunctorAdditiveUnitsEquiv ι d).injective <| Additive.toMul.injective <| Subtype.ext ?_
  rw [tateFunctorAdditiveUnitsEquiv_map_val,
    tateFunctorAdditiveUnitsEquiv_tateSectionOfCyclotomic_val,
    tateFunctorAdditiveUnitsEquiv_tateSectionOfCyclotomic_val, hε_nat f]

/-- If `S.obj c` is killed by `n` and `ι.obj c` admits a ring homomorphism `ψ` to a domain `K` with
`(n : K) ≠ 0`, then `s ↦ s ⊗ₜ[ℤ] ε c` is injective at `c`. -/
theorem tensorSectionNatTrans_app_app_injective {S : C ⥤ AddCommGrpCat.{w}} {c : C}
    (hS : ∀ s : S.obj c, n • s = 0) {K : Type*} [CommRing K] [IsDomain K] [NeZero (n : K)]
    (ψ : ι.obj c →+* K) :
    Function.Injective (((tensorSectionNatTrans (tateSectionOfCyclotomic ι ε hε_root)
      (tateSectionOfCyclotomic_naturality ι ε hε_nat hε_root)).app S).app c) := by
  have : NeZero n := .of_neZero_natCast K
  let : Module (ZMod n) (S.obj c) := AddCommGroup.zmodModule hS
  let logMap : (ι ⋙ CommRingCat.additiveUnits).tateFunctor.obj c →+ ZMod n :=
    (ψ.ratRootLog (ε c) (hε_root c)).comp (tateFunctorAdditiveUnitsEquiv ι c).toAddMonoidHom
  let pairing : S.obj c →ₗ[ℤ]
      (ι ⋙ CommRingCat.additiveUnits).tateFunctor.obj c →ₗ[ℤ] S.obj c :=
    (logMap.toIntLinearMap.smulRight (1 : S.obj c →ₗ[ℤ] S.obj c)).flip
  refine Function.LeftInverse.injective (g := TensorProduct.lift pairing) fun s ↦ ?_
  have hself : logMap (tateSectionOfCyclotomic ι ε hε_root c) = 1 := by
    have h : tateFunctorAdditiveUnitsEquiv ι c (tateSectionOfCyclotomic ι ε hε_root c) =
        Additive.ofMul ⟨ε c, TauCeti.apply_ofAdd_one_eq_one_of_isRoot_cyclotomic (hε_root c)⟩ :=
      Additive.toMul.injective <| Subtype.ext <|
        tateFunctorAdditiveUnitsEquiv_tateSectionOfCyclotomic_val ι ε hε_root c
    rw [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, h, ψ.ratRootLog_self]
  rw [tensorSectionNatTrans_app_app_apply, TensorProduct.lift.tmul]
  simp [pairing, hself]

/-- Local surjectivity of `S ⟶ S ⊗ 𝕋` along `ε`: if `S` is killed by `n` and `M` is a submonoid
of `ι.obj c` whose localization is a domain with `n ≠ 0`, then every element `x` of `(S ⊗ 𝕋).obj c`
lands in the image of `S ⟶ S ⊗ 𝕋` along every morphism inverting some `a ∈ M`. -/
theorem exists_mem_submonoid_mem_range_tensorSectionNatTrans_app_app {S : C ⥤ AddCommGrpCat.{w}}
    (hS : ∀ (d : C) (s : S.obj d), n • s = 0) {c : C}
    (x : (((objectwiseTensor C).obj S).obj (ι ⋙ CommRingCat.additiveUnits).tateFunctor).obj c)
    (M : Submonoid (ι.obj c)) [IsDomain (Localization M)] [NeZero (n : Localization M)] :
    ∃ a ∈ M, ∀ (d : C) (f : c ⟶ d), IsUnit (ι.map f a) →
      (((objectwiseTensor C).obj S).obj (ι ⋙ CommRingCat.additiveUnits).tateFunctor).map f x ∈
        Set.range (((tensorSectionNatTrans (tateSectionOfCyclotomic ι ε hε_root)
          (tateSectionOfCyclotomic_naturality ι ε hε_nat hε_root)).app S).app d) := by
  induction x using TensorProduct.inductionOn with
  | tmul s t =>
    let tM := (tateFunctorAdditiveUnitsEquiv ι c t).toMul
    have ht₁ : tM.val (ofAdd 1) = 1 := by
      have h := tM.property
      rw [MonoidHom.mem_ker] at h
      exact h
    obtain ⟨i, a, ha, hpow⟩ := M.exists_mem_submonoid_and_exists_pow_eq (hε_root c) ht₁
    refine ⟨a, ha, fun d f hfa ↦ ?_⟩
    obtain ⟨τ, hτ₁, hτ_pow⟩ := hpow (ι.map f).hom hfa
    let τ' : (ι ⋙ CommRingCat.additiveUnits).tateFunctor.obj d :=
      (tateFunctorAdditiveUnitsEquiv ι d).symm (Additive.ofMul ⟨τ, MonoidHom.mem_ker.mpr hτ₁⟩)
    have hdiff : (ι ⋙ CommRingCat.additiveUnits).tateFunctor.map f t =
        i • tateSectionOfCyclotomic ι ε hε_root d + n • τ' := by
      refine (tateFunctorAdditiveUnitsEquiv ι d).injective <| Additive.toMul.injective <|
        Subtype.ext <| MonoidHom.ext fun q ↦ ?_
      have hq := congrArg (fun g : Multiplicative ℚ →* (ι.obj d)ˣ ↦ g q) hτ_pow.symm
      have hεq := congrArg (fun g : Multiplicative ℚ →* (ι.obj d)ˣ ↦ g q) (hε_nat f)
      simp only [MonoidHom.comp_apply, MonoidHom.mul_apply, MonoidHom.inv_apply,
        MonoidHom.zpow_apply, MonoidHom.pow_apply, map_mul, map_inv, map_zpow] at hq hεq
      rw [hεq, mul_inv_eq_iff_eq_mul, mul_comm] at hq
      simpa [-tateFunctorAdditiveUnitsEquiv_apply_val, tateFunctorAdditiveUnitsEquiv_map_val,
        tateFunctorAdditiveUnitsEquiv_tateSectionOfCyclotomic_val, τ', tM] using hq
    refine ⟨i • S.map f s, ?_⟩
    rw [tensorSectionNatTrans_app_app_apply, objectwiseTensor.obj_obj_map_tmul, hdiff,
      TensorProduct.tmul_add, TensorProduct.smul_tmul, ← natCast_zsmul τ' n,
      ← TensorProduct.smul_tmul (r := (n : ℤ)), natCast_zsmul, hS d, TensorProduct.zero_tmul,
      add_zero]
  | add x y ihx ihy =>
    obtain ⟨a, ha, hax⟩ := ihx
    obtain ⟨b, hb, hby⟩ := ihy
    refine ⟨a * b, M.mul_mem ha hb, fun d f hfab ↦ ?_⟩
    rw [map_mul] at hfab
    obtain ⟨sx, hsx⟩ := hax d f (isUnit_of_mul_isUnit_left hfab)
    obtain ⟨sy, hsy⟩ := hby d f (isUnit_of_mul_isUnit_right hfab)
    exact ⟨sx + sy,
      (map_add _ sx sy).trans ((congrArg₂ (· + ·) hsx hsy).trans (map_add _ x y).symm)⟩

/-- Zariski-local surjectivity of `S ⟶ S ⊗ 𝕋` along `ε`: if `S` is killed by `n` and `m` is a
prime ideal of `ι.obj c` whose localization is a domain with `n ≠ 0`, then every element `x` of
`(S ⊗ 𝕋).obj c` lands in the image of `S ⟶ S ⊗ 𝕋` along every morphism inverting some `a ∉ m`. -/
theorem exists_notMem_mem_range_tensorSectionNatTrans_app_app {S : C ⥤ AddCommGrpCat.{w}}
    (hS : ∀ (d : C) (s : S.obj d), n • s = 0) {c : C}
    (x : (((objectwiseTensor C).obj S).obj (ι ⋙ CommRingCat.additiveUnits).tateFunctor).obj c)
    (m : Ideal (ι.obj c)) [m.IsPrime]
    [IsDomain (Localization.AtPrime m)] [NeZero (n : Localization.AtPrime m)] :
    ∃ a ∉ m, ∀ (d : C) (f : c ⟶ d), IsUnit (ι.map f a) →
      (((objectwiseTensor C).obj S).obj (ι ⋙ CommRingCat.additiveUnits).tateFunctor).map f x ∈
        Set.range (((tensorSectionNatTrans (tateSectionOfCyclotomic ι ε hε_root)
          (tateSectionOfCyclotomic_naturality ι ε hε_nat hε_root)).app S).app d) :=
  exists_mem_submonoid_mem_range_tensorSectionNatTrans_app_app ι ε hε_nat hε_root hS x m.primeCompl

end CyclotomicTate

/-- Over an absolutely integrally closed ring `A`, every functor `ι : C ⥤ CommRingCat.{w}` with
a natural transformation `(Functor.const C).obj A ⟶ ι` admits a compatible family of cyclotomic
systems of roots of unity of order `n ≠ 0`. -/
theorem exists_cyclotomicTateSection {A : CommRingCat.{w}} [TauCeti.IsAbsolutelyIntegrallyClosed A]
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
    have hnat : (α.app c ≫ ι.map f) = α.app d := by simpa using (α.naturality f).symm
    exact congrArg (fun g : A ⟶ ι.obj d ↦ (g (χ (ofAdd q) : A) : ι.obj d)) hnat
  · intro c
    simpa [Polynomial.map_cyclotomic] using hχ.map (α.app c).hom

end CategoryTheory
