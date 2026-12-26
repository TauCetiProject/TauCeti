/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Decalage.DerivedSingle
public import TauCeti.Data.ZMod.MulCastHom
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle

/-!
# Derived décalage of cyclic groups

For every `n > 1`, the short exact sequence with middle group `ℤ/n²` and outer
groups `ℤ/n` yields a distinguished triangle. Its outer terms vanish after derived
décalage by `n` while its middle term becomes `ℤ/n`. Thus the images of the first
two maps admit no distinguished completion on the image objects.
-/

public section

noncomputable section

open CategoryTheory Limits Pretriangulated

universe w

namespace DerivedCategory

variable (n : ℕ)

/-- The cyclic self-extension with middle group of order `n²`. -/
@[expose]
def zmodSquareExtension : ShortComplex (ModuleCat.{0} ℤ) :=
  ShortComplex.mk (ModuleCat.ofHom (ZMod.mulCastHom n (pow_two n).symm).toIntLinearMap)
    (ModuleCat.ofHom (ZMod.castHom (dvd_pow_self n (by decide : 2 ≠ 0))
      (ZMod n)).toAddMonoidHom.toIntLinearMap)
    (by exact ConcreteCategory.ext_apply (ZMod.castHom_mulCastHom n (pow_two n).symm))

lemma zmodSquareExtension_shortExact [NeZero n] : (zmodSquareExtension n).ShortExact :=
  ModuleCat.shortComplex_shortExact _ (ZMod.exact_mulCastHom_castHom n (pow_two n).symm)
    (ZMod.mulCastHom_injective _ _ (NeZero.ne n))
    (ZMod.castHom_surjective (dvd_pow_self n (by decide : 2 ≠ 0)))

/-- Quotient of `ℤ/n²` by its `n`-torsion is canonically `ℤ/n`, by reduction. -/
def quotientTorsionByZModSquareIso [NeZero n] :
    (ModuleCat.quotientTorsionBy (n : ℤ)).obj (ModuleCat.of ℤ (ZMod (n ^ 2))) ≅
      ModuleCat.of ℤ (ZMod n) := by
  let q := (ZMod.castHom (dvd_pow_self n (by decide : 2 ≠ 0))
    (ZMod n)).toAddMonoidHom.toIntLinearMap
  have h : Submodule.torsionBy ℤ (ZMod (n ^ 2)) (n : ℤ) = LinearMap.ker q := by
    ext x
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
    rw [Submodule.mem_torsionBy_iff, LinearMap.mem_ker, zsmul_eq_mul]
    change _ ↔ ZMod.castHom (dvd_pow_self n (by decide : 2 ≠ 0)) (ZMod n)
      (a : ZMod (n ^ 2)) = 0
    rw [map_intCast, ← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd,
      ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow, pow_two]
    exact mul_dvd_mul_iff_left (by exact_mod_cast NeZero.ne n)
  exact ((Submodule.quotEquivOfEq _ _ h).trans (q.quotKerEquivOfSurjective
    (ZMod.castHom_surjective (dvd_pow_self n (by decide : 2 ≠ 0))))).toModuleIso

variable [HasDerivedCategory.{w} (ModuleCat.{0} ℤ)] {n} (hn : IsRegular (n : ℤ))

lemma isZero_principalDecalage_single_zmod (j : ℤ) :
    IsZero ((principalDecalage hn).obj ((singleFunctor _ j).obj (ModuleCat.of ℤ (ZMod n)))) := by
  refine ((singleFunctorCompPrincipalDecalageIso hn j).app
    (ModuleCat.of ℤ (ZMod n))).isZero_iff.mpr ?_
  apply (singleFunctor _ j).map_isZero
  rw [ModuleCat.isZero_quotientTorsionBy_iff]
  intro x
  change (n : ℤ) • (x : ZMod n) = 0
  simp [zsmul_eq_mul]

/-- Derived décalage by `n` sends `ℤ/n²` in degree `j` to `ℤ/n` in the same degree. -/
def principalDecalageSingleZModSquareIso [NeZero n] (j : ℤ) :
    (principalDecalage hn).obj ((singleFunctor _ j).obj (ModuleCat.of ℤ (ZMod (n ^ 2)))) ≅
      (singleFunctor _ j).obj (ModuleCat.of ℤ (ZMod n)) :=
  (singleFunctorCompPrincipalDecalageIso hn j).app _ ≪≫
    (singleFunctor _ j).mapIso (quotientTorsionByZModSquareIso n)

lemma not_isZero_principalDecalage_single_zmod_square [NeZero n] (h : 1 < n) (j : ℤ) :
    ¬ IsZero ((principalDecalage hn).obj
      ((singleFunctor _ j).obj (ModuleCat.of ℤ (ZMod (n ^ 2))))) := by
  intro hz
  have hz' := (principalDecalageSingleZModSquareIso hn j).isZero_iff.mp hz
  have hz'' := ((singleFunctorCompHomologyFunctorIso _ j).app
    (ModuleCat.of ℤ (ZMod n))).isZero_iff.mp ((homologyFunctor _ j).map_isZero hz')
  have : Subsingleton (ZMod n) := ModuleCat.subsingleton_of_isZero hz''
  have : Fact (1 < n) := ⟨h⟩
  exact zero_ne_one (Subsingleton.elim (0 : ZMod n) 1)

/-- The cyclic extension is distinguished before décalage. After décalage no
choice of connecting morphism makes its image distinguished. -/
lemma zmodSquareExtension_not_preserved [NeZero n] (h : 1 < n) :
    let T := (zmodSquareExtension_shortExact n).singleTriangle
    let F := principalDecalage hn
    T ∈ distTriang _ ∧ ∀ δ : F.obj T.obj₃ ⟶ (F.obj T.obj₁)⟦(1 : ℤ)⟧,
      Triangle.mk (F.map T.mor₁) (F.map T.mor₂) δ ∉ distTriang _ := by
  refine ⟨(zmodSquareExtension_shortExact n).singleTriangle_distinguished, ?_⟩
  intro δ hδ
  exact not_isZero_principalDecalage_single_zmod_square hn h 0
    (Triangle.isZero₂_of_isZero₁₃ _ hδ (isZero_principalDecalage_single_zmod hn 0)
      (isZero_principalDecalage_single_zmod hn 0))

end DerivedCategory
