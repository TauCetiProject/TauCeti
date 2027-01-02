/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import TauCeti.Algebra.Homology.ModuleCat.Decalage.Basic

/-!
# Comparison with principal décalage on bounded complexes

On complexes strictly supported in degrees at most `b`, multiplication by `f ^ (b - i)`
maps degree `i` into the normalized décalage. On complexes strictly supported in degrees
at least `a`, multiplication by `f ^ (i - a)` maps back. Both composites on an interval
are multiplication by `f ^ (b - a)`. These are the strict bounds case of
Bhatt–Morrow–Scholze, *Integral p-adic Hodge theory*, Lemma 6.9.
-/

public section

open CategoryTheory

universe v u

namespace CochainComplex

variable {R : Type u} [CommRing R] {C D : CochainComplex (ModuleCat.{v} R) ℤ}
  {f : R} (hC : ∀ i, IsSMulRegular (C.X i) f) (hD : ∀ i, IsSMulRegular (D.X i) f)

section Upper

variable (b : ℤ) [C.IsStrictlyLE b]

private lemma pow_smul_mem_decalageSubmodule (f : R) (i : ℤ) (x : C.X i) :
    f ^ (b - i).toNat • x ∈ C.decalageSubmodule f i := by
  by_cases hi : i < b
  · rw [show (b - i).toNat = (b - (i + 1)).toNat + 1 by omega, pow_succ', mul_smul]
    exact smul_mem_decalageSubmodule _ _
  · apply mem_decalageSubmodule_of_d_eq_zero
    rw [(C.isZero_of_isStrictlyLE b (i + 1) (by omega)).eq_of_tgt (C.d i (i + 1)) 0]
    simp

private def toPrincipalDecalageLEF (f : R) (i : ℤ) :
    C.X i ⟶ ModuleCat.of R (C.decalageSubmodule f i) :=
  ModuleCat.ofHom ((LinearMap.lsmul R (C.X i) (f ^ (b - i).toNat)).codRestrict _
    (pow_smul_mem_decalageSubmodule b f i))

private lemma toPrincipalDecalageLEF_apply (f : R) (i : ℤ) (x : C.X i) :
    Subtype.val (toPrincipalDecalageLEF b f i x) = f ^ (b - i).toNat • x := rfl

/-- The upper comparison from a complex supported in degrees at most `b` to its décalage. -/
noncomputable def toPrincipalDecalageLE : C ⟶ C.principalDecalage f hC :=
  CochainComplex.ofHom (toPrincipalDecalageLEF b f) fun i ↦ by
    by_cases hi : i < b
    · ext x
      refine hC (i + 1) ?_
      beta_reduce
      rw [ModuleCat.comp_apply, ModuleCat.comp_apply, smul_principalDecalage_d,
        toPrincipalDecalageLEF_apply, toPrincipalDecalageLEF_apply, map_smul,
        show (b - i).toNat = (b - (i + 1)).toNat + 1 by omega, pow_succ', mul_smul]
    · exact (isZero_principalDecalage_X hC
        (C.isZero_of_isStrictlyLE b (i + 1) (by omega))).eq_of_tgt _ _

@[simp]
lemma toPrincipalDecalageLE_f_apply (i : ℤ) (x : C.X i) :
    Subtype.val ((toPrincipalDecalageLE hC b).f i x) = f ^ (b - i).toNat • x := (rfl)

@[reassoc]
lemma toPrincipalDecalageLE_naturality [D.IsStrictlyLE b] (φ : C ⟶ D) :
    φ ≫ toPrincipalDecalageLE hD b =
      toPrincipalDecalageLE hC b ≫ principalDecalageMap hC hD φ := by
  refine HomologicalComplex.hom_ext _ _ fun i ↦ ConcreteCategory.ext_apply fun x ↦ Subtype.ext ?_
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ModuleCat.comp_apply,
    ModuleCat.comp_apply, principalDecalageMap_f_apply, toPrincipalDecalageLE_f_apply,
    toPrincipalDecalageLE_f_apply, map_smul]

end Upper

section Lower

variable (a : ℤ) [C.IsStrictlyGE a]

/-- The lower comparison from décalage back to a complex supported in degrees at least `a`. -/
noncomputable def fromPrincipalDecalageGE : C.principalDecalage f hC ⟶ C :=
  CochainComplex.ofHom (fun i ↦ ModuleCat.ofHom
    ((f ^ (i - a).toNat) • (C.decalageSubmodule f i).subtype)) fun i ↦ by
      by_cases hi : a ≤ i
      · refine ConcreteCategory.ext_apply fun x ↦ ?_
        change f ^ (i + 1 - a).toNat • Subtype.val ((C.principalDecalage f hC).d i (i + 1) x) =
          C.d i (i + 1) (f ^ (i - a).toNat • x.val)
        rw [map_smul]
        rw [show (i + 1 - a).toNat = (i - a).toNat + 1 by omega, pow_succ, mul_smul,
          smul_principalDecalage_d]
      · exact (isZero_principalDecalage_X hC
          (C.isZero_of_isStrictlyGE a i (by omega))).eq_of_src _ _

@[simp]
lemma fromPrincipalDecalageGE_f_apply (i : ℤ) (x : C.decalageSubmodule f i) :
    (fromPrincipalDecalageGE hC a).f i x = f ^ (i - a).toNat • x.val := (rfl)

@[reassoc]
lemma fromPrincipalDecalageGE_naturality [D.IsStrictlyGE a] (φ : C ⟶ D) :
    principalDecalageMap hC hD φ ≫ fromPrincipalDecalageGE hD a =
      fromPrincipalDecalageGE hC a ≫ φ := by
  refine HomologicalComplex.hom_ext _ _ fun i ↦ ConcreteCategory.ext_apply fun x ↦ ?_
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ModuleCat.comp_apply,
    ModuleCat.comp_apply, fromPrincipalDecalageGE_f_apply, fromPrincipalDecalageGE_f_apply,
    principalDecalageMap_f_apply, map_smul]

end Lower

variable (a b : ℤ) [C.IsStrictlyGE a] [C.IsStrictlyLE b]

/-- On a strict interval the upper then lower comparison is the width power of `f`. -/
@[reassoc]
lemma toPrincipalDecalageLE_comp_fromPrincipalDecalageGE :
    toPrincipalDecalageLE hC b ≫ fromPrincipalDecalageGE hC a =
      f ^ (b - a).toNat • 𝟙 C := by
  refine HomologicalComplex.hom_ext _ _ fun i ↦ ?_
  by_cases hai : a ≤ i
  · by_cases hib : i ≤ b
    · refine ConcreteCategory.ext_apply fun x ↦ ?_
      rw [HomologicalComplex.comp_f, ModuleCat.comp_apply, fromPrincipalDecalageGE_f_apply,
        toPrincipalDecalageLE_f_apply, ← mul_smul, ← pow_add,
        show (i - a).toNat + (b - i).toNat = (b - a).toNat by omega]
      rfl
    · exact (C.isZero_of_isStrictlyLE b i (by omega)).eq_of_src _ _
  · exact (C.isZero_of_isStrictlyGE a i (by omega)).eq_of_src _ _

/-- The opposite composite is the same scalar on the décalage. -/
@[reassoc]
lemma fromPrincipalDecalageGE_comp_toPrincipalDecalageLE :
    fromPrincipalDecalageGE hC a ≫ toPrincipalDecalageLE hC b =
      f ^ (b - a).toNat • 𝟙 (C.principalDecalage f hC) := by
  refine HomologicalComplex.hom_ext _ _ fun i ↦ ?_
  by_cases hai : a ≤ i
  · by_cases hib : i ≤ b
    · refine ConcreteCategory.ext_apply fun x ↦ Subtype.ext ?_
      rw [HomologicalComplex.comp_f, ModuleCat.comp_apply, toPrincipalDecalageLE_f_apply,
        fromPrincipalDecalageGE_f_apply, ← mul_smul, ← pow_add,
        show (b - i).toNat + (i - a).toNat = (b - a).toNat by omega]
      rfl
    · exact (isZero_principalDecalage_X hC (C.isZero_of_isStrictlyLE b i (by omega))).eq_of_src _ _
  · exact (isZero_principalDecalage_X hC (C.isZero_of_isStrictlyGE a i (by omega))).eq_of_src _ _

end CochainComplex
