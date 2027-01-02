/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Decalage.Bounds

/-!
# Good truncations of principal décalage

The upper comparison applies to the good upper truncation, whose terms are still
torsion-free for the chosen scalar. For the lower comparison, a divided boundary
is an ordinary boundary at the cutoff precisely when the relevant torsion vanishes.
This gives the chain maps of Bhatt–Morrow–Scholze, Lemma 6.9, in principal coordinates.
-/

public section

open CategoryTheory

universe v u

namespace CochainComplex

variable {R : Type u} [CommRing R] {C D : CochainComplex (ModuleCat.{v} R) ℤ}
  {f : R} (hC : ∀ i, IsSMulRegular (C.X i) f) (hD : ∀ i, IsSMulRegular (D.X i) f)

section Upper

variable (b : ℤ)

include hC in
lemma isSMulRegular_truncLE (i : ℤ) : IsSMulRegular ((C.truncLE b).X i) f := by
  have hm : Mono ((C.ιTruncLE b).f i) := by unfold ιTruncLE; infer_instance
  exact (hC i).of_injective ((C.ιTruncLE b).f i).hom ((ModuleCat.mono_iff_injective _).1 hm)

/-- The upper comparison in normalized coordinates, including the cycles at the cutoff. -/
noncomputable def truncLEToPrincipalDecalage :
    C.truncLE b ⟶ (C.principalDecalage f hC).truncLE b :=
  inv ((C.truncLE b).ιTruncLE b) ≫ truncLEMap
    (toPrincipalDecalageLE (isSMulRegular_truncLE hC b) b ≫
      principalDecalageMap (isSMulRegular_truncLE hC b) hC (C.ιTruncLE b)) b

@[reassoc]
lemma truncLEToPrincipalDecalage_comp_ι :
    truncLEToPrincipalDecalage hC b ≫ (C.principalDecalage f hC).ιTruncLE b =
      toPrincipalDecalageLE (isSMulRegular_truncLE hC b) b ≫
        principalDecalageMap (isSMulRegular_truncLE hC b) hC (C.ιTruncLE b) := by
  rw [truncLEToPrincipalDecalage, Category.assoc, ιTruncLE_naturality, IsIso.inv_hom_id_assoc]

@[reassoc]
lemma truncLEToPrincipalDecalage_naturality (φ : C ⟶ D) :
    truncLEMap φ b ≫ truncLEToPrincipalDecalage hD b =
      truncLEToPrincipalDecalage hC b ≫ truncLEMap (principalDecalageMap hC hD φ) b := by
  have : Mono ((D.principalDecalage f hD).ιTruncLE b) := by unfold ιTruncLE; infer_instance
  rw [← cancel_mono ((D.principalDecalage f hD).ιTruncLE b), Category.assoc, Category.assoc,
    truncLEToPrincipalDecalage_comp_ι, ιTruncLE_naturality,
    truncLEToPrincipalDecalage_comp_ι_assoc, toPrincipalDecalageLE_naturality_assoc
      (isSMulRegular_truncLE hC b), ← principalDecalageMap_comp,
    ← principalDecalageMap_comp, ιTruncLE_naturality]

end Upper

section Lower

variable (a : ℤ) (ha : IsSMulRegular (C.homology a) f)

include hC ha in
/-- At a torsion-free cohomology degree, every divided boundary is an ordinary boundary. -/
lemma exists_d_eq_principalDecalage_d (i : ℤ) (hi : i + 1 = a)
    (x : C.decalageSubmodule f i) :
    ∃ y : C.X i, C.d i a y = Subtype.val ((C.principalDecalage f hC).d i a x) := by
  subst a
  rw [principalDecalage_d_apply]
  let z := C.moduleCatCyclesMk (principalDecalageD hC i x).val _ (CochainComplex.next ℤ _)
    (d_principalDecalageD hC i x)
  have hz : C.iCycles (i + 1) z = (principalDecalageD hC i x).val :=
    C.iCycles_moduleCatCyclesMk _ _ _ _ _
  have hp : (ComplexShape.up ℤ).prev (i + 1) = i := by rw [CochainComplex.prev]; omega
  have hzero : C.homologyπ (i + 1) z = 0 := by
    refine ha ?_
    beta_reduce
    rw [smul_zero, ← map_smul, C.moduleCat_homologyπ_eq_zero_iff_exists_d_eq hp, map_smul,
      hz, smul_principalDecalageD]
    exact ⟨x.val, rfl⟩
  rw [C.moduleCat_homologyπ_eq_zero_iff_exists_d_eq hp, hz] at hzero
  exact hzero

include ha in
private lemma lower_comm (i : ℤ) (x : C.decalageSubmodule f i) :
    (C.πTruncGE a).f (i + 1) (f ^ (i + 1 - a).toNat •
        Subtype.val ((C.principalDecalage f hC).d i (i + 1) x)) =
      (C.truncGE a).d i (i + 1) ((C.πTruncGE a).f i (f ^ (i - a).toNat • x.val)) := by
  by_cases hi : a ≤ i
  · rw [HomologicalComplex.Hom.comm_apply, map_smul (C.d i (i + 1)).hom,
      show (i + 1 - a).toNat = (i - a).toNat + 1 by omega, pow_succ, mul_smul,
      smul_principalDecalage_d]
  have hzero : (C.πTruncGE a).f i = 0 :=
    ((C.truncGE a).isZero_of_isStrictlyGE a i (by omega)).eq_of_tgt _ _
  by_cases he : i + 1 = a
  · subst a
    obtain ⟨y, hy⟩ := exists_d_eq_principalDecalage_d hC _ ha i rfl x
    rw [← hy, sub_self, Int.toNat_zero, pow_zero, one_smul, ← HomologicalComplex.Hom.comm_apply,
      hzero]
    simp
  · exact (ModuleCat.isZero_iff_subsingleton.1
      ((C.truncGE a).isZero_of_isStrictlyGE a (i + 1) (by omega))).elim _ _

/-- Multiplication by the degree power followed by projection to the good truncation. -/
noncomputable def principalDecalageToTruncGE :
    C.principalDecalage f hC ⟶ C.truncGE a :=
  CochainComplex.ofHom (fun i ↦ ModuleCat.ofHom
    ((f ^ (i - a).toNat) • (C.decalageSubmodule f i).subtype) ≫ (C.πTruncGE a).f i)
    fun i ↦ ConcreteCategory.ext_apply fun x ↦ lower_comm hC a ha i x

@[simp]
lemma principalDecalageToTruncGE_f_apply (i : ℤ) (x : C.decalageSubmodule f i) :
    (principalDecalageToTruncGE hC a ha).f i x =
      (C.πTruncGE a).f i (f ^ (i - a).toNat • x.val) := (rfl)

/-- The lower comparison on good truncations, using torsion-freeness only at the cutoff
on cohomology in addition to termwise torsion-freeness. -/
noncomputable def principalDecalageTruncGE :
    (C.principalDecalage f hC).truncGE a ⟶ C.truncGE a :=
  truncGEMap (principalDecalageToTruncGE hC a ha) a ≫ inv ((C.truncGE a).πTruncGE a)

@[reassoc]
lemma π_comp_principalDecalageTruncGE :
    (C.principalDecalage f hC).πTruncGE a ≫ principalDecalageTruncGE hC a ha =
      principalDecalageToTruncGE hC a ha := by
  rw [principalDecalageTruncGE, ← Category.assoc, πTruncGE_naturality, Category.assoc,
    IsIso.hom_inv_id, Category.comp_id]

@[reassoc]
lemma principalDecalageTruncGE_naturality (ha' : IsSMulRegular (D.homology a) f) (φ : C ⟶ D) :
    truncGEMap (principalDecalageMap hC hD φ) a ≫ principalDecalageTruncGE hD a ha' =
      principalDecalageTruncGE hC a ha ≫ truncGEMap φ a := by
  have : Epi ((C.principalDecalage f hC).πTruncGE a) := by unfold πTruncGE; infer_instance
  rw [← cancel_epi ((C.principalDecalage f hC).πTruncGE a), ← Category.assoc,
    πTruncGE_naturality, Category.assoc, π_comp_principalDecalageTruncGE,
    π_comp_principalDecalageTruncGE_assoc]
  refine HomologicalComplex.hom_ext _ _ fun i ↦ ConcreteCategory.ext_apply fun x ↦ ?_
  have h := HomologicalComplex.congr_hom (πTruncGE_naturality φ a) i
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f] at h
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ModuleCat.comp_apply,
    ModuleCat.comp_apply, principalDecalageToTruncGE_f_apply, principalDecalageToTruncGE_f_apply,
    principalDecalageMap_f_apply, ← ModuleCat.comp_apply, h, ModuleCat.comp_apply,
    map_smul (φ.f i).hom]

end Lower

end CochainComplex
