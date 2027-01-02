/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Decalage.Basic

/-!
# Change of generator for principal décalage

In normalized coordinates for an invertible ideal, changing the generator from
`f = g * u` to `g` multiplies degree `n` by `u ^ n`. This compensates for the change of
divided differential and gives the transition isomorphisms in all integer degrees.
-/

public section

open CategoryTheory

universe v u

namespace CochainComplex

variable {R : Type u} [CommRing R] {C D : CochainComplex (ModuleCat.{v} R) ℤ}
  {f g k : R} (hf : ∀ n, IsSMulRegular (C.X n) f) (hg : ∀ n, IsSMulRegular (C.X n) g)
  (u : Rˣ) (h : g * ↑u = f)

include h in
private lemma changeGenerator_mem {n : ℤ} (x : C.decalageSubmodule f n) :
    (↑(u ^ n) : R) • x.val ∈ C.decalageSubmodule g n := by
  obtain ⟨y, hy⟩ := (C.mem_decalageSubmodule_iff f).1 x.property
  apply mem_decalageSubmodule_of_smul_eq (y := (↑(u ^ n) : R) • ((u : R) • y))
  rw [map_smul, smul_comm g, ← mul_smul g (u : R), h, hy]

private def changeGeneratorF (n : ℤ) :
    ModuleCat.of R (C.decalageSubmodule f n) ⟶ ModuleCat.of R (C.decalageSubmodule g n) :=
  ModuleCat.ofHom (((↑(u ^ n) : R) • (C.decalageSubmodule f n).subtype).codRestrict _
    (changeGenerator_mem u h))

private lemma changeGeneratorF_apply (n : ℤ) (x : C.decalageSubmodule f n) :
    Subtype.val (changeGeneratorF u h n x) = (↑(u ^ n) : R) • x.val := (rfl)

/-- Transition map from the normalized chart with generator `g * u` to that with generator
`g`. Its degree factor is the ratio of the two trivializations of the tensor power. -/
noncomputable def principalDecalageChangeGenerator :
    C.principalDecalage f hf ⟶ C.principalDecalage g hg :=
  CochainComplex.ofHom (changeGeneratorF u h) fun n ↦ by
    ext x
    refine hg (n + 1) ?_
    beta_reduce
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply, smul_principalDecalage_d,
      changeGeneratorF_apply, changeGeneratorF_apply, map_smul, zpow_add, zpow_one,
      Units.val_mul, mul_smul, smul_comm g, ← mul_smul g (u : R), h, smul_principalDecalage_d]

@[simp]
lemma principalDecalageChangeGenerator_f_apply (n : ℤ) (x : C.decalageSubmodule f n) :
    Subtype.val ((principalDecalageChangeGenerator hf hg u h).f n x) =
      (↑(u ^ n) : R) • x.val := (rfl)

@[simp]
lemma principalDecalageChangeGenerator_one :
    principalDecalageChangeGenerator hf hf 1 (mul_one f) = 𝟙 _ := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ConcreteCategory.ext_apply fun x ↦ Subtype.ext ?_
  simp (config := { index := false }) only [HomologicalComplex.id_f, ConcreteCategory.id_apply,
    principalDecalageChangeGenerator_f_apply, one_zpow, Units.val_one, one_smul]

/-- The cocycle law for three local generators. -/
lemma principalDecalageChangeGenerator_comp (hk : ∀ n, IsSMulRegular (C.X n) k)
    (w : Rˣ) (hw : k * ↑w = g) :
    principalDecalageChangeGenerator hf hg u h ≫ principalDecalageChangeGenerator hg hk w hw =
      principalDecalageChangeGenerator hf hk (w * u)
        (by rw [Units.val_mul, ← mul_assoc, hw, h]) := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ConcreteCategory.ext_apply fun x ↦ Subtype.ext ?_
  simp (config := { index := false }) only [HomologicalComplex.comp_f, ConcreteCategory.comp_apply,
    principalDecalageChangeGenerator_f_apply, mul_zpow, Units.val_mul, mul_smul]

/-- The normalized complexes for two generators of the same invertible ideal are isomorphic. -/
noncomputable def principalDecalageChangeGeneratorIso :
    C.principalDecalage f hf ≅ C.principalDecalage g hg where
  hom := principalDecalageChangeGenerator hf hg u h
  inv := principalDecalageChangeGenerator hg hf u⁻¹ (by rw [← h, mul_assoc, u.mul_inv, mul_one])
  hom_inv_id := by
    refine HomologicalComplex.hom_ext _ _ fun n ↦ ConcreteCategory.ext_apply fun x ↦ Subtype.ext ?_
    simp (config := { index := false }) only
      [HomologicalComplex.comp_f, ConcreteCategory.comp_apply,
      principalDecalageChangeGenerator_f_apply, HomologicalComplex.id_f, ConcreteCategory.id_apply]
    rw [← mul_smul, ← Units.val_mul, ← mul_zpow]
    simp
  inv_hom_id := by
    refine HomologicalComplex.hom_ext _ _ fun n ↦ ConcreteCategory.ext_apply fun x ↦ Subtype.ext ?_
    simp (config := { index := false }) only
      [HomologicalComplex.comp_f, ConcreteCategory.comp_apply,
      principalDecalageChangeGenerator_f_apply, HomologicalComplex.id_f, ConcreteCategory.id_apply]
    rw [← mul_smul, ← Units.val_mul, ← mul_zpow]
    simp

@[simp]
lemma principalDecalageChangeGeneratorIso_hom :
    (principalDecalageChangeGeneratorIso hf hg u h).hom =
      principalDecalageChangeGenerator hf hg u h := (rfl)

@[simp]
lemma principalDecalageChangeGeneratorIso_inv :
    (principalDecalageChangeGeneratorIso hf hg u h).inv =
      principalDecalageChangeGenerator hg hf u⁻¹ (by rw [← h, mul_assoc, u.mul_inv, mul_one]) :=
  (rfl)

@[reassoc]
lemma principalDecalageChangeGenerator_naturality
    (hf' : ∀ n, IsSMulRegular (D.X n) f) (hg' : ∀ n, IsSMulRegular (D.X n) g) (φ : C ⟶ D) :
    principalDecalageMap hf hf' φ ≫ principalDecalageChangeGenerator hf' hg' u h =
      principalDecalageChangeGenerator hf hg u h ≫ principalDecalageMap hg hg' φ := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ConcreteCategory.ext_apply fun x ↦ Subtype.ext ?_
  simp (config := { index := false }) only [HomologicalComplex.comp_f, ConcreteCategory.comp_apply,
    principalDecalageChangeGenerator_f_apply, principalDecalageMap_f_apply, map_smul]

/-- In the common cycle module, change of generator is multiplication by the transition
function of the degree-`n` tensor power. -/
@[reassoc]
lemma principalDecalageCyclesIso_inv_changeGenerator (n : ℤ) :
    (C.principalDecalageCyclesIso f hf n).inv ≫
        HomologicalComplex.cyclesMap (principalDecalageChangeGenerator hf hg u h) n =
      (↑(u ^ n) : R) • (C.principalDecalageCyclesIso g hg n).inv := by
  ext z
  refine (C.principalDecalage g hg).moduleCat_iCycles_injective n (Subtype.ext ?_)
  rw [ModuleCat.comp_apply, HomologicalComplex.moduleCat_iCycles_cyclesMap_apply,
    principalDecalageChangeGenerator_f_apply, iCycles_principalDecalageCyclesIso_inv_apply,
    ModuleCat.hom_smul, LinearMap.smul_apply, map_smul, Submodule.coe_smul,
    iCycles_principalDecalageCyclesIso_inv_apply]

/-- The quotient maps on cohomology transform with the same tensor power as the cycles. -/
@[reassoc, elementwise]
lemma homologyToPrincipalDecalage_changeGenerator (n : ℤ) :
    C.homologyToPrincipalDecalage f hf n ≫
        HomologicalComplex.homologyMap (principalDecalageChangeGenerator hf hg u h) n =
      (↑(u ^ n) : R) • C.homologyToPrincipalDecalage g hg n := by
  rw [← cancel_epi (C.homologyπ n), homologyπ_homologyToPrincipalDecalage_assoc,
    HomologicalComplex.homologyπ_naturality, principalDecalageCyclesIso_inv_changeGenerator_assoc,
    Linear.smul_comp, Linear.comp_smul, homologyπ_homologyToPrincipalDecalage]

end CochainComplex
