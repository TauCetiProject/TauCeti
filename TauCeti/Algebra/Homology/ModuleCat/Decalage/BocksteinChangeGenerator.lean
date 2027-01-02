/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Decalage.Bockstein
public import TauCeti.Algebra.Homology.ModuleCat.Decalage.ChangeGenerator

/-!
# Change of generator for the Bockstein comparison

For `f = g * u` with `u` a unit, reduction from `C / f` to `C / g` identifies the
cohomology modules. Multiplying this identification in degree `n` by `u ^ n`
intertwines the Bockstein differentials. The resulting transition isomorphism is
compatible with reduction of principal décalage (Bhatt–Morrow–Scholze, Proposition 6.12).
-/

public section

open CategoryTheory HomologicalComplex

universe v u

namespace CochainComplex

variable {R : Type u} [CommRing R] {C : CochainComplex (ModuleCat.{v} R) ℤ}
  {f g k : R} (hf : ∀ i, IsSMulRegular (C.X i) f) (hg : ∀ i, IsSMulRegular (C.X i) g)
  (u : Rˣ) (h : g * ↑u = f)

private lemma epi_comparison (n : ℤ) : Epi ((C.principalDecalageToBocksteinComplex hf).f n) := by
  rw [principalDecalageToBocksteinComplex_f]
  have := (ModuleCat.epi_iff_surjective _).2 (C.principalDecalageToCycles_surjective hf n)
  infer_instance

private lemma changeGenerator_cycles (n : ℤ) :
    C.principalDecalageToCycles f hf n ≫
        ((↑(u ^ n) : R) • cyclesMap (C.moduleCatQuotSMulTopProj ((mul_comm _ _).trans h)) n) =
      (principalDecalageChangeGenerator hf hg u h).f n ≫ C.principalDecalageToCycles g hg n := by
  rw [Linear.comp_smul]
  ext x
  refine (C.moduleCatQuotSMulTop g).moduleCat_iCycles_injective n ?_
  rw [ModuleCat.hom_smul, LinearMap.smul_apply, ModuleCat.comp_apply, ModuleCat.comp_apply,
    map_smul, moduleCat_iCycles_cyclesMap_apply, iCycles_principalDecalageToCycles_apply,
    moduleCatQuotSMulTopProj_f_apply, iCycles_principalDecalageToCycles_apply,
    principalDecalageChangeGenerator_f_apply, map_smul]

private lemma changeGenerator_comparison (n : ℤ) :
    (C.principalDecalageToBocksteinComplex hf).f n ≫
        ((↑(u ^ n) : R) • homologyMap (C.moduleCatQuotSMulTopProj ((mul_comm _ _).trans h)) n) =
      (principalDecalageChangeGenerator hf hg u h).f n ≫
        (C.principalDecalageToBocksteinComplex hg).f n := by
  rw [principalDecalageToBocksteinComplex_f, principalDecalageToBocksteinComplex_f,
    Category.assoc, Linear.comp_smul, homologyπ_naturality, ← Linear.smul_comp,
    ← Category.assoc, changeGenerator_cycles hf hg u h, Category.assoc]

/-- The Bockstein transition map, with the twist by the degree power. -/
noncomputable def moduleCatBocksteinChangeGenerator :
    C.moduleCatBocksteinComplex f hf ⟶ C.moduleCatBocksteinComplex g hg :=
  CochainComplex.ofHom (fun n ↦
    (↑(u ^ n) : R) • homologyMap (C.moduleCatQuotSMulTopProj ((mul_comm _ _).trans h)) n)
    fun n ↦ by
      have := epi_comparison hf n
      rw [← cancel_epi ((C.principalDecalageToBocksteinComplex hf).f n),
        ← Category.assoc, HomologicalComplex.Hom.comm, Category.assoc,
        changeGenerator_comparison hf hg u h, ← Category.assoc, ← HomologicalComplex.Hom.comm,
        Category.assoc, ← HomologicalComplex.Hom.comm, ← Category.assoc,
        ← changeGenerator_comparison hf hg u h, Category.assoc]

lemma moduleCatBocksteinChangeGenerator_f (n : ℤ) :
    (moduleCatBocksteinChangeGenerator hf hg u h).f n =
      (↑(u ^ n) : R) • homologyMap (C.moduleCatQuotSMulTopProj ((mul_comm _ _).trans h)) n :=
  (rfl)

@[reassoc]
lemma principalDecalageToBocksteinComplex_changeGenerator :
    C.principalDecalageToBocksteinComplex hf ≫ moduleCatBocksteinChangeGenerator hf hg u h =
      principalDecalageChangeGenerator hf hg u h ≫ C.principalDecalageToBocksteinComplex hg :=
  HomologicalComplex.hom_ext _ _ (changeGenerator_comparison hf hg u h)

private lemma epi_principalDecalageToBocksteinComplex :
    Epi (C.principalDecalageToBocksteinComplex hf) :=
  epi_of_epi_f _ (epi_comparison hf)

/-- The Bockstein transitions satisfy the same cocycle law as the charts of décalage. -/
lemma moduleCatBocksteinChangeGenerator_comp (hk : ∀ n, IsSMulRegular (C.X n) k)
    (w : Rˣ) (hw : k * ↑w = g) :
    moduleCatBocksteinChangeGenerator hf hg u h ≫ moduleCatBocksteinChangeGenerator hg hk w hw =
      moduleCatBocksteinChangeGenerator hf hk (w * u)
        (by rw [Units.val_mul, ← mul_assoc, hw, h]) := by
  have := epi_principalDecalageToBocksteinComplex hf
  rw [← cancel_epi (C.principalDecalageToBocksteinComplex hf),
    principalDecalageToBocksteinComplex_changeGenerator_assoc,
    principalDecalageToBocksteinComplex_changeGenerator,
    principalDecalageToBocksteinComplex_changeGenerator,
    ← Category.assoc, principalDecalageChangeGenerator_comp]

/-- The induced isomorphism of Bockstein complexes for associated generators. -/
noncomputable def moduleCatBocksteinChangeGeneratorIso :
    C.moduleCatBocksteinComplex f hf ≅ C.moduleCatBocksteinComplex g hg where
  hom := moduleCatBocksteinChangeGenerator hf hg u h
  inv := moduleCatBocksteinChangeGenerator hg hf u⁻¹ (by rw [← h, mul_assoc, u.mul_inv, mul_one])
  hom_inv_id := by
    have := epi_principalDecalageToBocksteinComplex hf
    rw [← cancel_epi (C.principalDecalageToBocksteinComplex hf),
      principalDecalageToBocksteinComplex_changeGenerator_assoc,
      principalDecalageToBocksteinComplex_changeGenerator, Category.comp_id]
    simpa only [principalDecalageChangeGeneratorIso_hom, principalDecalageChangeGeneratorIso_inv]
      using (principalDecalageChangeGeneratorIso hf hg u h).hom_inv_id_assoc
        (C.principalDecalageToBocksteinComplex hf)
  inv_hom_id := by
    have := epi_principalDecalageToBocksteinComplex hg
    rw [← cancel_epi (C.principalDecalageToBocksteinComplex hg),
      principalDecalageToBocksteinComplex_changeGenerator_assoc,
      principalDecalageToBocksteinComplex_changeGenerator, Category.comp_id]
    simpa only [principalDecalageChangeGeneratorIso_hom, principalDecalageChangeGeneratorIso_inv]
      using (principalDecalageChangeGeneratorIso hf hg u h).inv_hom_id_assoc
        (C.principalDecalageToBocksteinComplex hg)

/-- Compatibility with the quasi-isomorphism from reduced décalage. On the left, the
change of modulus is the canonical projection, followed by the change of chart. -/
@[reassoc]
lemma principalDecalageQuotToBocksteinComplex_changeGenerator :
    C.principalDecalageQuotToBocksteinComplex hf ≫ moduleCatBocksteinChangeGenerator hf hg u h =
      (C.principalDecalage f hf).moduleCatQuotSMulTopProj ((mul_comm _ _).trans h) ≫
        moduleCatQuotSMulTopMap g (principalDecalageChangeGenerator hf hg u h) ≫
          C.principalDecalageQuotToBocksteinComplex hg := by
  apply moduleCatQuotSMulTop_hom_ext
  rw [moduleCatToQuotSMulTop_comp_principalDecalageQuotToBocksteinComplex_assoc,
    principalDecalageToBocksteinComplex_changeGenerator,
    moduleCatToQuotSMulTop_comp_moduleCatQuotSMulTopProj_assoc,
    moduleCatToQuotSMulTop_comp_moduleCatQuotSMulTopMap_assoc,
    moduleCatToQuotSMulTop_comp_principalDecalageQuotToBocksteinComplex]

variable {D : CochainComplex (ModuleCat.{v} R) ℤ}
  (hf' : ∀ n, IsSMulRegular (D.X n) f) (hg' : ∀ n, IsSMulRegular (D.X n) g)

@[reassoc]
lemma principalDecalageToBocksteinComplex_naturality (φ : C ⟶ D) :
    C.principalDecalageToBocksteinComplex hf ≫ moduleCatBocksteinComplexMap hf hf' φ =
      principalDecalageMap hf hf' φ ≫ D.principalDecalageToBocksteinComplex hf' := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, principalDecalageToBocksteinComplex_f,
    principalDecalageToBocksteinComplex_f, moduleCatBocksteinComplexMap_f, Category.assoc,
    homologyπ_naturality, principalDecalageToCycles_comp_cyclesMap_assoc hf hf']

@[reassoc]
lemma moduleCatBocksteinChangeGenerator_naturality (φ : C ⟶ D) :
    moduleCatBocksteinComplexMap hf hf' φ ≫ moduleCatBocksteinChangeGenerator hf' hg' u h =
      moduleCatBocksteinChangeGenerator hf hg u h ≫ moduleCatBocksteinComplexMap hg hg' φ := by
  have := epi_principalDecalageToBocksteinComplex hf
  rw [← cancel_epi (C.principalDecalageToBocksteinComplex hf),
    principalDecalageToBocksteinComplex_naturality_assoc,
    principalDecalageToBocksteinComplex_changeGenerator,
    principalDecalageToBocksteinComplex_changeGenerator_assoc,
    principalDecalageToBocksteinComplex_naturality,
    principalDecalageChangeGenerator_naturality_assoc]

end CochainComplex
