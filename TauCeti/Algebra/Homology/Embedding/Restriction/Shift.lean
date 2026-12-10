/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.Algebra.Homology.Embedding.Restriction
public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
public import TauCeti.Algebra.Homology.Embedding.Extend
public import TauCeti.Algebra.Homology.Embedding.UpAdd
public import TauCeti.Algebra.Homology.HomotopyCategory.ShiftSequence
import Mathlib.Tactic.Ring

/-!
# Translation of cochain indices and the signed shift

Restriction along `i ↦ i + k` translates the terms of a cochain complex without changing its
differential. The native shift by `k` also multiplies the differential by `(-1)^k`.
`CochainComplex.restrictionAddIsoShift` compares these functors by multiplication by
`(-1)^(i * k)` in degree `i`. This comparison allows state-indexed complexes with unchanged
edge signs to use native cochain shifts.

A chain complex `K` indexed by `ℕ` is read as a cochain complex in the degrees `n - •` by
extending it along `ComplexShape.embeddingUpIntLE n`, so that `K_i` sits in cochain degree
`n - i`. Reading it in the degrees `n' - •` instead translates this cochain complex by `k`, when
`n' + k = n`: `CochainComplex.extendFunctorEmbeddingUpIntLEIsoRestriction` identifies the two
without signs, and `CochainComplex.extendFunctorEmbeddingUpIntLEIsoShift` compares the first with
the native shift `⟦k⟧` of the second through the sign `(-1)^(q * k)` in degree `q`. In cohomology
the comparison with the shift is the sign `(-1)^(q * k)` times the identifications of both sides
with the homology of `K`
(`homologyMap_extendFunctorEmbeddingUpIntLEIsoShift_hom_app_comp_shiftIso_hom_app`).
-/

public section

open CategoryTheory HomologicalComplex

namespace CochainComplex

universe v u

variable (C : Type u) [Category.{v} C] [Preadditive C] (k : ℤ)

/-- Translating cochain indices without changing the differential agrees with the native
signed shift, through the degreewise sign `(-1)^(i * k)`. -/
noncomputable def restrictionAddIsoShift :
    (ComplexShape.embeddingUpAdd k).restrictionFunctor C ≅
      CategoryTheory.shiftFunctor (CochainComplex C ℤ) k :=
  NatIso.ofComponents
    (fun K ↦ Hom.isoOfComponents
      (fun i ↦ (i * k).negOnePow •
        K.restrictionXIso (ComplexShape.embeddingUpAdd k) (ComplexShape.embeddingUpAdd_f k i))
      (fun i j hij ↦ by
        obtain rfl : j = i + 1 := hij.symm
        simp only [ComplexShape.Embedding.restrictionFunctor_obj,
          restriction_d_eq K (ComplexShape.embeddingUpAdd k)
            (ComplexShape.embeddingUpAdd_f k i) (ComplexShape.embeddingUpAdd_f k (i + 1)),
          CochainComplex.shiftFunctor_obj_d', Preadditive.smul_iso_hom, Units.smul_def,
          Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.assoc, Iso.inv_hom_id,
          Category.comp_id, smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
        have hsign : k + i * k = (i + 1) * k := by ring
        rw [hsign]))
    (fun {K L} f ↦ by
      ext i
      simp only [comp_f, Hom.isoOfComponents_hom_f, Preadditive.smul_iso_hom,
        ComplexShape.Embedding.restrictionFunctor_map,
        restrictionMap_f' f (ComplexShape.embeddingUpAdd k) (ComplexShape.embeddingUpAdd_f k i),
        CochainComplex.shiftFunctor_map_f', Units.smul_def, Preadditive.zsmul_comp,
        Preadditive.comp_zsmul, Category.assoc, Iso.inv_hom_id, Category.comp_id])

/-- The forward comparison multiplies degree `i` by `(-1)^(i * k)`. -/
@[simp]
theorem restrictionAddIsoShift_hom_app_f (K : CochainComplex C ℤ) (i : ℤ) :
    ((restrictionAddIsoShift C k).hom.app K).f i =
      (i * k).negOnePow • (K.restrictionXIso (ComplexShape.embeddingUpAdd k)
        (ComplexShape.embeddingUpAdd_f k i)).hom := (rfl)

/-- The inverse comparison has the same degreewise sign. -/
@[simp]
theorem restrictionAddIsoShift_inv_app_f (K : CochainComplex C ℤ) (i : ℤ) :
    ((restrictionAddIsoShift C k).inv.app K).f i =
      (i * k).negOnePow • (K.restrictionXIso (ComplexShape.embeddingUpAdd k)
        (ComplexShape.embeddingUpAdd_f k i)).inv := by
  rw [← Int.units_inv_eq_self (i * k).negOnePow]
  rfl

section Extend

open ComplexShape Limits

variable [HasZeroObject C] {n n' : ℤ}

/-- **Reading a chain complex in translated cochain degrees.** A chain complex `K` indexed by `ℕ`,
read in the cochain degrees `n' - •`, is its reading in the cochain degrees `n - •` translated by
`k` (restricted along `q ↦ q + k`), when `n' + k = n`: both have the term `K_i` in degree
`n' - i` and the differential of `K`. -/
noncomputable def extendFunctorEmbeddingUpIntLEIsoRestriction (h : n' + k = n) :
    (embeddingUpIntLE n').extendFunctor C ≅
      (embeddingUpIntLE n).extendFunctor C ⋙ (embeddingUpAdd k).restrictionFunctor C :=
  (Functor.rightUnitor _).symm ≪≫
    Functor.isoWhiskerLeft _
      (Embedding.extendFunctorCompRestrictionFunctorIso C (embeddingUpAdd k)).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (Embedding.extendFunctorCompExtendFunctorIso C
      (e := embeddingUpIntLE n') (e' := embeddingUpAdd k) (e'' := embeddingUpIntLE n)
      (fun i ↦ by simp; lia)) _

/-- In the degree `n' - i`, the identification of the reading of `K` in the degrees `n' - •` with
the translated reading in the degrees `n - •` is the composite of the identifications of both
terms with `K_i`. -/
theorem extendFunctorEmbeddingUpIntLEIsoRestriction_hom_app_f (h : n' + k = n)
    (K : ChainComplex C ℕ) {i : ℕ} {q : ℤ} (hq : (embeddingUpIntLE n').f i = q)
    (hq' : (embeddingUpIntLE n).f i = q + k) :
    ((extendFunctorEmbeddingUpIntLEIsoRestriction C k h).hom.app K).f q =
      (K.extendXIso _ hq).hom ≫ (K.extendXIso _ hq').inv ≫
        ((K.extend (embeddingUpIntLE n)).restrictionXIso (embeddingUpAdd k)
          (embeddingUpAdd_f k q)).inv := by
  subst hq
  have key : (K.extendXIso (embeddingUpIntLE n) (hq'.trans (embeddingUpAdd_f k _).symm)).inv =
      (K.extendXIso _ hq').inv ≫ ((K.extend (embeddingUpIntLE n)).restrictionXIso (embeddingUpAdd k)
        (embeddingUpAdd_f k _)).inv := by
    dsimp only [restrictionXIso, extendXIso, extend.XIso, eqToIso.inv]
    exact (eqToHom_trans _ _).symm
  simp [-embeddingUpAdd_f, -embeddingUpIntLE_f, extendFunctorEmbeddingUpIntLEIsoRestriction,
    extendExtendXIso_hom _ K (i := i) (hq'.trans (embeddingUpAdd_f k _).symm), key]

/-- **Reading a chain complex in shifted cochain degrees.** A chain complex `K` indexed by `ℕ`,
read in the cochain degrees `n' - •`, is the native shift by `k` of its reading in the cochain
degrees `n - •`, when `n' + k = n`, through the sign `(-1)^(q * k)` in degree `q`. -/
noncomputable def extendFunctorEmbeddingUpIntLEIsoShift (h : n' + k = n) :
    (embeddingUpIntLE n').extendFunctor C ≅
      (embeddingUpIntLE n).extendFunctor C ⋙ CategoryTheory.shiftFunctor (CochainComplex C ℤ) k :=
  extendFunctorEmbeddingUpIntLEIsoRestriction C k h ≪≫
    Functor.isoWhiskerLeft _ (restrictionAddIsoShift C k)

/-- In the degree `q = n' - i`, the comparison of the reading of `K` in the degrees `n' - •` with
the shifted reading in the degrees `n - •` is `(-1)^(q * k)` times the composite of the
identifications of both terms with `K_i`. -/
theorem extendFunctorEmbeddingUpIntLEIsoShift_hom_app_f (h : n' + k = n)
    (K : ChainComplex C ℕ) {i : ℕ} {q : ℤ} (hq : (embeddingUpIntLE n').f i = q)
    (hq' : (embeddingUpIntLE n).f i = q + k) :
    ((extendFunctorEmbeddingUpIntLEIsoShift C k h).hom.app K).f q =
      (q * k).negOnePow • ((K.extendXIso _ hq).hom ≫ (K.extendXIso _ hq').inv) := by
  simp [extendFunctorEmbeddingUpIntLEIsoShift,
    extendFunctorEmbeddingUpIntLEIsoRestriction_hom_app_f C k h K hq hq']

variable [CategoryWithHomology C]

/-- **The comparison with the shift in cohomology.** In the degree `q = n' - i`, the comparison
of the reading of `K` in the degrees `n' - •` with the shifted reading in the degrees `n - •`
induces on cohomology, followed by the identification of the cohomology of a shift
(`(homologyFunctor C (up ℤ) 0).shiftIso`), `(-1)^(q * k)` times the composite of the
identifications of both cohomologies with the homology of `K` in degree `i`. -/
theorem homologyMap_extendFunctorEmbeddingUpIntLEIsoShift_hom_app_comp_shiftIso_hom_app
    (h : n' + k = n) (K : ChainComplex C ℕ) {i : ℕ} {q q' : ℤ} (hq : (embeddingUpIntLE n').f i = q)
    (hq' : (embeddingUpIntLE n).f i = q') (hqq' : k + q = q') :
    homologyMap ((extendFunctorEmbeddingUpIntLEIsoShift C k h).hom.app K) q ≫
        ((homologyFunctor C (up ℤ) 0).shiftIso k q q' hqq').hom.app _ =
      (q * k).negOnePow • ((K.extendHomologyIso _ hq).hom ≫ (K.extendHomologyIso _ hq').inv) := by
  rw [← cancel_epi (K.extendHomologyIso _ hq).inv, ← cancel_epi (K.homologyπ i)]
  simp only [homologyπ_extendHomologyIso_inv_assoc, homologyπ_naturality_assoc, Functor.comp_obj,
    homologyπ_homologyFunctor_shiftIso_hom_app, Iso.inv_hom_id_assoc, Linear.comp_units_smul,
    homologyπ_extendHomologyIso_inv]
  simp only [← Category.assoc, ← Linear.units_smul_comp]
  congr 1
  -- The identifications of `K_i` with the terms of degrees `q + k` and `q'` differ by `XIsoOfEq`.
  have key {a b : ℤ} (ha : (embeddingUpIntLE n).f i = a) (hab : a = b) :
      (K.extendXIso _ ha).inv ≫ ((K.extend _).XIsoOfEq hab).hom =
        (K.extendXIso _ (ha.trans hab)).inv := by
    subst hab
    simp
  rw [← cancel_mono ((K.extend _).iCycles q')]
  simp [shiftFunctorObjXIso, key,
    extendFunctorEmbeddingUpIntLEIsoShift_hom_app_f C k h K hq (hq'.trans (by lia))]

end Extend

end CochainComplex
