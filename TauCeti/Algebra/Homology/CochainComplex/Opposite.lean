/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.CochainComplexOpposite
public import Mathlib.Algebra.Homology.Single
public import TauCeti.CategoryTheory.Limits.Shapes.ZeroMorphisms

import TauCeti.Algebra.Homology.ShortComplex.Opposite

/-!
# Homology, quasi-isomorphisms and single complexes under opposition

Mathlib's `CochainComplex.opEquivalence` reverses the degrees. It preserves and reflects
quasi-isomorphisms (`CochainComplex.quasiIso_opEquivalence_map_iff`) and sends a complex supported
in one degree to the corresponding complex supported in the negative degree
(`CochainComplex.opEquivalenceSingleIso`), naturally in the object. The homology in degree `n` of
the opposite complex is the opposite of the homology in degree `-n`, naturally in the complex
(`CochainComplex.opEquivalenceCompHomologyFunctorIso`). This comparison is computed on
cycles (`CochainComplex.homologyπ_opEquivalenceCompHomologyFunctorIso_hom_app`).

An additive contravariant functor, given as `F : C ⥤ Dᵒᵖ`, acts on cochain complexes by reversing
the degrees and applying `F.leftOp` to each term. If the degrees are reversed once more, the result
is `F` applied to each term (`CategoryTheory.Functor.mapCochainComplexLeftOpRightOpIso`).
-/

public section

open CategoryTheory Opposite Limits HomologicalComplex

namespace CochainComplex

variable {C : Type*} [Category* C] [HasZeroMorphisms C]

/-- Opposition identifies quasi-isomorphisms in degree `-i` with those in degree `i`. -/
@[simp]
theorem quasiIsoAt_opEquivalence_map_iff [CategoryWithHomology C]
    {K L : CochainComplex C ℤ} (f : K ⟶ L) (i : ℤ) :
    QuasiIsoAt ((opEquivalence C).functor.map f.op) i ↔ QuasiIsoAt f (-i) := by
  rw [quasiIsoAt_iff' _ (i - 1) i (i + 1) (by simp) (by simp),
    quasiIsoAt_iff' _ (-(i + 1)) (-i) (-(i - 1)) (by simp; omega) (by simp; omega)]
  -- The first three-term complex is the opposite of the second with its terms reversed.
  exact ShortComplex.quasiIso_opMap_iff
    ((shortComplexFunctor' C _ (-(i + 1)) (-i) (-(i - 1))).map f)

/-- The opposite equivalence preserves and reflects quasi-isomorphisms. -/
@[simp]
theorem quasiIso_opEquivalence_map_iff [CategoryWithHomology C]
    {K L : CochainComplex C ℤ} (f : K ⟶ L) :
    QuasiIso ((opEquivalence C).functor.map f.op) ↔ QuasiIso f := by
  simp only [quasiIso_iff, quasiIsoAt_opEquivalence_map_iff]
  exact (Equiv.neg ℤ).forall_congr (fun _ ↦ Iff.rfl)

variable (C) in
/-- The inverse image of the quasi-isomorphism property under the opposite equivalence is the
opposite of the quasi-isomorphism property on the original cochain complexes. -/
theorem op_quasiIso_eq_inverseImage [CategoryWithHomology C] :
    (quasiIso C (ComplexShape.up ℤ)).op =
      (quasiIso Cᵒᵖ (ComplexShape.up ℤ)).inverseImage (opEquivalence C).functor := by
  ext K L f
  exact (quasiIso_opEquivalence_map_iff f.unop).symm

/-- Under the opposite equivalence, a single complex in degree `n` becomes a single complex
on the opposite object in degree `-n`. -/
noncomputable def opEquivalenceSingleIso [HasZeroObject C] (n : ℤ) (X : C) :
    (opEquivalence C).functor.obj (op ((single C (ComplexShape.up ℤ) n).obj X)) ≅
      (single Cᵒᵖ (ComplexShape.up ℤ) (-n)).obj (op X) := by
  refine Hom.isoOfComponents (fun i ↦ ?_) ?_
  · by_cases h : i = -n
    · have hn : -i = n := by omega
      exact (singleObjXIsoOfEq _ n X (-i) hn).symm.op ≪≫
        (singleObjXIsoOfEq _ (-n) (op X) i h).symm
    · have hn : -i ≠ n := by omega
      exact (isZero_single_obj_X _ n X (-i) hn).op.iso
        (isZero_single_obj_X _ (-n) (op X) i h)
  · intro i j _
    simp [opEquivalence, ChainComplex.cochainComplexEquivalence]

/-- In degree `-n`, the only nonzero one, `opEquivalenceSingleIso` is the composite of the
identifications of both terms with `op X`. -/
@[simp]
lemma opEquivalenceSingleIso_hom_f_neg [HasZeroObject C] (n : ℤ) (X : C) :
    (opEquivalenceSingleIso n X).hom.f (-n) =
      (singleObjXIsoOfEq (.up ℤ) n X (- -n) (neg_neg n)).inv.op ≫
        (singleObjXSelf (.up ℤ) (-n) (op X)).inv := by
  simp [opEquivalenceSingleIso, singleObjXSelf]

/-- `opEquivalenceSingleIso` is natural in the object. -/
@[reassoc]
lemma opEquivalenceSingleIso_hom_naturality [HasZeroObject C] (n : ℤ) {X Y : C} (f : X ⟶ Y) :
    (opEquivalence C).functor.map ((single C (.up ℤ) n).map f).op ≫
        (opEquivalenceSingleIso n X).hom =
      (opEquivalenceSingleIso n Y).hom ≫ (single Cᵒᵖ (.up ℤ) (-n)).map f.op := by
  have h (i : ℤ) (hi : i = n) : ((single C (.up ℤ) n).map f).f i =
      (singleObjXIsoOfEq (.up ℤ) n X i hi).hom ≫ f ≫
        (singleObjXIsoOfEq (.up ℤ) n Y i hi).inv := by
    subst hi
    exact single_map_f_self (.up ℤ) i f
  ext
  simp [opEquivalence, ChainComplex.cochainComplexEquivalence, h, single_map_f_self]

variable (C) in
/-- The homology in degree `n` of the opposite of a cochain complex is the opposite of its homology
in degree `-n`, naturally in the complex. -/
noncomputable def opEquivalenceCompHomologyFunctorIso [CategoryWithHomology C] (n : ℤ) :
    (opEquivalence C).functor ⋙ homologyFunctor Cᵒᵖ (ComplexShape.up ℤ) n ≅
      (homologyFunctor C (ComplexShape.up ℤ) (-n)).op :=
  -- The three-term complex of the opposite complex at `n` is the opposite of the one at `-n`.
  Functor.isoWhiskerLeft _
      (homologyFunctorIso' Cᵒᵖ (ComplexShape.up ℤ) (n - 1) n (n + 1) (by simp) (by simp)) ≪≫
    Functor.isoWhiskerLeft
      (shortComplexFunctor' C (ComplexShape.up ℤ) (-(n + 1)) (-n) (-(n - 1))).op
      (ShortComplex.homologyFunctorOpNatIso C).symm ≪≫
    NatIso.op (homologyFunctorIso' C (ComplexShape.up ℤ) (-(n + 1)) (-n) (-(n - 1))
      (by simp; omega) (by simp; omega))

/-- **The comparison of homology on cycles.** Preceded by the projection of the cycles of the
opposite complex and followed by the opposite of the projection of the cycles of `K`,
`opEquivalenceCompHomologyFunctorIso` is the composite of the two inclusions of cycles, through the
term `op (K.X (-n))`. This determines it, because the projections are epimorphisms. -/
@[reassoc]
lemma homologyπ_opEquivalenceCompHomologyFunctorIso_hom_app [CategoryWithHomology C] (n : ℤ)
    (K : CochainComplex C ℤ) :
    ((opEquivalence C).functor.obj (op K)).homologyπ n ≫
        (opEquivalenceCompHomologyFunctorIso C n).hom.app (op K) ≫ (K.homologyπ (-n)).op =
      ((opEquivalence C).functor.obj (op K)).iCycles n ≫ (K.iCycles (-n)).op := by
  let K' := (opEquivalence C).functor.obj (op K)
  let S := K.sc' (-(n + 1)) (-n) (-(n - 1))
  let e₁ : K'.sc n ⟶ S.op := (K'.isoSc' (n - 1) n (n + 1) (by simp) (by simp)).hom
  let e₂ : K.sc (-n) ⟶ S :=
    (K.isoSc' (-(n + 1)) (-n) (-(n - 1)) (by simp; omega) (by simp; omega)).hom
  have h : (K'.sc n).homologyπ ≫ ShortComplex.homologyMap e₁ ≫ S.homologyOpIso.hom ≫
      (ShortComplex.homologyMap e₂).op ≫ (K.sc (-n)).homologyπ.op =
      (K'.sc n).iCycles ≫ (K.sc (-n)).iCycles.op := by
    rw [ShortComplex.homologyπ_naturality_assoc, ← op_comp, ShortComplex.homologyπ_naturality,
      op_comp, ShortComplex.op_homologyπ_homologyOpIso_hom_homologyπ_op_assoc,
      ShortComplex.cyclesMap_i_assoc, ← op_comp, ShortComplex.cyclesMap_i]
    simp [e₁, e₂, natIsoSc']
  have h₀ : (opEquivalenceCompHomologyFunctorIso C n).hom.app (op K) =
      ShortComplex.homologyMap e₁ ≫ S.homologyOpIso.hom ≫ (ShortComplex.homologyMap e₂).op := by
    simp [opEquivalenceCompHomologyFunctorIso, homologyFunctorIso',
      ShortComplex.homologyFunctorOpNatIso, homology, e₁, e₂, S, K']
  simpa only [h₀, Category.assoc, homologyπ, iCycles, cycles, homology] using h

end CochainComplex

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [HasZeroMorphisms C] [HasZeroMorphisms D]
  (F : C ⥤ Dᵒᵖ) [F.PreservesZeroMorphisms]

/-- For a functor `F : C ⥤ Dᵒᵖ` preserving zero morphisms, reversing the degrees of a cochain
complex, applying `F.leftOp` to each term and reversing the degrees again is the same as applying
`F` to each term. In degree `n` the comparison is `F` applied to the identification of the terms in
degrees `- -n` and `n`. -/
noncomputable def mapCochainComplexLeftOpRightOpIso :
    ((CochainComplex.opEquivalence C).functor ⋙
        F.leftOp.mapHomologicalComplex (.up ℤ)).rightOp ⋙
        (CochainComplex.opEquivalence D).functor ≅ F.mapHomologicalComplex (.up ℤ) :=
  NatIso.ofComponents (fun K ↦ HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ F.mapIso (K.XIsoOfEq (neg_neg n)))
    (fun i j _ ↦ by
      simp [CochainComplex.opEquivalence, ChainComplex.cochainComplexEquivalence,
        ← Functor.map_comp]))
    (fun f ↦ by
      ext n
      simp [CochainComplex.opEquivalence, ChainComplex.cochainComplexEquivalence,
        ← Functor.map_comp, HomologicalComplex.XIsoOfEq_hom_naturality])

/-- In degree `n`, `mapCochainComplexLeftOpRightOpIso` is `F` applied to the identification of the
term in degree `- -n` with the term in degree `n`. -/
@[simp]
lemma mapCochainComplexLeftOpRightOpIso_hom_app_f (K : CochainComplex C ℤ) (n : ℤ) :
    (F.mapCochainComplexLeftOpRightOpIso.hom.app K).f n =
      F.map (K.XIsoOfEq (neg_neg n)).hom :=
  (rfl)

/-- In degree `n`, the inverse of `mapCochainComplexLeftOpRightOpIso` is `F` applied to the
identification of the term in degree `n` with the term in degree `- -n`. -/
@[simp]
lemma mapCochainComplexLeftOpRightOpIso_inv_app_f (K : CochainComplex C ℤ) (n : ℤ) :
    (F.mapCochainComplexLeftOpRightOpIso.inv.app K).f n =
      F.map (K.XIsoOfEq (neg_neg n)).inv :=
  (rfl)

end CategoryTheory.Functor
