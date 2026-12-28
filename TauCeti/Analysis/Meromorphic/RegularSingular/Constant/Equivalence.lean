/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.CategoryTheory.Abelian.Transfer
public import TauCeti.Analysis.Meromorphic.ConstantSystem
public import TauCeti.Analysis.Meromorphic.RegularSingular.Category
public import TauCeti.Algebra.Category.ConstantDifferenceSystem
public import TauCeti.Analysis.Meromorphic.RegularSingular.Constant.Reduction
-- Fullness uses the algebraic closure of ℂ for Laurent coefficient reconstruction.
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Normed.Ring.Finite

/-!
# Equivalence of constant and regular singular q-difference systems

For a complex unit `q`, realizing a constant `q`-difference system over `ℂ` as a meromorphic
`q`-difference module over `ℂ({z})` and evaluating Laurent polynomial intertwiners via
`TauCeti.meromorphicGerms.matrixOfLaurentCoeffs` defines an additive, faithful functor
`TauCeti.ConstantDifferenceSystem.toRegularSingular q :`
`ConstantDifferenceSystem q ⥤ (FrobeniusModuleCat.isRegularSingular q).FullSubcategory`.

When `q` has infinite multiplicative order, this functor is full by the Laurent classification of
horizontal maps (`TauCeti.meromorphicGerms.horizontalLaurentEquiv`). When `0 < ‖q‖ < 1`, it is also
essentially surjective by constant reduction
(`TauCeti.FrobeniusModuleCat.exists_iso_ofConstant_of_isRegularSingular`), giving an equivalence
`TauCeti.ConstantDifferenceSystem.regularSingularEquivalence q hq`. Transporting the abelian
structure along this equivalence makes `ConstantDifferenceSystem q` an abelian category such that
both directions and the composite with the inclusion into all `q`-difference modules preserve and
reflect short exact sequences.

## References

* J. Sauloy, *Galois theory of fuchsian q-difference equations*, Ann. Sci. ÉNS **36** (2003),
  Lemma 2.1.3.2 and §2.1.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Matrix
open scoped ZeroObject

namespace TauCeti.MatrixDifferenceSystem

open meromorphicGerms

/-- A morphism between constant systems is precisely a horizontal matrix of germs. -/
theorem ofConstant_hom_cond_iff_mem_horizontalSubmodule (q : ℂˣ) {n m : ℕ}
    (A : GL (Fin n) ℂ) (B : GL (Fin m) ℂ) (H : Matrix (Fin m) (Fin n) (meromorphicGerms ℂ 0)) :
    H.map (rescale q).toRingEquiv.toRingHom * (show Matrix (Fin n) (Fin n) _ from
      (ofConstant q A).matrix.val) =
      (show Matrix (Fin m) (Fin m) _ from (ofConstant q B).matrix.val) * H ↔
      H ∈ horizontalSubmodule q A.val B.val := by
  rw [mem_horizontalSubmodule, ofConstant_matrix, ofConstant_matrix,
    GeneralLinearGroup.val_map_apply, GeneralLinearGroup.val_map_apply]
  -- Only the coercion from the rescaling equivalence to its ring hom remains.
  rfl

end TauCeti.MatrixDifferenceSystem

namespace TauCeti.ConstantDifferenceSystem

open meromorphicGerms
open MatrixDifferenceSystem
  (ofConstant realization ofConstant_hom_cond_iff_mem_horizontalSubmodule)

section LaurentHom

variable {q : ℂˣ} {A B C : ConstantDifferenceSystem q}

/-- Interpret a Laurent intertwiner as a morphism of matrix difference systems. -/
def laurentHom (f : A ⟶ B) : ofConstant q A.matrix ⟶ ofConstant q B.matrix :=
  MatrixDifferenceSystem.homMk (matrixOfLaurentCoeffs f.val)
    ((ofConstant_hom_cond_iff_mem_horizontalSubmodule q A.matrix B.matrix _).mpr
      (matrixOfLaurentCoeffs_mem_horizontalSubmodule f.property))

@[simp] theorem laurentHom_val (f : A ⟶ B) : (laurentHom f).val = matrixOfLaurentCoeffs f.val :=
  MatrixDifferenceSystem.homMk_val _ _

@[simp] theorem laurentHom_id (A : ConstantDifferenceSystem q) :
    laurentHom (𝟙 A) = 𝟙 (ofConstant q A.matrix) :=
  MatrixDifferenceSystem.hom_ext <| (laurentHom_val _).trans <|
    (congrArg matrixOfLaurentCoeffs (id_val A)).trans matrixOfLaurentCoeffs_single_zero_one

@[simp] theorem laurentHom_comp (f : A ⟶ B) (g : B ⟶ C) :
    laurentHom (f ≫ g) = laurentHom f ≫ laurentHom g :=
  MatrixDifferenceSystem.hom_ext <| (laurentHom_val _).trans <|
    (matrixOfLaurentCoeffs_laurentMatrixMul g.val f.val).trans <| congrArg₂ (· * ·)
      (laurentHom_val g).symm (laurentHom_val f).symm

end LaurentHom

/-- Evaluate Laurent morphisms as matrices of meromorphic germs. -/
@[expose] def laurentFunctor (q : ℂˣ) :
    ConstantDifferenceSystem q ⥤ MatrixDifferenceSystem (rescale q).toRingEquiv.toRingHom where
  obj A := ofConstant q A.matrix
  map f := laurentHom f
  map_id := laurentHom_id
  map_comp := laurentHom_comp

@[simp] theorem laurentFunctor_obj (q : ℂˣ) (A : ConstantDifferenceSystem q) :
    (laurentFunctor q).obj A = ofConstant q A.matrix := rfl

@[simp] theorem laurentFunctor_map {q : ℂˣ} {A B : ConstantDifferenceSystem q} (f : A ⟶ B) :
    (laurentFunctor q).map f = laurentHom f := rfl

/-- The realization functor from constant `q`-difference systems with Laurent morphisms to the
full subcategory of regular singular `q`-difference modules over `ℂ({z})`. -/
-- The public map formulas identify the underlying objects with their realizations by definition.
@[expose] def toRegularSingular (q : ℂˣ) :
    ConstantDifferenceSystem q ⥤ (FrobeniusModuleCat.isRegularSingular q).FullSubcategory :=
  (FrobeniusModuleCat.isRegularSingular q).lift
    (laurentFunctor q ⋙ realization (rescale q).toRingEquiv.toRingHom)
    (fun A ↦ FrobeniusModuleCat.isRegularSingular_iff.mpr
      (MatrixDifferenceSystem.isRegularSingular_ofConstant q A.matrix))

@[simp] theorem toRegularSingular_map_hom {q : ℂˣ} {A B : ConstantDifferenceSystem q} (f : A ⟶ B) :
    ((toRegularSingular q).map f).hom =
      (realization (rescale q).toRingEquiv.toRingHom).map (laurentHom f) := (rfl)

@[simp] theorem toRegularSingular_obj_obj (q : ℂˣ) (A : ConstantDifferenceSystem q) :
    ((toRegularSingular q).obj A).obj =
      (MatrixDifferenceSystem.ofConstant q A.matrix).toFrobeniusModule := (rfl)

theorem toRegularSingular_map_hom_hom_f_hom {q : ℂˣ}
    {A B : ConstantDifferenceSystem q} (f : A ⟶ B) :
    ((toRegularSingular q).map f).hom.hom.f.hom =
      (matrixOfLaurentCoeffs f.val).mulVecLin :=
  (MatrixDifferenceSystem.realization_map_hom_f_hom (laurentHom f)).trans
    (congrArg Matrix.mulVecLin (laurentHom_val f))

instance (q : ℂˣ) : (toRegularSingular q).Additive where
  map_add {A B f g} := by
    apply ObjectProperty.hom_ext
    apply FrobeniusModuleCat.hom_ext
    apply ModuleCat.hom_injective
    -- Addition in the full subcategory is induced from the ambient Hom group.
    have hsum : ((toRegularSingular q).map f + (toRegularSingular q).map g).hom =
        ((toRegularSingular q).map f).hom + ((toRegularSingular q).map g).hom := rfl
    simp only [hsum, FrobeniusModuleCat.add_hom_f, ModuleCat.hom_add,
      toRegularSingular_map_hom_hom_f_hom, add_val, map_add matrixOfLaurentCoeffs f.val g.val]
    exact Matrix.mulVecLin_add _ _

instance (q : ℂˣ) : (laurentFunctor q).Faithful where
  map_injective {A B f g} h := by
    rw [laurentFunctor_map, laurentFunctor_map] at h
    exact hom_ext (matrixOfLaurentCoeffs_injective
      ((laurentHom_val f).symm.trans ((congrArg Subtype.val h).trans (laurentHom_val g))))

instance (q : ℂˣ) : (toRegularSingular q).Faithful := by
  unfold toRegularSingular
  infer_instance

/-- At infinite order every horizontal matrix of germs has a Laurent representative. -/
theorem full_laurentFunctor (q : ℂˣ) (hq : ¬ IsOfFinOrder q) :
    (laurentFunctor q).Full where
  map_surjective {A B} g := by
    let eqv := horizontalLaurentEquiv q hq A.matrix.val A.matrix.isUnit B.matrix.val
    let x : horizontalSubmodule q A.matrix.val B.matrix.val :=
      ⟨g.val, (ofConstant_hom_cond_iff_mem_horizontalSubmodule q A.matrix B.matrix _).mp g.property⟩
    let F := eqv x
    have hF := (mem_horizontalLaurentSubmodule q _ _ F.val).mp F.property
    refine ⟨homMk F.val hF, ?_⟩
    rw [laurentFunctor_map]
    apply MatrixDifferenceSystem.hom_ext
    rw [laurentHom_val, homMk_val, ← horizontalLaurentEquiv_symm_val q hq A.matrix.val
      A.matrix.isUnit B.matrix.val F]
    exact congrArg Subtype.val (eqv.symm_apply_apply x)

/-- When `q` has infinite multiplicative order, `toRegularSingular q` is full. -/
theorem full_toRegularSingular (q : ℂˣ) (hq : ¬ IsOfFinOrder q) :
    (toRegularSingular q).Full := by
  let := full_laurentFunctor q hq
  unfold toRegularSingular
  infer_instance

/-- For `‖q‖ < 1`, `toRegularSingular q` is essentially surjective by constant reduction. -/
theorem essSurj_toRegularSingular (q : ℂˣ) (hq : ‖(q : ℂ)‖ < 1) :
    (toRegularSingular q).EssSurj where
  mem_essImage M := by
    obtain ⟨n, C, _, ⟨e⟩⟩ := FrobeniusModuleCat.exists_iso_ofConstant_of_isRegularSingular hq
      (FrobeniusModuleCat.isRegularSingular_iff.mp M.property)
    exact ⟨⟨n, C⟩, ⟨ObjectProperty.isoMk _ e.symm⟩⟩

/-- For `‖q‖ < 1`, the realization functor `toRegularSingular q` is an equivalence. -/
theorem isEquivalence_toRegularSingular (q : ℂˣ) (hq : ‖(q : ℂ)‖ < 1) :
    (toRegularSingular q).IsEquivalence :=
  haveI := full_toRegularSingular q (Units.not_isOfFinOrder_of_norm_ne_one hq.ne)
  haveI := essSurj_toRegularSingular q hq
  {}

/-- The equivalence between constant `q`-difference systems with Laurent morphisms and regular
singular `q`-difference modules over `ℂ({z})` for `‖q‖ < 1`. -/
def regularSingularEquivalence (q : ℂˣ) (hq : ‖(q : ℂ)‖ < 1) :
    ConstantDifferenceSystem q ≌ (FrobeniusModuleCat.isRegularSingular q).FullSubcategory :=
  letI := isEquivalence_toRegularSingular q hq
  (toRegularSingular q).asEquivalence

@[simp] theorem regularSingularEquivalence_functor (q : ℂˣ) (hq : ‖(q : ℂ)‖ < 1) :
    (regularSingularEquivalence q hq).functor = toRegularSingular q := (rfl)

/-- The abelian structure on `ConstantDifferenceSystem q` transferred from regular singular
`q`-difference modules when `‖q‖ < 1`. -/
@[instance_reducible] def abelianOfNormLtOne (q : ℂˣ) (hq : ‖(q : ℂ)‖ < 1) :
    Abelian (ConstantDifferenceSystem q) := by
  letI := isEquivalence_toRegularSingular q hq
  haveI : HasFiniteProducts (ConstantDifferenceSystem q) :=
    ⟨fun _ ↦ Adjunction.hasLimitsOfShape_of_equivalence (toRegularSingular q)⟩
  exact abelianOfEquivalence (toRegularSingular q)

/-- `toRegularSingular q` preserves and reflects short exact sequences when `‖q‖ < 1`. -/
theorem shortExact_map_toRegularSingular_iff (q : ℂˣ) (hq : ‖(q : ℂ)‖ < 1)
    (S : ShortComplex (ConstantDifferenceSystem q)) :
    letI := abelianOfNormLtOne q hq
    (S.map (toRegularSingular q)).ShortExact ↔ S.ShortExact := by
  let := abelianOfNormLtOne q hq
  let := isEquivalence_toRegularSingular q hq
  exact ShortExact.shortExact_map_iff (toRegularSingular q)

/-- Realizing constant systems as `q`-difference modules preserves and reflects short exact
sequences when `‖q‖ < 1`. -/
theorem shortExact_map_toRegularSingular_comp_ι_iff (q : ℂˣ) (hq : ‖(q : ℂ)‖ < 1)
    (S : ShortComplex (ConstantDifferenceSystem q)) :
    letI := abelianOfNormLtOne q hq
    (S.map (toRegularSingular q ⋙ (FrobeniusModuleCat.isRegularSingular q).ι)).ShortExact ↔
      S.ShortExact := by
  let := abelianOfNormLtOne q hq
  let := isEquivalence_toRegularSingular q hq
  exact ShortExact.shortExact_map_iff
    (toRegularSingular q ⋙ (FrobeniusModuleCat.isRegularSingular q).ι)

/-- The quasi-inverse of `regularSingularEquivalence q hq` preserves and reflects short exact
sequences. -/
theorem shortExact_map_regularSingularEquivalence_inverse_iff (q : ℂˣ) (hq : ‖(q : ℂ)‖ < 1)
    (S : ShortComplex (FrobeniusModuleCat.isRegularSingular q).FullSubcategory) :
    letI := abelianOfNormLtOne q hq
    (S.map (regularSingularEquivalence q hq).inverse).ShortExact ↔ S.ShortExact := by
  let := abelianOfNormLtOne q hq
  exact ShortExact.shortExact_map_iff (regularSingularEquivalence q hq).inverse

end TauCeti.ConstantDifferenceSystem
