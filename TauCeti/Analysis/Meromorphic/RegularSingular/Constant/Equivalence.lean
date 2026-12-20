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
public import TauCeti.Analysis.Meromorphic.RegularSingular.Constant.Category
public import TauCeti.Analysis.Meromorphic.RegularSingular.Constant.Reduction
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Normed.Field.ZPowers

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

namespace TauCeti.ConstantDifferenceSystem

open meromorphicGerms
open MatrixDifferenceSystem (ofConstant realization)

private theorem matrixOfLaurentCoeffs_horizontal {m n : ℕ} {q : ℂˣ}
    (A : GL (Fin m) ℂ) (B : GL (Fin n) ℂ) (F : ℤ →₀ Matrix (Fin n) (Fin m) ℂ)
    (hF : ∀ k : ℤ, ((q ^ k : ℂˣ) : ℂ) • (F k * A.val) = B.val * F k) :
    (matrixOfLaurentCoeffs F).map (meromorphicGerms.rescale q) * A.val.map (algebraMap ℂ _) =
      B.val.map (algebraMap ℂ _) * matrixOfLaurentCoeffs F :=
  (horizontal_iff_forall_meromorphicLaurentCoeff q A.val B.val _).mpr fun k ↦ by
    rw [meromorphicLaurentCoeff_matrixOfLaurentCoeffs, ← Units.val_zpow_eq_zpow_val]
    exact hF k

/-- The realization functor from constant `q`-difference systems with Laurent morphisms to the
full subcategory of regular singular `q`-difference modules over `ℂ({z})`. -/
@[expose] def toRegularSingular (q : ℂˣ) :
    ConstantDifferenceSystem q ⥤ (FrobeniusModuleCat.isRegularSingular q).FullSubcategory where
  obj A := ⟨(ofConstant q A.matrix).toFrobeniusModule,
    FrobeniusModuleCat.isRegularSingular_iff.mpr
      (MatrixDifferenceSystem.isRegularSingular_ofConstant q A.matrix)⟩
  map {A B} f := ObjectProperty.homMk
    ((realization (rescale q).toRingEquiv.toRingHom).map
      (MatrixDifferenceSystem.homMk (A := ofConstant q A.matrix) (B := ofConstant q B.matrix)
        (matrixOfLaurentCoeffs f.val)
        (by exact matrixOfLaurentCoeffs_horizontal A.matrix B.matrix f.val f.property)))
  map_id A := ObjectProperty.hom_ext _ <| by
    have h : MatrixDifferenceSystem.homMk (A := ofConstant q A.matrix) (B := ofConstant q A.matrix)
        (matrixOfLaurentCoeffs (𝟙 A : A ⟶ A).val)
        (matrixOfLaurentCoeffs_horizontal A.matrix A.matrix (Subtype.val (𝟙 A))
          (Subtype.property (𝟙 A))) = 𝟙 (ofConstant q A.matrix) :=
      MatrixDifferenceSystem.hom_ext <| (MatrixDifferenceSystem.homMk_val _ _).trans <|
        (congrArg matrixOfLaurentCoeffs (id_val A)).trans matrixOfLaurentCoeffs_single_zero_one
    exact (congrArg (realization (rescale q).toRingEquiv.toRingHom).map h).trans
      ((realization (rescale q).toRingEquiv.toRingHom).map_id (ofConstant q A.matrix))
  map_comp {A B C} f g := ObjectProperty.hom_ext _ <| by
    let φ := MatrixDifferenceSystem.homMk (A := ofConstant q A.matrix) (B := ofConstant q B.matrix)
      (matrixOfLaurentCoeffs f.val) (matrixOfLaurentCoeffs_horizontal _ _ f.val f.property)
    let ψ := MatrixDifferenceSystem.homMk (A := ofConstant q B.matrix) (B := ofConstant q C.matrix)
      (matrixOfLaurentCoeffs g.val) (matrixOfLaurentCoeffs_horizontal _ _ g.val g.property)
    have h : MatrixDifferenceSystem.homMk (A := ofConstant q A.matrix) (B := ofConstant q C.matrix)
        (matrixOfLaurentCoeffs (f ≫ g).val)
        (matrixOfLaurentCoeffs_horizontal _ _ (f ≫ g).val (f ≫ g).property) = φ ≫ ψ :=
      MatrixDifferenceSystem.hom_ext <| (MatrixDifferenceSystem.homMk_val _ _).trans <|
        (matrixOfLaurentCoeffs_laurentMatrixMul g.val f.val).trans <| congrArg₂ (· * ·)
          (MatrixDifferenceSystem.homMk_val (A := ofConstant q B.matrix)
            (B := ofConstant q C.matrix) (matrixOfLaurentCoeffs g.val) _).symm
          (MatrixDifferenceSystem.homMk_val (A := ofConstant q A.matrix)
            (B := ofConstant q B.matrix) (matrixOfLaurentCoeffs f.val) _).symm
    exact (congrArg (realization (rescale q).toRingEquiv.toRingHom).map h).trans
      ((realization (rescale q).toRingEquiv.toRingHom).map_comp φ ψ)

@[simp] theorem toRegularSingular_obj_obj (q : ℂˣ) (A : ConstantDifferenceSystem q) :
    ((toRegularSingular q).obj A).obj =
      (MatrixDifferenceSystem.ofConstant q A.matrix).toFrobeniusModule := (rfl)

@[simp] theorem toRegularSingular_map_hom_hom_f_hom {q : ℂˣ}
    {A B : ConstantDifferenceSystem q} (f : A ⟶ B) :
    ((toRegularSingular q).map f).hom.hom.f.hom =
      (matrixOfLaurentCoeffs f.val).mulVecLin :=
  (MatrixDifferenceSystem.realization_map_hom_f_hom
    (MatrixDifferenceSystem.homMk
      (A := MatrixDifferenceSystem.ofConstant q A.matrix)
      (B := MatrixDifferenceSystem.ofConstant q B.matrix)
      (matrixOfLaurentCoeffs f.val)
      (matrixOfLaurentCoeffs_horizontal A.matrix B.matrix f.val f.property))).trans
    (congrArg Matrix.mulVecLin (MatrixDifferenceSystem.homMk_val _ _))

instance (q : ℂˣ) : (toRegularSingular q).Additive where
  map_add {A B f g} := by
    apply ObjectProperty.hom_ext
    apply FrobeniusModuleCat.hom_ext
    apply ModuleCat.hom_injective
    have hsum : ((toRegularSingular q).map f + (toRegularSingular q).map g).hom =
        ((toRegularSingular q).map f).hom + ((toRegularSingular q).map g).hom := rfl
    rw [hsum, FrobeniusModuleCat.add_hom_f, ModuleCat.hom_add,
      toRegularSingular_map_hom_hom_f_hom, toRegularSingular_map_hom_hom_f_hom,
      toRegularSingular_map_hom_hom_f_hom, add_val, map_add]
    exact Matrix.mulVecLin_add _ _

instance (q : ℂˣ) : (toRegularSingular q).Faithful where
  map_injective {A B f g} h := by
    have hf : (matrixOfLaurentCoeffs f.val).mulVecLin =
        (matrixOfLaurentCoeffs g.val).mulVecLin := by
      have hc := congrArg (fun φ ↦ φ.hom.hom.f.hom) h
      rwa [toRegularSingular_map_hom_hom_f_hom, toRegularSingular_map_hom_hom_f_hom] at hc
    have hm : matrixOfLaurentCoeffs f.val = matrixOfLaurentCoeffs g.val := by
      apply Matrix.ext; intro i j
      have hcol := congrFun (LinearMap.congr_fun hf (Pi.single j 1)) i
      simpa only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using hcol
    exact hom_ext (matrixOfLaurentCoeffs_injective hm)

/-- When `q` has infinite multiplicative order, `toRegularSingular q` is full. -/
theorem toRegularSingular_full (q : ℂˣ) (hq : ¬ IsOfFinOrder q) :
    (toRegularSingular q).Full where
  map_surjective {A B} g := by
    let e := MatrixDifferenceSystem.realizationHomEquiv
      (MatrixDifferenceSystem.ofConstant q A.matrix)
      (MatrixDifferenceSystem.ofConstant q B.matrix)
    let H : Matrix (Fin B.size) (Fin A.size) (meromorphicGerms ℂ 0) := (e g.hom).val
    have hH : H.map (rescale q) * A.matrix.val.map (algebraMap ℂ _) =
        B.matrix.val.map (algebraMap ℂ _) * H := (e g.hom).property
    let F := horizontalLaurentEquiv q hq A.matrix.val A.matrix.isUnit B.matrix.val
      ⟨H, (mem_horizontalSubmodule q A.matrix.val B.matrix.val H).mpr hH⟩
    have hFlaw : ∀ k : ℤ, ((q ^ k : ℂˣ) : ℂ) • (F.val k * A.matrix.val) = B.matrix.val * F.val k :=
      fun k ↦ by
        rw [Units.val_zpow_eq_zpow_val]
        exact (mem_horizontalLaurentSubmodule q A.matrix.val B.matrix.val F.val).mp F.property k
    refine ⟨homMk F.val hFlaw, ObjectProperty.hom_ext _ ?_⟩
    have hmat : MatrixDifferenceSystem.homMk
        (A := ofConstant q A.matrix) (B := ofConstant q B.matrix)
        (matrixOfLaurentCoeffs (homMk F.val hFlaw).val)
        (matrixOfLaurentCoeffs_horizontal _ _ (homMk F.val hFlaw).val
          (homMk F.val hFlaw).property) = e g.hom := by
      let eqv := horizontalLaurentEquiv q hq A.matrix.val A.matrix.isUnit B.matrix.val
      have hs := horizontalLaurentEquiv_symm_val q hq A.matrix.val A.matrix.isUnit B.matrix.val F
      exact MatrixDifferenceSystem.hom_ext <| (MatrixDifferenceSystem.homMk_val _ _).trans <|
        (congrArg matrixOfLaurentCoeffs (homMk_val F.val hFlaw)).trans <| hs.symm.trans <|
          congrArg Subtype.val (eqv.symm_apply_apply ⟨H, (mem_horizontalSubmodule q _ _ H).mpr hH⟩)
    exact (congrArg
      (MatrixDifferenceSystem.realization (meromorphicGerms.rescale q).toRingEquiv.toRingHom).map
      hmat).trans (e.symm_apply_apply g.hom)

/-- For `‖q‖ < 1`, `toRegularSingular q` is essentially surjective by constant reduction. -/
theorem toRegularSingular_essSurj (q : ℂˣ) (hq : ‖(q : ℂ)‖ < 1) :
    (toRegularSingular q).EssSurj where
  mem_essImage M := by
    obtain ⟨n, C, _, ⟨e⟩⟩ := FrobeniusModuleCat.exists_iso_ofConstant_of_isRegularSingular hq
      (FrobeniusModuleCat.isRegularSingular_iff.mp M.property)
    exact ⟨⟨n, C⟩, ⟨ObjectProperty.isoMk _ e.symm⟩⟩

private theorem not_isOfFinOrder_of_norm_lt_one {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) :
    ¬ IsOfFinOrder q := by
  intro hfin
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  have hnorm : ‖(q : ℂ) ^ (n : ℤ)‖ = 1 := by
    rw [zpow_natCast, ← Units.val_pow_eq_pow_val, hpow, Units.val_one, norm_one]
  exact norm_zpow_ne_one (ne_of_lt hq) (Nat.cast_ne_zero.mpr hn.ne') hnorm

/-- For `‖q‖ < 1`, the realization functor `toRegularSingular q` is an equivalence. -/
theorem toRegularSingular_isEquivalence (q : ℂˣ) (hq : ‖(q : ℂ)‖ < 1) :
    (toRegularSingular q).IsEquivalence :=
  haveI := toRegularSingular_full q (not_isOfFinOrder_of_norm_lt_one hq)
  haveI := toRegularSingular_essSurj q hq
  {}

/-- The equivalence between constant `q`-difference systems with Laurent morphisms and regular
singular `q`-difference modules over `ℂ({z})` for `‖q‖ < 1`. -/
def regularSingularEquivalence (q : ℂˣ) (hq : ‖(q : ℂ)‖ < 1) :
    ConstantDifferenceSystem q ≌ (FrobeniusModuleCat.isRegularSingular q).FullSubcategory :=
  letI := toRegularSingular_isEquivalence q hq
  (toRegularSingular q).asEquivalence

@[simp] theorem regularSingularEquivalence_functor (q : ℂˣ) (hq : ‖(q : ℂ)‖ < 1) :
    (regularSingularEquivalence q hq).functor = toRegularSingular q := (rfl)

/-- The abelian structure on `ConstantDifferenceSystem q` transferred from regular singular
`q`-difference modules when `‖q‖ < 1`. -/
@[instance_reducible] def abelianOfNormLtOne (q : ℂˣ) (hq : ‖(q : ℂ)‖ < 1) :
    Abelian (ConstantDifferenceSystem q) := by
  letI := toRegularSingular_isEquivalence q hq
  haveI : HasFiniteProducts (ConstantDifferenceSystem q) :=
    ⟨fun _ ↦ Adjunction.hasLimitsOfShape_of_equivalence (toRegularSingular q)⟩
  exact abelianOfEquivalence (toRegularSingular q)

/-- `toRegularSingular q` preserves and reflects short exact sequences when `‖q‖ < 1`. -/
theorem shortExact_map_toRegularSingular_iff (q : ℂˣ) (hq : ‖(q : ℂ)‖ < 1)
    (S : ShortComplex (ConstantDifferenceSystem q)) :
    letI := abelianOfNormLtOne q hq
    (S.map (toRegularSingular q)).ShortExact ↔ S.ShortExact := by
  let := abelianOfNormLtOne q hq
  let := toRegularSingular_isEquivalence q hq
  exact ShortExact.shortExact_map_iff (toRegularSingular q)

/-- Realizing constant systems as `q`-difference modules preserves and reflects short exact
sequences when `‖q‖ < 1`. -/
theorem shortExact_map_toRegularSingular_comp_ι_iff (q : ℂˣ) (hq : ‖(q : ℂ)‖ < 1)
    (S : ShortComplex (ConstantDifferenceSystem q)) :
    letI := abelianOfNormLtOne q hq
    (S.map (toRegularSingular q ⋙ (FrobeniusModuleCat.isRegularSingular q).ι)).ShortExact ↔
      S.ShortExact := by
  let := abelianOfNormLtOne q hq
  let := toRegularSingular_isEquivalence q hq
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
