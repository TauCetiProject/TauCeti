/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence
public import TauCeti.Algebra.Homology.LinearHomComplex.Evaluation
public import TauCeti.Algebra.Homology.Monoidal.Preadditive

/-!
# The coevaluation of a chain complex of modules and its regrading

Let `K` be a chain complex of modules over a commutative ring `R`, indexed by `ℤ` with
differential of degree `-1`, with dual complex `K∨` (`ChainComplex.linearDual`) and evaluation
`K∨ ⊗ K ⟶ R[0]`, `f ⊗ x ↦ f(x)` (`ChainComplex.linearDualEvaluation`). This file constructs the
**coevaluation** `ChainComplex.linearDualCoevaluation K : R[0] ⟶ K ⊗ K∨` and proves that with the
evaluation it is an exact pairing of `K` and `K∨` in the monoidal category of chain complexes
(`ChainComplex.exactPairingLinearDual`), whenever the regrading `K^k = K_(-k)` has an invertible
dual-tensor comparison, for instance when `K` is a finite complex of finitely generated projective
modules (`ChainComplex.isIso_linearHomComplexDualTensor_regrade`). On a line spanned by `e` in
degree `p`, with dual basis `e*`, it is `1 ↦ e ⊗ e*`.

The coevaluation is the coevaluation of cochain complexes (`TauCeti.linearHomComplexCoevaluation`)
transported along the regrading by `0` (`ChainComplex.regradeEquivalence`), which is a monoidal
functor (`ChainComplex.regradeZeroCoreMonoidal`) and identifies the dual of `K` with the dual of its
regrading without sign (`ChainComplex.regradeLinearDualIso`); the snake identities follow from
those of cochain complexes (`CategoryTheory.ExactPairing.ofFaithful`).

**Coevaluation and regrading.** For an integer `n`, the regrading `C^k = K_(n-k)` of `K` turns raw
homological degrees into cochain degrees. Through the comparison `ChainComplex.regradeTensorIso` of
the tensor product of the regradings of `K` by `n` and of `K∨` by `-n` with the regrading of
`K ⊗ K∨`, and the comparison `ChainComplex.regradeLinearDualIso` of the regrading of `K∨` by `-n`
with the dual of `C`, the regrading of the coevaluation of `K` is `(-1)^n` times the coevaluation of
`C` (`ChainComplex.restrictionMap_linearDualCoevaluation`). This is the same global sign as for the
evaluation (`ChainComplex.restrictionMap_linearDualEvaluation`). The proof is by uniqueness of the
coevaluation of an exact pairing with given evaluation: the regradings of the coevaluation and the
evaluation of `K` satisfy the zigzag identity of the regrading of `K`
(`ChainComplex.restrictionMap_evaluation_coevaluation`), and the regraded evaluation is `(-1)^n`
times the evaluation of `C`.

For the Floer complex `CF_*` of a symplectic manifold of dimension `2n`, regraded as
`C^k = CF_(n-k)`, the coevaluation is the sewing map by which count functionals on tensor products
of generators with their duals are composed along an intermediate end, and this is its conversion
between the raw grading, in which the counts of moduli spaces are oriented, and the cochain grading,
in which the product has degree zero.

**The regraded exact pairing.** Since the two signs `(-1)^n` cancel in the zigzag identities, the
regradings of the evaluation and coevaluation of `K` make the regradings of `K` by `n` and of `K∨`
by `-n` an exact pairing of cochain complexes (`ChainComplex.regradeExactPairing`): the exact
pairing of `C` with its own dual, transported along `ChainComplex.regradeLinearDualIso` twisted by
`(-1)^n`. It is the duality of the raw grading read in the cochain grading.

## Main definitions

* `ChainComplex.linearDualCoevaluation`: the coevaluation `R[0] ⟶ K ⊗ K∨` of a chain complex.
* `ChainComplex.exactPairingLinearDual`: the exact pairing of `K` and `K∨`, with evaluation
  `ChainComplex.linearDualEvaluation` and coevaluation `ChainComplex.linearDualCoevaluation`.
* `ChainComplex.regradeExactPairing`: the exact pairing of the regradings of `K` by `n` and of
  `K∨` by `-n`, with the regraded evaluation and coevaluation of `K`.

## Main results

* `ChainComplex.isIso_linearHomComplexDualTensor_regrade`: for a finite complex `K` of finitely
  generated projective modules, every regrading of `K` has an invertible dual-tensor comparison,
  which supplies the hypotheses of the results below.
* `ChainComplex.restrictionMap_linearDualCoevaluation`: the regrading by `n + -n` of the
  coevaluation of `K` is `(-1)^n` times the coevaluation of the regrading `C^k = K_(n-k)`, through
  `regradeTensorHom` and `regradeLinearDualIso`.
* `ChainComplex.regradeExactPairing_evaluation` and
  `ChainComplex.regradeExactPairing_coevaluation`: the evaluation and coevaluation of the regraded
  exact pairing are the regradings of those of `K`.

## References

* C. A. Weibel, *An introduction to homological algebra*, Section 2.7, on Hom complexes and
  their sign conventions.
* P. Etingof, S. Gelaki, D. Nikshych and V. Ostrik, *Tensor categories*, Mathematical Surveys and
  Monographs 205, AMS, 2015, Section 2.10, on exact pairings and the uniqueness of duals.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex ComplexShape

universe u

namespace ChainComplex

variable {R : Type u} [CommRing R] (K : ChainComplex (ModuleCat.{u} R) ℤ)

/-- The evaluation of the regrading `C` of `K` by `n`, read through the comparison of duals, is
`(-1)^n` times the regrading of the evaluation of `K`, read through the comparison of tensor
products. This is `ChainComplex.restrictionMap_linearDualEvaluation` solved for the evaluation
of `C`. -/
private theorem regradeLinearDualIso_inv_whiskerRight_comp_linearHomComplexEvaluation (n : ℤ) :
    (K.regradeLinearDualIso n).inv ▷ K.restriction (embeddingUpIntDownIntSub n) ≫
        TauCeti.linearHomComplexEvaluation R (K.restriction (embeddingUpIntDownIntSub n)) =
      n.negOnePow • (regradeTensorHom (-n) n (linearDual K) K ≫
        restrictionMap (linearDualEvaluation K) (embeddingUpIntDownIntSub (-n + n)) ≫
          (restrictionSingleIso (embeddingUpIntDownIntSub (-n + n)) (𝟙_ (ModuleCat.{u} R)) 0 0
            (by simp)).hom) := by
  rw [restrictionMap_linearDualEvaluation, ← regradeTensorIso_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Linear.comp_units_smul,
    Iso.inv_hom_id, Category.comp_id, smul_smul, Int.units_mul_self, one_smul]

/-- **The regradings of a finite complex of finitely generated projective modules have invertible
dual-tensor comparisons.** If every term of `K` is a finitely generated projective `R`-module and
only finitely many terms are nonzero, then for every `n` the dual-tensor comparison of the
regrading `C^k = K_(n-k)` of `K` is an isomorphism. This supplies the hypotheses of
`ChainComplex.exactPairingLinearDual` (for `n = 0`) and of
`ChainComplex.restrictionMap_linearDualCoevaluation` from conditions on `K` itself; it is
`TauCeti.isIso_linearHomComplexDualTensor` for the regrading, whose term in degree `k` is
`K_(n-k)`. -/
theorem isIso_linearHomComplexDualTensor_regrade [∀ i, Module.Finite R (K.X i)]
    [∀ i, Module.Projective R (K.X i)] (S : Finset ℤ) (hS : ∀ i ∉ S, IsZero (K.X i)) (n : ℤ)
    (B : CochainComplex (ModuleCat.{u} R) ℤ) :
    IsIso (TauCeti.linearHomComplexDualTensor R (K.restriction (embeddingUpIntDownIntSub n)) B) :=
  have (k : ℤ) : Module.Finite R ((K.restriction (embeddingUpIntDownIntSub n)).X k) :=
    inferInstanceAs (Module.Finite R (K.X (n - k)))
  have (k : ℤ) : Module.Projective R ((K.restriction (embeddingUpIntDownIntSub n)).X k) :=
    inferInstanceAs (Module.Projective R (K.X (n - k)))
  TauCeti.isIso_linearHomComplexDualTensor _ B (S.image (n - ·)) fun k hk ↦
    hS (n - k) fun h ↦ hk (Finset.mem_image.2 ⟨n - k, h, sub_sub_cancel n k⟩)

variable [IsIso (TauCeti.linearHomComplexDualTensor R (K.restriction (embeddingUpIntDownIntSub 0))
    (K.restriction (embeddingUpIntDownIntSub 0)))]

/-- The **coevaluation** `R[0] ⟶ K ⊗ K∨` of a chain complex of `R`-modules whose regrading
`K^k = K_(-k)` has an invertible dual-tensor comparison: the coevaluation of that cochain complex,
read back along the regrading by `0` through `ChainComplex.regradeLinearDualIso` and
`ChainComplex.regradeTensorHom`, neither of which carries a sign for the shift `0`. -/
def linearDualCoevaluation : 𝟙_ (ChainComplex (ModuleCat.{u} R) ℤ) ⟶ K ⊗ linearDual K :=
  (regradeEquivalence (ModuleCat.{u} R) 0).functor.preimage
    ((regradeSingleIso 0 (𝟙_ (ModuleCat.{u} R))).hom ≫
      TauCeti.linearHomComplexCoevaluation R (K.restriction (embeddingUpIntDownIntSub 0)) ≫
        K.restriction (embeddingUpIntDownIntSub 0) ◁ (K.regradeLinearDualIso 0).hom ≫
          regradeTensorHom 0 0 K (linearDual K))

/-- The regrading by `0` of the coevaluation of `K` is the coevaluation of the regrading by `0`,
read through `ChainComplex.regradeLinearDualIso` and `ChainComplex.regradeTensorHom`. -/
theorem restrictionMap_linearDualCoevaluation_zero :
    restrictionMap (linearDualCoevaluation K) (embeddingUpIntDownIntSub 0) =
      (regradeSingleIso 0 (𝟙_ (ModuleCat.{u} R))).hom ≫
        TauCeti.linearHomComplexCoevaluation R (K.restriction (embeddingUpIntDownIntSub 0)) ≫
          K.restriction (embeddingUpIntDownIntSub 0) ◁ (K.regradeLinearDualIso 0).hom ≫
            regradeTensorHom 0 0 K (linearDual K) :=
  (regradeEquivalence (ModuleCat.{u} R) 0).functor.map_preimage _

/-- A chain complex `K` and its dual complex `K∨` form an exact pairing, with the evaluation
`f ⊗ x ↦ f(x)` and the coevaluation `ChainComplex.linearDualCoevaluation`, whenever the regrading
`K^k = K_(-k)` has an invertible dual-tensor comparison. -/
instance exactPairingLinearDual : ExactPairing K (linearDual K) :=
  -- The exact pairing of the regradings by `0`, transported from that of the regrading of `K` and
  -- its dual; the instance `TauCeti.exactPairingLinearHomComplex` is passed explicitly, since its
  -- dual complex is spelled with a different but equal unit.
  letI : ExactPairing ((regradeEquivalence (ModuleCat.{u} R) 0).functor.obj K)
      ((regradeEquivalence (ModuleCat.{u} R) 0).functor.obj (linearDual K)) :=
    @exactPairingCongrRight _ _ _ _ _ _
      (TauCeti.exactPairingLinearHomComplex (K.restriction (embeddingUpIntDownIntSub 0)))
      (K.regradeLinearDualIso 0).symm
  .ofFaithful (regradeEquivalence (ModuleCat.{u} R) 0).functor (linearDualEvaluation K)
    (linearDualCoevaluation K)
    (by
      -- The evaluation of `exactPairingCongrRight` is the evaluation of the regrading after the
      -- comparison of duals.
      have hε : ε_ ((regradeEquivalence (ModuleCat.{u} R) 0).functor.obj K)
          ((regradeEquivalence (ModuleCat.{u} R) 0).functor.obj (linearDual K)) =
            (K.regradeLinearDualIso 0).inv ▷ K.restriction (embeddingUpIntDownIntSub 0) ≫
              TauCeti.linearHomComplexEvaluation R (K.restriction (embeddingUpIntDownIntSub 0)) :=
        rfl
      have h := restrictionMap_linearDualEvaluation K 0
      -- The regrading by `-0 + 0` is the regrading by `0`, and its sign `(-1)^0` is `1`.
      rw [Int.negOnePow_zero, one_smul] at h
      dsimp only [Int.reduceNeg, Int.reduceAdd] at h
      rw [regradeEquivalence_functor_map, regradeEquivalence_zero_δ, regradeEquivalence_zero_ε,
        regradeSingleIso_def, hε]
      dsimp only [regradeEquivalence_functor_obj]
      simpa only [Category.assoc] using h)
    (by
      -- The coevaluation of `exactPairingCongrRight` is the coevaluation of the regrading
      -- followed by the comparison of duals.
      have hη : η_ ((regradeEquivalence (ModuleCat.{u} R) 0).functor.obj K)
          ((regradeEquivalence (ModuleCat.{u} R) 0).functor.obj (linearDual K)) =
            TauCeti.linearHomComplexCoevaluation R (K.restriction (embeddingUpIntDownIntSub 0)) ≫
              K.restriction (embeddingUpIntDownIntSub 0) ◁ (K.regradeLinearDualIso 0).hom :=
        rfl
      rw [regradeEquivalence_functor_map, regradeEquivalence_zero_η, regradeEquivalence_zero_μ, hη]
      dsimp only [regradeEquivalence_functor_obj]
      simpa only [Category.assoc] using restrictionMap_linearDualCoevaluation_zero K)

/-- The evaluation of the exact pairing of `K` and `K∨` is `ChainComplex.linearDualEvaluation`. -/
@[simp]
theorem exactPairing_evaluation_eq_linearDualEvaluation :
    ε_ K (linearDual K) = linearDualEvaluation K :=
  (rfl)

/-- The coevaluation of the exact pairing of `K` and `K∨` is
`ChainComplex.linearDualCoevaluation`. -/
@[simp]
theorem exactPairing_coevaluation_eq_linearDualCoevaluation :
    η_ K (linearDual K) = linearDualCoevaluation K :=
  (rfl)

section Regrade

variable (n : ℤ)

/-- `(-1)^n` times the regrading of the coevaluation of `K`, read through the comparisons, satisfies
the zigzag identity with the evaluation of the regrading `C` of `K`: the two signs `(-1)^n`, of
the regraded coevaluation and of the regraded evaluation, cancel. -/
private theorem negOnePow_smul_whiskerRight_comp_linearHomComplexEvaluation :
    (n.negOnePow •
      ((restrictionSingleIso (embeddingUpIntDownIntSub (n + -n)) (𝟙_ (ModuleCat.{u} R)) 0 0
        (by simp)).inv ≫
        restrictionMap (linearDualCoevaluation K) (embeddingUpIntDownIntSub (n + -n)) ≫
          (regradeTensorIso n (-n) K (linearDual K)).inv ≫
            K.restriction (embeddingUpIntDownIntSub n) ◁ (K.regradeLinearDualIso n).inv)) ▷
              K.restriction (embeddingUpIntDownIntSub n) ≫ (α_ _ _ _).hom ≫
      K.restriction (embeddingUpIntDownIntSub n) ◁
        TauCeti.linearHomComplexEvaluation R (K.restriction (embeddingUpIntDownIntSub n)) ≫
          (ρ_ _).hom = (λ_ (K.restriction (embeddingUpIntDownIntSub n))).hom := by
  have hz := restrictionMap_evaluation_coevaluation n (linearDualCoevaluation K)
    (linearDualEvaluation K) (by simpa using ExactPairing.evaluation_coevaluation K (linearDual K))
  simp only [comp_whiskerRight, Category.assoc] at hz
  simp only [Units.smul_def, zsmul_whiskerRight, Preadditive.zsmul_comp,
    comp_whiskerRight, Category.assoc, associator_naturality_middle_assoc]
  rw [← whiskerLeft_comp_assoc,
    regradeLinearDualIso_inv_whiskerRight_comp_linearHomComplexEvaluation K n]
  simp only [Units.smul_def, whiskerLeft_zsmul, Preadditive.zsmul_comp,
    Preadditive.comp_zsmul, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
    one_smul]
  rw [reassoc_of% hz, Iso.inv_hom_id, Category.comp_id]

/-- **The coevaluations of the two gradings differ by `(-1)^n`.** The regrading by `n + -n` of the
coevaluation `R[0] ⟶ K ⊗ K∨` of a chain complex `K`, read from the unit of cochain complexes, is
`(-1)^n` times the coevaluation of the regrading `C^k = K_(n-k)` of `K`, followed by the comparison
`ChainComplex.regradeLinearDualIso` of the dual of `C` with the regrading of `K∨` by `-n` and the
comparison `ChainComplex.regradeTensorHom` of the tensor product of the regradings of `K` by `n`
and of `K∨` by `-n` with the regrading of `K ⊗ K∨`. -/
theorem restrictionMap_linearDualCoevaluation
    [IsIso (TauCeti.linearHomComplexDualTensor R (K.restriction (embeddingUpIntDownIntSub n))
      (K.restriction (embeddingUpIntDownIntSub n)))] :
    (restrictionSingleIso (embeddingUpIntDownIntSub (n + -n)) (𝟙_ (ModuleCat.{u} R)) 0 0
        (by simp)).inv ≫
      restrictionMap (linearDualCoevaluation K) (embeddingUpIntDownIntSub (n + -n)) =
    (n.negOnePow •
      TauCeti.linearHomComplexCoevaluation R (K.restriction (embeddingUpIntDownIntSub n))) ≫
        K.restriction (embeddingUpIntDownIntSub n) ◁ (K.regradeLinearDualIso n).hom ≫
          regradeTensorHom n (-n) K (linearDual K) := by
  -- By the zigzag identity, `(-1)^n` times the regraded coevaluation is the coevaluation of `C`:
  -- the coevaluation of an exact pairing is determined by its evaluation.
  have hη : (n.negOnePow •
      ((restrictionSingleIso (embeddingUpIntDownIntSub (n + -n)) (𝟙_ (ModuleCat.{u} R)) 0 0
        (by simp)).inv ≫
        restrictionMap (linearDualCoevaluation K) (embeddingUpIntDownIntSub (n + -n)) ≫
          (regradeTensorIso n (-n) K (linearDual K)).inv ≫
            K.restriction (embeddingUpIntDownIntSub n) ◁ (K.regradeLinearDualIso n).inv)) =
      TauCeti.linearHomComplexCoevaluation R (K.restriction (embeddingUpIntDownIntSub n)) := by
    refine (tensorRightHomEquiv (𝟙_ _) (K.restriction (embeddingUpIntDownIntSub n))
      (CochainComplex.linearHomComplex R (K.restriction (embeddingUpIntDownIntSub n)) (𝟙_ _))
      (K.restriction (embeddingUpIntDownIntSub n))).symm.injective ?_
    refine (negOnePow_smul_whiskerRight_comp_linearHomComplexEvaluation K n).trans ?_
    rw [eq_comm, Equiv.symm_apply_eq]
    simp [tensorRightHomEquiv, unitors_equal]
  rw [← hη]
  simp only [smul_smul, Int.units_mul_self, one_smul, Category.assoc, whiskerLeft_inv_hom_assoc,
    ← regradeTensorIso_hom, Iso.inv_hom_id, Category.comp_id]

variable [IsIso (TauCeti.linearHomComplexDualTensor R (K.restriction (embeddingUpIntDownIntSub n))
  (K.restriction (embeddingUpIntDownIntSub n)))]

omit [IsIso (TauCeti.linearHomComplexDualTensor R (K.restriction (embeddingUpIntDownIntSub 0))
    (K.restriction (embeddingUpIntDownIntSub 0)))] in
/-- **The regraded exact pairing.** The regradings of `K` by `n` and of its dual `K∨` by `-n` form
an exact pairing in the monoidal category of cochain complexes, whose evaluation and coevaluation
are the regradings of those of `K`, read through `ChainComplex.regradeTensorHom` and the
identification of the regraded unit (`ChainComplex.regradeExactPairing_evaluation`,
`ChainComplex.regradeExactPairing_coevaluation`). It is the exact pairing of the regrading `C` of
`K` with its own dual, transported along the comparison `ChainComplex.regradeLinearDualIso` twisted
by `(-1)^n`: the evaluations and the coevaluations of the two gradings differ by that sign. -/
instance regradeExactPairing :
    ExactPairing (K.restriction (embeddingUpIntDownIntSub n))
      ((linearDual K).restriction (embeddingUpIntDownIntSub (-n))) :=
  -- The instance `TauCeti.exactPairingLinearHomComplex` is passed explicitly, since its dual
  -- complex is spelled with a different but equal unit.
  @exactPairingCongrRight _ _ _ _ _ _
    (TauCeti.exactPairingLinearHomComplex (K.restriction (embeddingUpIntDownIntSub n)))
    (n.negOnePow • (K.regradeLinearDualIso n).symm)

omit [IsIso (TauCeti.linearHomComplexDualTensor R (K.restriction (embeddingUpIntDownIntSub 0))
    (K.restriction (embeddingUpIntDownIntSub 0)))] in
/-- The evaluation of the regraded exact pairing is the regrading of the evaluation of `K`. -/
@[simp]
theorem regradeExactPairing_evaluation :
    ε_ (K.restriction (embeddingUpIntDownIntSub n))
        ((linearDual K).restriction (embeddingUpIntDownIntSub (-n))) =
      regradeTensorHom (-n) n (linearDual K) K ≫
        restrictionMap (linearDualEvaluation K) (embeddingUpIntDownIntSub (-n + n)) ≫
          (restrictionSingleIso (embeddingUpIntDownIntSub (-n + n)) (𝟙_ (ModuleCat.{u} R)) 0 0
            (by simp)).hom := by
  -- The evaluation of `exactPairingCongrRight`, by definition: Mathlib states no lemma for it.
  have h : ε_ (K.restriction (embeddingUpIntDownIntSub n))
      ((linearDual K).restriction (embeddingUpIntDownIntSub (-n))) =
        (n.negOnePow • (K.regradeLinearDualIso n).inv) ▷
            K.restriction (embeddingUpIntDownIntSub n) ≫
          TauCeti.linearHomComplexEvaluation R (K.restriction (embeddingUpIntDownIntSub n)) :=
    rfl
  rw [h, Units.smul_def, zsmul_whiskerRight, Preadditive.zsmul_comp, ← Units.smul_def,
    regradeLinearDualIso_inv_whiskerRight_comp_linearHomComplexEvaluation, smul_smul,
    Int.units_mul_self, one_smul]

/-- The coevaluation of the regraded exact pairing is the regrading of the coevaluation of `K`. -/
@[simp]
theorem regradeExactPairing_coevaluation :
    η_ (K.restriction (embeddingUpIntDownIntSub n))
        ((linearDual K).restriction (embeddingUpIntDownIntSub (-n))) =
      (restrictionSingleIso (embeddingUpIntDownIntSub (n + -n)) (𝟙_ (ModuleCat.{u} R)) 0 0
          (by simp)).inv ≫
        restrictionMap (linearDualCoevaluation K) (embeddingUpIntDownIntSub (n + -n)) ≫
          (regradeTensorIso n (-n) K (linearDual K)).inv := by
  -- The coevaluation of `exactPairingCongrRight`, by definition: Mathlib states no lemma for it.
  have h : η_ (K.restriction (embeddingUpIntDownIntSub n))
      ((linearDual K).restriction (embeddingUpIntDownIntSub (-n))) =
        TauCeti.linearHomComplexCoevaluation R (K.restriction (embeddingUpIntDownIntSub n)) ≫
          K.restriction (embeddingUpIntDownIntSub n) ◁
            (n.negOnePow⁻¹ • (K.regradeLinearDualIso n).hom) :=
    rfl
  rw [h, reassoc_of% restrictionMap_linearDualCoevaluation K n, ← regradeTensorIso_hom,
    Iso.hom_inv_id, Category.comp_id, Int.units_inv_eq_self, Units.smul_def, whiskerLeft_zsmul,
    Preadditive.comp_zsmul, Linear.units_smul_comp, Units.smul_def]

end Regrade

end ChainComplex
