/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Category.Monoidal.Basic
public import TauCeti.CategoryTheory.Dagger.Standard
public import TauCeti.Analysis.CStarAlgebra.ScalarPart
import TauCeti.CategoryTheory.Linear.Endomorphism

/-!
# Positive closures of endomorphisms in C*-tensor categories

Let `X` and `Y` be paired by an exact pairing in a C*-tensor category. Closing an endomorphism
of `X` with the coevaluation and its dagger, or with the evaluation and its dagger, gives an
endomorphism of the tensor unit; closing only the tensor factor `X` of an endomorphism of `A ⊗ X`
or of `X ⊗ A` gives an endomorphism of `A`. These four maps are positive linear maps between
endomorphism C*-algebras, bounded by the squared norm of the cup, and they are faithful: a
positive endomorphism with zero closure is zero. No condition on the tensor unit is needed.

All four are instances of `CategoryTheory.Functor.compression`, the positive map
`a ↦ g ≫ F.map a ≫ dagger g` for a linear dagger functor `F` (here tensoring with an object) and
an arrow `g : A ⟶ F.obj Z`. It is faithful as soon as `g ≫ F.map k = 0` forces `k = 0`, which for
the four closures is the bijectivity of transposition along the pairing.

When the unit is nonzero and its endomorphisms are the scalars, composing with
`CStarAlgebra.scalarPart` makes the closures complex-valued: they are faithful positive
functionals on `End X` whose values at the identity are the squared norms of the cups. The two
closures agree exactly when the pairing is standard, and so do the two functionals.

## Main declarations

* `CategoryTheory.ExactPairing.coevaluationClosure`,
  `CategoryTheory.ExactPairing.evaluationClosure`: the closures `End X → End (𝟙_ C)`;
* `CategoryTheory.ExactPairing.partialCoevaluationClosure`,
  `CategoryTheory.ExactPairing.partialEvaluationClosure`: the partial closures
  `End (A ⊗ X) → End A` and `End (X ⊗ A) → End A`;
* `CategoryTheory.ExactPairing.coevaluationClosure_tensor`,
  `CategoryTheory.ExactPairing.evaluationClosure_tensor`: the closures for a tensor product of
  pairings close one factor at a time;
* `CategoryTheory.ExactPairing.isStandard_iff_coevaluationClosure_eq`: a pairing is standard
  exactly when its two closures agree;
* `CategoryTheory.ExactPairing.coevaluationFunctional`,
  `CategoryTheory.ExactPairing.evaluationFunctional`: the scalar-valued closures;
* `CategoryTheory.ExactPairing.coevaluationFunctional_tensor_tensorHom`,
  `CategoryTheory.ExactPairing.evaluationFunctional_tensor_tensorHom`: the functionals are
  multiplicative on tensor products.

## References

* R. Longo and J. E. Roberts, *A theory of dimension*, K-Theory 11 (1997), 103–159.
* S. Neshveyev and L. Tuset, *Compact Quantum Groups and Their Representation Categories*,
  Cours Spécialisés 20, Société Mathématique de France (2013).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open scoped ComplexOrder

universe v u

namespace CategoryTheory.ExactPairing

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [DaggerCategory C] [DaggerPreadditive C] [DaggerLinear ℂ C]
  [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [DaggerMonoidalCategory C] {X Y : C}

/-! ### The closures with values in the endomorphisms of the unit -/

section Closure

variable (P : ExactPairing X Y)

/-- Closing an endomorphism of `X` with the coevaluation and its dagger, as a positive linear map
to the endomorphisms of the unit. -/
def coevaluationClosure (_P : ExactPairing X Y) : End X →ₚ[ℂ] End (𝟙_ C) :=
  (tensorRight Y).compression (η_ X Y)

/-- Closing an endomorphism of `X` with the evaluation and its dagger, as a positive linear map
to the endomorphisms of the unit. -/
def evaluationClosure (_P : ExactPairing X Y) : End X →ₚ[ℂ] End (𝟙_ C) :=
  (tensorLeft Y).compression (dagger (ε_ X Y))

/-- The defining formula of the coevaluation closure. -/
@[simp] theorem coevaluationClosure_asHom (a : End X) :
    (P.coevaluationClosure a).asHom = η_ X Y ≫ a.asHom ▷ Y ≫ dagger (η_ X Y) := by
  simp [coevaluationClosure]

/-- The defining formula of the evaluation closure. -/
@[simp] theorem evaluationClosure_asHom (a : End X) :
    (P.evaluationClosure a).asHom = dagger (ε_ X Y) ≫ Y ◁ a.asHom ≫ ε_ X Y := by
  simp [evaluationClosure]

/-- The coevaluation closure of the identity has norm `‖η‖ ^ 2`. -/
@[simp] theorem norm_coevaluationClosure_one : ‖P.coevaluationClosure 1‖ = ‖η_ X Y‖ ^ 2 :=
  (tensorRight Y).norm_compression_one _

/-- The evaluation closure of the identity has norm `‖ε‖ ^ 2`. -/
@[simp] theorem norm_evaluationClosure_one : ‖P.evaluationClosure 1‖ = ‖ε_ X Y‖ ^ 2 := by
  rw [← CStarCategory.norm_dagger (ε_ X Y)]
  exact (tensorLeft Y).norm_compression_one _

/-- The coevaluation closure is bounded by the squared norm of the coevaluation. -/
theorem norm_coevaluationClosure_apply_le (a : End X) :
    ‖P.coevaluationClosure a‖ ≤ ‖η_ X Y‖ ^ 2 * ‖a‖ :=
  (tensorRight Y).norm_compression_apply_le _ a

/-- The evaluation closure is bounded by the squared norm of the evaluation. -/
theorem norm_evaluationClosure_apply_le (a : End X) :
    ‖P.evaluationClosure a‖ ≤ ‖ε_ X Y‖ ^ 2 * ‖a‖ := by
  rw [← CStarCategory.norm_dagger (ε_ X Y)]
  exact (tensorLeft Y).norm_compression_apply_le _ a

omit [Linear ℂ C] [DaggerCategory C] [DaggerPreadditive C] [DaggerLinear ℂ C]
  [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C] [MonoidalLinear ℂ C] [DaggerMonoidalCategory C] in
/-- An arrow out of `X` vanishes if its transpose along the coevaluation does. -/
private theorem eq_zero_of_coevaluation_comp (_P : ExactPairing X Y) {W : C} (k : X ⟶ W)
    (hk : η_ X Y ≫ (tensorRight Y).map k = 0) : k = 0 :=
  leftHom_ext (Y := Y) (by simpa using hk)

omit [Linear ℂ C] [DaggerPreadditive C] [DaggerLinear ℂ C] [∀ X Y : C, Norm (X ⟶ Y)]
  [CStarCategory C] [MonoidalLinear ℂ C] in
/-- An arrow out of `X` vanishes if its transpose along the dagger of the evaluation does. -/
private theorem eq_zero_of_dagger_evaluation_comp (P : ExactPairing X Y) {W : C} (k : X ⟶ W)
    (hk : dagger (ε_ X Y) ≫ (tensorLeft Y).map k = 0) : k = 0 :=
  @rightDualHom_ext C _ _ Y X _ P.dagger _ _ (by simpa using hk)

/-- **Faithfulness of the coevaluation closure**: a positive endomorphism with zero closure is
zero. -/
theorem coevaluationClosure_eq_zero_iff {a : End X} (ha : 0 ≤ a) :
    P.coevaluationClosure a = 0 ↔ a = 0 :=
  Functor.compression_eq_zero_iff P.eq_zero_of_coevaluation_comp ha

/-- **Faithfulness of the evaluation closure**: a positive endomorphism with zero closure is
zero. -/
theorem evaluationClosure_eq_zero_iff {a : End X} (ha : 0 ≤ a) :
    P.evaluationClosure a = 0 ↔ a = 0 :=
  Functor.compression_eq_zero_iff P.eq_zero_of_dagger_evaluation_comp ha

/-- The coevaluation closure is strictly positive on nonzero positive endomorphisms. -/
theorem coevaluationClosure_pos {a : End X} (ha : 0 < a) : 0 < P.coevaluationClosure a :=
  Functor.compression_pos P.eq_zero_of_coevaluation_comp ha

/-- The evaluation closure is strictly positive on nonzero positive endomorphisms. -/
theorem evaluationClosure_pos {a : End X} (ha : 0 < a) : 0 < P.evaluationClosure a :=
  Functor.compression_pos P.eq_zero_of_dagger_evaluation_comp ha

/-- The coevaluation closure of the identity of a nonzero object is strictly positive. -/
theorem coevaluationClosure_one_pos (hX : ¬Limits.IsZero X) : 0 < P.coevaluationClosure 1 :=
  Functor.compression_one_pos P.eq_zero_of_coevaluation_comp hX

/-- The evaluation closure of the identity of a nonzero object is strictly positive. -/
theorem evaluationClosure_one_pos (hX : ¬Limits.IsZero X) : 0 < P.evaluationClosure 1 :=
  Functor.compression_one_pos P.eq_zero_of_dagger_evaluation_comp hX

/-- A pairing is standard exactly when its two closures agree. -/
theorem isStandard_iff_coevaluationClosure_eq :
    P.IsStandard ↔ P.coevaluationClosure = P.evaluationClosure := by
  rw [isStandard_iff]
  refine ⟨fun h => ?_, fun h f => ?_⟩
  · ext a
    simpa using h a.asHom
  · simpa using congrArg End.asHom (DFunLike.congr_fun h (End.of f))

end Closure

/-! ### Partial closures -/

section Partial

variable (P : ExactPairing X Y) (A : C)

/-- Closing the right tensor factor of an endomorphism of `A ⊗ X` with the coevaluation and its
dagger, as a positive linear map to the endomorphisms of `A`. -/
def partialCoevaluationClosure (_P : ExactPairing X Y) (A : C) : End (A ⊗ X) →ₚ[ℂ] End A :=
  (tensorRight Y).compression ((ρ_ A).inv ≫ A ◁ η_ X Y ≫ (α_ A X Y).inv)

/-- Closing the left tensor factor of an endomorphism of `X ⊗ A` with the evaluation and its
dagger, as a positive linear map to the endomorphisms of `A`. -/
def partialEvaluationClosure (_P : ExactPairing X Y) (A : C) : End (X ⊗ A) →ₚ[ℂ] End A :=
  (tensorLeft Y).compression ((λ_ A).inv ≫ dagger (ε_ X Y) ▷ A ≫ (α_ Y X A).hom)

/-- The defining formula of the partial coevaluation closure. -/
@[simp] theorem partialCoevaluationClosure_asHom (a : End (A ⊗ X)) :
    (P.partialCoevaluationClosure A a).asHom =
      (ρ_ A).inv ≫ A ◁ η_ X Y ≫ (α_ A X Y).inv ≫ a.asHom ▷ Y ≫ (α_ A X Y).hom ≫
        A ◁ dagger (η_ X Y) ≫ (ρ_ A).hom := by
  simp [partialCoevaluationClosure]

/-- The defining formula of the partial evaluation closure. -/
@[simp] theorem partialEvaluationClosure_asHom (a : End (X ⊗ A)) :
    (P.partialEvaluationClosure A a).asHom =
      (λ_ A).inv ≫ dagger (ε_ X Y) ▷ A ≫ (α_ Y X A).hom ≫ Y ◁ a.asHom ≫ (α_ Y X A).inv ≫
        ε_ X Y ▷ A ≫ (λ_ A).hom := by
  simp [partialEvaluationClosure]

/-- The partial coevaluation closure of `A ◁ a` is the coevaluation closure of `a` tensored with
the identity of `A`. -/
theorem partialCoevaluationClosure_whiskerLeft (a : End X) :
    P.partialCoevaluationClosure A (End.of (A ◁ a.asHom)) =
      End.of ((ρ_ A).inv ≫ A ◁ (P.coevaluationClosure a).asHom ≫ (ρ_ A).hom) := by
  ext; simp

/-- The partial evaluation closure of `a ▷ A` is the evaluation closure of `a` tensored with the
identity of `A`. -/
theorem partialEvaluationClosure_whiskerRight (a : End X) :
    P.partialEvaluationClosure A (End.of (a.asHom ▷ A)) =
      End.of ((λ_ A).inv ≫ (P.evaluationClosure a).asHom ▷ A ≫ (λ_ A).hom) := by
  ext; simp

/-- The partial coevaluation closure is a bimodule map over the endomorphisms of `A`. -/
theorem partialCoevaluationClosure_whiskerRight_mul_mul (b c : End A) (a : End (A ⊗ X)) :
    P.partialCoevaluationClosure A (End.of (b.asHom ▷ X) * a * End.of (c.asHom ▷ X)) =
      b * P.partialCoevaluationClosure A a * c := by
  ext
  simp only [partialCoevaluationClosure_asHom, End.mul_asHom, comp_whiskerRight, Category.assoc]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, rightUnitor_naturality,
    ← associator_inv_naturality_left_assoc, whisker_exchange_assoc,
    ← rightUnitor_inv_naturality_assoc]

/-- The partial evaluation closure is a bimodule map over the endomorphisms of `A`. -/
theorem partialEvaluationClosure_whiskerLeft_mul_mul (b c : End A) (a : End (X ⊗ A)) :
    P.partialEvaluationClosure A (End.of (X ◁ b.asHom) * a * End.of (X ◁ c.asHom)) =
      b * P.partialEvaluationClosure A a * c := by
  ext
  simp only [partialEvaluationClosure_asHom, End.mul_asHom, MonoidalCategory.whiskerLeft_comp,
    Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, leftUnitor_naturality,
    ← associator_naturality_right_assoc, ← whisker_exchange_assoc,
    ← leftUnitor_inv_naturality_assoc]

/-- The partial coevaluation closure is bounded by the squared norm of the coevaluation. -/
theorem norm_partialCoevaluationClosure_apply_le (a : End (A ⊗ X)) :
    ‖P.partialCoevaluationClosure A a‖ ≤ ‖η_ X Y‖ ^ 2 * ‖a‖ := by
  refine ((tensorRight Y).norm_compression_apply_le _ a).trans ?_
  have h : ‖(ρ_ A).inv ≫ A ◁ η_ X Y ≫ (α_ A X Y).inv‖ ≤ ‖η_ X Y‖ := by
    rw [(isUnitary_rightUnitor_inv A).norm_comp_left,
      (isUnitary_associator_inv A X Y).norm_comp_right]
    exact CStarCategory.norm_whiskerLeft_le A _
  have := CStarCategory.norm_nonneg ((ρ_ A).inv ≫ A ◁ η_ X Y ≫ (α_ A X Y).inv)
  gcongr

/-- The partial evaluation closure is bounded by the squared norm of the evaluation. -/
theorem norm_partialEvaluationClosure_apply_le (a : End (X ⊗ A)) :
    ‖P.partialEvaluationClosure A a‖ ≤ ‖ε_ X Y‖ ^ 2 * ‖a‖ := by
  refine ((tensorLeft Y).norm_compression_apply_le _ a).trans ?_
  have h : ‖(λ_ A).inv ≫ dagger (ε_ X Y) ▷ A ≫ (α_ Y X A).hom‖ ≤ ‖ε_ X Y‖ := by
    rw [(isUnitary_leftUnitor_inv A).norm_comp_left,
      (isUnitary_associator Y X A).norm_comp_right, ← CStarCategory.norm_dagger (ε_ X Y)]
    exact CStarCategory.norm_whiskerRight_le _ A
  have := CStarCategory.norm_nonneg ((λ_ A).inv ≫ dagger (ε_ X Y) ▷ A ≫ (α_ Y X A).hom)
  gcongr

variable {A}

omit [Linear ℂ C] [DaggerCategory C] [DaggerPreadditive C] [DaggerLinear ℂ C]
  [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C] [MonoidalLinear ℂ C] [DaggerMonoidalCategory C] in
/-- An arrow out of `A ⊗ X` vanishes if its transpose along the coevaluation does. -/
private theorem eq_zero_of_partial_coevaluation_comp (_P : ExactPairing X Y) {W : C}
    (k : A ⊗ X ⟶ W)
    (hk : ((ρ_ A).inv ≫ A ◁ η_ X Y ≫ (α_ A X Y).inv) ≫ (tensorRight Y).map k = 0) : k = 0 :=
  (tensorRightHomEquiv A X Y W).injective (by simpa [tensorRightHomEquiv] using hk)

omit [Linear ℂ C] [DaggerPreadditive C] [DaggerLinear ℂ C] [∀ X Y : C, Norm (X ⟶ Y)]
  [CStarCategory C] [MonoidalLinear ℂ C] in
/-- An arrow out of `X ⊗ A` vanishes if its transpose along the dagger of the evaluation does. -/
private theorem eq_zero_of_partial_dagger_evaluation_comp (P : ExactPairing X Y) {W : C}
    (k : X ⊗ A ⟶ W)
    (hk : ((λ_ A).inv ≫ dagger (ε_ X Y) ▷ A ≫ (α_ Y X A).hom) ≫ (tensorLeft Y).map k = 0) :
    k = 0 :=
  (@tensorLeftHomEquiv C _ _ A Y X W P.dagger).injective
    (by simpa [tensorLeftHomEquiv] using hk)

/-- **Faithfulness of the partial coevaluation closure**: a positive endomorphism of `A ⊗ X` with
zero partial closure is zero. -/
theorem partialCoevaluationClosure_eq_zero_iff {a : End (A ⊗ X)} (ha : 0 ≤ a) :
    P.partialCoevaluationClosure A a = 0 ↔ a = 0 :=
  Functor.compression_eq_zero_iff P.eq_zero_of_partial_coevaluation_comp ha

/-- **Faithfulness of the partial evaluation closure**: a positive endomorphism of `X ⊗ A` with
zero partial closure is zero. -/
theorem partialEvaluationClosure_eq_zero_iff {a : End (X ⊗ A)} (ha : 0 ≤ a) :
    P.partialEvaluationClosure A a = 0 ↔ a = 0 :=
  Functor.compression_eq_zero_iff P.eq_zero_of_partial_dagger_evaluation_comp ha

/-- The partial coevaluation closure is strictly positive on nonzero positive endomorphisms. -/
theorem partialCoevaluationClosure_pos {a : End (A ⊗ X)} (ha : 0 < a) :
    0 < P.partialCoevaluationClosure A a :=
  Functor.compression_pos P.eq_zero_of_partial_coevaluation_comp ha

/-- The partial evaluation closure is strictly positive on nonzero positive endomorphisms. -/
theorem partialEvaluationClosure_pos {a : End (X ⊗ A)} (ha : 0 < a) :
    0 < P.partialEvaluationClosure A a :=
  Functor.compression_pos P.eq_zero_of_partial_dagger_evaluation_comp ha

/-- The partial coevaluation closure of the identity of a nonzero object `A ⊗ X` is strictly
positive. -/
theorem partialCoevaluationClosure_one_pos (h : ¬Limits.IsZero (A ⊗ X)) :
    0 < P.partialCoevaluationClosure A 1 :=
  Functor.compression_one_pos P.eq_zero_of_partial_coevaluation_comp h

/-- The partial evaluation closure of the identity of a nonzero object `X ⊗ A` is strictly
positive. -/
theorem partialEvaluationClosure_one_pos (h : ¬Limits.IsZero (X ⊗ A)) :
    0 < P.partialEvaluationClosure A 1 :=
  Functor.compression_one_pos P.eq_zero_of_partial_dagger_evaluation_comp h

/-- The coevaluation closure for a tensor product of pairings closes the right factor first and then
the left one. -/
theorem coevaluationClosure_tensor {X₁ X₂ Y₁ Y₂ : C} (P : ExactPairing X₁ Y₁)
    (Q : ExactPairing X₂ Y₂) (a : End (X₁ ⊗ X₂)) :
    (ExactPairing.tensor : ExactPairing (X₁ ⊗ X₂) (Y₂ ⊗ Y₁)).coevaluationClosure a =
      P.coevaluationClosure (Q.partialCoevaluationClosure X₁ a) := by
  ext
  simp only [coevaluationClosure_asHom, partialCoevaluationClosure_asHom,
    tensor_coevaluation_eq_comp, dagger_comp, dagger_whiskerLeft, dagger_whiskerRight,
    dagger_associator_hom, dagger_associator_inv, dagger_rightUnitor_inv, Category.assoc]
  monoidal

/-- The evaluation closure for a tensor product of pairings closes the left factor first and then
the right one. -/
theorem evaluationClosure_tensor {X₁ X₂ Y₁ Y₂ : C} (P : ExactPairing X₁ Y₁)
    (Q : ExactPairing X₂ Y₂) (a : End (X₁ ⊗ X₂)) :
    (ExactPairing.tensor : ExactPairing (X₁ ⊗ X₂) (Y₂ ⊗ Y₁)).evaluationClosure a =
      Q.evaluationClosure (P.partialEvaluationClosure X₂ a) := by
  ext
  simp only [evaluationClosure_asHom, partialEvaluationClosure_asHom,
    tensor_evaluation_eq_comp, dagger_comp, dagger_whiskerLeft, dagger_whiskerRight,
    dagger_associator_hom, dagger_associator_inv, dagger_leftUnitor_hom, Category.assoc]
  monoidal

end Partial

/-! ### Scalar-valued closures -/

section Functional

variable (P : ExactPairing X Y) (hC : Function.Bijective (algebraMap ℂ (End (𝟙_ C))))

/-- Over a scalar unit, the coevaluation closure as a positive functional on `End X`. -/
def coevaluationFunctional : End X →ₚ[ℂ] ℂ :=
  (CStarAlgebra.scalarPart hC).comp P.coevaluationClosure

/-- Over a scalar unit, the evaluation closure as a positive functional on `End X`. -/
def evaluationFunctional : End X →ₚ[ℂ] ℂ :=
  (CStarAlgebra.scalarPart hC).comp P.evaluationClosure

/-- The coevaluation functional is the scalar part of the coevaluation closure. -/
theorem coevaluationFunctional_apply (a : End X) :
    P.coevaluationFunctional hC a = CStarAlgebra.scalarPart hC (P.coevaluationClosure a) := (rfl)

/-- The evaluation functional is the scalar part of the evaluation closure. -/
theorem evaluationFunctional_apply (a : End X) :
    P.evaluationFunctional hC a = CStarAlgebra.scalarPart hC (P.evaluationClosure a) := (rfl)

/-- The coevaluation functional takes the value `‖η‖ ^ 2` at the identity. -/
@[simp] theorem coevaluationFunctional_one :
    P.coevaluationFunctional hC 1 = (‖η_ X Y‖ : ℂ) ^ 2 := by
  rw [coevaluationFunctional_apply, CStarAlgebra.scalarPart_of_nonneg hC (map_nonneg _ zero_le_one),
    P.norm_coevaluationClosure_one, Complex.ofReal_pow]

/-- The evaluation functional takes the value `‖ε‖ ^ 2` at the identity. -/
@[simp] theorem evaluationFunctional_one :
    P.evaluationFunctional hC 1 = (‖ε_ X Y‖ : ℂ) ^ 2 := by
  rw [evaluationFunctional_apply, CStarAlgebra.scalarPart_of_nonneg hC (map_nonneg _ zero_le_one),
    P.norm_evaluationClosure_one, Complex.ofReal_pow]

/-- The coevaluation functional is bounded by the squared norm of the coevaluation. -/
theorem norm_coevaluationFunctional_apply_le (a : End X) :
    ‖P.coevaluationFunctional hC a‖ ≤ ‖η_ X Y‖ ^ 2 * ‖a‖ := by
  rw [coevaluationFunctional_apply, CStarAlgebra.norm_scalarPart]
  exact P.norm_coevaluationClosure_apply_le a

/-- The evaluation functional is bounded by the squared norm of the evaluation. -/
theorem norm_evaluationFunctional_apply_le (a : End X) :
    ‖P.evaluationFunctional hC a‖ ≤ ‖ε_ X Y‖ ^ 2 * ‖a‖ := by
  rw [evaluationFunctional_apply, CStarAlgebra.norm_scalarPart]
  exact P.norm_evaluationClosure_apply_le a

/-- The coevaluation functional is faithful. -/
theorem coevaluationFunctional_eq_zero_iff {a : End X} (ha : 0 ≤ a) :
    P.coevaluationFunctional hC a = 0 ↔ a = 0 := by
  rw [coevaluationFunctional_apply, CStarAlgebra.scalarPart_eq_zero_iff,
    P.coevaluationClosure_eq_zero_iff ha]

/-- The evaluation functional is faithful. -/
theorem evaluationFunctional_eq_zero_iff {a : End X} (ha : 0 ≤ a) :
    P.evaluationFunctional hC a = 0 ↔ a = 0 := by
  rw [evaluationFunctional_apply, CStarAlgebra.scalarPart_eq_zero_iff,
    P.evaluationClosure_eq_zero_iff ha]

/-- The coevaluation functional is strictly positive on nonzero positive endomorphisms. -/
theorem coevaluationFunctional_pos {a : End X} (ha : 0 < a) : 0 < P.coevaluationFunctional hC a :=
  (CStarAlgebra.scalarPart_pos_iff hC).2 (P.coevaluationClosure_pos ha)

/-- The evaluation functional is strictly positive on nonzero positive endomorphisms. -/
theorem evaluationFunctional_pos {a : End X} (ha : 0 < a) : 0 < P.evaluationFunctional hC a :=
  (CStarAlgebra.scalarPart_pos_iff hC).2 (P.evaluationClosure_pos ha)

/-- The coevaluation functional is strictly positive at the identity of a nonzero object. -/
theorem coevaluationFunctional_one_pos (hX : ¬Limits.IsZero X) :
    0 < P.coevaluationFunctional hC 1 :=
  (CStarAlgebra.scalarPart_pos_iff hC).2 (P.coevaluationClosure_one_pos hX)

/-- The evaluation functional is strictly positive at the identity of a nonzero object. -/
theorem evaluationFunctional_one_pos (hX : ¬Limits.IsZero X) :
    0 < P.evaluationFunctional hC 1 :=
  (CStarAlgebra.scalarPart_pos_iff hC).2 (P.evaluationClosure_one_pos hX)

/-- Over a scalar unit, a pairing is standard exactly when its two functionals agree. -/
theorem isStandard_iff_coevaluationFunctional_eq :
    P.IsStandard ↔ P.coevaluationFunctional hC = P.evaluationFunctional hC := by
  rw [isStandard_iff_coevaluationClosure_eq]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [coevaluationFunctional, h, evaluationFunctional]
  · ext1 a
    exact CStarAlgebra.scalarPart_injective hC (DFunLike.congr_fun h a)

/-- Over a scalar unit, the partial coevaluation closure of `a ⊗ₘ b` is `a` scaled by the
coevaluation functional of `b`. -/
theorem partialCoevaluationClosure_tensorHom {A : C} (a : End A) (b : End X) :
    P.partialCoevaluationClosure A (End.of (a.asHom ⊗ₘ b.asHom)) =
      P.coevaluationFunctional hC b • a := by
  have hb := congrArg End.asHom (CStarAlgebra.algebraMap_scalarPart hC (P.coevaluationClosure b))
  have hab : End.of (a.asHom ⊗ₘ b.asHom) =
      End.of ((1 : End A).asHom ▷ X) * End.of (A ◁ b.asHom) * End.of (a.asHom ▷ X) := by
    ext; simp [tensorHom_def]
  rw [hab, partialCoevaluationClosure_whiskerRight_mul_mul,
    partialCoevaluationClosure_whiskerLeft, ← hb, coevaluationFunctional_apply]
  ext; simp [Algebra.algebraMap_eq_smul_one]

/-- Over a scalar unit, the partial evaluation closure of `b ⊗ₘ a` is `a` scaled by the evaluation
functional of `b`. -/
theorem partialEvaluationClosure_tensorHom {A : C} (b : End X) (a : End A) :
    P.partialEvaluationClosure A (End.of (b.asHom ⊗ₘ a.asHom)) =
      P.evaluationFunctional hC b • a := by
  have hb := congrArg End.asHom (CStarAlgebra.algebraMap_scalarPart hC (P.evaluationClosure b))
  have hab : End.of (b.asHom ⊗ₘ a.asHom) =
      End.of (X ◁ a.asHom) * End.of (b.asHom ▷ A) * End.of (X ◁ (1 : End A).asHom) := by
    ext; simp [tensorHom_def]
  rw [hab, partialEvaluationClosure_whiskerLeft_mul_mul,
    partialEvaluationClosure_whiskerRight, ← hb, evaluationFunctional_apply]
  ext; simp [Algebra.algebraMap_eq_smul_one]

/-- The coevaluation functional for a tensor product of pairings is multiplicative. -/
@[simp] theorem coevaluationFunctional_tensor_tensorHom {X₁ X₂ Y₁ Y₂ : C} (P : ExactPairing X₁ Y₁)
    (Q : ExactPairing X₂ Y₂) (a : End X₁) (b : End X₂) :
    (ExactPairing.tensor : ExactPairing (X₁ ⊗ X₂) (Y₂ ⊗ Y₁)).coevaluationFunctional hC
      (End.of (a.asHom ⊗ₘ b.asHom)) =
      P.coevaluationFunctional hC a * Q.coevaluationFunctional hC b := by
  rw [coevaluationFunctional_apply, coevaluationClosure_tensor,
    Q.partialCoevaluationClosure_tensorHom hC, ← coevaluationFunctional_apply, map_smul,
    smul_eq_mul, mul_comm]

/-- The evaluation functional for a tensor product of pairings is multiplicative. -/
@[simp] theorem evaluationFunctional_tensor_tensorHom {X₁ X₂ Y₁ Y₂ : C} (P : ExactPairing X₁ Y₁)
    (Q : ExactPairing X₂ Y₂) (a : End X₁) (b : End X₂) :
    (ExactPairing.tensor : ExactPairing (X₁ ⊗ X₂) (Y₂ ⊗ Y₁)).evaluationFunctional hC
      (End.of (a.asHom ⊗ₘ b.asHom)) =
      P.evaluationFunctional hC a * Q.evaluationFunctional hC b := by
  rw [evaluationFunctional_apply, evaluationClosure_tensor,
    P.partialEvaluationClosure_tensorHom hC, ← evaluationFunctional_apply, map_smul, smul_eq_mul]

end Functional

end CategoryTheory.ExactPairing
