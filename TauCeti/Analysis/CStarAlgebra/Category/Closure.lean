/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
public import TauCeti.Analysis.CStarAlgebra.Category.Monoidal
public import TauCeti.CategoryTheory.Dagger.Standard
import TauCeti.Analysis.CStarAlgebra.Category.Order
import TauCeti.CategoryTheory.Linear.Endomorphism

/-!
# Positive closures of endomorphisms in C*-tensor categories

Let `X` and `Y` be paired by an exact pairing in a C*-tensor category. Closing an endomorphism
of `X` with the coevaluation and its dagger, or with the evaluation and its dagger, gives an
endomorphism of the tensor unit; closing only the tensor factor `X` of an endomorphism of `A ⊗ X`
or of `X ⊗ A` gives an endomorphism of `A`. These four maps are positive linear maps between
endomorphism C*-algebras, bounded by the squared norm of the cup, and they are faithful: a
positive endomorphism with zero closure is zero. No condition on the tensor unit is needed.

All four have the form `a ↦ g ≫ F.map a ≫ dagger g` for a linear dagger functor `F` (tensoring
with an object) and an arrow `g : A ⟶ F.obj Z`. We construct this positive map once, as
`CategoryTheory.Functor.compression`. It is faithful as soon as `g ≫ F.map k = 0` forces `k = 0`,
which for the four closures is the bijectivity of transposition along the pairing.

For a standard pairing, where the two closures valued in the endomorphisms of the unit agree, the
closure is tracial. This also holds for an arbitrary tensor unit. The argument is as follows.
Transposing the dagger of an endomorphism `b` and taking the dagger again gives the transpose of
an endomorphism `t`, and sliding along the cups shows that the coevaluation closure takes equal
values on `a ≫ b` and `t ≫ a`, and the evaluation closure on `b ≫ a` and `a ≫ t`. If the two
closures agree, put `c = t - b`; then the closures of `c ≫ dagger c` and `dagger c ≫ c` are
negatives of each other. Both are positive, so they vanish, and `t = b` by faithfulness.

When the unit is nonzero and its endomorphisms are the scalars, composing with `End.scalarPart`
makes the closures complex-valued: they are faithful positive functionals on `End X` whose values
at the identity are the squared norms of the cups, and they are tracial for a standard pairing.

## Main declarations

* `CategoryTheory.Functor.compression`: the positive map `a ↦ g ≫ F.map a ≫ dagger g`;
* `CategoryTheory.ExactPairing.coevaluationClosure`,
  `CategoryTheory.ExactPairing.evaluationClosure`: the closures `End X → End (𝟙_ C)`;
* `CategoryTheory.ExactPairing.partialCoevaluationClosure`,
  `CategoryTheory.ExactPairing.partialEvaluationClosure`: the partial closures
  `End (A ⊗ X) → End A` and `End (X ⊗ A) → End A`;
* `CategoryTheory.ExactPairing.IsStandard.coevaluationClosure_mul_comm`: the closure of a
  standard pairing is tracial;
* `CategoryTheory.End.scalarPart`: the identification of the scalar endomorphisms of an object
  with `ℂ`, as a positive functional;
* `CategoryTheory.ExactPairing.coevaluationFunctional`,
  `CategoryTheory.ExactPairing.evaluationFunctional`: the scalar-valued closures.

## References

* R. Longo and J. E. Roberts, *A theory of dimension*, K-Theory 11 (1997), 103–159.
* S. Neshveyev and L. Tuset, *Compact Quantum Groups and Their Representation Categories*,
  Cours Spécialisés 20, Société Mathématique de France (2013).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open scoped ComplexOrder

universe v v' u u'

/-! ### Compression along a dagger functor -/

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Preadditive C] [CategoryTheory.Linear ℂ C]
  [DaggerCategory C] [DaggerPreadditive C] [DaggerLinear ℂ C]
  [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
variable {D : Type u'} [Category.{v'} D] [Preadditive D] [CategoryTheory.Linear ℂ D]
  [DaggerCategory D] [DaggerPreadditive D] [DaggerLinear ℂ D]
  [∀ X Y : D, Norm (X ⟶ Y)] [CStarCategory D]
variable (F : C ⥤ D) [F.Additive] [F.Linear ℂ] [F.PreservesDagger] {Z : C} {A : D}

/-- For a linear dagger functor `F` between C*-categories and an arrow `g : A ⟶ F.obj Z`, the
positive linear map `End Z → End A` sending `a` to `g ≫ F.map a ≫ dagger g`. -/
def compression (g : A ⟶ F.obj Z) : End Z →ₚ[ℂ] End A :=
  .mk₀
    { toFun a := End.of (g ≫ F.map a.asHom ≫ dagger g)
      map_add' a b := by ext; simp
      map_smul' c a := by ext; simp }
    fun a ha => by
      obtain ⟨W, f, rfl⟩ := End.nonneg_iff.1 ha
      simpa using End.self_comp_dagger_nonneg (g ≫ F.map f)

variable (g : A ⟶ F.obj Z)

/-- The defining formula of the compression. -/
@[simp] theorem compression_asHom (a : End Z) :
    (F.compression g a).asHom = g ≫ F.map a.asHom ≫ dagger g := (rfl)

/-- The compression of the identity is `g ≫ dagger g`. -/
theorem compression_one : F.compression g 1 = End.of (g ≫ dagger g) := by
  ext; simp

/-- The compression of the identity has norm `‖g‖ ^ 2`. -/
theorem norm_compression_one : ‖F.compression g 1‖ = ‖g‖ ^ 2 := by
  rw [compression_one, End.norm_of, CStarCategory.norm_self_comp_dagger]

/-- The compression along `g` is bounded by `‖g‖ ^ 2`. -/
theorem norm_compression_apply_le (a : End Z) : ‖F.compression g a‖ ≤ ‖g‖ ^ 2 * ‖a‖ := by
  rw [End.norm_def, End.norm_def, compression_asHom]
  calc ‖g ≫ F.map a.asHom ≫ dagger g‖ ≤ ‖g‖ * (‖F.map a.asHom‖ * ‖dagger g‖) :=
        (CStarCategory.norm_comp_le _ _).trans <|
          mul_le_mul_of_nonneg_left (CStarCategory.norm_comp_le _ _) (CStarCategory.norm_nonneg _)
    _ ≤ ‖g‖ * (‖a.asHom‖ * ‖g‖) := by
        rw [CStarCategory.norm_dagger]
        have := CStarCategory.norm_nonneg g
        gcongr
        exact F.norm_map_le _
    _ = ‖g‖ ^ 2 * ‖a.asHom‖ := by ring

variable {F g}

/-- The compression along `g` is faithful on positive endomorphisms when `g ≫ F.map k = 0` only
for `k = 0`. -/
theorem compression_eq_zero_iff
    (hg : ∀ {W : C} (k : Z ⟶ W), g ≫ F.map k = 0 → k = 0) {a : End Z} (ha : 0 ≤ a) :
    F.compression g a = 0 ↔ a = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, map_zero]⟩
  obtain ⟨W, f, rfl⟩ := End.nonneg_iff.1 ha
  have h0 : (g ≫ F.map f) ≫ dagger (g ≫ F.map f) = 0 := by
    simpa using congrArg End.asHom h
  rw [hg f (CStarCategory.self_comp_dagger_eq_zero.1 h0)]
  ext; simp

end CategoryTheory.Functor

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
    (P.coevaluationClosure a).asHom = η_ X Y ≫ a.asHom ▷ Y ≫ dagger (η_ X Y) := (rfl)

/-- The defining formula of the evaluation closure. -/
@[simp] theorem evaluationClosure_asHom (a : End X) :
    (P.evaluationClosure a).asHom = dagger (ε_ X Y) ≫ Y ◁ a.asHom ≫ ε_ X Y := by
  simp [evaluationClosure]

/-- The coevaluation closure of the identity has norm `‖η‖ ^ 2`. -/
theorem norm_coevaluationClosure_one : ‖P.coevaluationClosure 1‖ = ‖η_ X Y‖ ^ 2 :=
  (tensorRight Y).norm_compression_one _

/-- The evaluation closure of the identity has norm `‖ε‖ ^ 2`. -/
theorem norm_evaluationClosure_one : ‖P.evaluationClosure 1‖ = ‖ε_ X Y‖ ^ 2 := by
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

/-- **Faithfulness of the coevaluation closure**: a positive endomorphism with zero closure is
zero. -/
theorem coevaluationClosure_eq_zero_iff {a : End X} (ha : 0 ≤ a) :
    P.coevaluationClosure a = 0 ↔ a = 0 :=
  Functor.compression_eq_zero_iff
    (fun k hk => leftHom_ext (Y := Y) (by simpa using hk)) ha

/-- **Faithfulness of the evaluation closure**: a positive endomorphism with zero closure is
zero. -/
theorem evaluationClosure_eq_zero_iff {a : End X} (ha : 0 ≤ a) :
    P.evaluationClosure a = 0 ↔ a = 0 :=
  Functor.compression_eq_zero_iff
    (fun k hk => @rightDualHom_ext C _ _ Y X _ P.dagger _ _ (by simpa using hk)) ha

/-- The coevaluation closure is strictly positive on nonzero positive endomorphisms. -/
theorem coevaluationClosure_pos {a : End X} (ha : 0 < a) : 0 < P.coevaluationClosure a :=
  (map_nonneg _ ha.le).lt_of_ne' (mt (P.coevaluationClosure_eq_zero_iff ha.le).1 ha.ne')

/-- The evaluation closure is strictly positive on nonzero positive endomorphisms. -/
theorem evaluationClosure_pos {a : End X} (ha : 0 < a) : 0 < P.evaluationClosure a :=
  (map_nonneg _ ha.le).lt_of_ne' (mt (P.evaluationClosure_eq_zero_iff ha.le).1 ha.ne')

/-- The coevaluation closure of the identity of a nonzero object is strictly positive. -/
theorem coevaluationClosure_one_pos (hX : ¬Limits.IsZero X) : 0 < P.coevaluationClosure 1 :=
  P.coevaluationClosure_pos <| zero_le_one.lt_of_ne' fun h =>
    hX <| (Limits.IsZero.iff_id_eq_zero X).2 <| congrArg End.asHom h

/-- The evaluation closure of the identity of a nonzero object is strictly positive. -/
theorem evaluationClosure_one_pos (hX : ¬Limits.IsZero X) : 0 < P.evaluationClosure 1 :=
  P.evaluationClosure_pos <| zero_le_one.lt_of_ne' fun h =>
    hX <| (Limits.IsZero.iff_id_eq_zero X).2 <| congrArg End.asHom h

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

/-- **Faithfulness of the partial coevaluation closure**: a positive endomorphism of `A ⊗ X` with
zero partial closure is zero. -/
theorem partialCoevaluationClosure_eq_zero_iff {a : End (A ⊗ X)} (ha : 0 ≤ a) :
    P.partialCoevaluationClosure A a = 0 ↔ a = 0 :=
  Functor.compression_eq_zero_iff
    (fun {W} k hk => (tensorRightHomEquiv A X Y W).injective <| by
      simpa [tensorRightHomEquiv] using hk) ha

/-- **Faithfulness of the partial evaluation closure**: a positive endomorphism of `X ⊗ A` with
zero partial closure is zero. -/
theorem partialEvaluationClosure_eq_zero_iff {a : End (X ⊗ A)} (ha : 0 ≤ a) :
    P.partialEvaluationClosure A a = 0 ↔ a = 0 :=
  Functor.compression_eq_zero_iff
    (fun {W} k hk => (@tensorLeftHomEquiv C _ _ A Y X W P.dagger).injective <| by
      simpa [tensorLeftHomEquiv] using hk) ha

end Partial

/-! ### Traciality for standard pairings -/

section Tracial

omit [Preadditive C] [Linear ℂ C] [DaggerPreadditive C] [DaggerLinear ℂ C]
  [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- Sliding an endomorphism `b` of `X` around the two closures. The endomorphism `t` is the one
whose transpose is the dagger of the transpose of `dagger b`. -/
private theorem exists_slide (P : ExactPairing X Y) (b : X ⟶ X) :
    ∃ t : X ⟶ X,
      (∀ a : X ⟶ X, η_ X Y ≫ (a ≫ b) ▷ Y ≫ dagger (η_ X Y) =
        η_ X Y ≫ (t ≫ a) ▷ Y ≫ dagger (η_ X Y)) ∧
      ∀ a : X ⟶ X, dagger (ε_ X Y) ≫ Y ◁ (b ≫ a) ≫ ε_ X Y =
        dagger (ε_ X Y) ≫ Y ◁ (a ≫ t) ≫ ε_ X Y := by
  let m : Y ⟶ Y := dagger (rightMate P P (dagger b))
  have hm : rightMate P P (leftMate P P m) = m := rightMate_leftMate P P m
  have h₁ : η_ X Y ≫ X ◁ m = η_ X Y ≫ leftMate P P m ▷ Y := by
    rw [← coevaluation_comp_rightMate P P, hm]
  have h₂ : Y ◁ leftMate P P m ≫ ε_ X Y = m ▷ X ≫ ε_ X Y := by
    rw [← rightMate_comp_evaluation P P, hm]
  have h₃ : b ▷ Y ≫ dagger (η_ X Y) = X ◁ m ≫ dagger (η_ X Y) := by
    simpa [m] using (congrArg dagger (coevaluation_comp_rightMate P P (dagger b))).symm
  have h₄ : dagger (ε_ X Y) ≫ Y ◁ b = dagger (ε_ X Y) ≫ m ▷ X := by
    simpa [m] using (congrArg dagger (rightMate_comp_evaluation P P (dagger b))).symm
  refine ⟨leftMate P P m, fun a => ?_, fun a => ?_⟩
  · rw [comp_whiskerRight, Category.assoc, h₃, ← whisker_exchange_assoc, reassoc_of% h₁,
      comp_whiskerRight, Category.assoc]
  · rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, reassoc_of% h₄,
      ← whisker_exchange_assoc, ← h₂, MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- **The closure of a standard pairing is tracial.** The tensor unit is arbitrary, and the trace
takes values in its endomorphisms. -/
theorem IsStandard.coevaluationClosure_mul_comm {P : ExactPairing X Y} (hP : P.IsStandard)
    (a b : End X) : P.coevaluationClosure (a * b) = P.coevaluationClosure (b * a) := by
  obtain ⟨t, h₁, h₂⟩ := exists_slide P a.asHom
  have hφ (c : End X) : P.coevaluationClosure (a * c) = P.coevaluationClosure (c * End.of t) := by
    ext; simpa using h₁ c.asHom
  have hψ (c : End X) : P.coevaluationClosure (c * a) = P.coevaluationClosure (End.of t * c) := by
    rw [P.isStandard_iff_coevaluationClosure_eq.1 hP]
    ext; simpa using h₂ c.asHom
  -- The closures of `star d * d` and `d * star d` are negatives of each other.
  let d : End X := End.of t - a
  have hd : P.coevaluationClosure (star d * d) = -P.coevaluationClosure (d * star d) := by
    have e₁ := hφ (star d)
    have e₂ := hψ (star d)
    simp only [d, mul_sub, sub_mul, map_sub] at e₁ e₂ ⊢
    rw [← e₁, ← e₂]
    abel
  have h0 : P.coevaluationClosure (star d * d) = 0 :=
    le_antisymm (hd.trans_le (neg_nonpos.2 (map_nonneg _ (mul_star_self_nonneg d))))
      (map_nonneg _ (star_mul_self_nonneg d))
  have hta : End.of t = a := sub_eq_zero.1 <| star_mul_self_eq_zero.1 <|
    (P.coevaluationClosure_eq_zero_iff (star_mul_self_nonneg d)).1 h0
  rw [hφ b, hta]

/-- The evaluation closure of a standard pairing is tracial. -/
theorem IsStandard.evaluationClosure_mul_comm {P : ExactPairing X Y} (hP : P.IsStandard)
    (a b : End X) : P.evaluationClosure (a * b) = P.evaluationClosure (b * a) := by
  rw [← P.isStandard_iff_coevaluationClosure_eq.1 hP]
  exact hP.coevaluationClosure_mul_comm a b

end Tracial

end CategoryTheory.ExactPairing

/-! ### Scalar-valued closures -/

namespace CategoryTheory.End

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [DaggerCategory C] [DaggerPreadditive C] [DaggerLinear ℂ C]
  [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C] {Z : C}

/-- If the endomorphisms of `Z` are exactly the scalars, the positive functional on `End Z`
sending `c • 𝟙 Z` to `c`. -/
def scalarPart (hZ : Function.Bijective (algebraMap ℂ (End Z))) : End Z →ₚ[ℂ] ℂ :=
  .ofClass (StarAlgEquiv.ofBijective (StarAlgHom.ofId ℂ (End Z)) hZ).symm

variable (hZ : Function.Bijective (algebraMap ℂ (End Z)))

/-- An endomorphism is its scalar part times the identity. -/
@[simp] theorem algebraMap_scalarPart (a : End Z) : algebraMap ℂ (End Z) (scalarPart hZ a) = a :=
  (StarAlgEquiv.ofBijective (StarAlgHom.ofId ℂ (End Z)) hZ).apply_symm_apply a

/-- The scalar part of a scalar is that scalar. -/
@[simp] theorem scalarPart_algebraMap (c : ℂ) : scalarPart hZ (algebraMap ℂ (End Z) c) = c :=
  hZ.1 (algebraMap_scalarPart hZ _)

/-- The scalar part vanishes only at zero. -/
@[simp] theorem scalarPart_eq_zero_iff {a : End Z} : scalarPart hZ a = 0 ↔ a = 0 := by
  rw [← hZ.1.eq_iff, algebraMap_scalarPart, map_zero]

/-- Taking the scalar part preserves norms. -/
@[simp] theorem norm_scalarPart (a : End Z) : ‖scalarPart hZ a‖ = ‖a‖ := by
  have := hZ.1.nontrivial
  conv_rhs => rw [← algebraMap_scalarPart hZ a, norm_algebraMap']

/-- The scalar part of a positive endomorphism is its norm. -/
theorem scalarPart_of_nonneg {a : End Z} (ha : 0 ≤ a) : scalarPart hZ a = (‖a‖ : ℂ) := by
  rw [← norm_scalarPart hZ a]
  exact (RCLike.norm_of_nonneg' (map_nonneg _ ha)).symm

end CategoryTheory.End

namespace CategoryTheory.ExactPairing

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [DaggerCategory C] [DaggerPreadditive C] [DaggerLinear ℂ C]
  [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [DaggerMonoidalCategory C] {X Y : C}
  (P : ExactPairing X Y) (hC : Function.Bijective (algebraMap ℂ (End (𝟙_ C))))

/-- Over a scalar unit, the coevaluation closure as a positive functional on `End X`. -/
def coevaluationFunctional : End X →ₚ[ℂ] ℂ := (End.scalarPart hC).comp P.coevaluationClosure

/-- Over a scalar unit, the evaluation closure as a positive functional on `End X`. -/
def evaluationFunctional : End X →ₚ[ℂ] ℂ := (End.scalarPart hC).comp P.evaluationClosure

/-- The coevaluation functional is the scalar part of the coevaluation closure. -/
theorem coevaluationFunctional_apply (a : End X) :
    P.coevaluationFunctional hC a = End.scalarPart hC (P.coevaluationClosure a) := (rfl)

/-- The evaluation functional is the scalar part of the evaluation closure. -/
theorem evaluationFunctional_apply (a : End X) :
    P.evaluationFunctional hC a = End.scalarPart hC (P.evaluationClosure a) := (rfl)

/-- The coevaluation functional takes the value `‖η‖ ^ 2` at the identity. -/
theorem coevaluationFunctional_one : P.coevaluationFunctional hC 1 = (‖η_ X Y‖ : ℂ) ^ 2 := by
  rw [coevaluationFunctional_apply, End.scalarPart_of_nonneg hC (map_nonneg _ zero_le_one),
    P.norm_coevaluationClosure_one, Complex.ofReal_pow]

/-- The evaluation functional takes the value `‖ε‖ ^ 2` at the identity. -/
theorem evaluationFunctional_one : P.evaluationFunctional hC 1 = (‖ε_ X Y‖ : ℂ) ^ 2 := by
  rw [evaluationFunctional_apply, End.scalarPart_of_nonneg hC (map_nonneg _ zero_le_one),
    P.norm_evaluationClosure_one, Complex.ofReal_pow]

/-- The coevaluation functional is bounded by the squared norm of the coevaluation. -/
theorem norm_coevaluationFunctional_apply_le (a : End X) :
    ‖P.coevaluationFunctional hC a‖ ≤ ‖η_ X Y‖ ^ 2 * ‖a‖ := by
  rw [coevaluationFunctional_apply, End.norm_scalarPart]
  exact P.norm_coevaluationClosure_apply_le a

/-- The evaluation functional is bounded by the squared norm of the evaluation. -/
theorem norm_evaluationFunctional_apply_le (a : End X) :
    ‖P.evaluationFunctional hC a‖ ≤ ‖ε_ X Y‖ ^ 2 * ‖a‖ := by
  rw [evaluationFunctional_apply, End.norm_scalarPart]
  exact P.norm_evaluationClosure_apply_le a

/-- The coevaluation functional is faithful. -/
theorem coevaluationFunctional_eq_zero_iff {a : End X} (ha : 0 ≤ a) :
    P.coevaluationFunctional hC a = 0 ↔ a = 0 := by
  rw [coevaluationFunctional_apply, End.scalarPart_eq_zero_iff,
    P.coevaluationClosure_eq_zero_iff ha]

/-- The evaluation functional is faithful. -/
theorem evaluationFunctional_eq_zero_iff {a : End X} (ha : 0 ≤ a) :
    P.evaluationFunctional hC a = 0 ↔ a = 0 := by
  rw [evaluationFunctional_apply, End.scalarPart_eq_zero_iff,
    P.evaluationClosure_eq_zero_iff ha]

variable {P}

/-- The two functionals of a standard pairing agree. -/
theorem IsStandard.coevaluationFunctional_eq (hP : P.IsStandard) :
    P.coevaluationFunctional hC = P.evaluationFunctional hC := by
  rw [coevaluationFunctional, P.isStandard_iff_coevaluationClosure_eq.1 hP, evaluationFunctional]

/-- Over a scalar unit, the functional of a standard pairing is a trace on `End X`. -/
theorem IsStandard.coevaluationFunctional_mul_comm (hP : P.IsStandard) (a b : End X) :
    P.coevaluationFunctional hC (a * b) = P.coevaluationFunctional hC (b * a) := by
  rw [coevaluationFunctional_apply, hP.coevaluationClosure_mul_comm, coevaluationFunctional_apply]

end CategoryTheory.ExactPairing
