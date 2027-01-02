/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Linear
public import TauCeti.Analysis.CStarAlgebra.Category.Functor
public import TauCeti.CategoryTheory.Dagger.Monoidal.Basic
public import TauCeti.CategoryTheory.Monoidal.Rigid.Basic
import TauCeti.CategoryTheory.Monoidal.Rigid.Mate

/-!
# Norms of tensor products in C*-tensor categories

Let `C` be a C*-category with a bilinear dagger monoidal structure, that is a C*-tensor
category. Whiskering by an object is a complex linear dagger functor, so it is automatically
contractive, and tensor products of arrows satisfy the cross-norm bound
`‖f ⊗ g‖ ≤ ‖f‖ ‖g‖`. Tensor products of positive endomorphisms are positive.

Suppose every endomorphism of the unit is a scalar, as when the unit is simple. Then whiskering
by `X` is faithful as soon as some morphism `W ⊗ X ⟶ 𝟙_ C` (respectively `X ⊗ W ⟶ 𝟙_ C`) is
nonzero: closing up `(W ⊗ X) ◁ f` with such a cap and its adjoint gives `𝟙_ C ◁ f` multiplied by
a nonzero scalar, by positivity of the C*-category. In particular whiskering by a nonzero object
with a right dual is faithful, hence isometric: tensoring an identity of such an object onto a
morphism keeps its norm. Without a scalar unit this fails: in a multitensor category whose unit
has two simple summands, whiskering by one summand kills the identity of the other.

The zigzag equation of an exact pairing gives `‖𝟙 X‖ ≤ ‖η_ X Y‖ ‖ε_ X Y‖`, so the product of the
norms of the coevaluation and evaluation of a nonzero object is at least `1`. A solution `(R, S)`
of the conjugate equations is such a pairing with evaluation `dagger R`, so this is the lower
bound `1` on the products `‖R‖ ‖S‖` whose infimum is the intrinsic dimension of Longo and
Roberts.

## Main declarations

* `TauCeti.CStarCategory.norm_whiskerLeft_le`, `TauCeti.CStarCategory.norm_whiskerRight_le`,
  `TauCeti.CStarCategory.norm_tensorHom_le`: the tensor norm bounds;
* `CategoryTheory.End.tensorHom_nonneg`: tensor products of positive endomorphisms are positive;
* `CategoryTheory.End.sqrt_tensorHom`: their square roots are the tensor products of square roots;
* `TauCeti.CStarCategory.faithful_tensorLeft_of_ne_zero`,
  `TauCeti.CStarCategory.faithful_tensorRight_of_ne_zero`: faithfulness of whiskering by an
  object admitting a nonzero cap, over a scalar unit, and
  `TauCeti.CStarCategory.faithful_tensorLeft`, `TauCeti.CStarCategory.faithful_tensorRight` for a
  nonzero object with a right dual;
* `TauCeti.CStarCategory.norm_whiskerLeft`, `TauCeti.CStarCategory.norm_whiskerRight`:
  whiskering by a nonzero object with a dual is isometric over a scalar unit;
* `TauCeti.CStarCategory.norm_comp_le_norm_coevaluation_comp_mul_norm_comp_evaluation`: the norm of
  a composite through an object with a right dual is at most the product of the norms of the
  transposes of its two factors;
* `TauCeti.CStarCategory.one_le_norm_coevaluation_mul_norm_evaluation`: the coevaluation and
  evaluation of a nonzero object have norms with product at least `1`;
* `CategoryTheory.ExactPairing.norm_coevaluation_mul_norm_evaluation_exactPairingCongrLeft`,
  `CategoryTheory.ExactPairing.norm_coevaluation_mul_norm_evaluation_exactPairingCongrRight`:
  transporting either member of an exact pairing along a unitary preserves its norm product.

## References

* R. Longo and J. E. Roberts, *A theory of dimension*, K-Theory 11 (1997), 103–159, §2.
* S. Neshveyev and L. Tuset, *Compact Quantum Groups and Their Representation Categories*,
  Cours Spécialisés 20, Société Mathématique de France (2013), §2.1–2.2.
* D. Penneys, *Unitary dual functors for unitary multitensor categories*,
  Higher Structures 4 (2020), 22–56, §2.
-/

public section

open CategoryTheory MonoidalCategory Limits

universe v u

namespace TauCeti.CStarCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [DaggerCategory C] [DaggerPreadditive C] [DaggerLinear ℂ C]
  [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-! ### Tensor norm bounds -/

section TensorNorm

variable [DaggerMonoidalCategory C]

/-- Whiskering on the left is contractive. -/
theorem norm_whiskerLeft_le (X : C) {Y Z : C} (f : Y ⟶ Z) : ‖X ◁ f‖ ≤ ‖f‖ :=
  (tensorLeft X).norm_map_le f

/-- Whiskering on the right is contractive. -/
theorem norm_whiskerRight_le {X Y : C} (f : X ⟶ Y) (Z : C) : ‖f ▷ Z‖ ≤ ‖f‖ :=
  (tensorRight Z).norm_map_le f

/-- The cross-norm bound for tensor products of arrows. -/
theorem norm_tensorHom_le {X₁ Y₁ X₂ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    ‖f ⊗ₘ g‖ ≤ ‖f‖ * ‖g‖ := by
  rw [tensorHom_def]
  exact (norm_comp_le _ _).trans <| mul_le_mul (norm_whiskerRight_le f X₂)
    (norm_whiskerLeft_le Y₁ g) (norm_nonneg _) (norm_nonneg f)

end TensorNorm

/-! ### Faithfulness of whiskering over a scalar unit -/

section Faithful

variable (hC : Function.Surjective (algebraMap ℂ (End (𝟙_ C))))
include hC

/-- Over a scalar unit, whiskering on the left by `X` is faithful as soon as some morphism
`W ⊗ X ⟶ 𝟙_ C` is nonzero. -/
theorem faithful_tensorLeft_of_ne_zero {W X : C} {e : W ⊗ X ⟶ 𝟙_ C} (he : e ≠ 0) :
    (tensorLeft X).Faithful where
  map_injective {A B} g h hgh := by
    obtain ⟨c, hc0, hc⟩ := exists_ne_zero_smul_id_eq_dagger_comp hC he
    -- Closing up `(W ⊗ X) ◁ k` with `dagger e` and `e` multiplies `𝟙_ C ◁ k` by `c`.
    have key (k : A ⟶ B) : dagger e ▷ A ≫ (W ⊗ X) ◁ k ≫ e ▷ B = c • (𝟙_ C ◁ k) := by
      rw [← whisker_exchange_assoc, ← comp_whiskerRight, ← hc]
      simp
    have hWX : (W ⊗ X) ◁ g = (W ⊗ X) ◁ h := by
      have hgh' : X ◁ g = X ◁ h := by simpa using hgh
      rw [tensor_whiskerLeft, tensor_whiskerLeft, hgh']
    have h1 : 𝟙_ C ◁ g = 𝟙_ C ◁ h := (smul_right_inj hc0).1 (by rw [← key, ← key, hWX])
    simpa using h1

/-- Over a scalar unit, whiskering on the right by `X` is faithful as soon as some morphism
`X ⊗ W ⟶ 𝟙_ C` is nonzero. -/
theorem faithful_tensorRight_of_ne_zero {W X : C} {e : X ⊗ W ⟶ 𝟙_ C} (he : e ≠ 0) :
    (tensorRight X).Faithful where
  map_injective {A B} g h hgh := by
    obtain ⟨c, hc0, hc⟩ := exists_ne_zero_smul_id_eq_dagger_comp hC he
    -- Closing up `k ▷ (X ⊗ W)` with `dagger e` and `e` multiplies `k ▷ 𝟙_ C` by `c`.
    have key (k : A ⟶ B) : A ◁ dagger e ≫ k ▷ (X ⊗ W) ≫ B ◁ e = c • (k ▷ 𝟙_ C) := by
      rw [whisker_exchange_assoc, ← whiskerLeft_comp, ← hc]
      simp
    have hXW : g ▷ (X ⊗ W) = h ▷ (X ⊗ W) := by
      have hgh' : g ▷ X = h ▷ X := by simpa using hgh
      rw [whiskerRight_tensor, whiskerRight_tensor, hgh']
    have h1 : g ▷ 𝟙_ C = h ▷ 𝟙_ C := (smul_right_inj hc0).1 (by rw [← key, ← key, hXW])
    simpa using h1

variable {X : C}

/-- Over a scalar unit, whiskering on the left by a nonzero object with a right dual is
faithful. -/
theorem faithful_tensorLeft (Y : C) [ExactPairing X Y] (hX : ¬IsZero X) :
    (tensorLeft X).Faithful :=
  faithful_tensorLeft_of_ne_zero hC (evaluation_ne_zero (Y := Y) hX)

/-- Over a scalar unit, whiskering on the right by a nonzero object with a right dual is
faithful. -/
theorem faithful_tensorRight (Y : C) [ExactPairing X Y] (hX : ¬IsZero X) :
    (tensorRight X).Faithful :=
  faithful_tensorRight_of_ne_zero hC (e := dagger (η_ X Y)) (by
    simpa only [ne_eq, dagger_eq_zero] using coevaluation_ne_zero (Y := Y) hX)

variable [DaggerMonoidalCategory C]

/-- Over a scalar unit, whiskering on the left by a nonzero object with a right dual is
isometric. -/
theorem norm_whiskerLeft (Y : C) [ExactPairing X Y] (hX : ¬IsZero X) {A B : C} (f : A ⟶ B) :
    ‖X ◁ f‖ = ‖f‖ :=
  have := faithful_tensorLeft hC Y hX
  (tensorLeft X).norm_map f

/-- Over a scalar unit, whiskering on the right by a nonzero object with a right dual is
isometric. -/
theorem norm_whiskerRight (Y : C) [ExactPairing X Y] (hX : ¬IsZero X) {A B : C} (f : A ⟶ B) :
    ‖f ▷ X‖ = ‖f‖ :=
  have := faithful_tensorRight hC Y hX
  (tensorRight X).norm_map f

end Faithful

/-! ### Norms of evaluations and coevaluations -/

variable [DaggerMonoidalCategory C] {X Y : C} [ExactPairing X Y]

/-- The norm of a composite `g ≫ f` through an object `X` with right dual `Y` is at most the product
of the norms of the transpose of `f` along the coevaluation and the transpose of `g` along the
evaluation. -/
theorem norm_comp_le_norm_coevaluation_comp_mul_norm_comp_evaluation {U W : C} (g : U ⟶ X)
    (f : X ⟶ W) : ‖g ≫ f‖ ≤ ‖η_ X Y ≫ f ▷ Y‖ * ‖Y ◁ g ≫ ε_ X Y‖ := by
  have h : (λ_ U).hom ≫ (g ≫ f) ≫ (ρ_ W).inv =
      ((η_ X Y ≫ f ▷ Y) ▷ U ≫ (α_ W Y U).hom) ≫ W ◁ (Y ◁ g ≫ ε_ X Y) := by
    have hz := ExactPairing.evaluation_coevaluation X Y
    calc (λ_ U).hom ≫ (g ≫ f) ≫ (ρ_ W).inv
        = 𝟙_ C ◁ g ≫ ((λ_ X).hom ≫ (ρ_ X).inv) ≫ f ▷ 𝟙_ C := by simp
      _ = 𝟙_ C ◁ g ≫ (η_ X Y ▷ X ≫ (α_ X Y X).hom ≫ X ◁ ε_ X Y) ≫ f ▷ 𝟙_ C := by rw [hz]
      _ = _ := by
        simp only [Category.assoc, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
          whisker_exchange_assoc, whisker_exchange, associator_naturality_left_assoc,
          associator_naturality_right_assoc]
  calc ‖g ≫ f‖ = ‖(λ_ U).hom ≫ (g ≫ f) ≫ (ρ_ W).inv‖ := by
        rw [(DaggerMonoidalCategory.isUnitary_leftUnitor U).norm_comp_left,
          (isUnitary_rightUnitor_inv W).norm_comp_right]
    _ ≤ ‖(η_ X Y ≫ f ▷ Y) ▷ U ≫ (α_ W Y U).hom‖ * ‖W ◁ (Y ◁ g ≫ ε_ X Y)‖ :=
        h ▸ norm_comp_le _ _
    _ ≤ ‖η_ X Y ≫ f ▷ Y‖ * ‖Y ◁ g ≫ ε_ X Y‖ := by
        rw [(isUnitary_associator W Y U).norm_comp_right]
        exact mul_le_mul (norm_whiskerRight_le _ U) (norm_whiskerLeft_le W _) (norm_nonneg _)
          (norm_nonneg _)

/-- The zigzag equation bounds the norm of `𝟙 X` by the product of the norms of the coevaluation
and the evaluation of an exact pairing. -/
theorem norm_id_le_norm_coevaluation_mul_norm_evaluation :
    ‖𝟙 X‖ ≤ ‖η_ X Y‖ * ‖ε_ X Y‖ := by
  simpa using norm_comp_le_norm_coevaluation_comp_mul_norm_comp_evaluation (Y := Y) (𝟙 X) (𝟙 X)

/-- The coevaluation and evaluation of an exact pairing with a nonzero left member have norms
with product at least `1`. -/
theorem one_le_norm_coevaluation_mul_norm_evaluation (hX : ¬IsZero X) :
    1 ≤ ‖η_ X Y‖ * ‖ε_ X Y‖ :=
  (norm_id hX).symm.le.trans norm_id_le_norm_coevaluation_mul_norm_evaluation

end TauCeti.CStarCategory

namespace CategoryTheory.End

open TauCeti

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [DaggerCategory C] [DaggerPreadditive C] [DaggerLinear ℂ C]
  [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
  [MonoidalCategory C] [DaggerMonoidalCategory C]

/-- The tensor product of positive endomorphisms is positive. -/
theorem tensorHom_nonneg {X₁ X₂ : C} {a : End X₁} {b : End X₂} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ End.of (a.asHom ⊗ₘ b.asHom) := by
  obtain ⟨Y₁, f, rfl⟩ := nonneg_iff.1 ha
  obtain ⟨Y₂, g, rfl⟩ := nonneg_iff.1 hb
  simpa [tensorHom_comp_tensorHom] using self_comp_dagger_nonneg (f ⊗ₘ g)

/-- The square root of a tensor product of positive endomorphisms is the tensor product of their
square roots. -/
theorem sqrt_tensorHom {X₁ X₂ : C} {a : End X₁} {b : End X₂} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    CFC.sqrt (End.of (a.asHom ⊗ₘ b.asHom)) =
      End.of ((CFC.sqrt a).asHom ⊗ₘ (CFC.sqrt b).asHom) := by
  refine CFC.sqrt_unique ?_ (tensorHom_nonneg (CFC.sqrt_nonneg a) (CFC.sqrt_nonneg b))
  ext
  rw [End.mul_asHom, tensorHom_comp_tensorHom]
  simp only [← End.mul_asHom, CFC.sqrt_mul_sqrt_self a ha, CFC.sqrt_mul_sqrt_self b hb]

end CategoryTheory.End

namespace CategoryTheory.ExactPairing

open TauCeti

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [DaggerCategory C] [DaggerPreadditive C] [DaggerLinear ℂ C]
  [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [DaggerMonoidalCategory C] {X₁ X₂ Y₁ Y₂ : C}

/-- The coevaluation of a tensor product of exact pairings has norm at most the product of the
norms of the two coevaluations. -/
theorem norm_tensor_coevaluation_le [ExactPairing X₁ Y₁]
    [ExactPairing X₂ Y₂] : ‖η_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁)‖ ≤ ‖η_ X₁ Y₁‖ * ‖η_ X₂ Y₂‖ := by
  rw [ExactPairing.tensor_coevaluation_eq_comp]
  refine (CStarCategory.norm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left ?_ (CStarCategory.norm_nonneg _))
  rw [((isUnitary_rightUnitor_inv X₁).whiskerRight Y₁).norm_comp_left, ← Category.assoc,
    (isUnitary_associator _ _ _).norm_comp_right,
    ((isUnitary_associator_inv _ _ _).whiskerRight Y₁).norm_comp_right]
  exact (CStarCategory.norm_whiskerRight_le _ _).trans (CStarCategory.norm_whiskerLeft_le _ _)

/-- The evaluation of a tensor product of exact pairings has norm at most the product of the
norms of the two evaluations. -/
theorem norm_tensor_evaluation_le [ExactPairing X₁ Y₁]
    [ExactPairing X₂ Y₂] : ‖ε_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁)‖ ≤ ‖ε_ X₁ Y₁‖ * ‖ε_ X₂ Y₂‖ := by
  rw [ExactPairing.tensor_evaluation_eq_comp, (isUnitary_associator _ _ _).norm_comp_left,
    ((isUnitary_associator_inv _ _ _).whiskerLeft Y₂).norm_comp_left]
  refine (CStarCategory.norm_comp_le _ _).trans (mul_le_mul ?_ ?_ (CStarCategory.norm_nonneg _)
    (CStarCategory.norm_nonneg _))
  · exact (CStarCategory.norm_whiskerLeft_le _ _).trans (CStarCategory.norm_whiskerRight_le _ _)
  · rw [((isUnitary_leftUnitor X₂).whiskerLeft Y₂).norm_comp_left]

/-- The tensor product of two exact pairings has norm product at most the product of their norm
products. -/
theorem norm_tensor_coevaluation_mul_norm_tensor_evaluation_le
    [ExactPairing X₁ Y₁] [ExactPairing X₂ Y₂] :
    ‖η_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁)‖ * ‖ε_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁)‖ ≤
      (‖η_ X₁ Y₁‖ * ‖ε_ X₁ Y₁‖) * (‖η_ X₂ Y₂‖ * ‖ε_ X₂ Y₂‖) :=
  (mul_le_mul norm_tensor_coevaluation_le norm_tensor_evaluation_le
    (CStarCategory.norm_nonneg _)
    (mul_nonneg (CStarCategory.norm_nonneg _) (CStarCategory.norm_nonneg _))).trans_eq
    (by ring)

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- Unitary transport of the left member of an exact pairing preserves its norm product. -/
theorem norm_coevaluation_mul_norm_evaluation_exactPairingCongrLeft {X X' Y : C}
    (P : ExactPairing X' Y) (e : X ≅ X') (he : IsUnitary e.hom) :
    ‖@ExactPairing.coevaluation C _ _ X Y (exactPairingCongrLeft e)‖ *
        ‖@ExactPairing.evaluation C _ _ X Y (exactPairingCongrLeft e)‖ =
      ‖η_ X' Y‖ * ‖ε_ X' Y‖ := by
  rw [exactPairingCongrLeft_coevaluation, exactPairingCongrLeft_evaluation,
    (he.whiskerLeft Y).norm_comp_left, ← e.dagger_hom_eq_inv_of_isUnitary he,
    (he.dagger.whiskerRight Y).norm_comp_right]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- Unitary transport of the right member of an exact pairing preserves its norm product. -/
theorem norm_coevaluation_mul_norm_evaluation_exactPairingCongrRight {X Y Y' : C}
    (P : ExactPairing X Y') (e : Y ≅ Y') (he : IsUnitary e.hom) :
    ‖@ExactPairing.coevaluation C _ _ X Y (exactPairingCongrRight e)‖ *
        ‖@ExactPairing.evaluation C _ _ X Y (exactPairingCongrRight e)‖ =
      ‖η_ X Y'‖ * ‖ε_ X Y'‖ := by
  rw [exactPairingCongrRight_coevaluation, exactPairingCongrRight_evaluation,
    (he.whiskerRight X).norm_comp_left, ← e.dagger_hom_eq_inv_of_isUnitary he,
    (he.dagger.whiskerLeft X).norm_comp_right]

end CategoryTheory.ExactPairing
