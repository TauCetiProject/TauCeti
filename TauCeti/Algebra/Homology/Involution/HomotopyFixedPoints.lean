/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Homotopy fixed points of a chain complex with an involution

Let `X` be a chain complex indexed by `ℤ` with an involution `T`, a chain map with `T ∘ T = 1`.
Its homotopy fixed points `X^{hC₂} = Hom_{ℤ[C₂]}(W, X)` are formed with the standard free
resolution `W` of `ℤ` over `ℤ[C₂]`, which has `W_s = ℤ[C₂]` for `s ≥ 0` and differential
`1 + (-1)ˢ T : W_s → W_{s - 1}`. Concretely, the term of `X^{hC₂}` in degree `n` is the product
`∏_{s ≥ 0} X_{n + s}`, and the differential sends a family `φ = (φ_s)_s` to the family with
coefficients

* `d φ₀` in position `0`, and
* `d φ_{s + 1} + (-1)^(n + s) (φ_s + (-1)^(s + 1) T φ_s)` in position `s + 1`.

It squares to zero because `d² = 0`, `T` commutes with `d`, the sign `(-1)^(n + s)` changes with
the degree `n`, and `(1 + (-1)ˢ T)(1 - (-1)ˢ T) = 1 - T² = 0`. The totalisation is a product: the
family is infinite in every degree.

The groups `Hₙ(X^{hC₂})` are Ranicki's `Q`-groups. For a complex `C` of finitely generated
projective modules, with the involution of `Hom_R(DC, C)` transposing a map, an `n`-cycle of
`Hom_R(DC, C)^{hC₂}` is an `n`-dimensional symmetric structure on `C`: a map `φ₀ : DC → C` of
degree `n`, a homotopy `φ₁` from `φ₀` to its transpose, and higher coherences `φ_s`. This file
gives the construction for any complex with an involution in a preadditive category with
countable products, through its coefficients `φ ↦ φ_s` and the morphisms with prescribed
coefficients, its functoriality in equivariant chain maps, the chain map `X^{hC₂} → X` extracting
`φ₀`, and the description of the cycles by the equations above.

## Main definitions

* `ChainComplex.homotopyFixedPoints`: the complex `X^{hC₂}` of a complex with an involution.
* `ChainComplex.homotopyFixedPointsCoeff`: the coefficient `φ ↦ φ_s`, from degree `n` to
  `X_{n + s}`.
* `ChainComplex.homotopyFixedPointsLift`: the morphism into `X^{hC₂}` with given coefficients.
* `ChainComplex.homotopyFixedPointsMap`: the chain map induced by an equivariant chain map.
* `ChainComplex.homotopyFixedPointsπ`: the chain map `X^{hC₂} ⟶ X` taking `φ` to `φ₀`.

## Main results

* `ChainComplex.homotopyFixedPoints_d_coeff_zero`,
  `ChainComplex.homotopyFixedPoints_d_coeff_succ`: the coefficients of the differential.
* `ChainComplex.comp_homotopyFixedPoints_d_eq_zero_iff`: a family `φ` is a cycle exactly when
  `d φ₀ = 0` and `d φ_{s + 1} + (-1)^(n + s) (φ_s + (-1)^(s + 1) T φ_s) = 0` for all `s`.
* `ChainComplex.homotopyFixedPointsMap_id`, `ChainComplex.homotopyFixedPointsMap_comp`:
  functoriality.
* `ChainComplex.homotopyFixedPointsMap_comp_homotopyFixedPointsπ`: naturality of `φ ↦ φ₀`.

## References

* A. Ranicki, *The algebraic theory of surgery I. Foundations*, Proc. London Math. Soc. (3) 40
  (1980), 87–192, §1, pp. 96–104 (the standard resolution `W` and the `Q`-groups).
* B. Calmès, E. Dotto, Y. Harpaz, F. Hebestreit, M. Land, K. Moi, D. Nardin, T. Nikolaus and
  W. Steimle, *Hermitian K-theory for stable ∞-categories III: Grothendieck–Witt groups of
  rings*, arXiv:2009.07225v4, Definition 1.2.19.
-/

public section

open CategoryTheory Limits

universe v u

namespace ChainComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasProductsOfShape ℕ C]

variable (X : ChainComplex C ℤ) (T : X ⟶ X)

/-- The `s`-th coefficient of the differential of `X^{hC₂}` from degree `n` to degree `m`: `d φ₀`
for `s = 0`, and `d φ_{s + 1} + (-1)^(n + s) (φ_s + (-1)^(s + 1) T φ_s)` for `s + 1`, the second
term being present only when `m + 1 = n`. -/
private noncomputable def homotopyFixedPointsDCoeff (n m : ℤ) :
    (s : ℕ) → ((∏ᶜ fun s : ℕ ↦ X.X (n + s)) ⟶ X.X (m + s))
  | 0 => Pi.π _ 0 ≫ X.d _ _
  | s + 1 => Pi.π _ (s + 1) ≫ X.d _ _ +
      if h : n + s = m + (s + 1 : ℕ) then
        (n + s).negOnePow • (Pi.π (fun s : ℕ ↦ X.X (n + s)) s ≫ (X.XIsoOfEq h).hom ≫
          (𝟙 _ + (-1 : ℤ) ^ (s + 1) • T.f _))
      else 0

@[simp]
private lemma homotopyFixedPointsDCoeff_zero (n m : ℤ) :
    homotopyFixedPointsDCoeff X T n m 0 = Pi.π (fun s : ℕ ↦ X.X (n + s)) 0 ≫ X.d _ _ :=
  rfl

private lemma homotopyFixedPointsDCoeff_succ {n m : ℤ} (h : m + 1 = n) (s : ℕ) :
    homotopyFixedPointsDCoeff X T n m (s + 1) =
      Pi.π (fun s : ℕ ↦ X.X (n + s)) (s + 1) ≫ X.d _ _ +
        (n + s).negOnePow • (Pi.π (fun s : ℕ ↦ X.X (n + s)) s ≫
          (X.XIsoOfEq (by push_cast; omega)).hom ≫ (𝟙 _ + (-1 : ℤ) ^ (s + 1) • T.f _)) := by
  rw [homotopyFixedPointsDCoeff, dite_eq_left (by push_cast; omega)]

private lemma homotopyFixedPointsDCoeff_succ_of_ne {n m : ℤ} (h : m + 1 ≠ n) (s : ℕ) :
    homotopyFixedPointsDCoeff X T n m (s + 1) =
      Pi.π (fun s : ℕ ↦ X.X (n + s)) (s + 1) ≫ X.d _ _ := by
  rw [homotopyFixedPointsDCoeff, dite_eq_right (by push_cast; omega), add_zero]

/-- The differential of `X^{hC₂}` vanishes between degrees `n` and `m` unless `m + 1 = n`. -/
private lemma pi_lift_homotopyFixedPointsDCoeff_eq_zero {n m : ℤ} (h : m + 1 ≠ n) :
    Pi.lift (homotopyFixedPointsDCoeff X T n m) = 0 := by
  refine Pi.hom_ext _ _ fun s ↦ ?_
  rcases s with _ | s
  · simp [X.shape (n + 0) (m + 0) (by simp; omega)]
  · simp [homotopyFixedPointsDCoeff_succ_of_ne _ _ h,
      X.shape (n + ((s : ℤ) + 1)) (m + ((s : ℤ) + 1)) (by simp; omega)]

/-- The differential of `X^{hC₂}` squares to zero. -/
private lemma pi_lift_homotopyFixedPointsDCoeff_comp (hT : T ≫ T = 𝟙 X) (l : ℤ) :
    Pi.lift (homotopyFixedPointsDCoeff X T (l + 1 + 1) (l + 1)) ≫
      Pi.lift (homotopyFixedPointsDCoeff X T (l + 1) l) = 0 := by
  refine Pi.hom_ext _ _ fun s ↦ ?_
  have hTp (p : ℤ) : T.f p ≫ T.f p = 𝟙 _ := by rw [← HomologicalComplex.comp_f, hT]; rfl
  -- Expand both differentials into coefficients. The terms in `d (d φ_s)` cancel by `d² = 0`,
  -- those in `d φ_{s - 1}` because the sign `(-1)^(n + s)` changes with `n`, and those in
  -- `φ_{s - 2}` because `(1 + (-1)ˢ T)(1 - (-1)ˢ T) = 1 - T² = 0`.
  rcases s with _ | _ | s
  · simp
  · simp (disch := omega) only [Nat.reduceAdd, Int.cast_ofNat_Int, Category.assoc, limit.lift_π,
      Fan.mk_pt, Fan.mk_π_app, homotopyFixedPointsDCoeff_succ, CharP.cast_eq_zero, add_zero,
      Int.negOnePow_add, Int.negOnePow_one, mul_neg, mul_one, Int.reduceNeg, zero_add, pow_succ,
      pow_zero, neg_smul, one_smul, Preadditive.comp_add, Category.comp_id, Preadditive.comp_neg,
      smul_add, Units.smul_def, Units.val_neg, smul_neg, neg_neg, limit.lift_π_assoc,
      Discrete.functor_obj_eq_as, Preadditive.add_comp, HomologicalComplex.d_comp_d, comp_zero,
      Linear.smul_comp, HomologicalComplex.XIsoOfEq_hom_comp_d, Preadditive.neg_comp,
      HomologicalComplex.Hom.comm, HomologicalComplex.XIsoOfEq_hom_comp_d_assoc, Linear.comp_smul,
      homotopyFixedPointsDCoeff_zero, HomologicalComplex.d_comp_XIsoOfEq_hom,
      HomologicalComplex.d_comp_XIsoOfEq_hom_assoc, zero_comp]
    match_scalars <;> ring_nf
  · simp (disch := omega) only [Int.natCast_add, Int.cast_ofNat_Int, Category.assoc, limit.lift_π,
      Fan.mk_pt, Fan.mk_π_app, homotopyFixedPointsDCoeff_succ, Nat.cast_add, Nat.cast_one,
      Int.negOnePow_add, Int.negOnePow_one, mul_neg, mul_one, neg_mul, neg_neg, Int.reduceNeg,
      pow_succ, Preadditive.comp_add, Category.comp_id, Linear.comp_smul, smul_add, Units.smul_def,
      Units.val_mul, smul_smul, limit.lift_π_assoc, Discrete.functor_obj_eq_as, Units.val_neg,
      neg_smul, Preadditive.add_comp, HomologicalComplex.d_comp_d, comp_zero, Preadditive.neg_comp,
      Linear.smul_comp, HomologicalComplex.XIsoOfEq_hom_comp_d, HomologicalComplex.Hom.comm,
      HomologicalComplex.XIsoOfEq_hom_comp_d_assoc, zero_add, Preadditive.comp_neg, smul_neg,
      HomologicalComplex.d_comp_XIsoOfEq_hom, HomologicalComplex.XIsoOfEq_hom_comp_XIsoOfEq_hom,
      HomologicalComplex.XIsoOfEq_hom_naturality,
      HomologicalComplex.XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc,
      HomologicalComplex.d_comp_XIsoOfEq_hom_assoc,
      HomologicalComplex.XIsoOfEq_hom_naturality_assoc, hTp, zero_comp]
    match_scalars <;> ring_nf
    simp [pow_mul']

/-- The **homotopy fixed points** `X^{hC₂} = Hom_{ℤ[C₂]}(W, X)` of a chain complex `X` with an
involution `T`, for the standard free resolution `W` of `ℤ` over `ℤ[C₂]`: the term in degree `n`
is `∏_{s ≥ 0} X_{n + s}`, and the differential takes `φ` to the family with coefficients `d φ₀`
and `d φ_{s + 1} + (-1)^(n + s) (φ_s + (-1)^(s + 1) T φ_s)` (Ranicki, §1). -/
noncomputable def homotopyFixedPoints (hT : T ≫ T = 𝟙 X) : ChainComplex C ℤ where
  X n := ∏ᶜ fun s : ℕ ↦ X.X (n + s)
  d n m := Pi.lift (homotopyFixedPointsDCoeff X T n m)
  shape n m h := pi_lift_homotopyFixedPointsDCoeff_eq_zero X T h
  d_comp_d' n m l hnm hml := by
    simp only [ComplexShape.down_Rel] at hnm hml
    subst hnm hml
    exact pi_lift_homotopyFixedPointsDCoeff_comp X T hT l

variable (hT : T ≫ T = 𝟙 X)

/-- The coefficient `φ_s ∈ X_{n + s}` of an element `φ` of `X^{hC₂}` in degree `n`. -/
noncomputable def homotopyFixedPointsCoeff (n : ℤ) (s : ℕ) :
    (X.homotopyFixedPoints T hT).X n ⟶ X.X (n + s) :=
  Pi.π (fun s : ℕ ↦ X.X (n + s)) s

/-- The morphism into `X^{hC₂}` in degree `n` with prescribed coefficients `φ_s`. -/
noncomputable def homotopyFixedPointsLift (n : ℤ) {Z : C} (φ : (s : ℕ) → (Z ⟶ X.X (n + s))) :
    Z ⟶ (X.homotopyFixedPoints T hT).X n :=
  Pi.lift φ

/-- The coefficients of `homotopyFixedPointsLift` are the prescribed ones. -/
@[reassoc (attr := simp)]
lemma homotopyFixedPointsLift_coeff (n : ℤ) {Z : C} (φ : (s : ℕ) → (Z ⟶ X.X (n + s))) (s : ℕ) :
    X.homotopyFixedPointsLift T hT n φ ≫ X.homotopyFixedPointsCoeff T hT n s = φ s :=
  Pi.lift_comp_π _ _

variable {X T hT} in
/-- Morphisms into `X^{hC₂}` agree when all their coefficients agree. -/
@[ext]
lemma homotopyFixedPoints_hom_ext {n : ℤ} {Z : C} {f g : Z ⟶ (X.homotopyFixedPoints T hT).X n}
    (h : ∀ s, f ≫ X.homotopyFixedPointsCoeff T hT n s = g ≫ X.homotopyFixedPointsCoeff T hT n s) :
    f = g :=
  Pi.hom_ext _ _ h

/-- Precomposing `homotopyFixedPointsLift` precomposes each coefficient. -/
@[reassoc]
lemma comp_homotopyFixedPointsLift (n : ℤ) {Z Z' : C} (g : Z' ⟶ Z)
    (φ : (s : ℕ) → (Z ⟶ X.X (n + s))) :
    g ≫ X.homotopyFixedPointsLift T hT n φ = X.homotopyFixedPointsLift T hT n fun s ↦ g ≫ φ s :=
  homotopyFixedPoints_hom_ext fun s ↦ by simp

/-- The coefficient `φ₀` of the differential of `X^{hC₂}` is `d φ₀`. -/
@[reassoc (attr := simp)]
lemma homotopyFixedPoints_d_coeff_zero (n m : ℤ) :
    (X.homotopyFixedPoints T hT).d n m ≫ X.homotopyFixedPointsCoeff T hT m 0 =
      X.homotopyFixedPointsCoeff T hT n 0 ≫ X.d _ _ :=
  Pi.lift_comp_π _ _

/-- The coefficient `φ_{s + 1}` of the differential of `X^{hC₂}` from degree `n` to degree
`m = n - 1` is `d φ_{s + 1} + (-1)^(n + s) (φ_s + (-1)^(s + 1) T φ_s)`. -/
@[reassoc]
lemma homotopyFixedPoints_d_coeff_succ {n m : ℤ} (h : m + 1 = n) (s : ℕ) :
    (X.homotopyFixedPoints T hT).d n m ≫ X.homotopyFixedPointsCoeff T hT m (s + 1) =
      X.homotopyFixedPointsCoeff T hT n (s + 1) ≫ X.d _ _ +
        (n + s).negOnePow • (X.homotopyFixedPointsCoeff T hT n s ≫
          (X.XIsoOfEq (by push_cast; omega)).hom ≫ (𝟙 _ + (-1 : ℤ) ^ (s + 1) • T.f _)) :=
  (Pi.lift_comp_π _ _).trans (homotopyFixedPointsDCoeff_succ X T h s)

/-- A morphism `φ` into `X^{hC₂}` in degree `n`, with coefficients `φ_s`, is killed by the
differential to degree `m = n - 1` exactly when `d φ₀ = 0` and
`d φ_{s + 1} + (-1)^(n + s) (φ_s + (-1)^(s + 1) T φ_s) = 0` for every `s`. For `φ` an element of a
module, these are Ranicki's equations for an `n`-dimensional symmetric structure. -/
lemma comp_homotopyFixedPoints_d_eq_zero_iff {n m : ℤ} (h : m + 1 = n) {Z : C}
    (φ : Z ⟶ (X.homotopyFixedPoints T hT).X n) :
    φ ≫ (X.homotopyFixedPoints T hT).d n m = 0 ↔
      φ ≫ X.homotopyFixedPointsCoeff T hT n 0 ≫ X.d _ (m + (0 : ℕ)) = 0 ∧
        ∀ s : ℕ, φ ≫ X.homotopyFixedPointsCoeff T hT n (s + 1) ≫ X.d _ (m + (s + 1 : ℕ)) +
          (n + s).negOnePow • (φ ≫ X.homotopyFixedPointsCoeff T hT n s ≫
            (X.XIsoOfEq (by push_cast; omega)).hom ≫ (𝟙 _ + (-1 : ℤ) ^ (s + 1) • T.f _)) = 0 := by
  have hs (s : ℕ) := X.homotopyFixedPoints_d_coeff_succ T hT h s
  constructor
  · intro hφ
    refine ⟨?_, fun s ↦ ?_⟩
    · rw [← homotopyFixedPoints_d_coeff_zero, reassoc_of% hφ, zero_comp]
    · rw [← Linear.comp_units_smul, ← Preadditive.comp_add, ← hs, reassoc_of% hφ, zero_comp]
  · rintro ⟨hφ₀, hφs⟩
    ext s
    rw [Category.assoc, zero_comp]
    rcases s with _ | s
    · rw [homotopyFixedPoints_d_coeff_zero, hφ₀]
    · rw [hs, Preadditive.comp_add, Linear.comp_units_smul, hφs]

variable {X T hT}
variable {Y Z : ChainComplex C ℤ} {T' : Y ⟶ Y} {hT' : T' ≫ T' = 𝟙 Y} {T'' : Z ⟶ Z}
  {hT'' : T'' ≫ T'' = 𝟙 Z}

variable (hT hT') in
/-- The chain map `X^{hC₂} ⟶ Y^{hC₂}` induced by a chain map `f : X ⟶ Y` commuting with the
involutions, acting on each coefficient. -/
noncomputable def homotopyFixedPointsMap (f : X ⟶ Y) (hf : T ≫ f = f ≫ T') :
    X.homotopyFixedPoints T hT ⟶ Y.homotopyFixedPoints T' hT' where
  f n := Y.homotopyFixedPointsLift T' hT' n fun s ↦ X.homotopyFixedPointsCoeff T hT n s ≫ f.f _
  comm' n m h := by
    simp only [ComplexShape.down_Rel] at h
    have hfp (p : ℤ) : T.f p ≫ f.f p = f.f p ≫ T'.f p := by
      rw [← HomologicalComplex.comp_f, hf, HomologicalComplex.comp_f]
    ext s
    rcases s with _ | s
    · simp
    · simp [homotopyFixedPoints_d_coeff_succ _ _ _ h,
        homotopyFixedPoints_d_coeff_succ_assoc _ _ _ h, Preadditive.comp_add,
        Preadditive.add_comp, hfp, HomologicalComplex.XIsoOfEq_hom_naturality_assoc,
        HomologicalComplex.XIsoOfEq_hom_naturality]

/-- The coefficients of the chain map induced by an equivariant chain map. -/
@[reassoc (attr := simp)]
lemma homotopyFixedPointsMap_f_coeff (f : X ⟶ Y) (hf : T ≫ f = f ≫ T') (n : ℤ) (s : ℕ) :
    (homotopyFixedPointsMap hT hT' f hf).f n ≫ Y.homotopyFixedPointsCoeff T' hT' n s =
      X.homotopyFixedPointsCoeff T hT n s ≫ f.f (n + s) :=
  homotopyFixedPointsLift_coeff _ _ _ _ _ _

variable (hT) in
/-- The identity induces the identity of `X^{hC₂}`. -/
@[simp]
lemma homotopyFixedPointsMap_id :
    homotopyFixedPointsMap hT hT (𝟙 X) (by simp) = 𝟙 (X.homotopyFixedPoints T hT) := by
  ext n : 1
  ext s
  simp

/-- Homotopy fixed points take composites of equivariant chain maps to composites. -/
lemma homotopyFixedPointsMap_comp (f : X ⟶ Y) (hf : T ≫ f = f ≫ T') (g : Y ⟶ Z)
    (hg : T' ≫ g = g ≫ T'') :
    homotopyFixedPointsMap hT hT'' (f ≫ g) (by rw [reassoc_of% hf, hg, Category.assoc]) =
      homotopyFixedPointsMap hT hT' f hf ≫ homotopyFixedPointsMap hT' hT'' g hg := by
  ext n : 1
  ext s
  simp

variable (X T hT) in
/-- The chain map `X^{hC₂} ⟶ X` taking a family `φ` to its coefficient `φ₀`. For
`X = Hom_R(DC, C)` it takes a symmetric structure to its underlying map `DC → C`. -/
noncomputable def homotopyFixedPointsπ : X.homotopyFixedPoints T hT ⟶ X where
  f n := X.homotopyFixedPointsCoeff T hT n 0 ≫ (X.XIsoOfEq (by simp)).hom
  comm' _ _ _ := by simp

/-- The chain map `X^{hC₂} ⟶ X` is the coefficient `φ₀`. -/
lemma homotopyFixedPointsπ_f (n : ℤ) :
    (X.homotopyFixedPointsπ T hT).f n =
      X.homotopyFixedPointsCoeff T hT n 0 ≫ (X.XIsoOfEq (by simp)).hom :=
  (rfl)

/-- The coefficient `φ₀` is natural in equivariant chain maps. -/
@[reassoc (attr := simp)]
lemma homotopyFixedPointsMap_comp_homotopyFixedPointsπ (f : X ⟶ Y) (hf : T ≫ f = f ≫ T') :
    homotopyFixedPointsMap hT hT' f hf ≫ Y.homotopyFixedPointsπ T' hT' =
      X.homotopyFixedPointsπ T hT ≫ f := by
  ext n : 1
  simp [homotopyFixedPointsπ_f, HomologicalComplex.XIsoOfEq_hom_naturality]

end ChainComplex
