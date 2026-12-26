/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.Tactic.Module
import TauCeti.Algebra.Homology.HomologicalComplex.Basic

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
* `ChainComplex.homotopyFixedPointsSingle`: the morphism into `X^{hC₂}` with a single nonzero
  coefficient.
* `ChainComplex.homotopyFixedPointsMap`: the chain map induced by an equivariant chain map.
* `ChainComplex.homotopyFixedPointsπ`: the chain map `X^{hC₂} ⟶ X` taking `φ` to `φ₀`.
* `ChainComplex.homotopyFixedPointsι`: the morphism `x ↦ (x, 0, 0, …)` from `X_n` to degree `n` of
  `X^{hC₂}`.
* `Homotopy.homotopyFixedPointsMap`: the homotopy between maps of homotopy fixed points induced by
  a homotopy which commutes with the involutions up to a second homotopy.

## Main results

* `ChainComplex.id_add_zsmul_f_comp_d`, `ChainComplex.id_add_neg_one_pow_smul_f_comp_eq_zero`: the
  endomorphisms `1 + (-1)^k T` commute with the differential of `X`, and two of them with exponents
  of different parity compose to zero.
* `ChainComplex.homotopyFixedPoints_d_coeff_zero`,
  `ChainComplex.homotopyFixedPoints_d_coeff_succ`: the coefficients of the differential.
* `ChainComplex.comp_homotopyFixedPoints_d_eq_zero_iff`: a family `φ` is a cycle exactly when
  `d φ₀ = 0` and `d φ_{s + 1} + (-1)^(n + s) (φ_s + (-1)^(s + 1) T φ_s) = 0` for all `s`.
* `ChainComplex.homotopyFixedPointsMap_id`, `ChainComplex.homotopyFixedPointsMap_comp`:
  functoriality.
* `ChainComplex.homotopyFixedPointsMap_comp_homotopyFixedPointsπ`: naturality of `φ ↦ φ₀`.
* `ChainComplex.homotopyFixedPointsι_d`: the differential of `(x, 0, 0, …)` is
  `(d x, (-1)ⁿ (x - T x), 0, …)`, so on elements fixed by the involution `x ↦ (x, 0, 0, …)`
  commutes with the differentials.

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

/-! ### The factors `1 + (-1)^k T`

The endomorphism `1 + (-1)^k T` of `X_p` is the differential `W_k → W_{k - 1}` of the standard
resolution `W`, acting on `X`. -/

omit [HasProductsOfShape ℕ C] in
/-- For a chain map `T : X ⟶ X` and an integer `a`, the endomorphisms `1 + a T` commute with the
differential of `X`. -/
@[reassoc]
lemma id_add_zsmul_f_comp_d (a : ℤ) (p q : ℤ) :
    (𝟙 _ + a • T.f p) ≫ X.d p q = X.d p q ≫ (𝟙 _ + a • T.f q) := by
  simp [Preadditive.add_comp, Preadditive.comp_add]

variable {T} in
omit [HasProductsOfShape ℕ C] in
/-- For an involution `T` and exponents `k` and `l` of different parity, `1 + (-1)^k T` and
`1 + (-1)^l T` compose to `1 - T² = 0`. For `k` and `l` consecutive this says that the standard
resolution `W` is a complex. -/
@[reassoc]
lemma id_add_neg_one_pow_smul_f_comp_eq_zero (hT : T ≫ T = 𝟙 X) {k l : ℕ} (h : Odd (k + l))
    (p : ℤ) : (𝟙 _ + (-1 : ℤ) ^ k • T.f p) ≫ (𝟙 _ + (-1 : ℤ) ^ l • T.f p) = 0 := by
  have hkl : (-1 : ℤ) ^ k * (-1) ^ l = -1 := by rw [← pow_add, h.neg_one_pow]
  simp only [Preadditive.add_comp, Preadditive.comp_add, Category.comp_id, Category.id_comp,
    Linear.smul_comp, Linear.comp_smul, HomologicalComplex.f_comp_f_of_comp_eq_id hT p]
  match_scalars <;> rcases neg_one_pow_eq_or ℤ k with h | h <;> simp_all

/-! ### The construction -/

/-- The endomorphism `1 + (-1)^k T` of `X_p`. It has a name so that `simp` does not expand the sum
in the proof that the differential of `X^{hC₂}` squares to zero. -/
private def resolutionD (k : ℕ) (p : ℤ) : X.X p ⟶ X.X p :=
  𝟙 _ + (-1 : ℤ) ^ k • T.f p

/-- The `s`-th coefficient of the differential of `X^{hC₂}` from degree `n` to degree `m`: `d φ₀`
for `s = 0`, and `d φ_{s + 1} + (-1)^(n + s) (φ_s + (-1)^(s + 1) T φ_s)` for `s + 1`, the second
term being present only when `m + 1 = n`. -/
private noncomputable def homotopyFixedPointsDCoeff (n m : ℤ) :
    (s : ℕ) → ((∏ᶜ fun s : ℕ ↦ X.X (n + s)) ⟶ X.X (m + s))
  | 0 => Pi.π _ 0 ≫ X.d _ _
  | s + 1 => Pi.π _ (s + 1) ≫ X.d _ _ +
      if h : n + s = m + (s + 1 : ℕ) then
        (n + s).negOnePow • (Pi.π (fun s : ℕ ↦ X.X (n + s)) s ≫ (X.XIsoOfEq h).hom ≫
          resolutionD X T (s + 1) _)
      else 0

@[simp]
private lemma homotopyFixedPointsDCoeff_zero (n m : ℤ) :
    homotopyFixedPointsDCoeff X T n m 0 = Pi.π (fun s : ℕ ↦ X.X (n + s)) 0 ≫ X.d _ _ :=
  rfl

private lemma homotopyFixedPointsDCoeff_succ {n m : ℤ} (h : m + 1 = n) (s : ℕ) :
    homotopyFixedPointsDCoeff X T n m (s + 1) =
      Pi.π (fun s : ℕ ↦ X.X (n + s)) (s + 1) ≫ X.d _ _ +
        (n + s).negOnePow • (Pi.π (fun s : ℕ ↦ X.X (n + s)) s ≫
          (X.XIsoOfEq (by push_cast; omega)).hom ≫ resolutionD X T (s + 1) _) := by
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

omit [HasProductsOfShape ℕ C] in
/-- `id_add_zsmul_f_comp_d` for `resolutionD`. -/
private lemma resolutionD_comp_d (k : ℕ) (p q : ℤ) :
    resolutionD X T k p ≫ X.d p q = X.d p q ≫ resolutionD X T k q :=
  id_add_zsmul_f_comp_d X T _ p q

omit [HasProductsOfShape ℕ C] in
/-- `id_add_neg_one_pow_smul_f_comp_eq_zero` for `resolutionD`, with a transport between equal
degrees. -/
private lemma resolutionD_comp_resolutionD_succ_eq_zero (hT : T ≫ T = 𝟙 X) (k : ℕ) {p q : ℤ}
    (h : p = q) :
    resolutionD X T k p ≫ (X.XIsoOfEq h).hom ≫ resolutionD X T (k + 1) q = 0 := by
  subst h
  rw [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.id_comp]
  exact id_add_neg_one_pow_smul_f_comp_eq_zero X hT ⟨k, by ring⟩ p

/-- The differential of `X^{hC₂}` squares to zero: in `d (d φ)` the terms in `d (d φ_s)` cancel by
`d² = 0`, those in `d φ_{s - 1}` because the sign `(-1)^(n + s)` changes with `n`, and those in
`φ_{s - 2}` because consecutive factors `1 + (-1)ˢ T` compose to zero. -/
private lemma pi_lift_homotopyFixedPointsDCoeff_comp (hT : T ≫ T = 𝟙 X) (l : ℤ) :
    Pi.lift (homotopyFixedPointsDCoeff X T (l + 1 + 1) (l + 1)) ≫
      Pi.lift (homotopyFixedPointsDCoeff X T (l + 1) l) = 0 := by
  -- The sign `(-1)^(n + s)` changes with the degree `n`.
  have hε (k : ℤ) {A B : C} (f : A ⟶ B) :
      (l + 1 + 1 + k).negOnePow • f = -((l + 1 + k).negOnePow • f) := by
    simp [add_right_comm (l + 1) 1 k, Int.negOnePow_succ, Units.smul_def]
  refine Pi.hom_ext _ _ fun s ↦ ?_
  rcases s with _ | s
  · simp
  rcases s with _ | s <;>
    simp (disch := omega) only [Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π_assoc,
      homotopyFixedPointsDCoeff_zero, homotopyFixedPointsDCoeff_succ, Preadditive.add_comp,
      Preadditive.comp_add, Linear.units_smul_comp, Linear.comp_units_smul,
      HomologicalComplex.d_comp_d, comp_zero, zero_comp, zero_add, resolutionD_comp_d,
      HomologicalComplex.XIsoOfEq_hom_comp_d_assoc, HomologicalComplex.d_comp_XIsoOfEq_hom_assoc,
      resolutionD_comp_resolutionD_succ_eq_zero X T hT, smul_zero, add_zero] <;>
    rw [hε, neg_add_cancel]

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

/-- The morphism into `X^{hC₂}` in degree `n` whose coefficient in position `k` is `u` and whose
other coefficients vanish. -/
noncomputable def homotopyFixedPointsSingle (n : ℤ) {Z : C} (k : ℕ) (u : Z ⟶ X.X (n + k)) :
    Z ⟶ (X.homotopyFixedPoints T hT).X n :=
  X.homotopyFixedPointsLift T hT n (Pi.single (M := fun s : ℕ ↦ (Z ⟶ X.X (n + s))) k u)

/-- The coefficient of `homotopyFixedPointsSingle` in position `k` is the prescribed one. -/
@[reassoc (attr := simp)]
lemma homotopyFixedPointsSingle_coeff_self (n : ℤ) {Z : C} (k : ℕ) (u : Z ⟶ X.X (n + k)) :
    X.homotopyFixedPointsSingle T hT n k u ≫ X.homotopyFixedPointsCoeff T hT n k = u := by
  simp [homotopyFixedPointsSingle]

/-- The coefficients of `homotopyFixedPointsSingle` in positions other than `k` vanish. -/
@[reassoc]
lemma homotopyFixedPointsSingle_coeff_of_ne (n : ℤ) {Z : C} {k s : ℕ} (hs : s ≠ k)
    (u : Z ⟶ X.X (n + k)) :
    X.homotopyFixedPointsSingle T hT n k u ≫ X.homotopyFixedPointsCoeff T hT n s = 0 := by
  simp [homotopyFixedPointsSingle, Pi.single_eq_of_ne hs]

/-- Precomposing `homotopyFixedPointsSingle` precomposes its nonzero coefficient. -/
@[reassoc]
lemma comp_homotopyFixedPointsSingle (n : ℤ) {Z Z' : C} (g : Z' ⟶ Z) (k : ℕ)
    (u : Z ⟶ X.X (n + k)) :
    g ≫ X.homotopyFixedPointsSingle T hT n k u = X.homotopyFixedPointsSingle T hT n k (g ≫ u) := by
  ext s
  obtain rfl | hs := eq_or_ne s k
  · simp
  · simp [homotopyFixedPointsSingle_coeff_of_ne _ _ _ _ hs]

/-- The coefficient `φ₀` of the differential of `X^{hC₂}` is `d φ₀`. -/
@[reassoc (attr := simp)]
lemma homotopyFixedPoints_d_coeff_zero (n m : ℤ) :
    (X.homotopyFixedPoints T hT).d n m ≫ X.homotopyFixedPointsCoeff T hT m 0 =
      X.homotopyFixedPointsCoeff T hT n 0 ≫ X.d _ _ :=
  Pi.lift_comp_π _ _

/-- The coefficient `φ_{s + 1}` of the differential of `X^{hC₂}` from degree `n` to degree
`m = n - 1` is `d φ_{s + 1} + (-1)^(n + s) (φ_s + (-1)^(s + 1) T φ_s)`. -/
@[reassoc (attr := simp)]
lemma homotopyFixedPoints_d_coeff_succ {n m : ℤ} (h : m + 1 = n) (s : ℕ) :
    (X.homotopyFixedPoints T hT).d n m ≫ X.homotopyFixedPointsCoeff T hT m (s + 1) =
      X.homotopyFixedPointsCoeff T hT n (s + 1) ≫ X.d _ _ +
        (n + s).negOnePow • (X.homotopyFixedPointsCoeff T hT n s ≫
          (X.XIsoOfEq (by push_cast; omega)).hom ≫ (𝟙 _ + (-1 : ℤ) ^ (s + 1) • T.f _)) :=
  (Pi.lift_comp_π _ _).trans <| by
    simp only [homotopyFixedPointsDCoeff_succ X T h s, resolutionD, homotopyFixedPointsCoeff]
    -- The sides now differ only in the implicit source object of the composites:
    -- `(X.homotopyFixedPoints T hT).X n` is `∏ᶜ fun s ↦ X.X (n + s)` by definition.
    rfl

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
    · simpa using hφ =≫ X.homotopyFixedPointsCoeff T hT m 0
    · simpa [hs, Preadditive.comp_add] using hφ =≫ X.homotopyFixedPointsCoeff T hT m (s + 1)
  · rintro ⟨hφ₀, hφs⟩
    ext s
    rcases s with _ | s
    · simpa using hφ₀
    · simpa [hs, Preadditive.comp_add] using hφs s

variable {X T hT}
variable {Y Z : ChainComplex C ℤ} {T' : Y ⟶ Y} {hT' : T' ≫ T' = 𝟙 Y} {T'' : Z ⟶ Z}
  {hT'' : T'' ≫ T'' = 𝟙 Z}

variable (hT hT') in
/-- The degree `n` part of the chain map `X^{hC₂} ⟶ Y^{hC₂}` induced by `f : X ⟶ Y`. -/
private noncomputable def homotopyFixedPointsMapF (f : X ⟶ Y) (n : ℤ) :
    (X.homotopyFixedPoints T hT).X n ⟶ (Y.homotopyFixedPoints T' hT').X n :=
  Limits.Pi.map fun s : ℕ ↦ f.f (n + s)

/-- The degree `n` part of the induced chain map acts on each coefficient. -/
@[reassoc (attr := simp)]
private lemma homotopyFixedPointsMapF_coeff (f : X ⟶ Y) (n : ℤ) (s : ℕ) :
    homotopyFixedPointsMapF hT hT' f n ≫ Y.homotopyFixedPointsCoeff T' hT' n s =
      X.homotopyFixedPointsCoeff T hT n s ≫ f.f (n + s) :=
  Limits.Pi.map_π (fun s : ℕ ↦ f.f (n + s)) s

variable (hT hT') in
/-- The chain map `X^{hC₂} ⟶ Y^{hC₂}` induced by a chain map `f : X ⟶ Y` commuting with the
involutions, acting on each coefficient. -/
noncomputable def homotopyFixedPointsMap (f : X ⟶ Y) (hf : T ≫ f = f ≫ T') :
    X.homotopyFixedPoints T hT ⟶ Y.homotopyFixedPoints T' hT' where
  f := homotopyFixedPointsMapF hT hT' f
  comm' n m h := by
    simp only [ComplexShape.down_Rel] at h
    have hfp (p : ℤ) : T.f p ≫ f.f p = f.f p ≫ T'.f p := by
      rw [← HomologicalComplex.comp_f, hf, HomologicalComplex.comp_f]
    ext s
    rcases s with _ | s
    · simp
    · simp [homotopyFixedPoints_d_coeff_succ _ _ _ h,
        homotopyFixedPoints_d_coeff_succ_assoc _ _ _ h, Preadditive.add_comp, Preadditive.comp_add,
        hfp, HomologicalComplex.XIsoOfEq_hom_naturality,
        HomologicalComplex.XIsoOfEq_hom_naturality_assoc]

/-- The coefficients of the chain map induced by an equivariant chain map. -/
@[reassoc (attr := simp)]
lemma homotopyFixedPointsMap_f_coeff (f : X ⟶ Y) (hf : T ≫ f = f ≫ T') (n : ℤ) (s : ℕ) :
    (homotopyFixedPointsMap hT hT' f hf).f n ≫ Y.homotopyFixedPointsCoeff T' hT' n s =
      X.homotopyFixedPointsCoeff T hT n s ≫ f.f (n + s) :=
  homotopyFixedPointsMapF_coeff f n s

/-- The induced chain map acts on the nonzero coefficient of `homotopyFixedPointsSingle`. -/
@[reassoc (attr := simp)]
lemma homotopyFixedPointsSingle_homotopyFixedPointsMap_f (f : X ⟶ Y) (hf : T ≫ f = f ≫ T')
    (n : ℤ) {A : C} (k : ℕ) (u : A ⟶ X.X (n + k)) :
    X.homotopyFixedPointsSingle T hT n k u ≫ (homotopyFixedPointsMap hT hT' f hf).f n =
      Y.homotopyFixedPointsSingle T' hT' n k (u ≫ f.f (n + k)) := by
  ext s
  obtain rfl | hs := eq_or_ne s k
  · simp
  · simp [homotopyFixedPointsSingle_coeff_of_ne _ _ _ _ hs,
      homotopyFixedPointsSingle_coeff_of_ne_assoc _ _ _ _ hs]

variable (hT) in
/-- The identity induces the identity of `X^{hC₂}`. -/
@[simp]
lemma homotopyFixedPointsMap_id :
    homotopyFixedPointsMap hT hT (𝟙 X) (by simp) = 𝟙 (X.homotopyFixedPoints T hT) := by
  ext n s
  simp

/-- The zero map induces the zero map `X^{hC₂} ⟶ Y^{hC₂}`. -/
@[simp]
lemma homotopyFixedPointsMap_zero (h : T ≫ (0 : X ⟶ Y) = 0 ≫ T') :
    homotopyFixedPointsMap hT hT' 0 h = 0 := by
  ext n s
  simp

/-- Homotopy fixed points take composites of equivariant chain maps to composites. -/
@[reassoc]
lemma homotopyFixedPointsMap_comp (f : X ⟶ Y) (hf : T ≫ f = f ≫ T') (g : Y ⟶ Z)
    (hg : T' ≫ g = g ≫ T'') :
    homotopyFixedPointsMap hT hT'' (f ≫ g) (by rw [reassoc_of% hf, hg, Category.assoc]) =
      homotopyFixedPointsMap hT hT' f hf ≫ homotopyFixedPointsMap hT' hT'' g hg := by
  ext n s
  simp

variable (X T hT) in
/-- The chain map `X^{hC₂} ⟶ X` taking a family `φ` to its coefficient `φ₀`. For
`X = Hom_R(DC, C)` it takes a symmetric structure to its underlying map `DC → C`. -/
noncomputable def homotopyFixedPointsπ : X.homotopyFixedPoints T hT ⟶ X where
  f n := X.homotopyFixedPointsCoeff T hT n 0 ≫ (X.XIsoOfEq (by simp)).hom
  comm' _ _ _ := by simp

/-- The chain map `X^{hC₂} ⟶ X` is the coefficient `φ₀`. -/
@[simp]
lemma homotopyFixedPointsπ_f (n : ℤ) :
    (X.homotopyFixedPointsπ T hT).f n =
      X.homotopyFixedPointsCoeff T hT n 0 ≫ (X.XIsoOfEq (by simp)).hom :=
  (rfl)

variable (X T hT) in
/-- The projection followed by the involution is homotopic to the projection. The homotopy
in degree `n` is the signed first coefficient `(-1)^n φ₁`. -/
noncomputable def homotopyFixedPointsπHomotopy :
    Homotopy (X.homotopyFixedPointsπ T hT ≫ T) (X.homotopyFixedPointsπ T hT) where
  hom i j := if h : i + 1 = j then
    i.negOnePow • (X.homotopyFixedPointsCoeff T hT i 1 ≫ (X.XIsoOfEq (by simpa using h)).hom)
    else 0
  zero i j hij := dite_eq_right (by simp only [ComplexShape.down_Rel] at hij; omega)
  comm i := by
    rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel i (i - 1) by simp),
      prevD_eq _ (show (ComplexShape.down ℤ).Rel (i + 1) i by simp)]
    have hsign : (i - 1).negOnePow = -i.negOnePow := by
      simp [Int.negOnePow_sub]
    simp [homotopyFixedPoints_d_coeff_succ_assoc _ _ _ (show i - 1 + 1 = i by omega),
      Linear.units_smul_comp, Linear.comp_units_smul, Preadditive.add_comp, Preadditive.comp_add,
      hsign, smul_add, smul_smul, HomologicalComplex.XIsoOfEq_hom_naturality]

/-- The degree-raising components of the projection homotopy are the signed first coefficients. -/
@[simp]
theorem homotopyFixedPointsπHomotopy_hom (i : ℤ) :
    (X.homotopyFixedPointsπHomotopy T hT).hom i (i + 1) =
      i.negOnePow • (X.homotopyFixedPointsCoeff T hT i 1 ≫ (X.XIsoOfEq (by simp)).hom) := by
  simp [homotopyFixedPointsπHomotopy]

/-- The coefficient `φ₀` is natural in equivariant chain maps. -/
@[reassoc (attr := simp)]
lemma homotopyFixedPointsMap_comp_homotopyFixedPointsπ (f : X ⟶ Y) (hf : T ≫ f = f ≫ T') :
    homotopyFixedPointsMap hT hT' f hf ≫ Y.homotopyFixedPointsπ T' hT' =
      X.homotopyFixedPointsπ T hT ≫ f := by
  ext n : 1
  simp [HomologicalComplex.XIsoOfEq_hom_naturality]

/-! ### Invariant cycles -/

variable (X T hT) in
/-- The morphism `X_n ⟶ (X^{hC₂})_n` sending `x` to the family `(x, 0, 0, …)`. On elements fixed by
the involution it is compatible with the differentials
(`ChainComplex.homotopyFixedPointsι_d`), so it sends invariant cycles to cycles. -/
noncomputable def homotopyFixedPointsι (n : ℤ) : X.X n ⟶ (X.homotopyFixedPoints T hT).X n :=
  X.homotopyFixedPointsSingle T hT n 0 (X.XIsoOfEq (by simp)).hom

/-- The coefficient `φ₀` of `(x, 0, 0, …)` is `x`. -/
@[reassoc (attr := simp)]
lemma homotopyFixedPointsι_coeff_zero (n : ℤ) :
    X.homotopyFixedPointsι T hT n ≫ X.homotopyFixedPointsCoeff T hT n 0 =
      (X.XIsoOfEq (by simp)).hom :=
  X.homotopyFixedPointsSingle_coeff_self T hT n 0 _

/-- The coefficients of `(x, 0, 0, …)` in positive positions vanish. -/
@[reassoc (attr := simp)]
lemma homotopyFixedPointsι_coeff_succ (n : ℤ) (s : ℕ) :
    X.homotopyFixedPointsι T hT n ≫ X.homotopyFixedPointsCoeff T hT n (s + 1) = 0 :=
  X.homotopyFixedPointsSingle_coeff_of_ne T hT n s.succ_ne_zero _

/-- The chain map `X^{hC₂} ⟶ X` sends `(x, 0, 0, …)` to `x`. -/
@[reassoc]
lemma homotopyFixedPointsι_homotopyFixedPointsπ_f (n : ℤ) :
    X.homotopyFixedPointsι T hT n ≫ (X.homotopyFixedPointsπ T hT).f n = 𝟙 _ := by
  simp

/-- The map `x ↦ (x, 0, 0, …)` is natural in equivariant chain maps. -/
@[reassoc (attr := simp)]
lemma homotopyFixedPointsι_homotopyFixedPointsMap_f (f : X ⟶ Y) (hf : T ≫ f = f ≫ T') (n : ℤ) :
    X.homotopyFixedPointsι T hT n ≫ (homotopyFixedPointsMap hT hT' f hf).f n =
      f.f n ≫ Y.homotopyFixedPointsι T' hT' n := by
  rw [homotopyFixedPointsι, homotopyFixedPointsι,
    homotopyFixedPointsSingle_homotopyFixedPointsMap_f, comp_homotopyFixedPointsSingle,
    HomologicalComplex.XIsoOfEq_hom_naturality]

/-- The differential of `X^{hC₂}` sends the family `(x, 0, 0, …)` of an element `x` of degree `n` to
`(d x, (-1)ⁿ (x - T x), 0, …)`. For `x` fixed by the involution this is `(d x, 0, 0, …)`. -/
@[reassoc]
lemma homotopyFixedPointsι_d {n m : ℤ} (h : m + 1 = n) :
    X.homotopyFixedPointsι T hT n ≫ (X.homotopyFixedPoints T hT).d n m =
      X.d n m ≫ X.homotopyFixedPointsι T hT m +
        n.negOnePow • (𝟙 _ - T.f n) ≫
          X.homotopyFixedPointsSingle T hT m 1 (X.XIsoOfEq (by push_cast; omega)).hom := by
  ext s
  rcases s with _ | _ | s
  · simp [homotopyFixedPointsSingle_coeff_of_ne _ _ _ _ zero_ne_one]
  · simp [homotopyFixedPoints_d_coeff_succ _ _ _ h, sub_eq_add_neg,
      HomologicalComplex.XIsoOfEq_hom_naturality]
  · simp [homotopyFixedPoints_d_coeff_succ _ _ _ h,
      homotopyFixedPointsSingle_coeff_of_ne _ _ _ _ (show s + 1 + 1 ≠ 1 by omega)]

end ChainComplex

namespace Homotopy

/-! ### Homotopies -/

variable {C : Type u} [Category.{v} C] [Preadditive C] {X Y : ChainComplex C ℤ} {T : X ⟶ X}
  {T' : Y ⟶ Y} {f g : X ⟶ Y}

/-- If `T H T' - H = G d - d G`, then `H T' = T H + T G d - d T G`. -/
private lemma hom_comp_f_eq (hT : T ≫ T = 𝟙 X) {H : Homotopy f g}
    {G : (i j : ℤ) → (X.X i ⟶ Y.X j)}
    (hG : ∀ i j k l, k + 1 = i → i + 1 = j → j + 1 = l →
      T.f i ≫ H.hom i j ≫ T'.f j - H.hom i j = G i l ≫ Y.d l j - X.d i k ≫ G k j)
    {i j k l : ℤ} (hki : k + 1 = i) (hij : i + 1 = j) (hjl : j + 1 = l) :
    H.hom i j ≫ T'.f j =
      T.f i ≫ H.hom i j + T.f i ≫ G i l ≫ Y.d l j - X.d i k ≫ T.f k ≫ G k j := by
  rw [← HomologicalComplex.f_comp_f_of_comp_eq_id_assoc hT i (H.hom i j ≫ T'.f j),
    eq_add_of_sub_eq (hG i j k l hki hij hjl),
    ← HomologicalComplex.Hom.comm_assoc]
  simp only [Preadditive.comp_add, Preadditive.comp_sub]
  abel

variable [HasProductsOfShape ℕ C] {hT : T ≫ T = 𝟙 X} {hT' : T' ≫ T' = 𝟙 Y}

/-- The coefficients of the homotopy between maps of homotopy fixed points, from degree `n` to
degree `m`: `H φ₀` in position `0` and `H φ_{s + 1} + (-1)^m G (T φ_s)` in position `s + 1`. -/
private noncomputable def homotopyFixedPointsMapCoeff (H : Homotopy f g)
    (G : (i j : ℤ) → (X.X i ⟶ Y.X j)) (n m : ℤ) :
    (s : ℕ) → ((X.homotopyFixedPoints T hT).X n ⟶ Y.X (m + s))
  | 0 => X.homotopyFixedPointsCoeff T hT n 0 ≫ H.hom _ _
  | s + 1 => X.homotopyFixedPointsCoeff T hT n (s + 1) ≫ H.hom _ _ +
      m.negOnePow • (X.homotopyFixedPointsCoeff T hT n s ≫ T.f _ ≫ G _ _)

/-- The homotopy identity for `homotopyFixedPointsMap`, in each coefficient. -/
private lemma homotopyFixedPointsMap_comm (H : Homotopy f g) (hf : T ≫ f = f ≫ T')
    (hg : T ≫ g = g ≫ T') {G : (i j : ℤ) → (X.X i ⟶ Y.X j)}
    (hG : ∀ i j k l, k + 1 = i → i + 1 = j → j + 1 = l →
      T.f i ≫ H.hom i j ≫ T'.f j - H.hom i j = G i l ≫ Y.d l j - X.d i k ≫ G k j)
    (hG' : ∀ i j, i + 2 = j → T.f i ≫ G i j ≫ T'.f j = -G i j) (n : ℤ) :
    (ChainComplex.homotopyFixedPointsMap hT hT' f hf).f n =
      (X.homotopyFixedPoints T hT).d n (n - 1) ≫ Y.homotopyFixedPointsLift T' hT' n
          (homotopyFixedPointsMapCoeff H G (n - 1) n) +
        Y.homotopyFixedPointsLift T' hT' (n + 1) (homotopyFixedPointsMapCoeff H G n (n + 1)) ≫
          (Y.homotopyFixedPoints T' hT').d (n + 1) n +
        (ChainComplex.homotopyFixedPointsMap hT hT' g hg).f n := by
  ext s
  have hc := H.comm (n + s)
  rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel (n + s) (n - 1 + s) by simp; omega),
    prevD_eq _ (show (ComplexShape.down ℤ).Rel (n + 1 + s) (n + s) by simp; omega)] at hc
  rcases s with _ | s
  · simpa [homotopyFixedPointsMapCoeff, Preadditive.comp_add] using
      X.homotopyFixedPointsCoeff T hT n 0 ≫= hc
  have hdX := X.homotopyFixedPoints_d_coeff_succ_assoc T hT (sub_add_cancel n 1)
  have hdY := Y.homotopyFixedPoints_d_coeff_succ T' hT' (rfl : n + 1 = n + 1)
  -- The transports between equal degrees are absorbed by the families `H`, `T H`, `G` and `T G`.
  have hXH {a b : ℤ} (h : a = b) (c : ℤ) := X.XIsoOfEq_hom_comp_family (H.hom · c) h
  have hXTH {a b : ℤ} (h : a = b) (c : ℤ) :=
    X.XIsoOfEq_hom_comp_family (fun i ↦ T.f i ≫ H.hom i c) h
  have hXG {a b : ℤ} (h : a = b) (c : ℤ) := X.XIsoOfEq_hom_comp_family (G · c) h
  have hXTG {a b : ℤ} (h : a = b) (c : ℤ) :=
    X.XIsoOfEq_hom_comp_family (fun i ↦ T.f i ≫ G i c) h
  have hHT := X.homotopyFixedPointsCoeff T hT n s ≫=
    hom_comp_f_eq hT hG (show n - 1 + s + 1 = n + s by ring)
      (show n + s + 1 = n + (s + 1 : ℕ) by push_cast; ring)
      (show n + (s + 1 : ℕ) + 1 = n + 1 + (s + 1 : ℕ) by ring)
  have hc' := X.homotopyFixedPointsCoeff T hT n (s + 1) ≫= hc
  simp only [Preadditive.comp_add, Preadditive.comp_sub] at hHT hc'
  rcases s with _ | s <;>
  simp only [homotopyFixedPointsMapCoeff, ChainComplex.homotopyFixedPointsMap_f_coeff,
    ChainComplex.homotopyFixedPointsLift_coeff, ChainComplex.homotopyFixedPointsLift_coeff_assoc,
    Preadditive.add_comp, Preadditive.comp_add, Category.assoc, Category.comp_id, Units.smul_def,
    Preadditive.zsmul_comp, Preadditive.comp_zsmul, hdX, hdY, hXH, hXTH, hXG, hXTG,
    HomologicalComplex.f_comp_f_of_comp_eq_id_assoc hT,
    HomologicalComplex.family_comp_XIsoOfEq_hom, HomologicalComplex.family_comp_XIsoOfEq_hom_assoc]
  · rw [hc', hHT]
    rcases Int.units_eq_one_or n.negOnePow with h | h <;>
    · simp only [ChainComplex.homotopyFixedPoints_d_coeff_zero_assoc, Nat.cast_zero, zero_add,
        add_zero, h, Int.negOnePow_succ, Units.val_neg, Units.val_one, pow_one, neg_smul, one_smul,
        smul_add, smul_neg, neg_neg, neg_sub, add_left_inj]
      abel
  · rw [hc', hHT, X.homotopyFixedPointsCoeff T hT n s ≫=
      hG' (n + s) (n + (s + 1 + 1 : ℕ)) (by push_cast; ring)]
    -- The signs are `(-1)ⁿ` and `(-1)ˢ`; in each of the four cases the terms cancel in pairs.
    rcases Int.units_eq_one_or n.negOnePow with h | h <;>
    rcases neg_one_pow_eq_or ℤ s with h' | h' <;>
    · simp only [h, h', Nat.cast_add, Nat.cast_one, pow_succ, Int.negOnePow_add, Int.negOnePow_one,
        Int.coe_negOnePow_natCast, Units.val_neg, Units.val_one, mul_neg, mul_one, neg_mul, one_mul,
        neg_neg, neg_smul, one_smul, smul_add, smul_neg, Preadditive.comp_neg, neg_sub,
        add_left_inj]
      abel

/-- **Homotopies of maps of homotopy fixed points.** Let `H` be a homotopy between equivariant
chain maps `f` and `g` from `X` to `Y`. It need not commute with the involutions, but suppose that
its failure to do so is the boundary `G d - d G` of a family `G` of degree `2` which is
anti-invariant, `T G T' = -G`. Then `f` and `g` induce homotopic maps `X^{hC₂} ⟶ Y^{hC₂}`: the
homotopy sends `φ` of degree `n` to the family with coefficients `H φ₀` and
`H φ_{s + 1} + (-1)^(n + 1) G (T φ_s)`. -/
noncomputable def homotopyFixedPointsMap (H : Homotopy f g) (hf : T ≫ f = f ≫ T')
    (hg : T ≫ g = g ≫ T') (G : (i j : ℤ) → (X.X i ⟶ Y.X j))
    (hG : ∀ i j k l, k + 1 = i → i + 1 = j → j + 1 = l →
      T.f i ≫ H.hom i j ≫ T'.f j - H.hom i j = G i l ≫ Y.d l j - X.d i k ≫ G k j)
    (hG' : ∀ i j, i + 2 = j → T.f i ≫ G i j ≫ T'.f j = -G i j) :
    Homotopy (ChainComplex.homotopyFixedPointsMap hT hT' f hf)
      (ChainComplex.homotopyFixedPointsMap hT hT' g hg) where
  hom n m := if n + 1 = m then
    Y.homotopyFixedPointsLift T' hT' m (homotopyFixedPointsMapCoeff H G n m) else 0
  zero n m h := ite_eq_right (by simpa using h)
  comm n := by
    rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel n (n - 1) by simp),
      prevD_eq _ (show (ComplexShape.down ℤ).Rel (n + 1) n by simp),
      ite_eq_left (by omega), ite_eq_left rfl]
    exact homotopyFixedPointsMap_comm H hf hg hG hG' n

section

variable (H : Homotopy f g) (hf : T ≫ f = f ≫ T') (hg : T ≫ g = g ≫ T')
  (G : (i j : ℤ) → (X.X i ⟶ Y.X j))
  (hG : ∀ i j k l, k + 1 = i → i + 1 = j → j + 1 = l →
    T.f i ≫ H.hom i j ≫ T'.f j - H.hom i j = G i l ≫ Y.d l j - X.d i k ≫ G k j)
  (hG' : ∀ i j, i + 2 = j → T.f i ≫ G i j ≫ T'.f j = -G i j)

/-- The coefficient in position `0` of the homotopy between maps of homotopy fixed points is
`H φ₀`. -/
@[reassoc (attr := simp)]
lemma homotopyFixedPointsMap_hom_coeff_zero (n m : ℤ) :
    (H.homotopyFixedPointsMap (hT := hT) (hT' := hT') hf hg G hG hG').hom n m ≫
        Y.homotopyFixedPointsCoeff T' hT' m 0 =
      X.homotopyFixedPointsCoeff T hT n 0 ≫ H.hom _ _ := by
  by_cases h : n + 1 = m
  · simp [homotopyFixedPointsMap, h, homotopyFixedPointsMapCoeff]
  · rw [Homotopy.zero _ n m (by simpa using h), H.zero _ _ (by simpa using h), Limits.zero_comp,
      Limits.comp_zero]

/-- The coefficient in position `s + 1` of the homotopy between maps of homotopy fixed points,
from degree `n` to degree `m = n + 1`, is `H φ_{s + 1} + (-1)^m G (T φ_s)`. -/
@[reassoc]
lemma homotopyFixedPointsMap_hom_coeff_succ {n m : ℤ} (h : n + 1 = m) (s : ℕ) :
    (H.homotopyFixedPointsMap (hT := hT) (hT' := hT') hf hg G hG hG').hom n m ≫
        Y.homotopyFixedPointsCoeff T' hT' m (s + 1) =
      X.homotopyFixedPointsCoeff T hT n (s + 1) ≫ H.hom _ _ +
        m.negOnePow • (X.homotopyFixedPointsCoeff T hT n s ≫ T.f _ ≫ G _ _) := by
  simp [homotopyFixedPointsMap, h, homotopyFixedPointsMapCoeff]

end

end Homotopy
