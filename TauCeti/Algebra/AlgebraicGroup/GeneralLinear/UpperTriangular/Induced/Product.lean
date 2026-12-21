/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.Product
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.MultiPlace
import Mathlib.RingTheory.MvPolynomial.Tower
import TauCeti.Combinatorics.Young.OfRowLens
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.MultiPlace.FullColumns
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.UpperTriangular.MultiInvertible
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.UpperTriangular.Product

/-!
# Dual Weyl modules of a product of general linear groups as induced modules

Let `G = ∏_τ GL(N_τ)` be a finite product of general linear groups over a commutative ring `R`,
with coordinate ring `TauCeti.GeneralLinear.Product.CoordinateRing R N`, and let `B ⊆ G` be the
product of the upper-triangular subgroups. A family `d = (d_τ)` of integer vectors gives the
character `χ_d(b) = ∏_τ ∏_i (b_τ)ᵢᵢ ^ (d_τ)ᵢ` of `B`. The **regular functions of right weight
`χ_d`** (`TauCeti.GeneralLinear.Product.rightWeightSubmodule`) are the `F` with

```text
F(g b) = χ_d(b) F(g)
```

for all points `g` of `G` and `b` of `B` with values in all commutative `R`-algebras (in the
universe of the coordinate ring): this is the identity of regular functions on `G × B`, read on
points. With `G` acting by left translation it is the module induced from the character `χ_d⁻¹`
of `B`.

For a family `μ` of Young diagrams, `μ_τ` with at most `N_τ` rows, and integers `e_τ`, this
file identifies the functions of right weight `λ_μ + e`, where `(λ_μ)_τ` is the vector of row
lengths of `μ_τ`, with the multi-place dual Weyl module of `μ` twisted by `∏_τ det_τ ^ e_τ`, over
every commutative ring:

* a polynomial `p` in the matrix coordinates has right weight `χ_d` for a family of natural
  vectors `d` only if it is a multi-place dual Weyl polynomial of column degrees `d`
  (`mem_multiDualWeylModule_of_coordinateRingMap_mem_rightWeightSubmodule`), and conversely when
  `d = λ_μ` (`coordinateRingMap_mem_rightWeightSubmodule_iff`);
* the functions of right weight `λ_μ + e` are exactly the `p ∏_τ det_τ ^ e_τ` with `p` in the
  multi-place dual Weyl module of `μ` (`mem_rightWeightSubmodule_rowLen_add_iff`), and
  `p ↦ p ∏_τ det_τ ^ e_τ` is a linear equivalence (`multiDualWeylModuleEquiv`);
* consequently they form a free module of finite rank over every commutative ring, with the basis
  of products of standard bideterminants twisted by `∏_τ det_τ ^ e_τ` (`rightWeightBasis`).

This is the several-place form of
`TauCeti.GeneralLinear.UpperTriangular.dualWeylModuleEquiv`, stated on points rather than
through a Hopf algebra structure on the coordinate ring.

## Main declarations

* `TauCeti.GeneralLinear.Product.detZPow`: the unit `∏_τ det_τ ^ e_τ` of the coordinate ring.
* `TauCeti.GeneralLinear.Product.rightWeightSubmodule`: the regular functions of right weight
  `χ_d`.
* `TauCeti.GeneralLinear.Product.mul_detZPow_mem_rightWeightSubmodule_iff`: multiplying by
  `∏_τ det_τ ^ e_τ` shifts the weight by `e`.
* `TauCeti.GeneralLinear.Product.coordinateRingMap_mem_rightWeightSubmodule_iff`: polynomial
  functions of right weight `λ_μ` are the multi-place dual Weyl polynomials of `μ`.
* `TauCeti.GeneralLinear.Product.mem_rightWeightSubmodule_rowLen_add_iff` and
  `TauCeti.GeneralLinear.Product.multiDualWeylModuleEquiv`: the functions of right weight
  `λ_μ + e`.
* `TauCeti.GeneralLinear.Product.rightWeightBasis`: their basis.

## Implementation notes

A multi-place dual Weyl polynomial has weight `λ_μ` by
`TauCeti.DualWeylModule.aeval_mul_of_mem_multiDualWeylModule`. Conversely, a polynomial function
of weight `χ_d` satisfies the semi-invariance identity at the generic point of `G` and every
invertible upper-triangular family over the Laurent polynomials on its coordinate ring, which
detects multi-place dual Weyl polynomials
(`TauCeti.DualWeylModule.mem_multiDualWeylModule_of_forall_isUnit_det_aeval_mul`). An arbitrary
regular function becomes polynomial after multiplication by a power `(∏_τ det_τ) ^ m`, which
shifts its weight by `m` at every place; a multi-place dual Weyl polynomial with `m` full columns
added at every place is divisible by `(∏_τ det_τ) ^ m`
(`TauCeti.DualWeylModule.existsUnique_eq_prod_pow_mul_of_mem_multiDualWeylModule_rowLen`).

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., II.2.1 and Proposition II.2.6.
* J. A. Green, *Polynomial Representations of GLₙ*, Chapter 4.
* C. De Concini, D. Eisenbud, C. Procesi, *Young diagrams and determinantal varieties*,
  Invent. Math. **56** (1980), 129-165.
-/

public section

open MvPolynomial Matrix
open scoped LaurentPolynomial

namespace TauCeti.GeneralLinear.Product

universe u v

variable {R : Type u} [CommRing R] {Φ : Type v} [Fintype Φ] {N : Φ → ℕ}

/-! ### Powers of the generic determinants -/

variable (R N) in
/-- The unit `∏_τ det_τ ^ e_τ` of the coordinate ring of `∏_τ GL(N_τ)`, `det_τ` the determinant
of the generic matrix at the place `τ`. -/
noncomputable def detZPow (e : Φ → ℤ) : (CoordinateRing R N)ˣ :=
  ∏ τ, (isUnit_det_genericMatrix R N τ).unit ^ e τ

/-- The unit `∏_τ det_τ ^ e_τ` is the product of the powers of the generic determinants. -/
theorem detZPow_def (e : Φ → ℤ) :
    detZPow R N e = ∏ τ, (isUnit_det_genericMatrix R N τ).unit ^ e τ := (rfl)

/-- With all exponents zero, `∏_τ det_τ ^ e_τ` is `1`. -/
@[simp]
theorem detZPow_zero : detZPow R N 0 = 1 := by
  simp [detZPow_def]

/-- `∏_τ det_τ ^ e_τ` is multiplicative in the exponents. -/
theorem detZPow_add (e e' : Φ → ℤ) :
    detZPow R N (e + e') = detZPow R N e * detZPow R N e' := by
  simp only [detZPow_def, Pi.add_apply, _root_.zpow_add, Finset.prod_mul_distrib]

/-- Negating the exponents inverts `∏_τ det_τ ^ e_τ`. -/
@[simp]
theorem detZPow_neg (e : Φ → ℤ) : detZPow R N (-e) = (detZPow R N e)⁻¹ := by
  simp only [detZPow_def, Pi.neg_apply, _root_.zpow_neg, Finset.prod_inv_distrib]

/-- For a constant natural exponent `m`, `∏_τ det_τ ^ m` is the `m`-th power of the product of
the generic determinants. -/
theorem val_detZPow_natCast (m : ℕ) :
    ((detZPow R N fun _ ↦ (m : ℤ) : (CoordinateRing R N)ˣ) : CoordinateRing R N) =
      (∏ τ, (genericMatrix R N τ).det) ^ m := by
  simp [detZPow_def, Finset.prod_pow]

/-- Evaluating `∏_τ det_τ ^ e_τ` at a point `g` gives `∏_τ det(g_τ) ^ e_τ`. -/
theorem eval_detZPow {A : Type*} [CommRing A] [Algebra R A]
    (g : ∀ τ, GL (Fin (N τ)) A) (e : Φ → ℤ) :
    eval g ((detZPow R N e : (CoordinateRing R N)ˣ) : CoordinateRing R N) =
      ((∏ τ, GeneralLinearGroup.det (g τ) ^ e τ : Aˣ) : A) := by
  have h := Units.coe_map (eval (R := R) g : CoordinateRing R N →* A) (detZPow R N e)
  rw [MonoidHom.coe_ofClass] at h
  rw [← h, detZPow_def, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun τ _ ↦ ?_
  rw [map_zpow]
  congr 1
  ext
  rw [Units.coe_map, IsUnit.unit_spec, GeneralLinearGroup.val_det_apply, MonoidHom.coe_ofClass,
    AlgHom.map_det]
  exact congrArg Matrix.det (map_genericMatrix_eval g τ)

/-! ### Regular functions of a given right weight -/

variable (R N) in
/-- The regular functions of right weight `χ_d` on `∏_τ GL(N_τ)`, for the product of the
upper-triangular subgroups: the `F` with `F(g b) = (∏_τ ∏_i (b_τ)ᵢᵢ ^ (d_τ)ᵢ) F(g)` for all
families `g` of invertible matrices and `b` of invertible upper-triangular matrices over every
commutative `R`-algebra in the universe of the coordinate ring. -/
noncomputable def rightWeightSubmodule (d : ∀ τ, Fin (N τ) → ℤ) :
    Submodule R (CoordinateRing R N) where
  carrier := {F | ∀ (A : Type (max u v)) [CommRing A] [Algebra R A]
    (g : ∀ τ, GL (Fin (N τ)) A) (b : ∀ τ, upperTriangularGroup (Fin (N τ)) A),
    eval (fun τ ↦ g τ * (b τ : GL (Fin (N τ)) A)) F =
      ((∏ τ, ∏ i, UpperTriangularGroup.diag (b τ) i ^ d τ i : Aˣ) : A) * eval g F}
  add_mem' hF hF' A _ _ g b := by
    rw [map_add, map_add, hF A g b, hF' A g b, mul_add]
  zero_mem' A _ _ g b := by
    rw [map_zero, map_zero, mul_zero]
  smul_mem' r F hF A _ _ g b := by
    rw [map_smul, map_smul, hF A g b, mul_smul_comm]

theorem mem_rightWeightSubmodule_iff {d : ∀ τ, Fin (N τ) → ℤ} {F : CoordinateRing R N} :
    F ∈ rightWeightSubmodule R N d ↔
      ∀ (A : Type (max u v)) [CommRing A] [Algebra R A]
        (g : ∀ τ, GL (Fin (N τ)) A) (b : ∀ τ, upperTriangularGroup (Fin (N τ)) A),
        eval (fun τ ↦ g τ * (b τ : GL (Fin (N τ)) A)) F =
          ((∏ τ, ∏ i, UpperTriangularGroup.diag (b τ) i ^ d τ i : Aˣ) : A) * eval g F :=
  Iff.rfl

/-- **Twisting by determinants shifts the weight.** If `F` has right weight `χ_d`, then
`F ∏_τ det_τ ^ e_τ` has right weight `χ_{d + e}`, `e_τ` added to every entry of `d_τ`. -/
theorem mul_detZPow_mem_rightWeightSubmodule {d : ∀ τ, Fin (N τ) → ℤ} {F : CoordinateRing R N}
    (hF : F ∈ rightWeightSubmodule R N d) (e : Φ → ℤ) :
    F * (detZPow R N e : CoordinateRing R N) ∈
      rightWeightSubmodule R N fun τ i ↦ d τ i + e τ := by
  intro A _ _ g b
  have hchar : (∏ τ, ∏ i, UpperTriangularGroup.diag (b τ) i ^ (d τ i + e τ) : Aˣ) =
      (∏ τ, ∏ i, UpperTriangularGroup.diag (b τ) i ^ d τ i) *
        ∏ τ, GeneralLinearGroup.det (b τ : GL (Fin (N τ)) A) ^ e τ := by
    simp only [_root_.zpow_add, Finset.prod_mul_distrib, UpperTriangularGroup.det_coe_eq_prod_diag,
      Finset.prod_zpow]
  have hdet : (∏ τ, GeneralLinearGroup.det (g τ * (b τ : GL (Fin (N τ)) A)) ^ e τ : Aˣ) =
      (∏ τ, GeneralLinearGroup.det (g τ) ^ e τ) *
        ∏ τ, GeneralLinearGroup.det (b τ : GL (Fin (N τ)) A) ^ e τ := by
    simp only [map_mul, mul_zpow, Finset.prod_mul_distrib]
  rw [map_mul, map_mul, hF A g b, eval_detZPow, eval_detZPow, hchar, hdet]
  push_cast
  ring

/-- **Twisting by determinants shifts the weight.** `F` has right weight `χ_d` exactly when
`F ∏_τ det_τ ^ e_τ` has right weight `χ_{d + e}`. -/
theorem mul_detZPow_mem_rightWeightSubmodule_iff {d : ∀ τ, Fin (N τ) → ℤ}
    {F : CoordinateRing R N} (e : Φ → ℤ) :
    F * (detZPow R N e : CoordinateRing R N) ∈
        rightWeightSubmodule R N (fun τ i ↦ d τ i + e τ) ↔
      F ∈ rightWeightSubmodule R N d := by
  refine ⟨fun hF ↦ ?_, fun hF ↦ mul_detZPow_mem_rightWeightSubmodule hF e⟩
  simpa [mul_assoc, ← Units.val_mul, ← detZPow_add] using
    mul_detZPow_mem_rightWeightSubmodule hF (-e)

/-! ### Polynomial functions -/

variable [DecidableEq Φ]

/-- **Multi-place dual Weyl polynomials are weight functions.** A multi-place dual Weyl
polynomial of the column degrees `λ_μ` given by the row lengths of a family `μ` of Young
diagrams, as a function on `∏_τ GL(N_τ)`, has right weight `χ_{λ_μ}`. -/
theorem coordinateRingMap_mem_rightWeightSubmodule {μ : Φ → YoungDiagram}
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) {p : MvPolynomial (Σ τ, Fin (N τ) × Fin (N τ)) R}
    (hp : p ∈ multiDualWeylModule R N fun τ s ↦ (μ τ).rowLen s) :
    coordinateRingMap R N p ∈ rightWeightSubmodule R N fun τ i ↦ ((μ τ).rowLen i : ℤ) := by
  intro A _ _ g b
  rw [eval_coordinateRingMap, eval_coordinateRingMap]
  have h := DualWeylModule.aeval_mul_of_mem_multiDualWeylModule hμ hp (fun τ ↦ (g τ).val)
    (B := fun τ ↦ (b τ : GL (Fin (N τ)) A).val)
    fun τ ↦ UpperTriangularGroup.isUpperTriangular (b τ)
  simp only [GeneralLinearGroup.coe_mul]
  rw [h]
  simp

/-- **Polynomial weight functions are multi-place dual Weyl polynomials.** If the function on
`∏_τ GL(N_τ)` of a polynomial `p` in the matrix coordinates has right weight `χ_d` for a family
`d` of natural vectors, then `p` is a multi-place dual Weyl polynomial of column degrees `d`. -/
theorem mem_multiDualWeylModule_of_coordinateRingMap_mem_rightWeightSubmodule
    {d : ∀ τ, Fin (N τ) → ℕ} {p : MvPolynomial (Σ τ, Fin (N τ) × Fin (N τ)) R}
    (hp : coordinateRingMap R N p ∈ rightWeightSubmodule R N fun τ i ↦ (d τ i : ℤ)) :
    p ∈ multiDualWeylModule R N d := by
  refine DualWeylModule.mem_multiDualWeylModule_of_forall_isUnit_det_aeval_mul
    (genericMatrix R N) (by rw [aeval_genericMatrix]; exact coordinateRingMap_injective R N)
    fun B hB hdet ↦ ?_
  -- Translate the generic point, with values in the Laurent polynomials over the coordinate
  -- ring, by the invertible upper-triangular family `B`.
  let g : ∀ τ, GL (Fin (N τ)) (CoordinateRing R N)[T;T⁻¹] := fun τ ↦
    GeneralLinearGroup.map LaurentPolynomial.C
      (GeneralLinearGroup.mk'' (genericMatrix R N τ) (isUnit_det_genericMatrix R N τ))
  let b : ∀ τ, upperTriangularGroup (Fin (N τ)) (CoordinateRing R N)[T;T⁻¹] := fun τ ↦
    ⟨GeneralLinearGroup.mk'' (B τ) (hdet τ), UpperTriangularGroup.mem_iff.mpr (hB τ)⟩
  have key := hp _ g b
  rw [eval_coordinateRingMap, eval_coordinateRingMap] at key
  have hgen : aeval (R := R)
      (fun q : Σ τ, Fin (N τ) × Fin (N τ) ↦ (g q.1 : Matrix _ _ _) q.2.1 q.2.2) p =
        LaurentPolynomial.C (aeval (fun q : Σ τ, Fin (N τ) × Fin (N τ) ↦
        genericMatrix R N q.1 q.2.1 q.2.2) p) := by
    rw [LaurentPolynomial.C_eq_algebraMap, ← MvPolynomial.aeval_algebraMap_apply]
    refine congrArg (aeval · p) (funext fun q ↦ ?_)
    simp [g, GeneralLinearGroup.map_apply]
  rw [hgen] at key
  refine Eq.trans ?_ (key.trans ?_)
  · refine congrArg (aeval · p) (funext fun q ↦ ?_)
    simp [g, b]
  · congr 1
    push_cast
    simp [b]

/-- **Polynomial functions of the weight of a family of Young diagrams.** The function on
`∏_τ GL(N_τ)` of a polynomial `p` in the matrix coordinates has right weight `χ_{λ_μ}` exactly
when `p` is a multi-place dual Weyl polynomial of the row lengths of `μ`. -/
theorem coordinateRingMap_mem_rightWeightSubmodule_iff {μ : Φ → YoungDiagram}
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) {p : MvPolynomial (Σ τ, Fin (N τ) × Fin (N τ)) R} :
    coordinateRingMap R N p ∈ rightWeightSubmodule R N (fun τ i ↦ ((μ τ).rowLen i : ℤ)) ↔
      p ∈ multiDualWeylModule R N fun τ s ↦ (μ τ).rowLen s :=
  ⟨mem_multiDualWeylModule_of_coordinateRingMap_mem_rightWeightSubmodule,
    coordinateRingMap_mem_rightWeightSubmodule hμ⟩

omit [DecidableEq Φ] in
/-- The product over the places of the `m`-th powers of the generic full minors is, as a
regular function, the `m`-th power of the product of the generic determinants. -/
private theorem coordinateRingMap_prod_minor_pow (m : ℕ) :
    coordinateRingMap R N
        (∏ τ : Φ, rename (Sigma.mk τ) (mvPolynomialMinor R id (Fin.castLE (le_refl (N τ)))) ^ m) =
      ((detZPow R N fun _ ↦ (m : ℤ) : (CoordinateRing R N)ˣ) : CoordinateRing R N) := by
  rw [val_detZPow_natCast, ← Finset.prod_pow, ← aeval_genericMatrix, map_prod]
  refine Finset.prod_congr rfl fun τ _ ↦ ?_
  rw [map_pow, aeval_rename]
  congr 1
  simpa [Function.comp_def] using
    aeval_mvPolynomialMinor R (genericMatrix R N τ) id (Fin.castLE (le_refl (N τ)))

/-- **The functions of right weight `λ_μ + e`.** For a family `μ` of Young diagrams, `μ_τ` with
at most `N_τ` rows, and integers `e_τ`, a regular function on `∏_τ GL(N_τ)` has right weight
`b ↦ ∏_τ ∏_i (b_τ)ᵢᵢ ^ (rowLen(μ_τ, i) + e_τ)` exactly when it is `p ∏_τ det_τ ^ e_τ` for a
multi-place dual Weyl polynomial `p` of the row lengths of `μ`. -/
theorem mem_rightWeightSubmodule_rowLen_add_iff {μ : Φ → YoungDiagram}
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) (e : Φ → ℤ) {F : CoordinateRing R N} :
    F ∈ rightWeightSubmodule R N (fun τ i ↦ (μ τ).rowLen i + e τ) ↔
      ∃ p ∈ multiDualWeylModule R N (fun τ s ↦ (μ τ).rowLen s),
        coordinateRingMap R N p * (detZPow R N e : CoordinateRing R N) = F := by
  refine ⟨fun hF ↦ ?_, ?_⟩
  swap
  · rintro ⟨p, hp, rfl⟩
    exact mul_detZPow_mem_rightWeightSubmodule
      (coordinateRingMap_mem_rightWeightSubmodule hμ hp) e
  -- Untwist: `G = F ∏_τ det_τ ^ (-e_τ)` has weight `λ_μ`.
  have hG := (mul_detZPow_mem_rightWeightSubmodule_iff (d := fun τ i ↦ ((μ τ).rowLen i : ℤ))
    (F := F * (detZPow R N (-e) : CoordinateRing R N)) e).mp (by
      rwa [mul_assoc, ← Units.val_mul, ← detZPow_add, neg_add_cancel, detZPow_zero,
        Units.val_one, mul_one])
  -- Clear the denominator: `G (∏_τ det_τ) ^ m` is the function of a polynomial `p₀`.
  obtain ⟨m, p₀, hp₀⟩ := exists_mul_prod_det_pow_eq R N (F * (detZPow R N (-e) : _))
  rw [← val_detZPow_natCast] at hp₀
  -- `p₀` is a dual Weyl polynomial for `μ` with `m` full columns added at every place.
  have hν (τ : Φ) : Antitone fun i : Fin (N τ) ↦ (μ τ).rowLen i + m :=
    fun i j hij ↦ Nat.add_le_add_right ((μ τ).rowLen_anti _ _ hij) m
  have hrow (τ : Φ) (i : Fin (N τ)) :
      (YoungDiagram.ofRowLensFin _ (hν τ)).rowLen i = (μ τ).rowLen i + m :=
    YoungDiagram.rowLen_ofRowLensFin _ (hν τ) i
  have hp₀mem : p₀ ∈ multiDualWeylModule R N
      fun τ s ↦ (YoungDiagram.ofRowLensFin _ (hν τ)).rowLen s := by
    refine mem_multiDualWeylModule_of_coordinateRingMap_mem_rightWeightSubmodule ?_
    rw [← hp₀]
    convert mul_detZPow_mem_rightWeightSubmodule hG (fun _ ↦ (m : ℤ)) using 2
    funext τ i
    simp [hrow]
  -- Divide `p₀` by `(∏_τ det_τ) ^ m`.
  obtain ⟨q, hq, -⟩ :=
    DualWeylModule.existsUnique_eq_prod_pow_mul_of_mem_multiDualWeylModule_rowLen R hμ
      (fun τ ↦ YoungDiagram.colLen_zero_ofRowLensFin_le _ (hν τ)) (d := fun _ ↦ m)
      (fun τ i hi ↦ hrow τ ⟨i, hi⟩) (fun τ ↦ le_refl (N τ)) hp₀mem
  have hFq : F * (detZPow R N (-e) : CoordinateRing R N) = coordinateRingMap R N q :=
    (Units.mul_left_inj (detZPow R N fun _ ↦ (m : ℤ))).mp <| by
      rw [hp₀, hq, map_mul, coordinateRingMap_prod_minor_pow, mul_comm]
  refine ⟨q, q.property, ?_⟩
  rw [← hFq, mul_assoc, ← Units.val_mul, ← detZPow_add, neg_add_cancel, detZPow_zero,
    Units.val_one, mul_one]

/-! ### The comparison with the multi-place dual Weyl modules -/

/-- **The functions of right weight `λ_μ + e` form a multi-place dual Weyl module.** For a family
`μ` of Young diagrams, `μ_τ` with at most `N_τ` rows, and integers `e_τ`, the multi-place dual
Weyl module of the row lengths of `μ` is linearly equivalent to the regular functions on
`∏_τ GL(N_τ)` of right weight `b ↦ ∏_τ ∏_i (b_τ)ᵢᵢ ^ (rowLen(μ_τ, i) + e_τ)`, by
`p ↦ p ∏_τ det_τ ^ e_τ`. -/
noncomputable def multiDualWeylModuleEquiv {μ : Φ → YoungDiagram}
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) (e : Φ → ℤ) :
    multiDualWeylModule R N (fun τ (s : Fin (N τ)) ↦ (μ τ).rowLen s) ≃ₗ[R]
      rightWeightSubmodule R N (fun τ i ↦ (μ τ).rowLen i + e τ) :=
  LinearEquiv.ofBijective
    (((LinearMap.mulRight R (detZPow R N e : CoordinateRing R N)).comp
        ((coordinateRingMap R N).toLinearMap.comp (Submodule.subtype _))).codRestrict _
      fun p ↦ (mem_rightWeightSubmodule_rowLen_add_iff hμ e).mpr ⟨p, p.property, rfl⟩)
    ⟨fun _ _ h ↦ Subtype.ext <| coordinateRingMap_injective R N <|
        (Units.mul_left_inj _).mp (congrArg Subtype.val h),
      fun F ↦
        let ⟨p, hp, hpF⟩ := (mem_rightWeightSubmodule_rowLen_add_iff hμ e).mp F.property
        ⟨⟨p, hp⟩, Subtype.ext hpF⟩⟩

/-- The comparison `multiDualWeylModuleEquiv` sends a multi-place dual Weyl polynomial `p` to
the function `p ∏_τ det_τ ^ e_τ`. -/
@[simp]
theorem coe_multiDualWeylModuleEquiv_apply {μ : Φ → YoungDiagram}
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) (e : Φ → ℤ)
    (p : multiDualWeylModule R N (fun τ (s : Fin (N τ)) ↦ (μ τ).rowLen s)) :
    (multiDualWeylModuleEquiv hμ e p : CoordinateRing R N) =
      coordinateRingMap R N p * (detZPow R N e : CoordinateRing R N) :=
  (rfl)

/-- The inverse of the comparison `multiDualWeylModuleEquiv` sends a function `F` to the
polynomial whose function is `F ∏_τ det_τ ^ (-e_τ)`. -/
@[simp]
theorem coordinateRingMap_multiDualWeylModuleEquiv_symm_apply {μ : Φ → YoungDiagram}
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) (e : Φ → ℤ)
    (F : rightWeightSubmodule R N (fun τ i ↦ (μ τ).rowLen i + e τ)) :
    coordinateRingMap R N ((multiDualWeylModuleEquiv hμ e).symm F) =
      F * (detZPow R N (-e) : CoordinateRing R N) := by
  have hF := congrArg Subtype.val ((multiDualWeylModuleEquiv hμ e).apply_symm_apply F)
  rw [coe_multiDualWeylModuleEquiv_apply] at hF
  rw [← hF, mul_assoc, ← Units.val_mul, ← detZPow_add, add_neg_cancel, detZPow_zero,
    Units.val_one, mul_one]

/-- **The standard basis of the functions of right weight `λ_μ + e`**, over every commutative
ring: the products over the places of the standard bideterminants of the families of bounded
semistandard tableaux of shapes `μ_τ`, times `∏_τ det_τ ^ e_τ`. -/
noncomputable def rightWeightBasis {μ : Φ → YoungDiagram} (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ)
    (e : Φ → ℤ) :
    Module.Basis (∀ τ, BoundedSSYT (N τ) (μ τ)) R
      (rightWeightSubmodule R N (fun τ i ↦ (μ τ).rowLen i + e τ)) :=
  (DualWeylModule.multiStandardBasis R N hμ).map (multiDualWeylModuleEquiv hμ e)

/-- The basis vector of `rightWeightBasis` at a family `T` of tableaux is the product of the
standard bideterminants of the `T_τ`, times `∏_τ det_τ ^ e_τ`. -/
@[simp]
theorem coe_rightWeightBasis {μ : Φ → YoungDiagram} (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ)
    (e : Φ → ℤ) (T : ∀ τ, BoundedSSYT (N τ) (μ τ)) :
    (rightWeightBasis (R := R) hμ e T : CoordinateRing R N) =
      coordinateRingMap R N (∏ τ, rename (Sigma.mk τ)
        (DualWeylModule.bideterminant R (μ τ) (hμ τ) (DualWeylModule.ssytFilling (T τ)))) *
        (detZPow R N e : CoordinateRing R N) := by
  rw [rightWeightBasis, Module.Basis.map_apply, coe_multiDualWeylModuleEquiv_apply,
    DualWeylModule.coe_multiStandardBasis]

end TauCeti.GeneralLinear.Product
