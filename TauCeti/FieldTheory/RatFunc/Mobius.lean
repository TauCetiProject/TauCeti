/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import TauCeti.FieldTheory.RatFunc.Automorphism
public import TauCeti.FieldTheory.RatFunc.Basic
public import TauCeti.FieldTheory.RatFunc.Degree
public import TauCeti.Algebra.Polynomial.Homogenize.Substitution
-- Non-public: the nonzero determinant of a generator of `k(X)`, in the proofs only.
import Mathlib.Algebra.Polynomial.AlgebraMap
import TauCeti.Algebra.Polynomial.RingDivision
-- Non-public: `Matrix.GeneralLinearGroup.mem_center_iff_entries` identifies the kernel of the
-- action below with the centre of `GL₂(k)`, in the proofs only.
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Center.FinTwo
-- Non-public: finiteness and order of `PGL₂` over a finite field, read through
-- `TauCeti.RatFunc.pglEquivAlgEquiv` in the proofs only.
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.Card
-- Non-public: `TauCeti.GL2WeylElement`, the matrix of `t ↦ 1 / t`, in the proofs only.
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Bruhat

/-!
# Linear fractional transformations of the rational function field

Four elements `a, b, c, d` of an integral domain `k` with `a d - b c ≠ 0` give the linear fractional
transformation `(a X + b) / (c X + d)` of `k(X)`. The inverse linear fractional formula recovers
`X` from it. When `k` is a field, it is a transcendental generator of `k(X)` over `k` and
therefore the image of `X` under an automorphism of `k(X)` over `k`.

Over a field `k`, the coefficients form an invertible `2 × 2` matrix, and conversely every
invertible `2 × 2` matrix over `k` has nonzero determinant, so the construction applies to `GL₂(k)`.

## Main definitions

* `TauCeti.RatFunc.mobiusOf`: the linear fractional transformation of four coefficients, with its
  defining equation `mobiusOf_def`.
* `TauCeti.RatFunc.mobiusAutOf`: the automorphism of `k(X)` sending `X` to it.
* `Matrix.GeneralLinearGroup.mobius` (with `Matrix.GeneralLinearGroup.mobius_def`) and
  `Matrix.GeneralLinearGroup.mobiusAut`: the same for an invertible matrix.
* `TauCeti.RatFunc.mobiusAutHom`: the group homomorphism `GL₂(k) →* Aut(k(X)/k)`.
* `TauCeti.RatFunc.pglEquivAlgEquiv`: the isomorphism `PGL₂(k) ≃* Aut(k(X)/k)`, evaluated on a
  class of matrices by `Matrix.GeneralLinearGroup.pglEquivAlgEquiv_mk`.
* `TauCeti.RatFunc.rescale`: the action of units by substitution of `q X` for `X`.
* `TauCeti.RatFunc.translationAut`: the translation `X ↦ X + b`.
* `Units.ratFuncInversionAut`: the inversion `X ↦ q / X` for a unit `q`, an involution.
* `TauCeti.RatFunc.branchPointAut`: the homomorphism `Perm (Fin 3) →* Aut(k(X)/k)` of the six
  substitutions `X`, `1 - X`, `X / (X - 1)`, `1 / X`, `(X - 1) / X` and `1 / (1 - X)` permuting
  `0, 1, ∞`, with its values at `X` on the five nonidentity permutations
  (`TauCeti.RatFunc.branchPointAut_swap_zero_one_X` and its siblings).

## Main results

* `TauCeti.RatFunc.transcendental_mobiusOf` and `TauCeti.RatFunc.adjoin_mobiusOf_eq_top`: a linear
  fractional transformation is a transcendental generator of `k(X)`.
* `TauCeti.RatFunc.X_eq_div_mobiusOf`: the inverse coefficient matrix recovers `X`.
* `TauCeti.RatFunc.exists_mobiusOf_eq_of_adjoin_eq_top`: every generator of `k(X)` over `k` is a
  linear fractional transformation.
* `Matrix.GeneralLinearGroup.mobiusAut_mobius` and `TauCeti.RatFunc.mobiusAutHom`: substitution
  composes the coefficient matrices in the opposite order, so inversion gives a group
  homomorphism `GL₂(k) →* Aut(k(X)/k)`.
* `Matrix.GeneralLinearGroup.mul_algebraMap_mobius` and
  `Matrix.GeneralLinearGroup.pow_mul_aeval_algebraMap_mobius`: in a `k(X)`-algebra, the image `m`
  of `(a X + b) / (c X + d)` satisfies `a x + b = (c x + d) m`, and clearing the denominator of
  `p(m)` gives the homogeneous substitution of the matrix into `p`, evaluated at `x`.
* `Matrix.GeneralLinearGroup.mobiusAut_mobiusAut` and `Matrix.GeneralLinearGroup.mobiusAut_inv`:
  substituting `B` and then `A` is substituting `B * A`, and `A⁻¹` gives the inverse automorphism.
* `Matrix.GeneralLinearGroup.mobiusAut_algebraMap_eq_div` and
  `Matrix.GeneralLinearGroup.mobiusAut_algebraMap_div_algebraMap`: a polynomial of degree at most
  `n` becomes its homogeneous substitution divided by `(c X + d) ^ n`, and a quotient of two such
  polynomials becomes the quotient of their substitutions
  (`Matrix.GeneralLinearGroup.mobiusAut_eq_div_homogSubst` for `num f / denom f`).
* `Matrix.GeneralLinearGroup.mapDegree_mobiusAut`: substitution preserves the map degree.
* `TauCeti.RatFunc.branchPointAut_swap_zero_two_algebraMap_eq_div` and
  `TauCeti.RatFunc.branchPointAut_swap_zero_two_algebraMap_div_algebraMap`: the substitution
  `X ↦ 1 / X` carries a polynomial of degree at most `d` to the quotient of its reflection by
  `X ^ d`, and a quotient of two such polynomials to the quotient of their reflections.
* `TauCeti.RatFunc.mul_self_eq_one_of_eq_C_mul_X_zpow_mul_branchPointAut`: a nonzero `f` with
  `f(X) = c X ^ m f(1 / X)` has `c * c = 1`.
* `TauCeti.RatFunc.mobiusAutHom_surjective` and `TauCeti.RatFunc.ker_mobiusAutHom`: every
  automorphism of `k(X)` over `k` is a linear fractional transformation, and the kernel of
  `mobiusAutHom` is the centre of `GL₂(k)`.
* `TauCeti.RatFunc.infinite_algEquiv`: over an infinite field the translations already make
  `Aut(k(X)/k)` infinite.
* `TauCeti.RatFunc.finite_algEquiv` and `TauCeti.RatFunc.infinite_algEquiv_iff`: over a finite
  field `Aut(k(X)/k) ≅ PGL₂(k)` is finite, so it is infinite exactly when `k` is.
* `TauCeti.RatFunc.card_algEquiv`: over a field with `q` elements, `Aut(k(X)/k)` has order
  `q³ - q` (over an infinite field both sides are `0`).

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Exercise 1.2.
* E. Girondo and G. González-Diez, *Introduction to Compact Riemann Surfaces and Dessins
  d'Enfants*, LMS Student Texts 79, Cambridge University Press, 2012, §4.4, and S. K. Lando and
  A. K. Zvonkin, *Graphs on Surfaces and Their Applications*, Encyclopaedia of Mathematical
  Sciences 141, Springer, 2004, §1.5, for the six transformations permuting `0, 1, ∞`.
* AxiomMath/EnumerativeCombinatorics (Colin Defant, Apache 2.0), commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`: the statement of
  `TauCeti.RatFunc.branchPointAut_swap_zero_two_algebraMap_eq_div` is adapted from
  `ratFuncInvX_algebraMap_eq_div` in
  `EnumerativeCombinatorics/RationalSeries/Reciprocity.lean`.
-/

public section

open scoped MatrixGroups Polynomial

namespace TauCeti.RatFunc

open _root_.RatFunc

variable {K : Type*}

section Domain

variable [CommRing K] [IsDomain K]

section MobiusOf

variable (a b c d : K)

/-- The **linear fractional transformation** `(a X + b) / (c X + d)` of `k(X)`. -/
noncomputable def mobiusOf : RatFunc K := (C a * X + C b) / (C c * X + C d)

/-- The defining equation of `mobiusOf`. -/
theorem mobiusOf_def : mobiusOf a b c d = (C a * X + C b) / (C c * X + C d) := (rfl)

variable {a b c d} (hdet : a * d - b * c ≠ 0)
include hdet

/-- The denominator of a linear fractional transformation with invertible coefficients is
nonzero. -/
theorem mobiusOf_den_ne_zero : C c * X + C d ≠ 0 := fun h ↦ by
  obtain ⟨rfl, rfl⟩ := C_mul_X_add_C_eq_zero_iff.mp h
  exact hdet (by ring)

omit hdet in
/-- Clearing the denominator of a linear fractional transformation, whenever the denominator is
nonzero. -/
theorem mobiusOf_mul_den (hD : (C c * X + C d : RatFunc K) ≠ 0) :
    mobiusOf a b c d * (C c * X + C d) = C a * X + C b :=
  div_mul_cancel₀ _ hD

omit hdet in
/-- The coefficient `a - c · m` scaled by the denominator is the determinant. When the denominator
vanishes, `c = d = 0` and both sides are `0`. -/
theorem sub_mul_mobiusOf_mul_den :
    (C a - C c * mobiusOf a b c d) * (C c * X + C d) = C (a * d - b * c) := by
  by_cases hD : (C c * X + C d : RatFunc K) = 0
  · obtain ⟨rfl, rfl⟩ := C_mul_X_add_C_eq_zero_iff.mp hD
    simp
  · have h : mobiusOf a b c d * (C c * X + C d) = C a * X + C b := by
      rw [mobiusOf_def]
      exact div_mul_cancel₀ _ hD
    rw [map_sub, map_mul, map_mul]
    linear_combination (-(C c)) * h

/-- **The coefficient `a - c · m` is nonzero**, being the determinant over the denominator. -/
theorem sub_mul_mobiusOf_ne_zero : C a - C c * mobiusOf a b c d ≠ 0 := by
  intro h0
  refine ((map_eq_zero_iff C C_injective).not.mpr hdet) ?_
  rw [← sub_mul_mobiusOf_mul_den, h0, zero_mul]

omit hdet in
/-- **The adjugate coefficient identity** `X · (a - c · m) = d · m - b`, whenever the denominator
is nonzero: both sides are the determinant times `X` over the denominator. No hypothesis on the
determinant is needed; `X_eq_div_mobiusOf` uses it to divide and so recover `X` from `m`. -/
theorem X_mul_sub_mul_mobiusOf (hD : (C c * X + C d : RatFunc K) ≠ 0) :
    (X : RatFunc K) * (C a - C c * mobiusOf a b c d) = C d * mobiusOf a b c d - C b := by
  refine mul_right_cancel₀ hD ?_
  have h := mobiusOf_mul_den (a := a) (b := b) hD
  linear_combination (-(C c * X + C d)) * h

/-- **`X` is a linear fractional transformation of `m`**, by the inverse coefficient matrix. -/
theorem X_eq_div_mobiusOf :
    (X : RatFunc K) =
      (C d * mobiusOf a b c d - C b) / (C a - C c * mobiusOf a b c d) :=
  (eq_div_iff (sub_mul_mobiusOf_ne_zero hdet)).mpr
    (X_mul_sub_mul_mobiusOf (mobiusOf_den_ne_zero hdet))

/-- **A linear fractional transformation is transcendental**: its inverse formula expresses
`X` in terms of it and the constants. -/
theorem transcendental_mobiusOf : Transcendental K (mobiusOf a b c d) := by
  intro halg
  apply transcendental_X (K := K)
  rw [X_eq_div_mobiusOf hdet, div_eq_mul_inv]
  have hC (x : K) : IsAlgebraic K (C x : RatFunc K) := by
    simpa only [algebraMap_eq_C] using isAlgebraic_algebraMap (A := RatFunc K) x
  exact ((hC d).mul halg |>.sub (hC b)).mul (((hC a).sub ((hC c).mul halg)).inv)

/-- A nonzero linear expression in a Möbius transformation is nonzero. -/
theorem mul_mobiusOf_add_ne_zero (c' d' : K) (hcd' : c' ≠ 0 ∨ d' ≠ 0) :
    C c' * mobiusOf a b c d + C d' ≠ 0 := by
  intro h0
  apply C_mul_X_add_C_ne_zero hcd'
  have hpoly : (Polynomial.C c' * Polynomial.X + Polynomial.C d' : Polynomial K) = 0 :=
    (transcendental_iff.mp (transcendental_mobiusOf hdet)) _
      (by simpa [← algebraMap_eq_C] using h0)
  simpa using congrArg (algebraMap (Polynomial K) (RatFunc K)) hpoly

/-- **A linear fractional transformation is the identity exactly for a scalar coefficient
matrix**: `(a X + b) / (c X + d) = X` if and only if `b = 0`, `c = 0` and `a = d`. -/
theorem mobiusOf_eq_X_iff : mobiusOf a b c d = X ↔ b = 0 ∧ c = 0 ∧ a = d := by
  constructor
  · intro h
    rw [mobiusOf_def, div_eq_iff (mobiusOf_den_ne_zero hdet)] at h
    have hpoly : (Polynomial.C a * Polynomial.X + Polynomial.C b : Polynomial K) =
        Polynomial.C c * Polynomial.X ^ 2 + Polynomial.C d * Polynomial.X := by
      refine algebraMap_injective K ?_
      simp only [map_add, map_mul, map_pow, algebraMap_C, algebraMap_X]
      linear_combination h
    refine ⟨?_, ?_, ?_⟩
    · simpa using congrArg (fun p : Polynomial K ↦ p.coeff 0) hpoly
    · simpa using (congrArg (fun p : Polynomial K ↦ p.coeff 2) hpoly).symm
    · simpa using congrArg (fun p : Polynomial K ↦ p.coeff 1) hpoly
  · rintro ⟨rfl, rfl, rfl⟩
    have ha : a ≠ 0 := by
      intro h
      rw [h] at hdet
      simp at hdet
    simp [mobiusOf_def, (map_eq_zero_iff C C_injective).not.mpr ha]

omit hdet in
/-- Multiplying a linear expression in a Möbius transformation by its denominator multiplies
its coefficient row by the coefficient matrix, whenever the denominator is nonzero. -/
theorem mul_mobiusOf_add_mul_den (hD : (C c * X + C d : RatFunc K) ≠ 0) (c' d' : K) :
    (C c' * mobiusOf a b c d + C d') * (C c * X + C d) =
      C (c' * a + d' * c) * X + C (c' * b + d' * d) := by
  have hm := mobiusOf_mul_den (a := a) (b := b) hD
  simp only [map_add, map_mul]
  linear_combination (C c') * hm

end MobiusOf

/-- A translation `X + c` is a linear fractional transformation. -/
@[simp]
theorem mobiusOf_one_zero_one (c : K) : mobiusOf 1 c 0 1 = X + C c := by
  simp [mobiusOf_def]

end Domain

end TauCeti.RatFunc

namespace Matrix.GeneralLinearGroup

open RatFunc TauCeti.RatFunc

/-- **The denominator of a scalar multiple**: if `B = A λ` for a scalar `λ`, then the
denominators satisfy `c' x + d' = λ (c x + d)` in any commutative `k`-algebra. -/
theorem algebraMap_mul_add_of_eq_mul_scalar {K R : Type*} [CommRing K] [CommRing R]
    [Algebra K R] (A : GL (Fin 2) K) (x : R) {B : GL (Fin 2) K} {l : Kˣ}
    (hl : B = A * scalar (Fin 2) l) :
    algebraMap K R ((B : Matrix (Fin 2) (Fin 2) K) 1 0) * x +
        algebraMap K R ((B : Matrix (Fin 2) (Fin 2) K) 1 1) =
      algebraMap K R (l : K) * (algebraMap K R ((A : Matrix (Fin 2) (Fin 2) K) 1 0) * x +
        algebraMap K R ((A : Matrix (Fin 2) (Fin 2) K) 1 1)) := by
  simp only [hl, Units.val_mul, coe_scalar, Matrix.scalar_apply, Matrix.mul_diagonal, map_mul]
  ring

variable {K : Type*} [CommRing K] [IsDomain K]

variable (A : GL (Fin 2) K)

/-- The **linear fractional transformation of an invertible matrix** `A = !![a, b; c, d]`. -/
noncomputable def mobius : RatFunc K :=
  mobiusOf ((A : Matrix (Fin 2) (Fin 2) K) 0 0) ((A : Matrix (Fin 2) (Fin 2) K) 0 1)
    ((A : Matrix (Fin 2) (Fin 2) K) 1 0) ((A : Matrix (Fin 2) (Fin 2) K) 1 1)

/-- The defining equation of `mobius`. -/
theorem mobius_def : mobius A =
    mobiusOf ((A : Matrix (Fin 2) (Fin 2) K) 0 0) ((A : Matrix (Fin 2) (Fin 2) K) 0 1)
      ((A : Matrix (Fin 2) (Fin 2) K) 1 0) ((A : Matrix (Fin 2) (Fin 2) K) 1 1) := (rfl)

/-- The identity matrix gives the identity transformation. -/
@[simp]
theorem mobius_one : mobius (1 : GL (Fin 2) K) = X := by
  rw [mobius, mobiusOf]
  simp

section Algebra

variable {L : Type*} [CommRing L] [Algebra K L] [Algebra (RatFunc K) L]
  [IsScalarTower K (RatFunc K) L]

/-- In a `k(X)`-algebra, the image `m` of the linear fractional transformation
`(a X + b) / (c X + d)` satisfies `a x + b = (c x + d) m`, for `x` the image of `X`. -/
theorem mul_algebraMap_mobius :
    algebraMap K L ((A : Matrix (Fin 2) (Fin 2) K) 0 0) * algebraMap (RatFunc K) L X +
        algebraMap K L ((A : Matrix (Fin 2) (Fin 2) K) 0 1) =
      (algebraMap K L ((A : Matrix (Fin 2) (Fin 2) K) 1 0) * algebraMap (RatFunc K) L X +
        algebraMap K L ((A : Matrix (Fin 2) (Fin 2) K) 1 1)) *
        algebraMap (RatFunc K) L (mobius A) := by
  have hdet := A.det_ne_zero
  rw [Matrix.det_fin_two] at hdet
  have h := mobiusOf_mul_den (a := (A : Matrix (Fin 2) (Fin 2) K) 0 0)
    (b := (A : Matrix (Fin 2) (Fin 2) K) 0 1) (mobiusOf_den_ne_zero hdet)
  simp only [IsScalarTower.algebraMap_apply K (RatFunc K) L, RatFunc.algebraMap_eq_C, ← map_mul,
    ← map_add]
  rw [mobius_def, mul_comm _ (mobiusOf _ _ _ _), h]

/-- In a nontrivial `k(X)`-algebra, the image `c x + d` of the denominator of a linear fractional
transformation is nonzero. -/
theorem algebraMap_mul_add_ne_zero [Nontrivial L] :
    algebraMap K L ((A : Matrix (Fin 2) (Fin 2) K) 1 0) * algebraMap (RatFunc K) L X +
      algebraMap K L ((A : Matrix (Fin 2) (Fin 2) K) 1 1) ≠ 0 := by
  have hdet := A.det_ne_zero
  rw [Matrix.det_fin_two] at hdet
  simp only [IsScalarTower.algebraMap_apply K (RatFunc K) L, RatFunc.algebraMap_eq_C, ← map_mul,
    ← map_add]
  exact (map_ne_zero_iff _ (algebraMap (RatFunc K) L).injective).mpr (mobiusOf_den_ne_zero hdet)

/-- **Clearing the denominator of a substitution**: for `p` of degree at most `n`,
`(c x + d) ^ n p(m) = (p ∘ₙ A)(x)` in a `k(X)`-algebra, where `x` is the image of `X` and `m` the
image of `(a X + b) / (c X + d)`. -/
theorem pow_mul_aeval_algebraMap_mobius {p : K[X]} {n : ℕ} (hp : p.natDegree ≤ n) :
    (algebraMap K L ((A : Matrix (Fin 2) (Fin 2) K) 1 0) * algebraMap (RatFunc K) L X +
        algebraMap K L ((A : Matrix (Fin 2) (Fin 2) K) 1 1)) ^ n *
        Polynomial.aeval (algebraMap (RatFunc K) L (mobius A)) p =
      algebraMap (RatFunc K) L (algebraMap K[X] (RatFunc K) (p.homogSubst n A)) := by
  rw [← RatFunc.aeval_X_left_eq_algebraMap, ← Polynomial.aeval_algebraMap_apply,
    Polynomial.aeval_homogSubst_of_eq_mul hp _ (mul_algebraMap_mobius A)]

end Algebra

end Matrix.GeneralLinearGroup

namespace TauCeti.RatFunc

open _root_.RatFunc

variable {K : Type*}

section Field

variable [Field K]

section MobiusOf

variable {a b c d : K} (hdet : a * d - b * c ≠ 0)
include hdet

/-- **A linear fractional transformation generates `k(X)`**, since `X` is a linear fractional
transformation of it. -/
theorem adjoin_mobiusOf_eq_top : IntermediateField.adjoin K {mobiusOf a b c d} = ⊤ := by
  refine top_le_iff.mp ?_
  rw [← adjoin_X]
  refine IntermediateField.adjoin_simple_le_iff.mpr ?_
  rw [X_eq_div_mobiusOf hdet]
  simp only [← algebraMap_eq_C]
  exact div_mem
    (sub_mem (mul_mem (IntermediateField.algebraMap_mem _ _)
      (IntermediateField.mem_adjoin_simple_self _ _)) (IntermediateField.algebraMap_mem _ _))
    (sub_mem (IntermediateField.algebraMap_mem _ _)
      (mul_mem (IntermediateField.algebraMap_mem _ _)
        (IntermediateField.mem_adjoin_simple_self _ _)))

/-- **The automorphism of `k(X)` given by a linear fractional transformation**: the automorphism
sending `X` to `(a X + b) / (c X + d)`. -/
noncomputable def mobiusAutOf : RatFunc K ≃ₐ[K] RatFunc K :=
  algEquivOfAdjoinEqTop (adjoin_mobiusOf_eq_top hdet)

@[simp]
theorem mobiusAutOf_X : mobiusAutOf hdet X = mobiusOf a b c d :=
  algEquivOfAdjoinEqTop_X _

/-- **A linear fractional transformation gives the identity automorphism exactly for a scalar
coefficient matrix.** -/
theorem mobiusAutOf_eq_one_iff : mobiusAutOf hdet = 1 ↔ b = 0 ∧ c = 0 ∧ a = d := by
  rw [← mobiusOf_eq_X_iff hdet]
  refine ⟨fun h ↦ ?_, fun h ↦ algEquiv_ext (by rw [mobiusAutOf_X, h, AlgEquiv.one_apply])⟩
  rw [← mobiusAutOf_X hdet, h, AlgEquiv.one_apply]

section Comp

variable (a' b' c' d' : K)

/-- **Substitution composes linear fractional transformations by multiplying their coefficient
matrices in the opposite order.** Only the inner transformation needs an invertible coefficient
matrix; the outer coefficients may be arbitrary. -/
theorem mobiusAutOf_mobiusOf :
    mobiusAutOf hdet (mobiusOf a' b' c' d') =
      mobiusOf (a' * a + b' * c) (a' * b + b' * d) (c' * a + d' * c) (c' * b + d' * d) := by
  rw [mobiusOf_def, map_div₀]
  simp only [map_add, map_mul, ← algebraMap_eq_C, AlgEquiv.commutes, mobiusAutOf_X]
  simp only [algebraMap_eq_C]
  rw [← mul_div_mul_right _ _ (mobiusOf_den_ne_zero hdet),
    mul_mobiusOf_add_mul_den (mobiusOf_den_ne_zero hdet),
    mul_mobiusOf_add_mul_den (mobiusOf_den_ne_zero hdet), mobiusOf_def]

end Comp

end MobiusOf

end Field

end TauCeti.RatFunc

namespace Matrix.GeneralLinearGroup

open RatFunc TauCeti.RatFunc

variable {K : Type*} [Field K] (A : GL (Fin 2) K)

/-- The automorphism of `k(X)` given by an invertible matrix. -/
noncomputable def mobiusAut : RatFunc K ≃ₐ[K] RatFunc K :=
  mobiusAutOf (by simpa only [Matrix.det_fin_two] using A.det_ne_zero)

@[simp]
theorem mobiusAut_X : mobiusAut A X = mobius A :=
  mobiusAutOf_X _

/-- **Substituting one linear fractional transformation into another multiplies the matrices in
the opposite order.** -/
theorem mobiusAut_mobius (B : GL (Fin 2) K) : mobiusAut A (mobius B) = mobius (B * A) := by
  rw [mobiusAut, mobius_def, mobius_def, mobiusAutOf_mobiusOf]
  simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

/-- **The identity automorphism comes exactly from the central matrices.** -/
theorem mobiusAut_eq_one_iff : mobiusAut A = 1 ↔ A ∈ Subgroup.center (GL (Fin 2) K) := by
  rw [mobiusAut, mobiusAutOf_eq_one_iff, Matrix.GeneralLinearGroup.mem_center_iff_entries]

/-- **Substitution composes the automorphisms of linear fractional transformations in the opposite
order**: substituting `B` and then `A` is substituting `B * A`. -/
theorem mobiusAut_mobiusAut (B : GL (Fin 2) K) (f : RatFunc K) :
    mobiusAut A (mobiusAut B f) = mobiusAut (B * A) f := by
  have h : (mobiusAut B).trans (mobiusAut A) = mobiusAut (B * A) := algEquiv_ext (by
    rw [AlgEquiv.trans_apply, mobiusAut_X, mobiusAut_X, mobiusAut_mobius])
  rw [← h, AlgEquiv.trans_apply]

/-- The identity matrix gives the identity automorphism. -/
@[simp]
theorem mobiusAut_one : mobiusAut (1 : GL (Fin 2) K) = 1 :=
  (mobiusAut_eq_one_iff 1).2 (Subgroup.one_mem _)

/-- The automorphism of the inverse matrix is the inverse automorphism. -/
@[simp]
theorem mobiusAut_inv : mobiusAut A⁻¹ = (mobiusAut A).symm := by
  refine AlgEquiv.ext fun f ↦ ?_
  rw [AlgEquiv.eq_symm_apply, mobiusAut_mobiusAut, inv_mul_cancel, mobiusAut_one,
    AlgEquiv.one_apply]

/-- The inverse of the automorphism of `A` sends `X` to the linear fractional transformation of
`A⁻¹`. -/
@[simp]
theorem mobiusAut_symm_X : (mobiusAut A).symm X = mobius A⁻¹ := by
  rw [← mobiusAut_inv, mobiusAut_X]

section Algebra

variable {L : Type*} [CommRing L] [Algebra K L] [Algebra (RatFunc K) L]
  [IsScalarTower K (RatFunc K) L]

/-- In a `k(X)`-algebra, the image of a polynomial after the substitution `X ↦ m` is the
polynomial evaluated at the image of `m`, for `m = (a X + b) / (c X + d)`. -/
theorem algebraMap_mobiusAut_algebraMap (p : K[X]) :
    algebraMap (RatFunc K) L (mobiusAut A (algebraMap K[X] (RatFunc K) p)) =
      Polynomial.aeval (algebraMap (RatFunc K) L (mobius A)) p := by
  rw [← RatFunc.aeval_X_left_eq_algebraMap, ← Polynomial.aeval_algHom_apply, mobiusAut_X,
    Polynomial.aeval_algebraMap_apply]

end Algebra

/-- **Substituting a linear fractional transformation into a polynomial**: for `p` of degree at
most `n`, `p((a X + b) / (c X + d)) = (p ∘ₙ A) / (c X + d) ^ n`, where `p ∘ₙ A` is the homogeneous
substitution `Polynomial.homogSubst p n A`. -/
theorem mobiusAut_algebraMap_eq_div {p : K[X]} {n : ℕ} (hp : p.natDegree ≤ n) :
    mobiusAut A (algebraMap K[X] (RatFunc K) p) =
      algebraMap K[X] (RatFunc K) (p.homogSubst n A) /
        (C ((A : Matrix (Fin 2) (Fin 2) K) 1 0) * X +
          C ((A : Matrix (Fin 2) (Fin 2) K) 1 1)) ^ n := by
  have h := pow_mul_aeval_algebraMap_mobius (L := RatFunc K) A hp
  rw [← algebraMap_mobiusAut_algebraMap] at h
  simp only [Algebra.algebraMap_self, RingHom.id_apply, algebraMap_eq_C] at h
  have hden : C ((A : Matrix (Fin 2) (Fin 2) K) 1 0) * X +
      C ((A : Matrix (Fin 2) (Fin 2) K) 1 1) ≠ 0 :=
    mobiusOf_den_ne_zero (by simpa only [Matrix.det_fin_two] using A.det_ne_zero)
  rw [eq_div_iff (pow_ne_zero _ hden), mul_comm, h]

/-- **Substituting a linear fractional transformation into a fraction**: for `p` and `q` of degree
at most `n`, `(p / q) ∘ A = (p ∘ₙ A) / (q ∘ₙ A)`, with the homogeneous substitutions
`Polynomial.homogSubst` in degree `n`. -/
theorem mobiusAut_algebraMap_div_algebraMap {p q : K[X]} {n : ℕ} (hp : p.natDegree ≤ n)
    (hq : q.natDegree ≤ n) :
    mobiusAut A (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) =
      algebraMap K[X] (RatFunc K) (p.homogSubst n A) /
        algebraMap K[X] (RatFunc K) (q.homogSubst n A) := by
  have hden : C ((A : Matrix (Fin 2) (Fin 2) K) 1 0) * X +
      C ((A : Matrix (Fin 2) (Fin 2) K) 1 1) ≠ 0 :=
    mobiusOf_den_ne_zero (by simpa only [Matrix.det_fin_two] using A.det_ne_zero)
  rw [map_div₀, mobiusAut_algebraMap_eq_div A hp, mobiusAut_algebraMap_eq_div A hq,
    div_div_div_cancel_right₀ (pow_ne_zero _ hden)]

/-- `f ∘ A` is the quotient of the homogeneous substitutions of `A` into the numerator and the
denominator of `f`, in degree the map degree of `f`. -/
theorem mobiusAut_eq_div_homogSubst (f : RatFunc K) :
    mobiusAut A f =
      algebraMap K[X] (RatFunc K) (f.num.homogSubst f.mapDegree A) /
        algebraMap K[X] (RatFunc K) (f.denom.homogSubst f.mapDegree A) := by
  conv_lhs => rw [← f.num_div_denom]
  exact mobiusAut_algebraMap_div_algebraMap A (f.mapDegree_def ▸ le_max_left _ _)
    (f.mapDegree_def ▸ le_max_right _ _)

/-- Substituting a linear fractional transformation does not increase the map degree. -/
private theorem mapDegree_mobiusAut_le (f : RatFunc K) :
    (mobiusAut A f).mapDegree ≤ f.mapDegree := by
  rw [mobiusAut_eq_div_homogSubst]
  exact (mapDegree_div_le _ _).trans
    (max_le (Polynomial.natDegree_homogSubst_le _ _ _) (Polynomial.natDegree_homogSubst_le _ _ _))

/-- **Substituting a linear fractional transformation preserves the map degree**: `f ∘ A` and `f`
define maps `ℙ¹ → ℙ¹` of the same degree. -/
@[simp]
theorem mapDegree_mobiusAut (f : RatFunc K) : (mobiusAut A f).mapDegree = f.mapDegree :=
  (mapDegree_mobiusAut_le A f).antisymm (by
    simpa using mapDegree_mobiusAut_le A⁻¹ (mobiusAut A f))

end Matrix.GeneralLinearGroup

namespace TauCeti.RatFunc

open _root_.RatFunc

open Matrix.GeneralLinearGroup

variable {K : Type*} [Field K]

/-- **The linear fractional transformations as a group of automorphisms**: the homomorphism
`GL₂(k) →* Aut(k(X)/k)` sending `A` to the automorphism `X ↦ (a X + b) / (c X + d)` of the inverse
matrix. Inversion is what makes it a homomorphism rather than an antihomomorphism, since
substitution composes the matrices in the opposite order. -/
noncomputable def mobiusAutHom : GL (Fin 2) K →* (RatFunc K ≃ₐ[K] RatFunc K) where
  toFun A := mobiusAut A⁻¹
  map_one' := by rw [inv_one, mobiusAut_one]
  map_mul' A B := AlgEquiv.ext fun f ↦ by rw [AlgEquiv.mul_apply, mobiusAut_mobiusAut, mul_inv_rev]

end TauCeti.RatFunc

namespace Matrix.GeneralLinearGroup

open RatFunc TauCeti.RatFunc

variable {K : Type*} [Field K] (A : GL (Fin 2) K)

@[simp]
theorem mobiusAutHom_apply_X : mobiusAutHom A X = mobius A⁻¹ :=
  mobiusAut_X _

end Matrix.GeneralLinearGroup

namespace TauCeti.RatFunc

open _root_.RatFunc

open Matrix.GeneralLinearGroup

variable {K : Type*} [Field K]

/-- **The kernel of the linear fractional action is the centre of `GL₂(k)`**: the scalar matrices.
So `PGL₂(k)` acts faithfully on `k(X)`. -/
theorem ker_mobiusAutHom :
    (mobiusAutHom : GL (Fin 2) K →* _).ker = Subgroup.center (GL (Fin 2) K) := by
  ext A
  rw [MonoidHom.mem_ker, mobiusAutHom, MonoidHom.coe_mk, OneHom.coe_mk, mobiusAut_eq_one_iff,
    Subgroup.inv_mem_iff]

/-- **Every generator of `k(X)` over `k` is a linear fractional transformation**: its numerator and
denominator have degree at most one, and the determinant of their coefficients is nonzero. -/
theorem exists_mobiusOf_eq_of_adjoin_eq_top {f : RatFunc K}
    (htop : IntermediateField.adjoin K {f} = ⊤) :
    ∃ a b c d : K, a * d - b * c ≠ 0 ∧ mobiusOf a b c d = f := by
  have hmax : max f.num.natDegree f.denom.natDegree = 1 := by
    rw [← finrank_eq_max_natDegree f]
    exact IntermediateField.finrank_eq_one_iff_eq_top.mpr htop
  have hnumle : f.num.natDegree ≤ 1 := le_of_max_le_left hmax.le
  have hdenle : f.denom.natDegree ≤ 1 := le_of_max_le_right hmax.le
  have hnum := Polynomial.eq_X_add_C_of_natDegree_le_one hnumle
  have hden := Polynomial.eq_X_add_C_of_natDegree_le_one hdenle
  set a := f.num.coeff 1
  set b := f.num.coeff 0
  set c := f.denom.coeff 1
  set d := f.denom.coeff 0
  have hdet : a * d - b * c ≠ 0 :=
    Polynomial.coeff_one_mul_coeff_zero_sub_ne_zero_of_isCoprime_of_max_natDegree_eq_one
      (isCoprime_num_denom f) hmax
  refine ⟨a, b, c, d, hdet, ?_⟩
  rw [mobiusOf_def, ← num_div_denom f]
  conv_rhs => rw [hnum, hden]
  simp only [map_add, map_mul, algebraMap_C, algebraMap_X]

/-- **Every automorphism of `k(X)` over `k` is a linear fractional transformation.** -/
theorem mobiusAutHom_surjective :
    Function.Surjective (mobiusAutHom : GL (Fin 2) K →* (RatFunc K ≃ₐ[K] RatFunc K)) := by
  intro σ
  obtain ⟨a, b, c, d, hdet, hf⟩ :=
    exists_mobiusOf_eq_of_adjoin_eq_top (adjoin_apply_X_eq_top σ)
  have hunit : IsUnit (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) K) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of]
    exact isUnit_iff_ne_zero.mpr hdet
  refine ⟨hunit.unit⁻¹, ?_⟩
  refine algEquiv_ext ?_
  rw [mobiusAutHom_apply_X, inv_inv, mobius_def]
  simpa [IsUnit.unit_spec] using hf

/-- **`PGL₂(k)` is the automorphism group of the rational function field** (Stichtenoth,
Exercise 1.2): the linear fractional transformations exhaust the automorphisms of `k(X)` over `k`,
and two matrices give the same automorphism exactly when they differ by a scalar. -/
noncomputable def pglEquivAlgEquiv : PGL(2, K) ≃* (RatFunc K ≃ₐ[K] RatFunc K) :=
  (QuotientGroup.quotientMulEquivOfEq ker_mobiusAutHom.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ mobiusAutHom_surjective)

end TauCeti.RatFunc

namespace Matrix.GeneralLinearGroup

open RatFunc TauCeti.RatFunc

variable {K : Type*} [Field K]

/-- The isomorphism `PGL₂(k) ≃* Aut(k(X)/k)` sends the class of a matrix `A` to `mobiusAutHom A`,
the automorphism that maps `X` to the linear fractional transformation of the inverse matrix `A⁻¹`
(`Matrix.GeneralLinearGroup.mobiusAutHom_apply_X`). -/
@[simp]
theorem pglEquivAlgEquiv_mk (A : GL (Fin 2) K) :
    pglEquivAlgEquiv (Matrix.ProjGenLinGroup.mk A) = mobiusAutHom A := by rfl

end Matrix.GeneralLinearGroup

namespace TauCeti.RatFunc

open _root_.RatFunc

variable {K : Type*} [Field K]

/-- The multiplicative family of automorphisms `f(X) ↦ f(q X)`. -/
noncomputable def rescale : Kˣ →* (RatFunc K ≃ₐ[K] RatFunc K) where
  toFun q := mobiusAutOf (a := (q : K)) (b := 0) (c := 0) (d := 1) (by simp)
  map_one' := algEquiv_ext (by simp [mobiusOf_def])
  map_mul' q r := algEquiv_ext (by
    simp [mobiusOf_def, AlgEquiv.mul_apply, ← algebraMap_eq_C, mul_left_comm, mul_assoc])

/-- The inverse of the ring equivalence for scaling by `q` scales by `q⁻¹`. -/
theorem rescale_toRingEquiv_symm (q : Kˣ) :
    (rescale q).toRingEquiv.symm = (rescale q⁻¹).toRingEquiv := by
  rw [map_inv, AlgEquiv.aut_inv, AlgEquiv.toRingEquiv_symm]

/-- Rescaling sends the rational coordinate to `q X`. -/
@[simp]
theorem rescale_X (q : Kˣ) : rescale q X = C (q : K) * X := by
  simp [rescale, mobiusOf_def]

/-- Rescaling fixes constant rational functions. -/
@[simp]
theorem rescale_C (q : Kˣ) (c : K) : rescale q (C c) = C c :=
  (rescale q).commutes c

/-- Rescaling a polynomial inside `RatFunc K` substitutes `q * X` for `X`. -/
@[simp]
theorem rescale_algebraMap (q : Kˣ) (p : K[X]) :
    rescale q (algebraMap K[X] (RatFunc K) p) =
      algebraMap K[X] (RatFunc K) (p.comp (Polynomial.C (q : K) * Polynomial.X)) := by
  rw [algebraMap_comp_eq_aeval, ← _root_.RatFunc.aeval_X_left_eq_algebraMap,
    ← Polynomial.aeval_algHom_apply]
  simp [rescale_X, _root_.RatFunc.algebraMap_X]

/-- Rescaling a rational function substitutes `q * X` in its numerator and denominator. -/
theorem _root_.RatFunc.rescale_eq_div_comp (f : RatFunc K) (q : Kˣ) :
    rescale q f =
      algebraMap K[X] (RatFunc K) (f.num.comp (Polynomial.C (q : K) * Polynomial.X)) /
        algebraMap K[X] (RatFunc K) (f.denom.comp (Polynomial.C (q : K) * Polynomial.X)) := by
  conv_lhs => rw [← _root_.RatFunc.num_div_denom f]
  rw [map_div₀, rescale_algebraMap, rescale_algebraMap]

section Translation

variable (b : K)

/-- The **translation automorphism** `X ↦ X + b` of `k(X)`. -/
noncomputable def translationAut : RatFunc K ≃ₐ[K] RatFunc K :=
  mobiusAutOf (a := 1) (b := b) (c := 0) (d := 1) (by simp)

@[simp]
theorem translationAut_X : translationAut b X = X + C b := by
  rw [translationAut, mobiusAutOf_X, mobiusOf_one_zero_one]

/-- Distinct scalars give distinct translations. -/
theorem translationAut_injective : Function.Injective (translationAut : K → _) := by
  intro b₁ b₂ h
  have hX := congrArg (fun σ : RatFunc K ≃ₐ[K] RatFunc K ↦ σ X) h
  simp only [translationAut_X, add_right_inj] at hX
  exact C_injective hX

/-- **The automorphism group of `k(X)` over an infinite field is infinite**, witnessed by the
translations. This is why the finiteness of the automorphism group of a function field fails in
genus zero; `TauCeti.IsEllipticFunctionField.infinite_algEquiv` is the genus-one counterpart. -/
theorem infinite_algEquiv [Infinite K] : Infinite (RatFunc K ≃ₐ[K] RatFunc K) :=
  Infinite.of_injective _ (translationAut_injective (K := K))

end Translation

section Finite

/-- **The automorphism group of `k(X)` over a finite field is finite**, because it is `PGL₂(k)`. -/
instance finite_algEquiv [Finite K] : Finite (RatFunc K ≃ₐ[K] RatFunc K) :=
  Finite.of_equiv _ pglEquivAlgEquiv.toEquiv

/-- **The automorphism group of `k(X)` is infinite exactly when `k` is infinite**: the
translations make it infinite over an infinite field, and over a finite field it is the finite
group `PGL₂(k)`. -/
theorem infinite_algEquiv_iff : Infinite (RatFunc K ≃ₐ[K] RatFunc K) ↔ Infinite K := by
  refine ⟨fun h ↦ ?_, fun _ ↦ infinite_algEquiv⟩
  by_contra hK
  rw [not_infinite_iff_finite] at hK
  exact not_finite (RatFunc K ≃ₐ[K] RatFunc K)

/-- **The order of the automorphism group of `𝔽_q(X)` is `q³ - q`**, the order of `PGL₂(𝔽_q)`.
Over an infinite field both sides are `0`, as `Nat.card` of an infinite type is `0`. -/
theorem card_algEquiv :
    Nat.card (RatFunc K ≃ₐ[K] RatFunc K) = Nat.card K ^ 3 - Nat.card K := by
  rcases finite_or_infinite K with hK | hK
  · have := Fintype.ofFinite K
    rw [← Nat.card_congr pglEquivAlgEquiv.toEquiv, TauCeti.natCard_PGL_fin_two,
      Nat.card_eq_fintype_card]
  · have := infinite_algEquiv (K := K)
    simp [Nat.card_eq_zero_of_infinite]

end Finite

section BranchPoints

open Equiv

/-- The integer coefficient matrices `!![a, b; c, d]` of the six transformations
`(a t + b) / (c t + d)` permuting `0, 1, ∞`, normalized so that they form a subgroup of
`GL₂(ℤ)` isomorphic to the symmetric group. A permutation of `Fin 3` is determined by its values
at `0` and `1`. -/
private def branchPointMatrix (ρ : Perm (Fin 3)) : Matrix (Fin 2) (Fin 2) ℤ :=
  match ρ 0, ρ 1 with
  | 1, 0 => !![-1, 1; 0, 1]
  | 0, 2 => !![1, 0; 1, -1]
  | 2, 1 => !![0, -1; -1, 0]
  | 1, 2 => !![-1, 1; -1, 0]
  | 2, 0 => !![0, -1; 1, -1]
  | _, _ => 1

/-- Substitution composes the matrices in the opposite order. -/
private theorem branchPointMatrix_mul (ρ ρ' : Perm (Fin 3)) :
    branchPointMatrix (ρ * ρ') = branchPointMatrix ρ' * branchPointMatrix ρ := by
  revert ρ ρ'
  decide

/-- The six coefficient matrices have determinant `±1`, so they are invertible over any field. -/
private theorem det_branchPointMatrix_ne_zero (ρ : Perm (Fin 3)) :
    ((branchPointMatrix ρ 0 0 : ℤ) : K) * (branchPointMatrix ρ 1 1 : ℤ) -
      (branchPointMatrix ρ 0 1 : ℤ) * (branchPointMatrix ρ 1 0 : ℤ) ≠ 0 := by
  have h : ∀ ρ : Perm (Fin 3), branchPointMatrix ρ 0 0 * branchPointMatrix ρ 1 1 -
      branchPointMatrix ρ 0 1 * branchPointMatrix ρ 1 0 = 1 ∨
    branchPointMatrix ρ 0 0 * branchPointMatrix ρ 1 1 -
      branchPointMatrix ρ 0 1 * branchPointMatrix ρ 1 0 = -1 := by decide
  rw [← Int.cast_mul, ← Int.cast_mul, ← Int.cast_sub]
  rcases h ρ with h | h <;> simp [h]

/-- The coefficient matrix of `t ↦ 1 - t`. -/
private theorem branchPointMatrix_swap_zero_one :
    branchPointMatrix (swap 0 1) = !![-1, 1; 0, 1] := by decide

/-- The coefficient matrix of `t ↦ t / (t - 1)`. -/
private theorem branchPointMatrix_swap_one_two :
    branchPointMatrix (swap 1 2) = !![1, 0; 1, -1] := by decide

/-- The coefficient matrix of `t ↦ 1 / t`. -/
private theorem branchPointMatrix_swap_zero_two :
    branchPointMatrix (swap 0 2) = !![0, -1; -1, 0] := by decide

/-- The coefficient matrix of `t ↦ (t - 1) / t`. -/
private theorem branchPointMatrix_finRotate :
    branchPointMatrix (finRotate 3) = !![-1, 1; -1, 0] := by decide

/-- The coefficient matrix of `t ↦ 1 / (1 - t)`. -/
private theorem branchPointMatrix_finRotate_inv :
    branchPointMatrix (finRotate 3)⁻¹ = !![0, -1; 1, -1] := by decide

/-- The substitution attached to `ρ`, before it is bundled as a homomorphism. -/
private noncomputable def branchPointAutFun (ρ : Perm (Fin 3)) : RatFunc K ≃ₐ[K] RatFunc K :=
  mobiusAutOf (det_branchPointMatrix_ne_zero ρ)

/-- The defining value of the substitution attached to `ρ`. -/
private theorem branchPointAutFun_X (ρ : Perm (Fin 3)) :
    branchPointAutFun ρ X = mobiusOf ((branchPointMatrix ρ 0 0 : ℤ) : K)
      (branchPointMatrix ρ 0 1 : ℤ) (branchPointMatrix ρ 1 0 : ℤ) (branchPointMatrix ρ 1 1 : ℤ) :=
  mobiusAutOf_X _

variable (K) in
/-- **The automorphisms of `k(t)` permuting the branch points `0, 1, ∞`**: for
`ρ : Perm (Fin 3)`, the substitution `t ↦ m(t)` by the linear fractional transformation `m` that
sends the point numbered `ρ i` to the point numbered `i`, where `0, 1, 2` number `0, 1, ∞`. The
five nonidentity substitutions are `1 - t`, `t / (t - 1)`, `1 / t`, `(t - 1) / t` and
`1 / (1 - t)` (`TauCeti.RatFunc.branchPointAut_swap_zero_one_X` and its siblings, the last one for
the inverse of `finRotate 3`), and they act on the
marked places through `ρ` (`TauCeti.Place.map_branchPointAut_markedPlace`). -/
noncomputable def branchPointAut : Perm (Fin 3) →* (RatFunc K ≃ₐ[K] RatFunc K) where
  toFun := branchPointAutFun
  map_one' := algEquiv_ext (by
    rw [branchPointAutFun_X, AlgEquiv.one_apply]
    simp [branchPointMatrix, mobiusOf_def])
  map_mul' ρ ρ' := algEquiv_ext (by
    rw [AlgEquiv.mul_apply, branchPointAutFun_X, branchPointAutFun_X, branchPointAutFun,
      mobiusAutOf_mobiusOf, branchPointMatrix_mul]
    simp [Matrix.mul_apply, Fin.sum_univ_two])

/-- The value of `TauCeti.RatFunc.branchPointAut ρ` at `X`, read off the coefficient matrix. -/
private theorem branchPointAut_X (ρ : Perm (Fin 3)) :
    branchPointAut K ρ X = mobiusOf ((branchPointMatrix ρ 0 0 : ℤ) : K)
      (branchPointMatrix ρ 0 1 : ℤ) (branchPointMatrix ρ 1 0 : ℤ) (branchPointMatrix ρ 1 1 : ℤ) :=
  branchPointAutFun_X ρ

/-- The substitution exchanging `0` and `1` is `t ↦ 1 - t`. -/
@[simp]
theorem branchPointAut_swap_zero_one_X : branchPointAut K (swap 0 1) X = 1 - X := by
  rw [branchPointAut_X, branchPointMatrix_swap_zero_one]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Int.cast_neg, Int.cast_one, Int.cast_zero, mobiusOf_def, map_neg,
    map_one, map_zero, zero_mul, zero_add, div_one]
  ring

/-- The substitution exchanging `1` and `∞` is `t ↦ t / (t - 1)`. -/
@[simp]
theorem branchPointAut_swap_one_two_X : branchPointAut K (swap 1 2) X = X / (X - 1) := by
  rw [branchPointAut_X, branchPointMatrix_swap_one_two]
  simp [mobiusOf_def, sub_eq_add_neg]

/-- The substitution exchanging `0` and `∞` is `t ↦ 1 / t`. -/
@[simp]
theorem branchPointAut_swap_zero_two_X : branchPointAut K (swap 0 2) X = X⁻¹ := by
  rw [branchPointAut_X, branchPointMatrix_swap_zero_two]
  simp [mobiusOf_def]

/-- The substitution `t ↦ 1 / t` is its own inverse. -/
@[simp]
theorem branchPointAut_swap_zero_two_symm :
    (branchPointAut K (swap 0 2)).symm = branchPointAut K (swap 0 2) := by
  rw [← AlgEquiv.aut_inv, ← map_inv, swap_inv]

/-- Applying the substitution `t ↦ 1 / t` twice gives back the original function. -/
@[simp]
theorem branchPointAut_swap_zero_two_apply_apply {f : RatFunc K} :
    branchPointAut K (swap 0 2) (branchPointAut K (swap 0 2) f) = f := by
  rw [← AlgEquiv.mul_apply, ← map_mul, swap_mul_self, map_one, AlgEquiv.one_apply]

/-- If a nonzero rational function `f` satisfies `f(t) = c t ^ m f(1 / t)` for a constant `c` and an
integer `m`, then `c * c = 1`. -/
theorem mul_self_eq_one_of_eq_C_mul_X_zpow_mul_branchPointAut {f : RatFunc K} (hf : f ≠ 0)
    {c : K} {m : ℤ} (h : f = C c * X ^ m * branchPointAut K (swap 0 2) f) : c * c = 1 := by
  have hX : (X : RatFunc K) ^ m ≠ 0 := zpow_ne_zero m X_ne_zero
  have h' := congrArg (branchPointAut K (swap 0 2)) h
  simp only [map_mul, map_zpow₀, branchPointAut_swap_zero_two_X,
    branchPointAut_swap_zero_two_apply_apply, ← algebraMap_eq_C, AlgEquiv.commutes,
    inv_zpow] at h'
  rw [h', ← algebraMap_eq_C] at h
  refine (algebraMap K (RatFunc K)).injective (mul_right_cancel₀ hf ?_)
  rw [map_mul, map_one, one_mul]
  conv_rhs => rw [h]
  field_simp

/-- The substitution `t ↦ 1 / t` is the one given by the Weyl element `!![0, 1; 1, 0]`. -/
private theorem branchPointAut_swap_zero_two_eq_mobiusAut :
    branchPointAut K (swap 0 2) = (GL2WeylElement K).mobiusAut :=
  algEquiv_ext (by simp [Matrix.GeneralLinearGroup.mobius_def, mobiusOf_def])

/-- The substitution `t ↦ 1 / t` carries a polynomial `P` of degree at most `d` to the quotient of
its reflection `Polynomial.reflect d P` by `t ^ d`. -/
theorem branchPointAut_swap_zero_two_algebraMap_eq_div {P : K[X]} {d : ℕ} (hP : P.natDegree ≤ d) :
    branchPointAut K (swap 0 2) (algebraMap K[X] (RatFunc K) P) =
      algebraMap K[X] (RatFunc K) (P.reflect d) / X ^ d := by
  rw [branchPointAut_swap_zero_two_eq_mobiusAut,
    Matrix.GeneralLinearGroup.mobiusAut_algebraMap_eq_div _ hP, coe_gl2WeylElement,
    Polynomial.homogSubst_eq_reflect hP]
  simp

/-- The substitution `t ↦ 1 / t` carries the quotient of two polynomials of degree at most `d` to
the quotient of their reflections `Polynomial.reflect d`. -/
theorem branchPointAut_swap_zero_two_algebraMap_div_algebraMap {P Q : K[X]} {d : ℕ}
    (hP : P.natDegree ≤ d) (hQ : Q.natDegree ≤ d) :
    branchPointAut K (swap 0 2) (algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q) =
      algebraMap K[X] (RatFunc K) (P.reflect d) / algebraMap K[X] (RatFunc K) (Q.reflect d) := by
  rw [branchPointAut_swap_zero_two_eq_mobiusAut,
    Matrix.GeneralLinearGroup.mobiusAut_algebraMap_div_algebraMap _ hP hQ,
    coe_gl2WeylElement, Polynomial.homogSubst_eq_reflect hP, Polynomial.homogSubst_eq_reflect hQ]

/-- The substitution reordering the branch points along `0 → 1 → ∞ → 0` is
`t ↦ (t - 1) / t`. -/
@[simp]
theorem branchPointAut_finRotate_X : branchPointAut K (finRotate 3) X = (X - 1) / X := by
  rw [branchPointAut_X, branchPointMatrix_finRotate]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Int.cast_neg, Int.cast_one, Int.cast_zero, mobiusOf_def, map_neg,
    map_one, map_zero, add_zero]
  ring

/-- The substitution reordering the branch points along `0 → ∞ → 1 → 0`, the inverse of
`TauCeti.RatFunc.branchPointAut (finRotate 3)`, is `t ↦ 1 / (1 - t)`. It is stated for the inverse
automorphism, the simp-normal form of `branchPointAut K (finRotate 3)⁻¹`. -/
@[simp]
theorem branchPointAut_finRotate_symm_X : (branchPointAut K (finRotate 3)).symm X = (1 - X)⁻¹ := by
  rw [← AlgEquiv.aut_inv, ← map_inv, branchPointAut_X, branchPointMatrix_finRotate_inv]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Int.cast_neg, Int.cast_one, Int.cast_zero, mobiusOf_def, map_neg,
    map_one, map_zero, zero_mul, zero_add, one_mul]
  rw [neg_div, one_div, ← inv_neg]
  ring

end BranchPoints

end TauCeti.RatFunc

namespace RatFunc

open Equiv TauCeti.RatFunc

variable {K : Type*} [Field K]

/-- Passing to the reciprocal coordinate replaces the dilation factor by its inverse. -/
@[simp]
theorem branchPointAut_swap_zero_two_rescale (f : RatFunc K) (q : Kˣ) :
    branchPointAut K (swap 0 2) (rescale q f) =
      rescale q⁻¹ (branchPointAut K (swap 0 2) f) := by
  have h : branchPointAut K (swap 0 2) * rescale q =
      rescale q⁻¹ * branchPointAut K (swap 0 2) := by
    apply algEquiv_ext
    simp only [AlgEquiv.mul_apply, rescale_X, branchPointAut_swap_zero_two_X, map_mul, map_inv₀,
      ← algebraMap_eq_C, AlgEquiv.commutes, Units.val_inv_eq_inv_val, mul_inv_rev, inv_inv,
      mul_comm]
  exact DFunLike.congr_fun h f

end RatFunc

namespace Units

open _root_.RatFunc TauCeti.RatFunc

variable {K : Type*} [Field K]

/-- The **inversion automorphism** `X ↦ q / X` of `k(X)`, for a unit `q`. -/
noncomputable def ratFuncInversionAut (q : Kˣ) : RatFunc K ≃ₐ[K] RatFunc K :=
  mobiusAutOf (a := 0) (b := (q : K)) (c := 1) (d := 0) (by simp)

/-- Inversion sends the rational coordinate to `q / X`. -/
@[simp]
theorem ratFuncInversionAut_X (q : Kˣ) : q.ratFuncInversionAut X = C (q : K) / X := by
  simp [ratFuncInversionAut, mobiusOf_def]

/-- **Inversion is an involution**: `X ↦ q / X ↦ q / (q / X) = X`. -/
@[simp]
theorem ratFuncInversionAut_ratFuncInversionAut (q : Kˣ) (f : RatFunc K) :
    q.ratFuncInversionAut (q.ratFuncInversionAut f) = f := by
  have h : q.ratFuncInversionAut * q.ratFuncInversionAut = 1 :=
    algEquiv_ext (by simp [AlgEquiv.mul_apply, ← algebraMap_eq_C])
  exact DFunLike.congr_fun h f

/-- Inversion is its own inverse. -/
@[simp]
theorem ratFuncInversionAut_symm (q : Kˣ) : q.ratFuncInversionAut.symm = q.ratFuncInversionAut :=
  AlgEquiv.ext fun f ↦ by
    rw [AlgEquiv.symm_apply_eq, ratFuncInversionAut_ratFuncInversionAut]

end Units
