/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.RatFunc.CompletionAtInfty
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.CoefficientLattice
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
public import TauCeti.RingTheory.Valuation.SupVec
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.RingTheory.Valuation.ValuationSubring
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
import TauCeti.FieldTheory.RatFunc.ReducedBasis
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ValuationSubring

/-!
# Vector norms and orthogonal factorization for polynomial lattices

Over a field `k`, let `A = k[T]` and `K_∞ = RatFunc.CompletionAtInfty k` be the completion
`k((T⁻¹))` of `k(T)` at infinity, with valuation ring `𝒪_∞ = k⟦T⁻¹⟧`. Given an invertible
matrix `M ∈ GL_N(K_∞)`, the polynomial lattice `Λ_M = M · A^N ⊂ K_∞^N` is realized via
`Matrix.GeneralLinearGroup.coefficientLattice`.

On `K_∞^N` we measure vectors by the supremum valuation `TauCeti.inftyVecVal v = max_i |v_i|` and
the fractional-part valuation `TauCeti.inftyNegVecVal v = max_i |negPart (v_i)|`. Every matrix
`M ∈ GL_N(K_∞)` admits an orthogonal factorization `M = U · diag(T^e) · γ` with
`U ∈ GL_N(𝒪_∞)`, `γ ∈ GL_N(k[T])`, and monotone exponents `e₀ ≤ ⋯ ≤ e_{N-1}`.

## Main definitions

* `TauCeti.inftyVecVal`: the supremum valuation `max_i |v_i|` on `ι → RatFunc.CompletionAtInfty k`,
  defined as `Valuation.supVec Valued.v`.
* `TauCeti.inftyNegVecVal`: the supremum valuation `max_i |negPart (v_i)|` of the strictly negative
  Laurent parts.

## Main results

* `TauCeti.exists_orthogonal_factorization`: every `M ∈ GL_N(K_∞)` factors as
  `U · diag(T^e) · γ` with `U ∈ GL_N(𝒪_∞)`, `Monotone e`, and `γ ∈ GL_N(k[T])`.

## References

* T. D. Browning and W. Sawin, *A geometric version of the circle method*, Ann. of Math. (2) 191
  (2020), 893–948, §6, Lemma 6.4 and its proof (pp. 937–938).
-/

public section

open Matrix Matrix.GeneralLinearGroup RatFunc.CompletionAtInfty
open scoped Polynomial WithZero

namespace TauCeti

section VecVal

variable {k ι : Type*} [Field k] [DecidableEq (RatFunc k)] [Fintype ι]

/-- The supremum of the valuations at infinity of the coordinates of `v`. -/
noncomputable abbrev inftyVecVal (v : ι → RatFunc.CompletionAtInfty k) : ℤᵐ⁰ :=
  Valuation.supVec Valued.v v

theorem inftyVecVal_diagGL_unitX_zpow_mulVec [DecidableEq ι] (e : ι → ℤ)
    (v : ι → RatFunc.CompletionAtInfty k) :
    inftyVecVal ((GeneralLinearGroup.diagonal (fun i => unitX k ^ e i) :
        Matrix ι ι (RatFunc.CompletionAtInfty k)) *ᵥ v) =
      Finset.univ.sup fun i => WithZero.exp (e i) * Valued.v (v i) := by
  simp only [inftyVecVal, Valuation.supVec_def, GeneralLinearGroup.coe_diagonal_apply,
    Matrix.mulVec_diagonal, map_mul, valuation_unitX_zpow]

theorem inftyVecVal_unitX_zpow_smul (j : ℤ) (v : ι → RatFunc.CompletionAtInfty k) :
    inftyVecVal (((unitX k ^ j : (RatFunc.CompletionAtInfty k)ˣ) :
        RatFunc.CompletionAtInfty k) • v) =
      WithZero.exp j * inftyVecVal v := by
  rw [inftyVecVal, Valuation.supVec_smul, valuation_unitX_zpow]

theorem inftyVecVal_map_valuationSubring_mulVec [DecidableEq ι]
    (U : GL ι (Valued.v : Valuation (RatFunc.CompletionAtInfty k) ℤᵐ⁰).valuationSubring)
    (v : ι → RatFunc.CompletionAtInfty k) :
    inftyVecVal ((GeneralLinearGroup.map (algebraMap _ (RatFunc.CompletionAtInfty k)) U :
        Matrix ι ι (RatFunc.CompletionAtInfty k)) *ᵥ v) =
      inftyVecVal v :=
  Valuation.supVec_map_valuationSubring_mulVec _ U v

/-- The supremum valuation of the strictly negative Laurent parts of the coordinates of `v`. -/
noncomputable def inftyNegVecVal (v : ι → RatFunc.CompletionAtInfty k) : ℤᵐ⁰ :=
  inftyVecVal fun i => RatFunc.CompletionAtInfty.negPart (v i)

@[simp]
theorem inftyNegVecVal_zero : inftyNegVecVal (0 : ι → RatFunc.CompletionAtInfty k) = 0 := by
  rw [inftyNegVecVal]
  simp only [Pi.zero_apply, RatFunc.CompletionAtInfty.negPart_zero]
  exact Valuation.supVec_zero _

/-- `inftyNegVecVal v ≤ r` holds iff every coordinate's negative Laurent part has valuation
at most `r`. -/
theorem inftyNegVecVal_le_iff {v : ι → RatFunc.CompletionAtInfty k} {r : ℤᵐ⁰} :
    inftyNegVecVal v ≤ r ↔ ∀ i, Valued.v (negPart (v i)) ≤ r :=
  Valuation.supVec_le_iff _

/-- Every vector `v` has strictly sub-unit fractional-part valuation `inftyNegVecVal v < 1`. -/
theorem inftyNegVecVal_lt_one (v : ι → RatFunc.CompletionAtInfty k) :
    inftyNegVecVal v < 1 :=
  (Valuation.supVec_lt_iff _ one_pos).mpr fun i => valuation_negPart_lt_one (v i)

/-- Ultrametric inequality for `inftyNegVecVal`. -/
theorem inftyNegVecVal_add_le (u v : ι → RatFunc.CompletionAtInfty k) :
    inftyNegVecVal (u + v) ≤ max (inftyNegVecVal u) (inftyNegVecVal v) := by
  have h : Valued.v.supVec (fun i => negPart (u i) + negPart (v i)) ≤
      max (Valued.v.supVec (fun i => negPart (u i)))
        (Valued.v.supVec (fun i => negPart (v i))) :=
    Valuation.supVec_add_le Valued.v (fun i => negPart (u i)) (fun i => negPart (v i))
  simpa only [inftyNegVecVal, inftyVecVal, Pi.add_apply, negPart_add] using h

/-- Negating a vector preserves `inftyNegVecVal`. -/
@[simp]
theorem inftyNegVecVal_neg (v : ι → RatFunc.CompletionAtInfty k) :
    inftyNegVecVal (-v) = inftyNegVecVal v := by
  simp [inftyNegVecVal, inftyVecVal, Valuation.supVec_def]

/-- Adding a polynomial vector does not change `inftyNegVecVal`. -/
@[simp]
theorem inftyNegVecVal_add_algebraMap (v : ι → RatFunc.CompletionAtInfty k) (y : ι → k[X]) :
    inftyNegVecVal (v + algebraMap k[X] (RatFunc.CompletionAtInfty k) ∘ y) =
      inftyNegVecVal v := by
  simp [inftyNegVecVal, inftyVecVal, Valuation.supVec_def]

theorem inftyNegVecVal_lt_exp_iff {v : ι → RatFunc.CompletionAtInfty k} {c : ℤ} (hc : 0 ≤ c) :
    inftyNegVecVal v < WithZero.exp (-c) ↔
      ∃ y : ι → k[X], inftyVecVal (v + algebraMap k[X] (RatFunc.CompletionAtInfty k) ∘ y) <
        WithZero.exp (-c) := by
  simp only [inftyNegVecVal, inftyVecVal,
    Valuation.supVec_lt_iff (Valued.v : Valuation (RatFunc.CompletionAtInfty k) ℤᵐ⁰)
      WithZero.exp_pos,
    Pi.add_apply, Function.comp_apply, valuation_negPart_lt_exp_iff hc]
  exact Classical.skolem

theorem eq_neg_polyPart_of_inftyVecVal_add_lt {v : ι → RatFunc.CompletionAtInfty k}
    {y : ι → k[X]} {c : ℤ} (hc : 0 ≤ c)
    (h : inftyVecVal (v + algebraMap k[X] (RatFunc.CompletionAtInfty k) ∘ y) <
      WithZero.exp (-c)) :
    y = fun i => -polyPart (v i) := by
  funext i
  exact eq_neg_polyPart_of_valuation_add_lt hc
    ((Valuation.supVec_lt_iff (Valued.v : Valuation (RatFunc.CompletionAtInfty k) ℤᵐ⁰)
      WithZero.exp_pos).mp h i)

end VecVal

section OrthogonalFactorization

variable {k : Type*} [Field k] [DecidableEq (RatFunc k)] {N : ℕ}

/-- The determinant of an invertible polynomial matrix over `k[T]` has valuation `1` in
`RatFunc.CompletionAtInfty k`. -/
theorem valuation_det_map_polynomial_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : GL ι k[X]) :
    Valued.v ((GeneralLinearGroup.map (algebraMap k[X] (RatFunc.CompletionAtInfty k)) γ :
      Matrix ι ι (RatFunc.CompletionAtInfty k)).det) = 1 := by
  obtain ⟨r, hr, hCr⟩ := Polynomial.isUnit_iff.mp ((Matrix.isUnit_iff_isUnit_det _).mp γ.isUnit)
  rw [← GeneralLinearGroup.val_det_apply, GeneralLinearGroup.val_det_map,
    GeneralLinearGroup.val_det_apply, ← hCr, algebraMap_polynomial_C]
  exact valuation_algebraMap_base hr.ne_zero

/-- Density of `k(T)` in `RatFunc.CompletionAtInfty k` with explicit valuation error bound. -/
private theorem exists_ratFunc_valuation_sub_lt (x : RatFunc.CompletionAtInfty k) (m : ℤ) :
    ∃ r : RatFunc k,
      Valued.v (algebraMap (RatFunc k) (RatFunc.CompletionAtInfty k) r - x) < WithZero.exp m := by
  let t : RatFunc.CompletionAtInfty k :=
    algebraMap (RatFunc k) (RatFunc.CompletionAtInfty k) RatFunc.X
  let p : k[X] := polyPart (t ^ (-m) * x)
  refine ⟨algebraMap k[X] (RatFunc k) p * RatFunc.X ^ m, ?_⟩
  have hdiff : algebraMap (RatFunc k) (RatFunc.CompletionAtInfty k)
      (algebraMap k[X] (RatFunc k) p * RatFunc.X ^ m) - x =
      -(t ^ m * negPart (t ^ (-m) * x)) := by
    rw [map_mul, map_zpow₀, ← IsScalarTower.algebraMap_apply k[X] (RatFunc k) _,
      RatFunc.CompletionAtInfty.negPart_def,
      mul_sub, ← mul_assoc, ← zpow_add₀ algebraMap_X_ne_zero, add_neg_cancel, zpow_zero, one_mul]
    ring
  rw [hdiff, Valuation.map_neg, map_mul, valuation_algebraMap_X_zpow]
  simpa [mul_one] using mul_lt_mul_of_pos_left (valuation_negPart_lt_one (t ^ (-m) * x))
    (WithZero.exp_pos (a := m))

/-- A matrix over `K_∞` entrywise within valuation `< 1` of the identity lifts to `GL_N(𝒪_∞)`. -/
private theorem exists_map_valuationSubring_of_sub_one_lt_one
    (W : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k))
    (hW_sub_lt : ∀ i j : Fin N,
      Valued.v (W i j - (1 : Matrix (Fin N) (Fin N) _) i j) < 1) :
    ∃ U : GL (Fin N) (Valued.v : Valuation (RatFunc.CompletionAtInfty k) ℤᵐ⁰).valuationSubring,
      ((GeneralLinearGroup.map (algebraMap _ _) U :
          GL (Fin N) (RatFunc.CompletionAtInfty k)) :
        Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) = W := by
  let O := (Valued.v : Valuation (RatFunc.CompletionAtInfty k) ℤᵐ⁰).valuationSubring
  have hW_le (i j : Fin N) : Valued.v (W i j) ≤ 1 := by
    have hone : Valued.v ((1 : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) i j) ≤ 1 := by
      simp only [Matrix.one_apply]; split_ifs <;> simp
    simpa [sub_add_cancel] using (Valued.v.map_add
      (W i j - (1 : Matrix (Fin N) (Fin N) _) i j) ((1 : Matrix (Fin N) (Fin N) _) i j)).trans
      (max_le (hW_sub_lt i j).le hone)
  let W₀ : Matrix (Fin N) (Fin N) O := Matrix.of fun i j => ⟨W i j, hW_le i j⟩
  have hres : (constantCoeff k).mapMatrix W₀ = 1 := by
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, constantCoeff_apply, ← sub_eq_zero]
    have hcoeff : coeff (W i j - (1 : Matrix (Fin N) (Fin N) _) i j) 0 = 0 :=
      coeff_eq_zero_of_valuation_lt (by simpa [WithZero.exp_zero] using hW_sub_lt i j)
    have h1 : coeff (1 : RatFunc.CompletionAtInfty k) 0 = 1 := by
      simp [coeff_def]
    rw [coeff_sub] at hcoeff
    by_cases hij : i = j
    · subst hij; simpa [W₀, h1] using hcoeff
    · simpa [W₀, hij] using hcoeff
  have hW₀_det : IsUnit W₀.det := by
    have hc : constantCoeff k W₀.det ≠ 0 := by
      rw [RingHom.map_det, hres, Matrix.det_one]
      exact one_ne_zero
    have hv1 : Valued.v (W₀.det : RatFunc.CompletionAtInfty k) = 1 :=
      (valuation_eq_one_iff_constantCoeff_ne_zero W₀.det).mpr hc
    exact (O.valuation_eq_one_iff W₀.det).mpr <|
      (Valuation.isEquiv_valuation_valuationSubring
        (Valued.v : Valuation (RatFunc.CompletionAtInfty k) ℤᵐ⁰)).eq_one_iff_eq_one.mp hv1
  refine ⟨GeneralLinearGroup.mk'' W₀ hW₀_det, ?_⟩
  ext i j; simp [W₀, GeneralLinearGroup.map_apply]

/-- Every `M ∈ GL_N(K_∞)` is left-equivalent over `GL_N(𝒪_∞)` to an invertible matrix over
`k(T)`. -/
private theorem exists_ratFunc_matrix_eq_map_mul (M : GL (Fin N) (RatFunc.CompletionAtInfty k)) :
    ∃ (T : Matrix (Fin N) (Fin N) (RatFunc k))
      (U : GL (Fin N) (Valued.v : Valuation (RatFunc.CompletionAtInfty k) ℤᵐ⁰).valuationSubring),
      T.det ≠ 0 ∧
      T.map (algebraMap (RatFunc k) (RatFunc.CompletionAtInfty k)) =
        ((GeneralLinearGroup.map (algebraMap _ _) U * M :
          GL (Fin N) (RatFunc.CompletionAtInfty k)) :
          Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) := by
  let Minv : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k) := M⁻¹
  let B : ℤᵐ⁰ := max 1 (Finset.univ.sup fun p : Fin N × Fin N => Valued.v (Minv p.1 p.2))
  have hB0 : B ≠ 0 := (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'
  let d : ℤ := WithZero.log B
  have hMinv (r j : Fin N) : Valued.v (Minv r j) ≤ WithZero.exp d := by
    rw [WithZero.exp_log hB0]
    exact (Finset.le_sup (f := fun p : Fin N × Fin N => Valued.v (Minv p.1 p.2))
      (Finset.mem_univ (r, j))).trans (le_max_right _ _)
  choose T hT using fun i r => exists_ratFunc_valuation_sub_lt
    ((M : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) i r) (-d)
  let Tmat : Matrix (Fin N) (Fin N) (RatFunc k) := Matrix.of T
  let T' : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k) :=
    Tmat.map (algebraMap (RatFunc k) (RatFunc.CompletionAtInfty k))
  let W : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k) := T' * Minv
  have hW_sub_lt (i j : Fin N) :
      Valued.v (W i j - (1 : Matrix (Fin N) (Fin N) _) i j) < 1 := by
    have hEq : W - 1 = (T' - (M : Matrix (Fin N) (Fin N) _)) * Minv := by
      rw [Matrix.sub_mul]; simp [W, Minv]
    rw [← Matrix.sub_apply, hEq, Matrix.mul_apply]
    refine Valued.v.map_sum_lt' zero_lt_one fun r _ => ?_
    rw [map_mul, Matrix.sub_apply]
    calc Valued.v (T' i r - (M : Matrix (Fin N) (Fin N) _) i r) * Valued.v (Minv r j)
        ≤ Valued.v (T' i r - (M : Matrix (Fin N) (Fin N) _) i r) * WithZero.exp d :=
          mul_le_mul_of_nonneg_left (hMinv r j) zero_le
      _ < WithZero.exp (-d) * WithZero.exp d :=
          mul_lt_mul_of_pos_right (hT i r) (WithZero.exp_pos (a := d))
      _ = 1 := by rw [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]
  obtain ⟨U, hUM⟩ := exists_map_valuationSubring_of_sub_one_lt_one W hW_sub_lt
  have hT'_eq : T' = ((GeneralLinearGroup.map (algebraMap _ _) U * M :
      GL (Fin N) (RatFunc.CompletionAtInfty k)) :
      Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) := by
    rw [Units.val_mul, hUM]; simp [W, Minv, Matrix.mul_assoc]
  refine ⟨Tmat, U, fun hdet0 => ?_, hT'_eq⟩
  have hdet' : T'.det = 0 := by
    rw [show T' = (algebraMap (RatFunc k) _).mapMatrix Tmat from rfl, ← RingHom.map_det, hdet0,
      map_zero]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
    (GeneralLinearGroup.map (algebraMap _ _) U * M).isUnit).ne_zero (hT'_eq ▸ hdet')

/-- A matrix `S_gl` in `GL_N(K_∞)` whose underlying matrix is the image of an `𝒪_∞`-integral,
unit-determinant matrix over `k(T)` lifts to `GL_N(𝒪_∞)`. -/
private theorem exists_map_valuationSubring_of_ratFunc_eq
    (S_gl : GL (Fin N) (RatFunc.CompletionAtInfty k))
    (S_rat : Matrix (Fin N) (Fin N) (RatFunc k))
    (hS_eq : (S_gl : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) =
      S_rat.map (algebraMap (RatFunc k) (RatFunc.CompletionAtInfty k)))
    (hS : ∀ i j, S_rat i j ∈ (TauCeti.Place.infty k).integers)
    (hv : (TauCeti.Place.infty k).valuation S_rat.det = 1) :
    ∃ U₂ : GL (Fin N) (Valued.v : Valuation (RatFunc.CompletionAtInfty k) ℤᵐ⁰).valuationSubring,
      GeneralLinearGroup.map (algebraMap _ _) U₂ = S_gl := by
  let O := (Valued.v : Valuation (RatFunc.CompletionAtInfty k) ℤᵐ⁰).valuationSubring
  have heq_val := Valuation.isEquiv_valuation_valuationSubring
    (Valued.v : Valuation (RatFunc.CompletionAtInfty k) ℤᵐ⁰)
  have hS_le (i j : Fin N) :
      O.valuation ((S_gl : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) i j) ≤ 1 := by
    rw [heq_val.le_one_iff_le_one.symm, hS_eq, Matrix.map_apply, valuation_algebraMap_ratFunc,
      ← TauCeti.Place.valuation_infty]
    exact (TauCeti.Place.mem_integers_iff _).mp (hS i j)
  have hS_det :
      O.valuation (S_gl : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)).det = 1 := by
    rw [heq_val.eq_one_iff_eq_one.symm, hS_eq, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
      valuation_algebraMap_ratFunc, ← TauCeti.Place.valuation_infty]
    exact hv
  exact O.exists_map_eq_of_valuation_le_one_of_valuation_det_eq_one hS_le hS_det

/-- Helper identifying the `K_∞`-matrix `U₁ * M * γ₁ * diag(T^d)` with the image of its
`k(T)`-representative. -/
private theorem coe_mul_map_diag_eq_map_ratFunc
    (M : GL (Fin N) (RatFunc.CompletionAtInfty k))
    (U₁ : GL (Fin N) (Valued.v : Valuation (RatFunc.CompletionAtInfty k) ℤᵐ⁰).valuationSubring)
    (T : Matrix (Fin N) (Fin N) (RatFunc k))
    (hT_eq : T.map (algebraMap (RatFunc k) (RatFunc.CompletionAtInfty k)) =
      ((GeneralLinearGroup.map (algebraMap _ _) U₁ * M :
        GL (Fin N) (RatFunc.CompletionAtInfty k)) :
        Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)))
    (γ₁ : GL (Fin N) k[X]) (d : Fin N → ℤ) :
    ((GeneralLinearGroup.map (algebraMap _ _) U₁ * M *
        GeneralLinearGroup.map (algebraMap k[X] _) γ₁ *
        GeneralLinearGroup.diagonal (fun j => unitX k ^ d j) :
          GL (Fin N) (RatFunc.CompletionAtInfty k)) :
        Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) =
      (T * (γ₁ : Matrix (Fin N) (Fin N) k[X]).map (algebraMap k[X] (RatFunc k)) *
        Matrix.diagonal fun j => (RatFunc.X : RatFunc k) ^ d j).map
          (algebraMap (RatFunc k) (RatFunc.CompletionAtInfty k)) := by
  have hP_map : (GeneralLinearGroup.map (algebraMap k[X] (RatFunc.CompletionAtInfty k)) γ₁ :
      Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) =
      ((γ₁ : Matrix (Fin N) (Fin N) k[X]).map (algebraMap k[X] (RatFunc k))).map
        (algebraMap (RatFunc k) (RatFunc.CompletionAtInfty k)) := by
    ext i j; rw [GeneralLinearGroup.map_apply, Matrix.map_apply, Matrix.map_apply,
      IsScalarTower.algebraMap_apply k[X] (RatFunc k) (RatFunc.CompletionAtInfty k)]
  have hD_map : (GeneralLinearGroup.diagonal (fun j => unitX k ^ d j) :
      Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) =
      (Matrix.diagonal fun j => (RatFunc.X : RatFunc k) ^ d j).map
        (algebraMap (RatFunc k) (RatFunc.CompletionAtInfty k)) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  simp only [Units.val_mul, ← hT_eq, hP_map, hD_map, ← RingHom.mapMatrix_apply, ← map_mul]

/-- **Orthogonal factorization of `GL_N(k((T⁻¹)))`.** Every invertible matrix `M` over
`RatFunc.CompletionAtInfty k` factors as `U · diag(T^e) · γ` with `U ∈ GL_N(𝒪_∞)`,
`Monotone e`, and `γ ∈ GL_N(k[T])`. Deduced from
`Matrix.exists_det_eq_one_mul_diagonal_mem_integers_infty` by density of `k(T)` in `K_∞`. -/
theorem exists_orthogonal_factorization (M : GL (Fin N) (RatFunc.CompletionAtInfty k)) :
    ∃ (U : GL (Fin N) (Valued.v : Valuation (RatFunc.CompletionAtInfty k) ℤᵐ⁰).valuationSubring)
      (e : Fin N → ℤ) (γ : GL (Fin N) k[X]),
      Monotone e ∧
      M = GeneralLinearGroup.map (algebraMap _ _) U *
          GeneralLinearGroup.diagonal (fun i => unitX k ^ e i) *
          GeneralLinearGroup.map (algebraMap k[X] _) γ := by
  let O := (Valued.v : Valuation (RatFunc.CompletionAtInfty k) ℤᵐ⁰).valuationSubring
  obtain ⟨T, U₁, hT, hT_eq⟩ := exists_ratFunc_matrix_eq_map_mul M
  obtain ⟨P, d, hP, hS, hv⟩ := T.exists_det_eq_one_mul_diagonal_mem_integers_infty hT
  let γ₁ : GL (Fin N) k[X] := GeneralLinearGroup.mk'' P (by rw [hP]; exact isUnit_one)
  let S_gl : GL (Fin N) (RatFunc.CompletionAtInfty k) :=
    GeneralLinearGroup.map (algebraMap _ _) U₁ * M *
      GeneralLinearGroup.map (algebraMap k[X] _) γ₁ *
      GeneralLinearGroup.diagonal (fun j => unitX k ^ d j)
  obtain ⟨U₂, hU₂⟩ := exists_map_valuationSubring_of_ratFunc_eq S_gl
    (T * P.map (algebraMap k[X] (RatFunc k)) *
      Matrix.diagonal fun j => (RatFunc.X : RatFunc k) ^ d j)
    (coe_mul_map_diag_eq_map_ratFunc M U₁ T hT_eq γ₁ d) hS hv
  let e₀ : Fin N → ℤ := fun j => -d j
  let σ : Equiv.Perm (Fin N) := Tuple.sort e₀
  let e : Fin N → ℤ := e₀ ∘ σ
  have hdiag_inv : GeneralLinearGroup.diagonal (fun j => unitX k ^ d j) *
      GeneralLinearGroup.diagonal (fun j => unitX k ^ e₀ j) = 1 := by
    rw [← map_mul]; convert map_one (GeneralLinearGroup.diagonal : _ →* GL (Fin N) _)
    funext j; simp [e₀]
  have hM₀ : M = GeneralLinearGroup.map (algebraMap _ _) (U₁⁻¹ * U₂) *
      GeneralLinearGroup.diagonal (fun j => unitX k ^ e₀ j) *
      GeneralLinearGroup.map (algebraMap k[X] _) γ₁⁻¹ := by
    rw [map_mul, map_inv, map_inv, hU₂]; dsimp only [S_gl]
    calc M = (GeneralLinearGroup.map (algebraMap _ _) U₁)⁻¹ *
            (GeneralLinearGroup.map (algebraMap _ _) U₁ * M *
              GeneralLinearGroup.map (algebraMap k[X] _) γ₁ *
              (GeneralLinearGroup.diagonal (fun j => unitX k ^ d j) *
                GeneralLinearGroup.diagonal (fun j => unitX k ^ e₀ j)) *
              (GeneralLinearGroup.map (algebraMap k[X] _) γ₁)⁻¹) := by
          rw [hdiag_inv, mul_one]; group
      _ = _ := by group
  have hswap : GeneralLinearGroup.diagonal (fun j => unitX k ^ e₀ j) =
      GeneralLinearGroup.map (algebraMap _ _) (permutationGL σ : GL (Fin N) O) *
        GeneralLinearGroup.diagonal (fun j => unitX k ^ e j) *
        GeneralLinearGroup.map (algebraMap k[X] _) ((permutationGL σ : GL (Fin N) k[X])⁻¹) := by
    rw [map_inv, map_permutationGL, map_permutationGL, permutationGL_mul_diagGL_mul_inv]
    congr 1; funext j; simp [e, Function.comp_def]
  refine ⟨U₁⁻¹ * U₂ * permutationGL σ, e, (permutationGL σ)⁻¹ * γ₁⁻¹, Tuple.monotone_sort e₀, ?_⟩
  rw [hM₀, hswap]; simp only [O, map_mul, map_inv]; group

end OrthogonalFactorization

end TauCeti
