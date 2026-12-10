/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.RatFunc.CompletionAtInfty
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.CoefficientLattice
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Valuation.ValuationSubring
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Scalar
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ValuationSubring

/-!
# Orthogonal bases and successive minima for polynomial lattices

Over a field `k`, let `A = k[T]` and `K_∞ = RatFunc.CompletionAtInfty k` be the completion
`k((T⁻¹))` of `k(T)` at infinity, with valuation ring `𝒪_∞ = k⟦T⁻¹⟧`. Given an invertible
matrix `M ∈ GL_N(K_∞)`, the polynomial lattice `Λ_M = M · A^N ⊂ K_∞^N` is realized via
`Matrix.GeneralLinearGroup.coefficientLattice`.

On `K_∞^N` we measure vectors by the supremum valuation `TauCeti.inftyVecVal v = max_i |v_i|` and
the fractional-part valuation `TauCeti.inftyNegVecVal v = max_i |negPart (v_i)|`. Every matrix
`M ∈ GL_N(K_∞)` admits an orthogonal factorization `M = U · diag(T^e) · γ` with
`U ∈ GL_N(𝒪_∞)`, `γ ∈ GL_N(k[T])`, and monotone exponents `e₀ ≤ ⋯ ≤ e_{N-1}`. Equivalently, `Λ_M`
admits an orthogonal `k[T]`-basis whose norms `exp (e_i)` are the successive minima
`TauCeti.successiveMinimum Λ_M i`, satisfying `∏_i R̂_i = |det M|`.

## Main definitions

* `TauCeti.inftyVecVal`: the supremum valuation `max_i |v_i|` on `ι → RatFunc.CompletionAtInfty k`.
* `TauCeti.inftyNegVecVal`: the supremum valuation `max_i |negPart (v_i)|` of the strictly negative
  Laurent parts.
* `TauCeti.HasLinIndepInBall`: existence of `m` linearly independent lattice vectors in the
  closed ball of radius `r`.
* `TauCeti.successiveMinimum`: the `i`-th successive minimum `R̂_i` of a polynomial lattice.

## Main results

* `TauCeti.inftyVecVal_map_valuationSubring_mulVec`: left multiplication by `GL_ι(𝒪_∞)` preserves
  `inftyVecVal`.
* `TauCeti.exists_orthogonal_factorization`: every `M ∈ GL_N(K_∞)` factors as
  `U · diag(T^e) · γ` with `U ∈ GL_N(𝒪_∞)`, `Monotone e`, and `γ ∈ GL_N(k[T])`.
* `TauCeti.exists_orthogonal_basis`: every `Λ_M` has an orthogonal `k[T]`-basis attaining the
  successive minima.
* `TauCeti.prod_successiveMinimum_eq_valuation_det`: `∏_i R̂_i = |det M|`.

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
noncomputable def inftyVecVal (v : ι → RatFunc.CompletionAtInfty k) : ℤᵐ⁰ :=
  Finset.univ.sup fun i => Valued.v (v i)

@[simp]
theorem inftyVecVal_zero : inftyVecVal (0 : ι → RatFunc.CompletionAtInfty k) = 0 := by
  simp [inftyVecVal]

theorem inftyVecVal_le_iff {v : ι → RatFunc.CompletionAtInfty k} {r : ℤᵐ⁰} :
    inftyVecVal v ≤ r ↔ ∀ i, Valued.v (v i) ≤ r := by
  simp [inftyVecVal, Finset.sup_le_iff]

theorem inftyVecVal_lt_iff {v : ι → RatFunc.CompletionAtInfty k} {r : ℤᵐ⁰} (hr : 0 < r) :
    inftyVecVal v < r ↔ ∀ i, Valued.v (v i) < r := by
  simpa [inftyVecVal] using Finset.sup_lt_iff (α := ℤᵐ⁰) (s := Finset.univ)
    (f := fun i => Valued.v (v i)) hr

theorem inftyVecVal_lt_exp_iff {v : ι → RatFunc.CompletionAtInfty k} {d : ℤ} :
    inftyVecVal v < WithZero.exp d ↔ ∀ i, Valued.v (v i) < WithZero.exp d :=
  inftyVecVal_lt_iff WithZero.exp_pos

@[simp]
theorem inftyVecVal_eq_zero_iff {v : ι → RatFunc.CompletionAtInfty k} :
    inftyVecVal v = 0 ↔ v = 0 := by
  rw [← nonpos_iff_eq_zero, inftyVecVal_le_iff]
  simp [funext_iff]

theorem inftyVecVal_add_le (u v : ι → RatFunc.CompletionAtInfty k) :
    inftyVecVal (u + v) ≤ max (inftyVecVal u) (inftyVecVal v) := by
  rw [inftyVecVal_le_iff]
  intro i
  exact (Valuation.map_add _ _ _).trans
    (max_le_max (inftyVecVal_le_iff.mp le_rfl i) (inftyVecVal_le_iff.mp le_rfl i))

@[simp]
theorem inftyVecVal_neg (v : ι → RatFunc.CompletionAtInfty k) :
    inftyVecVal (-v) = inftyVecVal v := by
  simp [inftyVecVal]

theorem inftyVecVal_smul (c : RatFunc.CompletionAtInfty k)
    (v : ι → RatFunc.CompletionAtInfty k) :
    inftyVecVal (c • v) = Valued.v c * inftyVecVal v := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · refine le_antisymm ?_ ?_
    · rw [inftyVecVal_le_iff]
      intro i
      rw [Pi.smul_apply, smul_eq_mul, map_mul]
      exact mul_le_mul_right (inftyVecVal_le_iff.mp le_rfl i) (Valued.v c)
    · have hvinv : inftyVecVal v ≤ (Valued.v c)⁻¹ * inftyVecVal (c • v) := by
        rw [inftyVecVal_le_iff]
        intro i
        have hvc : c⁻¹ * (c * v i) = v i := inv_mul_cancel_left₀ hc (v i)
        have hi : Valued.v (v i) = (Valued.v c)⁻¹ * Valued.v ((c • v) i) := by
          rw [← map_inv₀, ← map_mul, Pi.smul_apply, smul_eq_mul, hvc]
        rw [hi]
        exact mul_le_mul_of_nonneg_left (inftyVecVal_le_iff.mp le_rfl i) zero_le
      calc Valued.v c * inftyVecVal v
          ≤ Valued.v c * ((Valued.v c)⁻¹ * inftyVecVal (c • v)) :=
            mul_le_mul_of_nonneg_left hvinv zero_le
        _ = inftyVecVal (c • v) := by
            rw [← mul_assoc, mul_inv_cancel₀ ((Valuation.ne_zero_iff _).mpr hc), one_mul]

theorem inftyVecVal_mulVec_le_of_val_le_one
    {A : Matrix ι ι (RatFunc.CompletionAtInfty k)}
    (hA : ∀ i j, Valued.v (A i j) ≤ 1) (v : ι → RatFunc.CompletionAtInfty k) :
    inftyVecVal (A *ᵥ v) ≤ inftyVecVal v := by
  rw [inftyVecVal_le_iff]
  intro i
  rw [Matrix.mulVec, dotProduct]
  refine Valuation.map_sum_le (v := Valued.v) fun j _ => ?_
  rw [map_mul]
  calc Valued.v (A i j) * Valued.v (v j) ≤ 1 * inftyVecVal v :=
        mul_le_mul' (hA i j) (inftyVecVal_le_iff.mp le_rfl j)
    _ = inftyVecVal v := one_mul _

/-- Left multiplication by an invertible matrix over the valuation subring `𝒪_∞` preserves
`inftyVecVal`. -/
theorem inftyVecVal_map_valuationSubring_mulVec [DecidableEq ι]
    (U : GL ι (Valued.v : Valuation (RatFunc.CompletionAtInfty k) ℤᵐ⁰).valuationSubring)
    (v : ι → RatFunc.CompletionAtInfty k) :
    inftyVecVal ((GeneralLinearGroup.map (algebraMap _ (RatFunc.CompletionAtInfty k)) U :
        Matrix ι ι (RatFunc.CompletionAtInfty k)) *ᵥ v) =
      inftyVecVal v := by
  have hle (V : GL ι (Valued.v : Valuation (RatFunc.CompletionAtInfty k) ℤᵐ⁰).valuationSubring)
      (w : ι → RatFunc.CompletionAtInfty k) :
      inftyVecVal ((GeneralLinearGroup.map (algebraMap _ (RatFunc.CompletionAtInfty k)) V :
          Matrix ι ι (RatFunc.CompletionAtInfty k)) *ᵥ w) ≤ inftyVecVal w := by
    refine inftyVecVal_mulVec_le_of_val_le_one (fun i j => ?_) w
    rw [GeneralLinearGroup.map_apply]
    exact ((V : Matrix ι ι (Valued.v :
      Valuation (RatFunc.CompletionAtInfty k) ℤᵐ⁰).valuationSubring) i j).property
  refine le_antisymm (hle U v) ?_
  have hinv : v = (GeneralLinearGroup.map (algebraMap _ (RatFunc.CompletionAtInfty k)) U⁻¹ :
        Matrix ι ι (RatFunc.CompletionAtInfty k)) *ᵥ
        ((GeneralLinearGroup.map (algebraMap _ (RatFunc.CompletionAtInfty k)) U :
          Matrix ι ι (RatFunc.CompletionAtInfty k)) *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one,
      Units.val_one, Matrix.one_mulVec]
  conv_lhs => rw [hinv]
  exact hle U⁻¹ _

theorem inftyVecVal_diagGL_unitX_zpow_mulVec [DecidableEq ι] (e : ι → ℤ)
    (v : ι → RatFunc.CompletionAtInfty k) :
    inftyVecVal ((diagGL (fun i => unitX k ^ e i) :
        Matrix ι ι (RatFunc.CompletionAtInfty k)) *ᵥ v) =
      Finset.univ.sup fun i => WithZero.exp (e i) * Valued.v (v i) := by
  simp only [inftyVecVal, diagGL_coe, Matrix.mulVec_diagonal, map_mul, valuation_unitX_zpow]

theorem inftyVecVal_unitX_zpow_smul (j : ℤ) (v : ι → RatFunc.CompletionAtInfty k) :
    inftyVecVal (((unitX k ^ j : (RatFunc.CompletionAtInfty k)ˣ) :
        RatFunc.CompletionAtInfty k) • v) =
      WithZero.exp j * inftyVecVal v := by
  rw [inftyVecVal_smul, valuation_unitX_zpow]

theorem valuation_det_le_prod_inftyVecVal [DecidableEq ι]
    (A : Matrix ι ι (RatFunc.CompletionAtInfty k)) :
    Valued.v A.det ≤ ∏ j : ι, inftyVecVal (fun i => A i j) := by
  rw [Matrix.det_apply']
  refine Valuation.map_sum_le (v := Valued.v) fun σ _ => ?_
  rw [map_mul, map_prod]
  have hsign : Valued.v ((Equiv.Perm.sign σ : ℤ) : RatFunc.CompletionAtInfty k) ≤ 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  calc Valued.v ((Equiv.Perm.sign σ : ℤ) : RatFunc.CompletionAtInfty k) *
        ∏ j : ι, Valued.v (A (σ j) j)
      ≤ 1 * ∏ j : ι, inftyVecVal (fun i => A i j) :=
        mul_le_mul' hsign (Finset.prod_le_prod fun j _ =>
          Finset.le_sup (f := fun i => Valued.v (A i j)) (Finset.mem_univ (σ j)))
    _ = ∏ j : ι, inftyVecVal (fun i => A i j) := one_mul _

/-- The supremum valuation of the strictly negative Laurent parts of the coordinates of `v`. -/
noncomputable def inftyNegVecVal (v : ι → RatFunc.CompletionAtInfty k) : ℤᵐ⁰ :=
  inftyVecVal fun i => RatFunc.CompletionAtInfty.negPart (v i)

@[simp]
theorem inftyNegVecVal_zero : inftyNegVecVal (0 : ι → RatFunc.CompletionAtInfty k) = 0 := by
  rw [inftyNegVecVal]
  simp only [Pi.zero_apply, RatFunc.CompletionAtInfty.negPart_zero]
  exact inftyVecVal_zero

theorem inftyNegVecVal_lt_exp_iff {v : ι → RatFunc.CompletionAtInfty k} {c : ℤ} (hc : 0 ≤ c) :
    inftyNegVecVal v < WithZero.exp (-c) ↔
      ∃ y : ι → k[X], inftyVecVal (v + algebraMap k[X] (RatFunc.CompletionAtInfty k) ∘ y) <
        WithZero.exp (-c) := by
  simp only [inftyNegVecVal, inftyVecVal_lt_exp_iff, Pi.add_apply, Function.comp_apply,
    valuation_negPart_lt_exp_iff hc]
  exact Classical.skolem

theorem eq_neg_polyPart_of_inftyVecVal_add_lt {v : ι → RatFunc.CompletionAtInfty k}
    {y : ι → k[X]} {c : ℤ} (hc : 0 ≤ c)
    (h : inftyVecVal (v + algebraMap k[X] (RatFunc.CompletionAtInfty k) ∘ y) <
      WithZero.exp (-c)) :
    y = fun i => -polyPart (v i) := by
  funext i
  exact eq_neg_polyPart_of_valuation_add_lt hc (inftyVecVal_lt_exp_iff.mp h i)

end VecVal

section OrthogonalFactorization

variable {k : Type*} [Field k] [DecidableEq (RatFunc k)] {N : ℕ}

private theorem valuation_det_map_polynomial_eq_one (γ : GL (Fin N) k[X]) :
    Valued.v ((GeneralLinearGroup.map (algebraMap k[X] (RatFunc.CompletionAtInfty k)) γ :
      Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)).det) = 1 := by
  have hunit : IsUnit (γ : Matrix (Fin N) (Fin N) k[X]).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp γ.isUnit
  obtain ⟨r, hr, hCr⟩ := Polynomial.isUnit_iff.mp hunit
  have hdet : ((GeneralLinearGroup.map (algebraMap k[X] (RatFunc.CompletionAtInfty k)) γ :
      Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)).det) =
      algebraMap k (RatFunc.CompletionAtInfty k) r := by
    have hmap : (GeneralLinearGroup.map (algebraMap k[X] (RatFunc.CompletionAtInfty k)) γ :
        Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) =
        (algebraMap k[X] (RatFunc.CompletionAtInfty k)).mapMatrix
          (γ : Matrix (Fin N) (Fin N) k[X]) :=
      rfl
    rw [hmap, ← RingHom.map_det, ← hCr, algebraMap_polynomial_C]
  rw [hdet]
  exact valuation_algebraMap_C hr.ne_zero

private theorem inftyVecVal_col_ne_zero (B : GL (Fin N) (RatFunc.CompletionAtInfty k))
    (j : Fin N) :
    inftyVecVal (fun i => (B : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) i j) ≠ 0 := by
  intro h
  have hcol : ∀ i, (B : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) i j = 0 := by
    simpa [inftyVecVal_eq_zero_iff, funext_iff] using h
  have hdet : (B : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)).det = 0 :=
    Matrix.det_eq_zero_of_column_eq_zero j hcol
  exact ((Matrix.isUnit_iff_isUnit_det _).mp B.isUnit).ne_zero hdet

private noncomputable def colLogSum (B : GL (Fin N) (RatFunc.CompletionAtInfty k)) : ℤ :=
  ∑ j : Fin N, WithZero.log
    (inftyVecVal fun i => (B : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) i j)

private theorem log_valuation_det_le_colLogSum (B : GL (Fin N) (RatFunc.CompletionAtInfty k)) :
    WithZero.log (Valued.v (B : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)).det) ≤
      colLogSum B := by
  have hdet0 : Valued.v (B : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)).det ≠ 0 := by
    simp [((Matrix.isUnit_iff_isUnit_det _).mp B.isUnit).ne_zero]
  have hexp_sum (s : Finset (Fin N)) (f : Fin N → ℤ) :
      WithZero.exp (∑ j ∈ s, f j) = ∏ j ∈ s, WithZero.exp (f j) := by
    induction s using Finset.induction with
    | empty => simp
    | insert j s hj hs => simp [hj, hs, WithZero.exp_add]
  have hprod_eq :
      WithZero.exp (colLogSum B) =
        ∏ j : Fin N, inftyVecVal (fun i =>
          (B : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) i j) := by
    rw [colLogSum, hexp_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    exact WithZero.exp_log (inftyVecVal_col_ne_zero B j)
  rw [← WithZero.exp_le_exp, WithZero.exp_log hdet0, hprod_eq]
  exact valuation_det_le_prod_inftyVecVal
    (B : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k))

private theorem exists_min_colLogSum (M : GL (Fin N) (RatFunc.CompletionAtInfty k)) :
    ∃ γ : GL (Fin N) k[X], ∀ γ' : GL (Fin N) k[X],
      colLogSum (M * GeneralLinearGroup.map (algebraMap k[X] _) γ) ≤
        colLogSum (M * GeneralLinearGroup.map (algebraMap k[X] _) γ') := by
  let score (γ : GL (Fin N) k[X]) : ℕ :=
    (colLogSum (M * GeneralLinearGroup.map (algebraMap k[X] _) γ) -
      WithZero.log (Valued.v (M : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)).det)).toNat
  have hdet_eq (γ : GL (Fin N) k[X]) :
      Valued.v ((M * GeneralLinearGroup.map (algebraMap k[X] (RatFunc.CompletionAtInfty k)) γ :
        GL (Fin N) (RatFunc.CompletionAtInfty k)) :
        Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)).det =
      Valued.v (M : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)).det := by
    rw [Units.val_mul, Matrix.det_mul, map_mul, valuation_det_map_polynomial_eq_one, mul_one]
  have hge (γ : GL (Fin N) k[X]) :
      WithZero.log (Valued.v (M : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)).det) ≤
        colLogSum (M * GeneralLinearGroup.map (algebraMap k[X] _) γ) :=
    (congrArg WithZero.log (hdet_eq γ)).symm.trans_le
      (log_valuation_det_le_colLogSum
        (M * GeneralLinearGroup.map (algebraMap k[X] (RatFunc.CompletionAtInfty k)) γ))
  classical
  obtain ⟨γ₀, hγ₀⟩ := Nat.find_spec (⟨score 1, 1, rfl⟩ : ∃ n, ∃ γ, score γ = n)
  refine ⟨γ₀, fun γ' => ?_⟩
  have hmin : score γ₀ ≤ score γ' := hγ₀ ▸ Nat.find_min' _ ⟨γ', rfl⟩
  have h0 := hge γ₀
  have h1 := hge γ'
  dsimp only [score] at hmin
  omega

private noncomputable def colCombUnit (j₀ : Fin N) (p : Fin N → k[X]) (hp : p j₀ = 0) :
    GL (Fin N) k[X] :=
  let C : Matrix (Fin N) (Fin N) k[X] := Matrix.of fun i j => if j = j₀ then p i else 0
  have hCC : C * C = 0 := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.mul_apply]
    change ∑ r : Fin N, C i r * C r j = 0
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases hr : r = j₀
    · rw [hr]; by_cases hj : j = j₀ <;> simp [C, hj, hp]
    · simp [C, hr]
  { val := 1 + C
    inv := 1 - C
    val_inv := by simp [add_mul, mul_sub, hCC]
    inv_val := by simp [sub_mul, mul_add, hCC] }

private theorem mul_colCombUnit_apply (B : GL (Fin N) (RatFunc.CompletionAtInfty k))
    (j₀ : Fin N) (p : Fin N → k[X]) (hp : p j₀ = 0) (i j : Fin N) :
    (((B * GeneralLinearGroup.map (algebraMap k[X] (RatFunc.CompletionAtInfty k))
        (colCombUnit j₀ p hp) : GL (Fin N) (RatFunc.CompletionAtInfty k)) :
        Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) i j) =
      if j = j₀ then (B : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) i j₀ +
        ∑ r : Fin N, (B : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) i r *
          algebraMap k[X] (RatFunc.CompletionAtInfty k) (p r)
      else (B : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) i j := by
  rw [Units.val_mul, Matrix.mul_apply]
  simp only [colCombUnit, GeneralLinearGroup.map_apply, Matrix.add_apply, Matrix.one_apply,
    Matrix.of_apply, map_add, apply_ite (algebraMap k[X] (RatFunc.CompletionAtInfty k)),
    map_zero, map_one]
  split_ifs with hj
  · subst hj
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · simp only [add_zero, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private noncomputable def colCombPoly [DecidableEq k]
    (e : Fin N → ℤ) (j₀ : Fin N) (c : Fin N → k) (j : Fin N) : k[X] :=
  if j = j₀ ∨ c j = 0 then 0
  else Polynomial.C ((c j₀)⁻¹ * c j) * Polynomial.X ^ (e j₀ - e j).toNat

private theorem colComb_entry_valuation_le [DecidableEq k]
    (B : GL (Fin N) (RatFunc.CompletionAtInfty k)) {e : Fin N → ℤ}
    (hB : ∀ i j, Valued.v ((B : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) i j) ≤
      WithZero.exp (e j))
    {c : Fin N → k} {j₀ : Fin N} (hmax : ∀ j, c j ≠ 0 → e j ≤ e j₀) (i : Fin N) :
    Valued.v ((B : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) i j₀ +
        ∑ j : Fin N, (B : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) i j *
          algebraMap k[X] (RatFunc.CompletionAtInfty k) (colCombPoly e j₀ c j)) ≤
      WithZero.exp (e j₀) := by
  refine Valued.v.map_add_le (hB i j₀)
    (Valuation.map_sum_le (v := Valued.v) fun j _ => ?_)
  dsimp only [colCombPoly]
  split_ifs with hj
  · simp
  · push Not at hj
    have hej : e j ≤ e j₀ := hmax j hj.2
    rw [map_mul, map_mul, map_pow, algebraMap_polynomial_C, algebraMap_polynomial_X,
      map_mul, Valuation.map_pow, valuation_algebraMap_X, ← WithZero.exp_nsmul, nsmul_eq_mul,
      mul_one, Int.toNat_of_nonneg (by omega), mul_left_comm]
    calc Valued.v (algebraMap k (RatFunc.CompletionAtInfty k) ((c j₀)⁻¹ * c j)) *
          (Valued.v ((B : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) i j) *
            WithZero.exp (e j₀ - e j))
        ≤ 1 * (WithZero.exp (e j) * WithZero.exp (e j₀ - e j)) :=
          mul_le_mul' (valuation_algebraMap_C_le_one _)
            (mul_le_mul_of_nonneg_right (hB i j) zero_le)
      _ = WithZero.exp (e j₀) := by rw [one_mul, ← WithZero.exp_add]; congr 1; omega

private theorem colComb_entry_leading_coeff_term [DecidableEq k]
    (B : GL (Fin N) (RatFunc.CompletionAtInfty k)) {e : Fin N → ℤ}
    {c : Fin N → k} {j₀ : Fin N} (hmax : ∀ j, c j ≠ 0 → e j ≤ e j₀) (i j : Fin N) :
    coeff ((B : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) i j *
        algebraMap k[X] (RatFunc.CompletionAtInfty k) (colCombPoly e j₀ c j)) (e j₀) =
      if j = j₀ then 0 else (c j₀)⁻¹ * c j *
        coeff ((B : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) i j) (e j) := by
  dsimp only [colCombPoly]
  by_cases hj : j = j₀
  · simp [hj]
  · rw [ite_eq_right (fun h => absurd h hj)]
    by_cases hcj : c j = 0
    · simp [hcj]
    · rw [ite_eq_right (fun h => h.elim (fun h1 => absurd h1 hj) (fun h2 => absurd h2 hcj))]
      have hej : e j ≤ e j₀ := hmax j hcj
      have hpow : algebraMap (RatFunc k) (RatFunc.CompletionAtInfty k) RatFunc.X ^
          (e j₀ - e j).toNat =
          ((unitX k ^ (e j₀ - e j) : (RatFunc.CompletionAtInfty k)ˣ) :
            RatFunc.CompletionAtInfty k) := by
        rw [val_unitX_zpow, ← _root_.zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr hej)]
      rw [map_mul, map_pow, algebraMap_polynomial_C, algebraMap_polynomial_X, mul_left_comm,
        coeff_algebraMap_C_mul, hpow,
        mul_comm ((B : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) i j),
        coeff_unitX_zpow_mul, sub_sub_cancel]

private theorem colComb_entry_leading_coeff_eq_zero [DecidableEq k]
    (B : GL (Fin N) (RatFunc.CompletionAtInfty k)) {e : Fin N → ℤ}
    {c : Fin N → k} {j₀ : Fin N} (hj₀ : c j₀ ≠ 0) (hmax : ∀ j, c j ≠ 0 → e j ≤ e j₀)
    (hker : (Matrix.of fun i j =>
        coeff ((B : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) i j) (e j)) *ᵥ c = 0)
    (i : Fin N) :
    coeff ((B : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) i j₀ +
        ∑ j : Fin N, (B : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) i j *
          algebraMap k[X] (RatFunc.CompletionAtInfty k) (colCombPoly e j₀ c j)) (e j₀) = 0 := by
  rw [coeff_add, coeff_sum, Finset.sum_congr rfl fun j _ =>
    colComb_entry_leading_coeff_term B hmax i j]
  have hrow := congrFun hker i
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hrow
  have hsum : ∑ j : Fin N, (c j₀)⁻¹ * c j *
      coeff ((B : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) i j) (e j) = 0 := by
    calc ∑ j : Fin N, (c j₀)⁻¹ * c j *
          coeff ((B : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) i j) (e j)
        = (c j₀)⁻¹ * ∑ j : Fin N,
            coeff ((B : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) i j) (e j) * c j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
      _ = 0 := by rw [hrow, mul_zero]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)] at hsum
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀), ite_eq_left (by simp), zero_add]
  have herase : ∑ j ∈ Finset.univ.erase j₀,
      (if j = j₀ then 0 else (c j₀)⁻¹ * c j *
        coeff ((B : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) i j) (e j)) =
      ∑ j ∈ Finset.univ.erase j₀, (c j₀)⁻¹ * c j *
        coeff ((B : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) i j) (e j) :=
    Finset.sum_congr rfl fun j hj => ite_eq_right (fun h => absurd h (Finset.ne_of_mem_erase hj))
  rw [herase]
  simpa [inv_mul_cancel₀ hj₀] using hsum

private theorem drop_col_of_leadingMatrix_ker (B : GL (Fin N) (RatFunc.CompletionAtInfty k))
    {c : Fin N → k} (hc : c ≠ 0)
    (hker : (Matrix.of fun i j =>
        coeff ((B : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) i j)
          (WithZero.log (inftyVecVal fun r =>
            (B : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) r j))) *ᵥ c = 0) :
    ∃ γ : GL (Fin N) k[X],
      colLogSum (B * GeneralLinearGroup.map (algebraMap k[X] _) γ) < colLogSum B := by
  classical
  let e (j : Fin N) : ℤ :=
    WithZero.log (inftyVecVal fun r =>
      (B : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) r j)
  have hB (i j : Fin N) :
      Valued.v ((B : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) i j) ≤
        WithZero.exp (e j) := by
    dsimp only [e]; rw [WithZero.exp_log (inftyVecVal_col_ne_zero B j)]
    exact Finset.le_sup
      (f := fun r => Valued.v ((B : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) r j))
      (Finset.mem_univ i)
  let s : Finset (Fin N) := Finset.univ.filter fun j => c j ≠ 0
  have hs : s.Nonempty := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hc
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  obtain ⟨j₀, hj₀s, hj₀max⟩ := Finset.exists_max_image s e hs
  have hj₀ : c j₀ ≠ 0 := (Finset.mem_filter.mp hj₀s).2
  have hmax (j : Fin N) (hj : c j ≠ 0) : e j ≤ e j₀ :=
    hj₀max j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
  have hp0 : colCombPoly e j₀ c j₀ = 0 := by simp [colCombPoly]
  let B' := B * GeneralLinearGroup.map (algebraMap k[X] _) (colCombUnit j₀ (colCombPoly e j₀ c) hp0)
  have hcol_lt : inftyVecVal (fun i =>
      (B' : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) i j₀) < WithZero.exp (e j₀) := by
    rw [inftyVecVal_lt_exp_iff]; intro i
    have hmul : (B' : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) i j₀ =
        (B : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) i j₀ +
          ∑ r : Fin N, (B : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) i r *
            algebraMap k[X] (RatFunc.CompletionAtInfty k) (colCombPoly e j₀ c r) := by
      simpa only [B', ↓reduceIte] using
        mul_colCombUnit_apply B j₀ (colCombPoly e j₀ c) hp0 i j₀
    rw [hmul]
    exact valuation_lt_exp_of_le_of_coeff_eq_zero
      (colComb_entry_valuation_le B hB hmax i)
      (colComb_entry_leading_coeff_eq_zero B hj₀ hmax hker i)
  have hlt_log : WithZero.log (inftyVecVal fun i =>
      (B' : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) i j₀) < e j₀ :=
    WithZero.exp_lt_exp.mp (by rwa [WithZero.exp_log (inftyVecVal_col_ne_zero B' j₀)])
  refine ⟨colCombUnit j₀ (colCombPoly e j₀ c) hp0,
    Finset.sum_lt_sum (fun j _ => ?_) ⟨j₀, Finset.mem_univ _, hlt_log⟩⟩
  · by_cases hj : j = j₀
    · subst hj; exact hlt_log.le
    · have hcol_eq : (fun i => (B' : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) i j) =
          fun i => (B : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) i j :=
        funext fun i => by
          simpa only [B', Units.val_mul, ite_eq_right (fun h => absurd h hj)] using
            mul_colCombUnit_apply B j₀ (colCombPoly e j₀ c) hp0 i j
      rw [hcol_eq]

private theorem det_leadingMatrix_ne_zero_of_min_colLogSum
    (B : GL (Fin N) (RatFunc.CompletionAtInfty k))
    (hmin : ∀ γ' : GL (Fin N) k[X],
      colLogSum B ≤ colLogSum (B * GeneralLinearGroup.map (algebraMap k[X] _) γ')) :
    (Matrix.of fun i j =>
        coeff ((B : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) i j)
          (WithZero.log (inftyVecVal fun r =>
            (B : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) r j))).det ≠ 0 := by
  intro hdet
  obtain ⟨c, hc, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  obtain ⟨γ, hlt⟩ := drop_col_of_leadingMatrix_ker B hc hker
  exact (hmin γ).not_gt hlt

private theorem valuationSubring_valuation_le_one_iff (x : RatFunc.CompletionAtInfty k) :
    (Valued.v : Valuation (RatFunc.CompletionAtInfty k) ℤᵐ⁰).valuationSubring.valuation x ≤ 1 ↔
      Valued.v x ≤ 1 := by
  rw [ValuationSubring.valuation_le_one_iff, Valuation.mem_valuationSubring_iff]

private theorem valuationSubring_valuation_eq_one_iff (x : RatFunc.CompletionAtInfty k) :
    (Valued.v : Valuation (RatFunc.CompletionAtInfty k) ℤᵐ⁰).valuationSubring.valuation x = 1 ↔
      Valued.v x = 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · constructor <;> intro h
    · refine le_antisymm ((valuationSubring_valuation_le_one_iff x).mp h.le) ?_
      have hinv : Valued.v x⁻¹ ≤ 1 :=
        (valuationSubring_valuation_le_one_iff x⁻¹).mp (by simp [h])
      have hmul : Valued.v x * Valued.v x⁻¹ ≤ Valued.v x * 1 :=
        mul_le_mul_of_nonneg_left hinv zero_le
      rwa [← map_mul, mul_inv_cancel₀ hx, map_one, mul_one] at hmul
    · refine le_antisymm ((valuationSubring_valuation_le_one_iff x).mpr h.le) ?_
      have hinv :
          (Valued.v : Valuation (RatFunc.CompletionAtInfty k) ℤᵐ⁰).valuationSubring.valuation
            x⁻¹ ≤ 1 :=
        (valuationSubring_valuation_le_one_iff x⁻¹).mpr (by simp [h])
      have hmul :
          (Valued.v : Valuation (RatFunc.CompletionAtInfty k) ℤᵐ⁰).valuationSubring.valuation x *
            (Valued.v : Valuation (RatFunc.CompletionAtInfty k) ℤᵐ⁰).valuationSubring.valuation
              x⁻¹ ≤
            (Valued.v : Valuation (RatFunc.CompletionAtInfty k) ℤᵐ⁰).valuationSubring.valuation x *
              1 :=
        mul_le_mul_of_nonneg_left hinv zero_le
      rwa [← map_mul, mul_inv_cancel₀ hx, map_one, mul_one] at hmul

private theorem exists_map_valuationSubring_of_min_colLogSum
    (B : GL (Fin N) (RatFunc.CompletionAtInfty k))
    (hmin : ∀ γ' : GL (Fin N) k[X],
      colLogSum B ≤ colLogSum (B * GeneralLinearGroup.map (algebraMap k[X] _) γ'))
    (e : Fin N → ℤ)
    (he : ∀ j, e j = WithZero.log (inftyVecVal fun r =>
      (B : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) r j)) :
    ∃ U : GL (Fin N) (Valued.v : Valuation (RatFunc.CompletionAtInfty k) ℤᵐ⁰).valuationSubring,
      GeneralLinearGroup.map (algebraMap _ _) U = B * diagGL (fun j => unitX k ^ (-e j)) := by
  have hLdet := det_leadingMatrix_ne_zero_of_min_colLogSum B hmin
  let A : GL (Fin N) (RatFunc.CompletionAtInfty k) := B * diagGL (fun j => unitX k ^ (-e j))
  let O := (Valued.v : Valuation (RatFunc.CompletionAtInfty k) ℤᵐ⁰).valuationSubring
  have hA_le (i j : Fin N) :
      O.valuation ((A : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) i j) ≤ 1 := by
    have hB_le :
        Valued.v ((B : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) i j) ≤
          WithZero.exp (e j) := by
      rw [he j, WithZero.exp_log (inftyVecVal_col_ne_zero B j)]
      exact Finset.le_sup
        (f := fun r => Valued.v ((B : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) r j))
        (Finset.mem_univ i)
    have hAij : (A : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) i j =
        (B : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) i j *
          ((unitX k ^ (-e j) : (RatFunc.CompletionAtInfty k)ˣ) :
            RatFunc.CompletionAtInfty k) := by
      simp [A, Units.val_mul, diagGL_coe, Matrix.mul_diagonal]
    rw [valuationSubring_valuation_le_one_iff, hAij, map_mul, valuation_unitX_zpow]
    calc Valued.v ((B : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) i j) *
          WithZero.exp (-e j)
        ≤ WithZero.exp (e j) * WithZero.exp (-e j) :=
          mul_le_mul_of_nonneg_right hB_le zero_le
      _ = 1 := by rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]
  obtain ⟨A₀, hA₀⟩ := O.exists_map_matrix_eq_of_valuation_le_one hA_le
  have hdet_eq : (constantCoeffHom k) A₀.det ≠ 0 := by
    rw [RingHom.map_det]
    convert hLdet using 2
    ext i j
    have hAij : (A₀ i j : RatFunc.CompletionAtInfty k) =
        (A : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) i j :=
      congr_fun₂ hA₀ i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, constantCoeffHom_apply, hAij,
      Matrix.of_apply]
    have hAij' : (A : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) i j =
        ((unitX k ^ (-e j) : (RatFunc.CompletionAtInfty k)ˣ) : RatFunc.CompletionAtInfty k) *
          (B : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) i j := by
      simp [A, Units.val_mul, diagGL_coe, Matrix.mul_diagonal, mul_comm]
    rw [hAij', coeff_unitX_zpow_mul, sub_neg_eq_add, zero_add, he j]
  have hAdet :
      O.valuation (A : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)).det = 1 := by
    have hdetA : (A : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)).det =
        algebraMap O (RatFunc.CompletionAtInfty k) A₀.det := by
      rw [← hA₀, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    rw [hdetA, valuationSubring_valuation_eq_one_iff]
    exact (valuation_eq_one_iff_constantCoeffHom_ne_zero (K := k) A₀.det).mpr hdet_eq
  obtain ⟨U, hU⟩ := O.exists_map_eq_of_valuation_le_one_of_valuation_det_eq_one hA_le hAdet
  exact ⟨U, hU⟩

private theorem colLogSum_mul_permutationGL (B₀ : GL (Fin N) (RatFunc.CompletionAtInfty k))
    (σ : Equiv.Perm (Fin N)) :
    (∀ j, (fun i =>
        ((B₀ * GeneralLinearGroup.map (algebraMap k[X] _) (permutationGL σ) :
          GL (Fin N) (RatFunc.CompletionAtInfty k)) :
          Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) i j) =
        fun i => (B₀ : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) i (σ j)) ∧
      colLogSum (B₀ * GeneralLinearGroup.map (algebraMap k[X] _) (permutationGL σ)) =
        colLogSum B₀ := by
  have hcol (j : Fin N) :
      (fun i =>
        ((B₀ * GeneralLinearGroup.map (algebraMap k[X] _) (permutationGL σ) :
          GL (Fin N) (RatFunc.CompletionAtInfty k)) :
          Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) i j) =
        fun i => (B₀ : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) i (σ j) := by
    ext i
    have hperm : GeneralLinearGroup.map (algebraMap k[X] (RatFunc.CompletionAtInfty k))
        (permutationGL σ) = permutationGL σ := by
      apply Units.ext; ext a b; simp [permutationGL_coe, Equiv.Perm.permMatrix]
    simp [hperm]
  refine ⟨hcol, ?_⟩
  simp only [colLogSum, hcol]
  exact Equiv.sum_comp σ fun j =>
    WithZero.log (inftyVecVal fun i =>
      (B₀ : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) i j)

/-- **Orthogonal factorization of `GL_N(k((T⁻¹)))`.** Every invertible matrix `M` over
`RatFunc.CompletionAtInfty k` factors as `U · diag(T^e) · γ` with `U ∈ GL_N(𝒪_∞)`,
`Monotone e`, and `γ ∈ GL_N(k[T])`. -/
theorem exists_orthogonal_factorization (M : GL (Fin N) (RatFunc.CompletionAtInfty k)) :
    ∃ (U : GL (Fin N) (Valued.v : Valuation (RatFunc.CompletionAtInfty k) ℤᵐ⁰).valuationSubring)
      (e : Fin N → ℤ) (γ : GL (Fin N) k[X]),
      Monotone e ∧
      M = GeneralLinearGroup.map (algebraMap _ _) U *
          diagGL (fun i => unitX k ^ e i) *
          GeneralLinearGroup.map (algebraMap k[X] _) γ := by
  obtain ⟨γ₀, hγ₀⟩ := exists_min_colLogSum M
  let B₀ := M * GeneralLinearGroup.map (algebraMap k[X] _) γ₀
  let e₀ (j : Fin N) : ℤ := WithZero.log (inftyVecVal fun r =>
    (B₀ : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) r j)
  let σ : Equiv.Perm (Fin N) := Tuple.sort e₀
  let B₁ := B₀ * GeneralLinearGroup.map (algebraMap k[X] _) (permutationGL σ)
  obtain ⟨hB₁_col, hB₁_sum⟩ := colLogSum_mul_permutationGL B₀ σ
  have hB₁_eq : B₁ = M * GeneralLinearGroup.map (algebraMap k[X] _) (γ₀ * permutationGL σ) := by
    simp [B₁, B₀, map_mul, mul_assoc]
  have hB₁_min : ∀ γ' : GL (Fin N) k[X],
      colLogSum B₁ ≤ colLogSum (B₁ * GeneralLinearGroup.map (algebraMap k[X] _) γ') := fun γ' => by
    rw [hB₁_sum, hB₁_eq, mul_assoc, ← map_mul]; exact hγ₀ _
  let e (j : Fin N) : ℤ := e₀ (σ j)
  have he_eq (j : Fin N) : e j = WithZero.log (inftyVecVal fun r =>
      (B₁ : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) r j) := by
    dsimp only [e, e₀, B₁]
    rw [hB₁_col j]
  obtain ⟨U, hU⟩ := exists_map_valuationSubring_of_min_colLogSum B₁ hB₁_min e he_eq
  refine ⟨U, e, (γ₀ * permutationGL σ)⁻¹, Tuple.monotone_sort e₀, ?_⟩
  have hdiag : diagGL (fun j => unitX k ^ (-e j)) * diagGL (fun j => unitX k ^ e j) = 1 := by
    rw [← map_mul]; convert map_one (diagGL (ι := Fin N) (k := RatFunc.CompletionAtInfty k))
    ext j; simp
  calc M = B₁ * (GeneralLinearGroup.map (algebraMap k[X] _) (γ₀ * permutationGL σ))⁻¹ := by
        rw [hB₁_eq, mul_inv_cancel_right]
    _ = GeneralLinearGroup.map (algebraMap _ _) U * diagGL (fun j => unitX k ^ e j) *
          GeneralLinearGroup.map (algebraMap k[X] _) (γ₀ * permutationGL σ)⁻¹ := by
        rw [hU, map_inv, mul_assoc B₁, hdiag, mul_one]

end OrthogonalFactorization

section SuccessiveMinima

variable {k : Type*} [Field k] [DecidableEq (RatFunc k)] {N : ℕ}

/-- There exist `m` vectors in `Λ` that are linearly independent over `RatFunc.CompletionAtInfty k`
and lie in the closed ball `{v | inftyVecVal v ≤ r}`. -/
def HasLinIndepInBall (Λ : Submodule k[X] (Fin N → RatFunc.CompletionAtInfty k))
    (m : ℕ) (r : ℤᵐ⁰) : Prop :=
  ∃ u : Fin m → (Fin N → RatFunc.CompletionAtInfty k),
    LinearIndependent (RatFunc.CompletionAtInfty k) u ∧
      ∀ j, u j ∈ Λ ∧ inftyVecVal (u j) ≤ r

/-- The `i`-th successive minimum `R̂_i` of a polynomial lattice `Λ ⊂ k((T⁻¹))^N`: the least
radius `r ∈ exp ℤ` such that `{v ∈ Λ | inftyVecVal v ≤ r}` contains `i + 1` vectors linearly
independent over `k((T⁻¹))`. -/
noncomputable def successiveMinimum (Λ : Submodule k[X] (Fin N → RatFunc.CompletionAtInfty k))
    (i : Fin N) : ℤᵐ⁰ := by
  classical
  exact if h : ∃ d : ℤ, IsLeast {r | HasLinIndepInBall Λ (i.val + 1) r} (WithZero.exp d) then
    WithZero.exp h.choose
  else 0

private theorem linearIndependent_cols_of_gl (D : GL (Fin N) (RatFunc.CompletionAtInfty k)) :
    LinearIndependent (RatFunc.CompletionAtInfty k)
      fun j : Fin N => fun i => (D : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) i j := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have hmul : (D : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) *ᵥ c = 0 := by
    ext i
    simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hc i
  have hinv := congrArg ((↑D⁻¹ : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) *ᵥ ·) hmul
  simpa [Matrix.mulVec_mulVec, ← Units.val_mul] using congrFun hinv j

theorem inftyVecVal_map_mulVec_of_factorization
    {U : GL (Fin N) (Valued.v : Valuation (RatFunc.CompletionAtInfty k) ℤᵐ⁰).valuationSubring}
    {e : Fin N → ℤ} (c : Fin N → k[X]) :
    inftyVecVal (((GeneralLinearGroup.map (algebraMap _ (RatFunc.CompletionAtInfty k)) U *
        diagGL (fun j => unitX k ^ e j) : GL (Fin N) (RatFunc.CompletionAtInfty k)) :
        Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) *ᵥ (algebraMap k[X] _ ∘ c)) =
      Finset.univ.sup fun j =>
        WithZero.exp (e j) * Valued.v (algebraMap k[X] (RatFunc.CompletionAtInfty k) (c j)) := by
  rw [Units.val_mul, ← Matrix.mulVec_mulVec, inftyVecVal_map_valuationSubring_mulVec,
    inftyVecVal_diagGL_unitX_zpow_mulVec]
  rfl

private theorem finrank_span_cols_lt_le
    (D : GL (Fin N) (RatFunc.CompletionAtInfty k)) (i : Fin N) :
    let cols : Fin N → (Fin N → RatFunc.CompletionAtInfty k) :=
      fun j r' => (D : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) r' j
    Module.finrank (RatFunc.CompletionAtInfty k)
        (Submodule.span (RatFunc.CompletionAtInfty k) (cols '' {j : Fin N | j.val < i.val})) ≤
      i.val := by
  classical
  intro cols
  let S := cols '' {j : Fin N | j.val < i.val}
  refine (finrank_span_le_card S).trans ?_
  have hcard_S : S.toFinset.card ≤ (Finset.univ.filter (fun j : Fin N => j.val < i.val)).card := by
    simpa [S, Set.toFinset_image] using Finset.card_image_le
  have hbij : Finset.univ.filter (fun j : Fin N => j.val < i.val) =
      Finset.univ.image (fun t : Fin i.val => (⟨t.val, by omega⟩ : Fin N)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hj => ⟨⟨j.val, hj⟩, rfl⟩, fun ⟨t, ht⟩ => ht ▸ t.isLt⟩
  have hfilt : (Finset.univ.filter (fun j : Fin N => j.val < i.val)).card = i.val := by
    rw [hbij]
    exact (Finset.card_image_of_injective Finset.univ
      fun a b h => Fin.ext (Fin.mk.inj h)).trans (Finset.card_fin i.val)
  exact hcard_S.trans hfilt.le

private theorem mem_span_cols_lt_of_val_le
    {U : GL (Fin N) (Valued.v : Valuation (RatFunc.CompletionAtInfty k) ℤᵐ⁰).valuationSubring}
    {e : Fin N → ℤ} (he : Monotone e) {i : Fin N} {r : ℤᵐ⁰} (hlt : r < WithZero.exp (e i))
    {v : Fin N → RatFunc.CompletionAtInfty k}
    (hv_mem : v ∈ (coefficientLattice (R := k[X])
      (GeneralLinearGroup.map (algebraMap _ _) U * diagGL (fun j => unitX k ^ e j)) :
      Submodule k[X] _))
    (hv_val : inftyVecVal v ≤ r) :
    v ∈ Submodule.span (RatFunc.CompletionAtInfty k)
      ((fun j r' => ((GeneralLinearGroup.map (algebraMap _ _) U *
        diagGL (fun j => unitX k ^ e j) : GL (Fin N) _) :
        Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) r' j) ''
        {j : Fin N | j.val < i.val}) := by
  let D := GeneralLinearGroup.map (algebraMap _ _) U * diagGL (fun j => unitX k ^ e j)
  let cols : Fin N → (Fin N → RatFunc.CompletionAtInfty k) :=
    fun j r' => (D : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) r' j
  obtain ⟨c, hc⟩ := (mem_coefficientLattice_iff D).mp hv_mem
  have hcz (j : Fin N) (hj : i.val ≤ j.val) : c j = 0 := by
    by_contra hc0
    have h1 : WithZero.exp (e i) ≤ WithZero.exp (e j) :=
      WithZero.exp_le_exp.mpr (he (Fin.mk_le_mk.mpr hj))
    have h2 : WithZero.exp (e j) ≤ inftyVecVal v := by
      rw [← hc, inftyVecVal_map_mulVec_of_factorization]
      have hval : 1 ≤ Valued.v (algebraMap k[X] (RatFunc.CompletionAtInfty k) (c j)) :=
        not_lt.mp fun hlt1 => hc0 (valuation_algebraMap_polynomial_lt_one_iff.mp hlt1)
      have hmul : WithZero.exp (e j) * 1 ≤
          WithZero.exp (e j) * Valued.v (algebraMap k[X] (RatFunc.CompletionAtInfty k) (c j)) :=
        mul_le_mul_of_nonneg_left hval zero_le
      exact le_trans (by simpa using hmul) (Finset.le_sup (Finset.mem_univ j))
    exact hlt.not_ge (h1.trans (h2.trans hv_val))
  have hv_eq : v = ∑ j ∈ Finset.univ.filter (fun j : Fin N => j.val < i.val),
      algebraMap k[X] (RatFunc.CompletionAtInfty k) (c j) • cols j := by
    rw [← hc]; ext r'
    simp only [Matrix.mulVec, dotProduct, Function.comp_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, cols]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin N => j.val < i.val)]
    have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin N => ¬j.val < i.val),
        (D : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) r' j *
          algebraMap k[X] _ (c j) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        rw [hcz j (by simp only [Finset.mem_filter, not_lt] at hj; exact hj.2), map_zero, mul_zero]
    rw [hzero, add_zero]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [hv_eq]
  exact Submodule.sum_mem _ fun j hj =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, by simpa using hj, rfl⟩)

private theorem exp_le_of_hasLinIndepInBall
    {M : GL (Fin N) (RatFunc.CompletionAtInfty k)}
    {U : GL (Fin N) (Valued.v : Valuation (RatFunc.CompletionAtInfty k) ℤᵐ⁰).valuationSubring}
    {e : Fin N → ℤ} {γ : GL (Fin N) k[X]} (he : Monotone e)
    (hM : M = GeneralLinearGroup.map (algebraMap _ _) U *
        diagGL (fun j => unitX k ^ e j) * GeneralLinearGroup.map (algebraMap k[X] _) γ)
    {i : Fin N} {r : ℤᵐ⁰}
    (h : HasLinIndepInBall (coefficientLattice (R := k[X]) M) (i.val + 1) r) :
    WithZero.exp (e i) ≤ r := by
  let D := GeneralLinearGroup.map (algebraMap _ _) U * diagGL (fun j => unitX k ^ e j)
  have hΛ : (coefficientLattice (R := k[X]) M : Submodule k[X] _) =
      coefficientLattice (R := k[X]) D := by
    rw [hM, coefficientLattice_mul_map]
  rcases h with ⟨u, hli, hu⟩
  by_contra hlt
  rw [not_le] at hlt
  let cols : Fin N → (Fin N → RatFunc.CompletionAtInfty k) :=
    fun j r' => (D : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) r' j
  have hsub (t : Fin (i.val + 1)) :
      u t ∈ Submodule.span (RatFunc.CompletionAtInfty k) (cols '' {j : Fin N | j.val < i.val}) :=
    mem_span_cols_lt_of_val_le he hlt (hΛ ▸ (hu t).1) (hu t).2
  have hcard : i.val + 1 = Module.finrank (RatFunc.CompletionAtInfty k)
      (Submodule.span (RatFunc.CompletionAtInfty k) (Set.range u)) :=
    (Fintype.card_fin _).symm.trans (finrank_span_eq_card hli).symm
  have hle_fin : Module.finrank (RatFunc.CompletionAtInfty k)
      (Submodule.span (RatFunc.CompletionAtInfty k) (Set.range u)) ≤
      Module.finrank (RatFunc.CompletionAtInfty k)
        (Submodule.span (RatFunc.CompletionAtInfty k)
          (cols '' {j : Fin N | j.val < i.val})) :=
    Submodule.finrank_mono (Submodule.span_le.mpr (Set.range_subset_iff.mpr hsub))
  have hle_i := hcard.le.trans (hle_fin.trans (finrank_span_cols_lt_le D i))
  omega

private theorem hasLinIndepInBall_of_exp_le
    {M : GL (Fin N) (RatFunc.CompletionAtInfty k)}
    {U : GL (Fin N) (Valued.v : Valuation (RatFunc.CompletionAtInfty k) ℤᵐ⁰).valuationSubring}
    {e : Fin N → ℤ} {γ : GL (Fin N) k[X]} (he : Monotone e)
    (hM : M = GeneralLinearGroup.map (algebraMap _ _) U *
        diagGL (fun j => unitX k ^ e j) * GeneralLinearGroup.map (algebraMap k[X] _) γ)
    {i : Fin N} {r : ℤᵐ⁰} (hr : WithZero.exp (e i) ≤ r) :
    HasLinIndepInBall (coefficientLattice (R := k[X]) M) (i.val + 1) r := by
  let D := GeneralLinearGroup.map (algebraMap _ _) U * diagGL (fun j => unitX k ^ e j)
  have hΛ : (coefficientLattice (R := k[X]) M : Submodule k[X] _) =
      coefficientLattice (R := k[X]) D := by
    rw [hM, coefficientLattice_mul_map]
  let incl (t : Fin (i.val + 1)) : Fin N := ⟨t.val, by omega⟩
  have hincl : Function.Injective incl := fun _ _ h =>
    Fin.ext (by simpa [incl] using congrArg Fin.val h)
  refine ⟨fun t r' => (D : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) r' (incl t),
    (linearIndependent_cols_of_gl D).comp incl hincl, fun t => ⟨?_, ?_⟩⟩
  · rw [hΛ, mem_coefficientLattice_iff]
    refine ⟨Pi.single (incl t) 1, ?_⟩
    ext r'
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, apply_ite (algebraMap k[X] _)]
  · have hcol :
        (fun r' => (D : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) r' (incl t)) =
        (D : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) *ᵥ
          (algebraMap k[X] _ ∘ Pi.single (incl t) (1 : k[X])) := by
      ext r'
      simp [Matrix.mulVec, dotProduct, Pi.single_apply, apply_ite (algebraMap k[X] _)]
    change inftyVecVal (fun r' =>
        (D : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) r' (incl t)) ≤ r
    rw [hcol, inftyVecVal_map_mulVec_of_factorization]
    refine Finset.sup_le fun j _ => ?_
    by_cases hj : j = incl t
    · subst hj; simp only [Pi.single_eq_same, map_one, mul_one]
      exact (WithZero.exp_le_exp.mpr (he (Fin.mk_le_mk.mpr (by omega)))).trans hr
    · simp [Pi.single_eq_of_ne hj]

theorem hasLinIndepInBall_iff_exp_le
    {M : GL (Fin N) (RatFunc.CompletionAtInfty k)}
    {U : GL (Fin N) (Valued.v : Valuation (RatFunc.CompletionAtInfty k) ℤᵐ⁰).valuationSubring}
    {e : Fin N → ℤ} {γ : GL (Fin N) k[X]} (he : Monotone e)
    (hM : M = GeneralLinearGroup.map (algebraMap _ _) U *
        diagGL (fun j => unitX k ^ e j) * GeneralLinearGroup.map (algebraMap k[X] _) γ)
    (i : Fin N) (r : ℤᵐ⁰) :
    HasLinIndepInBall (coefficientLattice (R := k[X]) M) (i.val + 1) r ↔
      WithZero.exp (e i) ≤ r :=
  ⟨exp_le_of_hasLinIndepInBall he hM, hasLinIndepInBall_of_exp_le he hM⟩

theorem isLeast_hasLinIndepInBall_of_factorization
    {M : GL (Fin N) (RatFunc.CompletionAtInfty k)}
    {U : GL (Fin N) (Valued.v : Valuation (RatFunc.CompletionAtInfty k) ℤᵐ⁰).valuationSubring}
    {e : Fin N → ℤ} {γ : GL (Fin N) k[X]} (he : Monotone e)
    (hM : M = GeneralLinearGroup.map (algebraMap _ _) U *
        diagGL (fun j => unitX k ^ e j) * GeneralLinearGroup.map (algebraMap k[X] _) γ)
    (i : Fin N) :
    IsLeast {r | HasLinIndepInBall (coefficientLattice (R := k[X]) M) (i.val + 1) r}
      (WithZero.exp (e i)) := by
  refine ⟨(hasLinIndepInBall_iff_exp_le he hM i _).mpr le_rfl, fun r hr => ?_⟩
  exact (hasLinIndepInBall_iff_exp_le he hM i r).mp hr

/-- In any monotone orthogonal factorization `M = U · diag(T^e) · γ`, the `i`-th successive
minimum of `Λ_M` is `exp (e i)`. -/
theorem successiveMinimum_eq_exp_of_factorization
    {M : GL (Fin N) (RatFunc.CompletionAtInfty k)}
    {U : GL (Fin N) (Valued.v : Valuation (RatFunc.CompletionAtInfty k) ℤᵐ⁰).valuationSubring}
    {e : Fin N → ℤ} {γ : GL (Fin N) k[X]} (he : Monotone e)
    (hM : M = GeneralLinearGroup.map (algebraMap _ _) U *
        diagGL (fun j => unitX k ^ e j) * GeneralLinearGroup.map (algebraMap k[X] _) γ)
    (i : Fin N) :
    successiveMinimum (coefficientLattice (R := k[X]) M) i = WithZero.exp (e i) := by
  classical
  have hleast := isLeast_hasLinIndepInBall_of_factorization he hM i
  have hex : ∃ d : ℤ,
      IsLeast {r | HasLinIndepInBall (coefficientLattice (R := k[X]) M) (i.val + 1) r}
        (WithZero.exp d) := ⟨e i, hleast⟩
  simp only [successiveMinimum, hex, ↓reduceDIte]
  exact hex.choose_spec.unique hleast

theorem isLeast_hasLinIndepInBall_successiveMinimum
    (M : GL (Fin N) (RatFunc.CompletionAtInfty k)) (i : Fin N) :
    IsLeast {r | HasLinIndepInBall (coefficientLattice (R := k[X]) M) (i.val + 1) r}
      (successiveMinimum (coefficientLattice (R := k[X]) M) i) := by
  obtain ⟨U, e, γ, he, hM⟩ := exists_orthogonal_factorization M
  rw [successiveMinimum_eq_exp_of_factorization he hM i]
  exact isLeast_hasLinIndepInBall_of_factorization he hM i

theorem successiveMinimum_ne_zero (M : GL (Fin N) (RatFunc.CompletionAtInfty k)) (i : Fin N) :
    successiveMinimum (coefficientLattice (R := k[X]) M) i ≠ 0 := by
  obtain ⟨U, e, γ, he, hM⟩ := exists_orthogonal_factorization M
  rw [successiveMinimum_eq_exp_of_factorization he hM i]
  simp

theorem exists_successiveMinimum_eq_exp (M : GL (Fin N) (RatFunc.CompletionAtInfty k)) :
    ∃ e : Fin N → ℤ, Monotone e ∧
      ∀ i, successiveMinimum (coefficientLattice (R := k[X]) M) i = WithZero.exp (e i) := by
  obtain ⟨U, e, γ, he, hM⟩ := exists_orthogonal_factorization M
  exact ⟨e, he, fun i => successiveMinimum_eq_exp_of_factorization he hM i⟩

theorem successiveMinimum_mono (M : GL (Fin N) (RatFunc.CompletionAtInfty k)) :
    Monotone (successiveMinimum (coefficientLattice (R := k[X]) M)) := by
  obtain ⟨e, he, h⟩ := exists_successiveMinimum_eq_exp M
  intro i j hij
  rw [h i, h j, WithZero.exp_le_exp]
  exact he hij

/-- **Determinant product identity.** The product of the successive minima of `Λ_M` equals
`|det M|`. -/
theorem prod_successiveMinimum_eq_valuation_det (M : GL (Fin N) (RatFunc.CompletionAtInfty k)) :
    ∏ i : Fin N, successiveMinimum (coefficientLattice (R := k[X]) M) i =
      Valued.v (M : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)).det := by
  obtain ⟨U, e, γ, he, hM⟩ := exists_orthogonal_factorization M
  have hdetU : Valued.v (GeneralLinearGroup.map (algebraMap _ (RatFunc.CompletionAtInfty k)) U :
      Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)).det = 1 :=
    (valuationSubring_valuation_eq_one_iff (k := k) _).mp
      (ValuationSubring.valuation_det_map_eq_one _ U)
  have hdet_diag : Valued.v (diagGL (fun j => unitX k ^ e j) :
      Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)).det =
      ∏ j : Fin N, WithZero.exp (e j) := by
    simp [diagGL_coe, val_unitX]
  simp_rw [successiveMinimum_eq_exp_of_factorization he hM]
  conv_rhs =>
    rw [hM, Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, map_mul, map_mul,
      hdetU, one_mul, valuation_det_map_polynomial_eq_one, mul_one, hdet_diag]

/-- Left multiplication by `GL_N(𝒪_∞)` preserves the successive minima of `Λ_M`. -/
theorem successiveMinimum_map_valuationSubring_mul
    (U : GL (Fin N) (Valued.v : Valuation (RatFunc.CompletionAtInfty k) ℤᵐ⁰).valuationSubring)
    (M : GL (Fin N) (RatFunc.CompletionAtInfty k)) (i : Fin N) :
    successiveMinimum (coefficientLattice (R := k[X])
        (GeneralLinearGroup.map (algebraMap _ _) U * M)) i =
      successiveMinimum (coefficientLattice (R := k[X]) M) i := by
  obtain ⟨V, e, γ, he, hM⟩ := exists_orthogonal_factorization M
  have hUM : GeneralLinearGroup.map (algebraMap _ _) U * M =
      GeneralLinearGroup.map (algebraMap _ _) (U * V) *
        diagGL (fun j => unitX k ^ e j) * GeneralLinearGroup.map (algebraMap k[X] _) γ := by
    rw [map_mul, hM]
    simp [mul_assoc]
  rw [successiveMinimum_eq_exp_of_factorization he hUM i,
    successiveMinimum_eq_exp_of_factorization he hM i]

private theorem scalar_mul_comm {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    (c : Rˣ) (A : GL n R) :
    GeneralLinearGroup.scalar n c * A = A * GeneralLinearGroup.scalar n c := by
  apply Units.ext
  ext a b
  simp [GeneralLinearGroup.coe_scalar, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]

/-- Scaling `M` by `T^j` multiplies every successive minimum by `exp j`. -/
theorem successiveMinimum_scalar_unitX_zpow_mul (j : ℤ)
    (M : GL (Fin N) (RatFunc.CompletionAtInfty k)) (i : Fin N) :
    successiveMinimum (coefficientLattice (R := k[X])
        (GeneralLinearGroup.scalar (Fin N) (unitX k ^ j) * M)) i =
      WithZero.exp j * successiveMinimum (coefficientLattice (R := k[X]) M) i := by
  obtain ⟨U, e, γ, he, hM⟩ := exists_orthogonal_factorization M
  have hscal : GeneralLinearGroup.scalar (Fin N) (unitX k ^ j) * M =
      GeneralLinearGroup.map (algebraMap _ _) U *
        diagGL (fun r => unitX k ^ (j + e r)) * GeneralLinearGroup.map (algebraMap k[X] _) γ := by
    rw [hM, ← mul_assoc, ← mul_assoc, scalar_mul_comm _ (GeneralLinearGroup.map _ U)]
    congr 1
    rw [mul_assoc (GeneralLinearGroup.map _ U)]
    congr 1
    apply Units.ext
    rw [Units.val_mul, GeneralLinearGroup.coe_scalar, scalar_apply, diagGL_coe, diagGL_coe]
    ext a b
    by_cases hab : a = b
    · subst hab; simp [_root_.zpow_add]
    · simp [hab]
  have he' : Monotone (fun r => j + e r) := fun a b hab => add_le_add_right (he hab) j
  rw [successiveMinimum_eq_exp_of_factorization he' hscal i,
    successiveMinimum_eq_exp_of_factorization he hM i, WithZero.exp_add]

private theorem span_cols_eq_coefficientLattice
    (D : GL (Fin N) (RatFunc.CompletionAtInfty k)) :
    Submodule.span k[X]
        (Set.range fun j : Fin N => fun i =>
          (D : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) i j) =
      coefficientLattice (R := k[X]) D := by
  let v : Fin N → (Fin N → RatFunc.CompletionAtInfty k) :=
    fun j i => (D : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) i j
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact SetLike.mem_coe.mpr ((mem_coefficientLattice_iff D).mpr ⟨Pi.single j 1, by
      ext i
      simp [Matrix.mulVec, dotProduct, Pi.single_apply, apply_ite (algebraMap k[X] _)]⟩)
  · intro w hw
    obtain ⟨c, rfl⟩ := (mem_coefficientLattice_iff D).mp hw
    have hsum : (D : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) *ᵥ
        (algebraMap k[X] _ ∘ c) = ∑ j : Fin N, c j • v j := by
      ext i
      simp [v, Matrix.mulVec, dotProduct, Algebra.smul_def, mul_comm]
    rw [hsum]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- **Existence of an orthogonal `k[T]`-basis.** Every polynomial lattice `Λ_M` admits a
`k[T]`-basis `v₀, …, v_{N-1}` that is orthogonal (`|∑ c_j v_j| = max_j |c_j| |v_j|`) and
attains the successive minima (`|v_j| = R̂_j`). -/
theorem exists_orthogonal_basis (M : GL (Fin N) (RatFunc.CompletionAtInfty k)) :
    ∃ v : Fin N → (Fin N → RatFunc.CompletionAtInfty k),
      LinearIndependent k[X] v ∧
      Submodule.span k[X] (Set.range v) = coefficientLattice (R := k[X]) M ∧
      (∀ c : Fin N → RatFunc.CompletionAtInfty k,
        inftyVecVal (∑ j : Fin N, c j • v j) =
          Finset.univ.sup fun j => Valued.v (c j) * inftyVecVal (v j)) ∧
      (∀ j : Fin N, inftyVecVal (v j) =
        successiveMinimum (coefficientLattice (R := k[X]) M) j) := by
  obtain ⟨U, e, γ, he, hM⟩ := exists_orthogonal_factorization M
  let D := GeneralLinearGroup.map (algebraMap _ _) U * diagGL (fun j => unitX k ^ e j)
  let v : Fin N → (Fin N → RatFunc.CompletionAtInfty k) :=
    fun j i => (D : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) i j
  have hv_norm (j : Fin N) : inftyVecVal (v j) = WithZero.exp (e j) := by
    have hcol : v j = (D : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) *ᵥ
        (algebraMap k[X] _ ∘ Pi.single j (1 : k[X])) := by
      ext i; simp [v, Matrix.mulVec, dotProduct, Pi.single_apply, apply_ite (algebraMap k[X] _)]
    rw [hcol, inftyVecVal_map_mulVec_of_factorization]
    refine le_antisymm (Finset.sup_le fun r _ => ?_) ?_
    · by_cases hr : r = j
      · subst hr; simp
      · simp [Pi.single_eq_of_ne hr]
    · exact le_trans (by simp) (Finset.le_sup
        (f := fun r => WithZero.exp (e r) *
          Valued.v (algebraMap k[X] (RatFunc.CompletionAtInfty k)
            ((Pi.single j (1 : k[X]) : Fin N → k[X]) r)))
        (Finset.mem_univ j))
  have hli_A : LinearIndependent k[X] v := by
    rw [Fintype.linearIndependent_iff]
    intro p hp j
    have hpK : ∑ r : Fin N, algebraMap k[X] (RatFunc.CompletionAtInfty k) (p r) • v r = 0 := by
      ext i
      have := congrFun hp i
      simpa [Algebra.smul_def] using this
    exact algebraMap_polynomial_injective
      (by simpa using (Fintype.linearIndependent_iff.mp (linearIndependent_cols_of_gl D)) _ hpK j)
  refine ⟨v, hli_A, ?_, fun c => ?_, fun j => ?_⟩
  · rw [span_cols_eq_coefficientLattice D, hM, coefficientLattice_mul_map]
  · have hsum : ∑ j : Fin N, c j • v j =
        (D : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) *ᵥ c := by
      ext i; simp [v, Matrix.mulVec, dotProduct, mul_comm]
    rw [hsum, Units.val_mul, ← Matrix.mulVec_mulVec, inftyVecVal_map_valuationSubring_mulVec,
      inftyVecVal_diagGL_unitX_zpow_mulVec]
    exact Finset.sup_congr rfl fun j _ => by rw [hv_norm j, mul_comm]
  · rw [hv_norm j, successiveMinimum_eq_exp_of_factorization he hM j]

end SuccessiveMinima

end TauCeti
