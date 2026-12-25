/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.NumberTheory.Height.Class
public import TauCeti.NumberTheory.Height.GeneralizedGlobalField.NormalizedHeight
public import TauCeti.NumberTheory.Height.Matrix
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.FieldTheory.IntermediateField.Algebraic
import TauCeti.NumberTheory.Height.GeneralizedGlobalField.BaseChange
import TauCeti.NumberTheory.Height.NumberField

/-!
# Normalized heights under linear coordinate changes

Let `K` be a generalized global field and `Ω` an algebraic extension of `K`. A matrix `A` over `K`
acts on tuples and on projective points over `Ω`. This file shows that `A` raises the normalized
height `h_K` by at most a constant that depends on `A` only, and changes it by a bounded amount if
`A` is injective. The bound is uniform over all points with coordinates in `Ω`, although these
generate extensions of `K` of unbounded degree: over a finite extension `F` of `K`, the entry
height of `A` and the total weight are both `[F : K]` times those over `K`
(`Height.GeneralizedGlobalField.logHeight_map_algebraMap`,
`Height.GeneralizedGlobalField.totalWeight_extendAbsValues`), and `h_K` divides by `[F : K]`.

The corresponding statements for the height relative to a fixed field are in
`TauCeti.NumberTheory.Height.CoordinateChange`.

## Main results

* `Matrix.normalizedHeight_mulVec_le`:
  `h_K (A x) ≤ totalWeight K * log #n + h(A) + h_K (x)`.
* `Matrix.abs_normalizedHeight_mulVec_sub_le`: the two-sided bound for a matrix with a left inverse.
* `Matrix.GeneralLinearGroup.abs_normalizedHeight_mulVec_sub_le`: the two-sided bound for an
  invertible matrix.
* `Projectivization.exists_abs_normalizedHeight_map_sub_le`: an injective matrix over `K` changes
  the normalized height of projective points over `Ω` boundedly.
* `TauCeti.HeightClass.pullback_map_mk_normalizedHeight`: the same statement for height classes.

## References

* B. Conrad, *Chow's K/k-image and K/k-trace, and the Lang–Néron theorem*, Enseign. Math. 52
  (2006), §9.
-/

public section

open Height AdmissibleAbsValues Matrix Module

namespace Height.GeneralizedGlobalField

variable {K : Type*} [Field K] [GeneralizedGlobalField K]

/-- In a finite extension `L` of `K`, with the places extended from `K`, the logarithmic entry
height of a matrix over `K` is multiplied by `[L : K]`. -/
theorem logHeight_map_algebraMap {m n : Type*} [Finite m] [Finite n] (L : Type*) [Field L]
    [Algebra K L] [FiniteDimensional K L] (A : Matrix m n K) :
    (letI := extendAbsValues K L; (A.map (algebraMap K L)).logHeight) =
      finrank K L * A.logHeight := by
  simpa only [Matrix.logHeight_def, Matrix.map_apply, Function.comp_def] using
    logHeight_algebraMap L fun q : m × n ↦ A q.1 q.2

end Height.GeneralizedGlobalField

namespace Matrix

open Height.GeneralizedGlobalField

variable {K : Type*} [Field K] [GeneralizedGlobalField K] {Ω : Type*} [Field Ω] [Algebra K Ω]
  [Algebra.IsAlgebraic K Ω] {m n : Type*}

/-- **The normalized height of a matrix-vector product.** For a matrix `A` over `K` and a tuple `x`
over an algebraic extension of `K`, the normalized height of `A *ᵥ x` is at most that of `x` plus
`totalWeight K * log #n` and the logarithmic entry height of `A` over `K`. -/
theorem normalizedHeight_mulVec_le [Finite m] [Fintype n] (A : Matrix m n K) (x : n → Ω) :
    normalizedHeight K (A.map (algebraMap K Ω) *ᵥ x) ≤
      totalWeight K * Real.log (Nat.card n) + A.logHeight + normalizedHeight K x := by
  obtain ⟨F, _, y, rfl⟩ := IntermediateField.exists_finiteDimensional_val_comp_eq (F := K) x
    fun _ ↦ Algebra.IsIntegral.isIntegral _
  have hA : A.map (algebraMap K Ω) *ᵥ (F.val ∘ y) =
      F.val ∘ (A.map (algebraMap K F) *ᵥ y) := by
    funext i
    simp only [mulVec, dotProduct, Matrix.map_apply, Function.comp_apply, map_sum, map_mul,
      AlgHom.commutes]
  -- The bound in `F`, whose constants are `[F : K]` times those of `K`.
  have h := letI := extendAbsValues K F; Matrix.logHeight_mulVec_le (A.map (algebraMap K F)) y
  rw [Height.GeneralizedGlobalField.logHeight_map_algebraMap, totalWeight_extendAbsValues,
    Nat.cast_mul] at h
  have hF : (0 : ℝ) < finrank K F := Nat.cast_pos.mpr finrank_pos
  rw [hA, normalizedHeight_algHom_comp K F F.val, normalizedHeight_algHom_comp K F F.val,
    inv_mul_le_iff₀ hF, mul_add, mul_inv_cancel_left₀ hF.ne']
  linarith

/-- **The normalized height of a matrix-vector product, from below.** If `B * A = 1`, then
`x ↦ A *ᵥ x` lowers the normalized height by at most `totalWeight K * log #m + B.logHeight`. -/
theorem normalizedHeight_le_normalizedHeight_mulVec_add [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n K} {B : Matrix n m K} (hBA : B * A = 1) (x : n → Ω) :
    normalizedHeight K x ≤ normalizedHeight K (A.map (algebraMap K Ω) *ᵥ x) +
      (totalWeight K * Real.log (Nat.card m) + B.logHeight) := by
  have h := normalizedHeight_mulVec_le B (A.map (algebraMap K Ω) *ᵥ x)
  rw [mulVec_mulVec, ← Matrix.map_mul, hBA, Matrix.map_one _ (map_zero _) (map_one _),
    one_mulVec] at h
  linarith

/-- **Linear coordinate changes move normalized heights boundedly.** If `B * A = 1`, then
`x ↦ A *ᵥ x` changes the normalized height by at most the larger of
`totalWeight K * log #n + A.logHeight` and `totalWeight K * log #m + B.logHeight`. The bound depends
neither on `x` nor on the extension `Ω`. -/
theorem abs_normalizedHeight_mulVec_sub_le [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n K} {B : Matrix n m K} (hBA : B * A = 1) (x : n → Ω) :
    |normalizedHeight K (A.map (algebraMap K Ω) *ᵥ x) - normalizedHeight K x| ≤
      max (totalWeight K * Real.log (Nat.card n) + A.logHeight)
        (totalWeight K * Real.log (Nat.card m) + B.logHeight) := by
  rw [abs_sub_le_iff]
  exact ⟨le_max_of_le_left (by linarith [normalizedHeight_mulVec_le A x]),
    le_max_of_le_right (by linarith [normalizedHeight_le_normalizedHeight_mulVec_add hBA x])⟩

end Matrix

namespace Matrix.GeneralLinearGroup

open Height.GeneralizedGlobalField

variable {K : Type*} [Field K] [GeneralizedGlobalField K] {Ω : Type*} [Field Ω] [Algebra K Ω]
  [Algebra.IsAlgebraic K Ω] {n : Type*} [Fintype n] [DecidableEq n]

/-- **Invertible coordinate changes over `K` move `h_K` boundedly.** An invertible matrix `T` over
`K` changes the normalized height of a tuple over an algebraic extension of `K` by at most
`totalWeight K * log #n` plus the larger of the entry heights of `T` and `T⁻¹`. -/
theorem abs_normalizedHeight_mulVec_sub_le (T : GL n K) (x : n → Ω) :
    |normalizedHeight K ((T : Matrix n n K).map (algebraMap K Ω) *ᵥ x) - normalizedHeight K x| ≤
      totalWeight K * Real.log (Nat.card n) +
        max (T : Matrix n n K).logHeight (↑T⁻¹ : Matrix n n K).logHeight := by
  rw [← max_add_add_left]
  exact Matrix.abs_normalizedHeight_mulVec_sub_le T.inv_mul x

end Matrix.GeneralLinearGroup

namespace Projectivization

variable {K : Type*} [Field K] [GeneralizedGlobalField K] {Ω : Type*} [Field Ω] [Algebra K Ω]
  [Algebra.IsAlgebraic K Ω] {ι ι' : Type*} [Fintype ι] [Finite ι']

/-- **Injective linear maps over `K` move `h_K` boundedly.** A matrix `A` over `K` that is injective
on tuples over `Ω` changes the normalized height of projective points over `Ω` by a bounded amount.
Injectivity on tuples over `Ω` is equivalent to injectivity on tuples over `K`; it is assumed over
`Ω` because the map of projective spaces needs it there. -/
theorem exists_abs_normalizedHeight_map_sub_le {A : Matrix ι' ι K}
    (hA : Function.Injective (A.map (algebraMap K Ω)).mulVecLin) :
    ∃ C, ∀ x : Projectivization Ω (ι → Ω),
      |normalizedHeight K (map _ hA x) - normalizedHeight K x| ≤ C := by
  classical
  have := Fintype.ofFinite ι'
  -- `A` is injective over `K`, so it has a left inverse `B` over `K`.
  have hmap (w : ι → K) : (A.map (algebraMap K Ω)).mulVecLin (algebraMap K Ω ∘ w) =
      algebraMap K Ω ∘ A.mulVecLin w :=
    funext fun i ↦ ((algebraMap K Ω).map_mulVec A w i).symm
  have hK : Function.Injective A.mulVecLin := fun u v huv ↦ by
    have h : algebraMap K Ω ∘ u = algebraMap K Ω ∘ v := hA (by rw [hmap, hmap, huv])
    exact (algebraMap K Ω).injective.comp_left h
  obtain ⟨g, hg⟩ := A.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hK)
  have hBA : LinearMap.toMatrix' g * A = 1 := by
    rw [← LinearMap.toMatrix'_id, ← hg, LinearMap.toMatrix'_comp, Matrix.toMatrix'_mulVecLin]
  refine ⟨max (totalWeight K * Real.log (Nat.card ι) + A.logHeight)
    (totalWeight K * Real.log (Nat.card ι') + (LinearMap.toMatrix' g).logHeight), fun x ↦ ?_⟩
  rw [← x.mk_rep, map_mk, normalizedHeight_mk, normalizedHeight_mk, mulVecLin_apply]
  exact Matrix.abs_normalizedHeight_mulVec_sub_le hBA x.rep

end Projectivization

namespace TauCeti.HeightClass

variable {K : Type*} [Field K] [GeneralizedGlobalField K] {Ω : Type*} [Field Ω] [Algebra K Ω]
  [Algebra.IsAlgebraic K Ω] {ι ι' : Type*} [Fintype ι] [Finite ι']

/-- **The class of `h_K` is independent of linear coordinates over `K`.** Along the map of
projective spaces over `Ω` induced by an injective matrix over `K`, the class of the normalized
height pulls back to the class of the normalized height. -/
theorem pullback_map_mk_normalizedHeight {A : Matrix ι' ι K}
    (hA : Function.Injective (A.map (algebraMap K Ω)).mulVecLin) :
    pullback (Projectivization.map _ hA) (mk (Projectivization.normalizedHeight K)) =
      mk (Projectivization.normalizedHeight K) := by
  rw [pullback_mk, mk_eq_mk_iff]
  exact Projectivization.exists_abs_normalizedHeight_map_sub_le hA

end TauCeti.HeightClass

/-! ### Examples -/

section Examples

open Height.GeneralizedGlobalField

/-- The shear `(x, y) ↦ (x, x + y)` and its inverse have entry height one over every generalized
global field `K`, so the shear changes the normalized height of a pair over an algebraic extension
by at most `totalWeight K * log 2`. The total weight is `[K : ℚ]` for a number field. -/
example (K : Type*) [Field K] [GeneralizedGlobalField K] {Ω : Type*} [Field Ω] [Algebra K Ω]
    [Algebra.IsAlgebraic K Ω] (x : Fin 2 → Ω) :
    |normalizedHeight K ((!![(1 : K), 0; 1, 1]).map (algebraMap K Ω) *ᵥ x) -
      normalizedHeight K x| ≤ totalWeight K * Real.log 2 := by
  have hBA : !![(1 : K), 0; -1, 1] * !![(1 : K), 0; 1, 1] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  -- The squares of the entries are taken from the tuple `(1, 0)`, of height zero.
  have key (A : Matrix (Fin 2) (Fin 2) K) (f : Fin 2 × Fin 2 → Fin 2)
      (hA : ∀ q, A q.1 q.2 ^ 2 = ![1, 0] (f q)) : A.logHeight = 0 := by
    have h := logHeight_pow (fun q : Fin 2 × Fin 2 ↦ A q.1 q.2) 2
    rw [show (fun q : Fin 2 × Fin 2 ↦ A q.1 q.2) ^ 2 = ![1, 0] ∘ f from funext hA] at h
    have h' : logHeight (![(1 : K), 0] ∘ f) ≤ 0 := (logHeight_comp_le f _).trans (by simp)
    rw [Matrix.logHeight_def]
    refine le_antisymm ?_ (logHeight_nonneg _)
    push_cast at h
    linarith
  have hA := key !![1, 0; 1, 1] (fun q ↦ !![0, 1; 0, 0] q.1 q.2) (by simp [Fin.forall_fin_two])
  have hB := key !![1, 0; -1, 1] (fun q ↦ !![0, 1; 0, 0] q.1 q.2) (by simp [Fin.forall_fin_two])
  simpa [hA, hB] using abs_normalizedHeight_mulVec_sub_le hBA x

/-- Over every number field `K` the shear attains its bound `[K : ℚ] log 2`: it sends `[1 : 1]`, of
height zero, to `[1 : 2]`. For `K = ℚ(i)` the bound is `2 log 2`. -/
example (K : Type*) [Field K] [NumberField K] {Ω : Type*} [Field Ω] [Algebra K Ω]
    [Algebra.IsAlgebraic K Ω] :
    normalizedHeight K ((!![(1 : K), 0; 1, 1]).map (algebraMap K Ω) *ᵥ ![(1 : Ω), 1]) -
      normalizedHeight K ![(1 : Ω), 1] = finrank ℚ K * Real.log 2 := by
  have h1 : ![(1 : Ω), 1] = algebraMap K Ω ∘ (1 : Fin 2 → K) := by
    ext i; fin_cases i <;> simp
  have h2 : (!![(1 : K), 0; 1, 1]).map (algebraMap K Ω) *ᵥ ![(1 : Ω), 1] =
      algebraMap K Ω ∘ algebraMap ℚ K ∘ ((↑) : ℤ → ℚ) ∘ ![1, 2] := by
    ext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, one_add_one_eq_two] using
        (map_ofNat (algebraMap K Ω) 2).symm
  have h3 : (⨆ i : Fin 2, |(![1, 2] : Fin 2 → ℤ) i|) = 2 :=
    le_antisymm (ciSup_le (by decide)) (le_ciSup_of_le (Set.finite_range _).bddAbove 1 (by decide))
  rw [h2, h1, normalizedHeight_algebraMap_comp, normalizedHeight_algebraMap_comp,
    NumberField.logHeight_algebraMap, Rat.logHeight_eq_max_abs_of_gcd_eq_one (by decide), h3,
    Height.logHeight_one]
  simp

end Examples
