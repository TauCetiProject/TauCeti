/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module
public import TauCeti.NumberTheory.ModularForms.VectorValued.Coefficients.LiftTransport
public import TauCeti.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Algebra.Order.Floor.Ring
/-!
# Matrix action on full vector expansions

A finite matrix `A` combines coefficients, and an integer shift `d j i` attached to each entry
translates the source degree read by that entry. When every nonzero entry `A j i` joins the
exponent lifts `α i = β j + d j i`, the resulting full series with exponent lifts `β` sums to the
matrix-transformed specified function. Equal exponent lifts are the case `d = 0`. Vanishing
below a lower bound transports through the nonzero entries of each row.
The coefficient action is linear for arbitrary shifts and composes by matrix multiplication
when the shifts match the exponent lifts.
-/
public section
open scoped BigOperators Matrix
namespace TauCeti.ModularForms.VectorValued.Coefficients

/-- Apply a matrix to coefficient vectors, the entry `A j i` reading the source dictionary at the
degree shifted by `d j i`. -/
def mulVecCoefficients {ι κ : Type*} [Fintype ι] (A : Matrix κ ι ℂ) (d : κ → ι → ℤ)
    (c : ι → ℤ → ℂ) : κ → ℤ → ℂ := fun j n ↦ ∑ i, A j i * c i (n - d j i)

/-- Evaluation of matrix-transformed coefficients is the row-weighted finite sum. -/
@[simp]
theorem mulVecCoefficients_apply {ι κ : Type*} [Fintype ι] (A : Matrix κ ι ℂ)
    (d : κ → ι → ℤ) (c : ι → ℤ → ℂ) (j : κ) (n : ℤ) :
    mulVecCoefficients A d c j n = ∑ i, A j i * c i (n - d j i) := (rfl)

end TauCeti.ModularForms.VectorValued.Coefficients

open TauCeti.ModularForms.VectorValued.Coefficients

/-- Matrix transport with arbitrary degree shifts is linear on the coefficient families. -/
def Matrix.mulVecCoefficientsLinearMap {J L : Type*} [Fintype J] (A : Matrix L J ℂ)
    (d : L → J → ℤ) : (J → ℤ → ℂ) →ₗ[ℂ] (L → ℤ → ℂ) where
  toFun := mulVecCoefficients A d
  map_add' c c' := by
    funext l n
    simpa only [mulVecCoefficients_apply, dotProduct, Pi.add_apply] using
      dotProduct_add (A l) (fun j ↦ c j (n - d l j)) (fun j ↦ c' j (n - d l j))
  map_smul' a c := by
    funext l n
    simpa only [mulVecCoefficients_apply, dotProduct, Pi.smul_apply, RingHom.id_apply] using
      dotProduct_smul a (A l) (fun j ↦ c j (n - d l j))

/-- The linear map acts by the shifted matrix coefficient formula. -/
@[simp]
theorem Matrix.mulVecCoefficientsLinearMap_apply {J L : Type*} [Fintype J] (A : Matrix L J ℂ)
    (d : L → J → ℤ) (c : J → ℤ → ℂ) :
    A.mulVecCoefficientsLinearMap d c = mulVecCoefficients A d c := (rfl)

section

variable {J L M : Type*} [Fintype J] [Fintype L]

/-- Successive matrix transports with compatible exponent lifts compose by matrix multiplication.
The arrays of shifts need to agree with the exponent differences only at nonzero entries. -/
theorem Matrix.mulVecCoefficients_mulVecCoefficients (A : Matrix L J ℂ) (B : Matrix M L ℂ)
    {r : J → ℂ} {s : L → ℂ} {t : M → ℂ}
    {d : L → J → ℤ} {e : M → L → ℤ} {f : M → J → ℤ}
    (hd : ∀ l j, A l j ≠ 0 → r j = s l + d l j)
    (he : ∀ m l, B m l ≠ 0 → s l = t m + e m l)
    (hf : ∀ m j, (B * A) m j ≠ 0 → r j = t m + f m j)
    (c : J → ℤ → ℂ) :
    mulVecCoefficients B e (mulVecCoefficients A d c) = mulVecCoefficients (B * A) f c := by
  funext m n
  -- A common shift is needed even at entries where the matrix product cancels.
  let shift (j : J) : ℤ := ⌊(r j - t m).re⌋
  have shift_eq (j : J) (z : ℤ) (hz : r j = t m + z) : shift j = z := by
    simp [shift, hz, Complex.intCast_re]
  let v (j : J) : ℂ := c j (n - shift j)
  calc
    _ = (B *ᵥ (A *ᵥ v)) m := by
      simp only [mulVecCoefficients_apply, Matrix.mulVec_apply_eq_sum, ← smul_eq_mul (α := ℂ)]
      refine Finset.sum_smul_congr_of_ne_zero Finset.univ (B m) _ _ fun l _ hB ↦ ?_
      refine Finset.sum_smul_congr_of_ne_zero Finset.univ (A l) _ _ fun j _ hA ↦ ?_
      have hsum : shift j = e m l + d l j := by
        apply shift_eq
        rw [hd l j hA, he m l hB, Int.cast_add, add_assoc]
      simp only [v, hsum, sub_sub]
    _ = ((B * A) *ᵥ v) m := congrFun (Matrix.mulVec_mulVec v B A) m
    _ = _ := by
      simp only [Matrix.mulVec_apply_eq_sum, mulVecCoefficients_apply, ← smul_eq_mul (α := ℂ)]
      refine Finset.sum_smul_congr_of_ne_zero Finset.univ ((B * A) m) _ _ fun j _ h ↦ ?_
      simp only [v, shift_eq j _ (hf m j h)]

end

namespace TauCeti.ModularForms.VectorValued.Coefficients

variable {J : Type*} [Fintype J] in
/-- The identity matrix fixes every coefficient family when its diagonal shifts are zero. -/
@[simp]
theorem mulVecCoefficients_one [DecidableEq J] {d : J → J → ℤ} (hd : ∀ j, d j j = 0)
    (c : J → ℤ → ℂ) : mulVecCoefficients (1 : Matrix J J ℂ) d c = c := by
  funext j n
  simpa only [mulVecCoefficients_apply, Matrix.mulVec_apply_eq_sum, hd, sub_zero] using
    congrFun (Matrix.one_mulVec (fun i ↦ c i (n - d j i))) j

/-- Finite matrix action preserves the full expansion when every nonzero entry `A j i` joins
the exponent lifts `s.exponent i = beta j + d j i`. -/
def FixedVectorExpansion.matrixTransport {X ι κ : Type*} [Fintype ι]
    {F : X → ι → ℂ} {wave : ℂ → X → ℂ} (s : FixedVectorExpansion F wave)
    (A : Matrix κ ι ℂ) (beta : κ → ℂ) (d : κ → ι → ℤ)
    (hcompat : ∀ j i, A j i ≠ 0 → s.exponent i = beta j + (d j i : ℂ)) :
    FixedVectorExpansion (fun x j ↦ (A *ᵥ F x) j) wave where
  exponent := beta
  coeff := mulVecCoefficients A d s.coeff
  hasSum := by
    intro x j
    have hs := hasSum_sum (s := Finset.univ) fun i _ ↦
      (Equiv.subRight (d j i)).hasSum_iff.mpr ((s.hasSum x i).mul_left (A j i))
    rw [Matrix.mulVec_apply_eq_sum]
    convert hs using 1
    funext n
    simp only [mulVecCoefficients_apply, Finset.sum_mul, mul_assoc, Function.comp_apply,
      Equiv.subRight_apply]
    refine Finset.sum_smul_congr_of_ne_zero Finset.univ (A j) _ _ fun i _ hi ↦ ?_
    rw [hcompat j i hi, Int.cast_sub, add_assoc, add_sub_cancel]

/-- The transported expansion has the matrix-transformed coefficient dictionary. -/
@[simp]
theorem FixedVectorExpansion.matrixTransport_coeff {X ι κ : Type*} [Fintype ι]
    {F : X → ι → ℂ} {wave : ℂ → X → ℂ} (s : FixedVectorExpansion F wave)
    (A : Matrix κ ι ℂ) (beta : κ → ℂ) (d : κ → ι → ℤ)
    (hcompat : ∀ j i, A j i ≠ 0 → s.exponent i = beta j + (d j i : ℂ)) (j : κ) (n : ℤ) :
    (s.matrixTransport A beta d hcompat).coeff j n = mulVecCoefficients A d s.coeff j n :=
  (rfl)

/-- The transported expansion uses the supplied target exponent lifts. -/
@[simp]
theorem FixedVectorExpansion.matrixTransport_exponent {X ι κ : Type*} [Fintype ι]
    {F : X → ι → ℂ} {wave : ℂ → X → ℂ} (s : FixedVectorExpansion F wave)
    (A : Matrix κ ι ℂ) (beta : κ → ℂ) (d : κ → ι → ℤ)
    (hcompat : ∀ j i, A j i ≠ 0 → s.exponent i = beta j + (d j i : ℂ)) (j : κ) :
    (s.matrixTransport A beta d hcompat).exponent j = beta j := (rfl)

/-- A transformed row vanishes below a lower bound when, at each nonzero entry of that row, the
shifted source coefficients vanish there. -/
theorem mulVecCoefficients_eq_zero_of_lt {ι κ : Type*} [Fintype ι] (A : Matrix κ ι ℂ)
    (d : κ → ι → ℤ) (c : ι → ℤ → ℂ) (L : κ → ℤ)
    (hl : ∀ j i n, A j i ≠ 0 → n < L j → c i (n - d j i) = 0) :
    ∀ j n, n < L j → mulVecCoefficients A d c j n = 0 := by
  intro j n hn
  rw [mulVecCoefficients_apply]
  simpa using Finset.sum_smul_congr_of_ne_zero Finset.univ (A j) (fun i ↦ c i (n - d j i)) 0
    fun i _ hi ↦ hl j i n hi hn

end TauCeti.ModularForms.VectorValued.Coefficients
