/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Action.ConjAct
public import TauCeti.Algebra.Group.TwistedPeriodic
public import TauCeti.LinearAlgebra.Matrix.LinearFactor.Reorder
public import TauCeti.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.GroupWithZero.Action.Prod
import TauCeti.Algebra.Group.Action.Pow
import TauCeti.LinearAlgebra.Matrix.Charpoly.Smul
import TauCeti.Logic.Equiv.Fin.Rotate

/-!
# Twisted sequences and elementary discrete Schlesinger steps

Given `q : Rˣ`, `L : (Matrix n n R)ˣ`, and `X : Fin d → Matrix n n R`, the twisted sequence
`Units.twistedSeq q L X : ℤ → Matrix n n R` extends `X` by `Q_{t + d} = q L Q_t L⁻¹`
(`Units.twistMatrix`). The degree-`m` component `Units.twistPoly` of the graded twist on monic
matrix polynomials sends `charmatrixProd` of a window to `charmatrixProd` of the shifted window.
Degrees add under multiplication.

Applying `List.wordFactorSwap` along `List.finRange (d - 1)` or its reverse
defines the elementary discrete Schlesinger steps `Units.schlesingerStep` and
`Units.schlesingerStepInv` with polynomial rational-map presentations
`Units.schlesingerStepPresentation` and `Units.schlesingerStepInvPresentation`. We prove the
step equations, characteristic polynomial shifts, and inverse laws on the admissible domains.
In either direction, for an admissible input, the step equation and shifted spectra determine
the output when the candidate output window has pairwise coprime characteristic polynomials
or the input has separated orbits. Diagonal tuples satisfying the separation hypothesis belong
to the forward domain when `L` commutes with each factor.
The simultaneous shift identity `T_{d - 1} ∘ ⋯ ∘ T_0 = twistMatrix q⁻¹ L⁻¹` holds when every
intermediate step is admissible and the input characteristic polynomials are pairwise coprime.
Separated input orbits imply pairwise coprimality. Each intermediate step still requires
admissibility.

## References

* A. Borodin, *Isomonodromy transformations of linear systems of difference equations*, Ann. of
  Math. **160** (2004), Introduction (7q), §4(a)–(c), Proposition 4.8.
-/

public section

open Polynomial Matrix TauCeti TauCeti.BraidGroup

namespace Units

section Twist
variable {R n : Type*} [CommSemiring R] [Fintype n] [DecidableEq n]

/-- The matrix twist `M ↦ q • (L * M * L⁻¹)` defining quasi-periodicity of the twisted sequence. -/
def twistMatrix (q : Rˣ) (L : (Matrix n n R)ˣ) (M : Matrix n n R) : Matrix n n R :=
  (q : R) • ((L : Matrix n n R) * M * (↑L⁻¹ : Matrix n n R))

theorem twistMatrix_def (q : Rˣ) (L : (Matrix n n R)ˣ) (M : Matrix n n R) :
    q.twistMatrix L M = (q : R) • ((L : Matrix n n R) * M * (↑L⁻¹ : Matrix n n R)) := (rfl)

@[simp] theorem twistMatrix_one_one (M : Matrix n n R) : Units.twistMatrix 1 1 M = M := by
  simp [Units.twistMatrix]

@[simp] theorem twistMatrix_twistMatrix (q₁ q₂ : Rˣ) (L₁ L₂ : (Matrix n n R)ˣ) (M : Matrix n n R) :
    twistMatrix q₁ L₁ (twistMatrix q₂ L₂ M) = twistMatrix (q₁ * q₂) (L₁ * L₂) M := by
  simp [twistMatrix, smul_smul, mul_assoc]

/-- The degree-`m` component `P(z) ↦ q^m L P(q⁻¹ z) L⁻¹` of the graded twist on monic
matrix polynomials. -/
noncomputable def twistPoly (q : Rˣ) (L : (Matrix n n R)ˣ) (m : ℕ)
    (P : Matrix n n R[X]) : Matrix n n R[X] :=
  ((q : R) ^ m) • ((L : Matrix n n R).map C *
    P.map (Polynomial.compRingHom (C ((q⁻¹ : Rˣ) : R) * Polynomial.X)) *
    (↑L⁻¹ : Matrix n n R).map C)

theorem twistPoly_def (q : Rˣ) (L : (Matrix n n R)ˣ) (m : ℕ) (P : Matrix n n R[X]) :
    q.twistPoly L m P = ((q : R) ^ m) • ((L : Matrix n n R).map C *
      P.map (Polynomial.compRingHom (C ((q⁻¹ : Rˣ) : R) * Polynomial.X)) *
      (↑L⁻¹ : Matrix n n R).map C) := (rfl)

/-- Twisting at grade `m` conjugates the coefficient of degree `k` and scales it by
`q ^ m * (q⁻¹) ^ k`. -/
theorem coeff_matPolyEquiv_twistPoly (q : Rˣ) (L : (Matrix n n R)ˣ) (m k : ℕ)
    (P : Matrix n n R[X]) :
    (matPolyEquiv (q.twistPoly L m P)).coeff k =
      ((q : R) ^ m * ((q⁻¹ : Rˣ) : R) ^ k) •
        ((L : Matrix n n R) * (matPolyEquiv P).coeff k * (↑L⁻¹ : Matrix n n R)) := by
  have h : (matPolyEquiv (P.map (compRingHom (C ((q⁻¹ : Rˣ) : R) * X)))).coeff k =
      ((q⁻¹ : Rˣ) : R) ^ k • (matPolyEquiv P).coeff k := by
    ext i j
    simp only [matPolyEquiv_coeff_apply, Matrix.map_apply, coe_compRingHom_apply,
      comp_C_mul_X_coeff, Matrix.smul_apply, smul_eq_mul]
    exact mul_comm _ _
  rw [twistPoly_def, map_smul, map_mul, map_mul, matPolyEquiv_map_C, matPolyEquiv_map_C]
  simp only [AddMonoidAlgebra.coeff_smul_apply, coeff_mul_C, coeff_C_mul, h,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul]

/-- Twisting at the degree of a monic matrix polynomial preserves its leading coefficient
and degree. -/
theorem monic_and_natDegree_eq_matPolyEquiv_twistPoly (q : Rˣ) (L : (Matrix n n R)ˣ) (m : ℕ)
    (P : Matrix n n R[X]) (hp : (matPolyEquiv P).Monic) (hm : (matPolyEquiv P).natDegree = m) :
    (matPolyEquiv (q.twistPoly L m P)).Monic ∧
      (matPolyEquiv (q.twistPoly L m P)).natDegree = m := by
  have hle : (matPolyEquiv (q.twistPoly L m P)).natDegree ≤ m := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [coeff_matPolyEquiv_twistPoly, coeff_eq_zero_of_natDegree_lt (hm.trans_lt hk),
      mul_zero, zero_mul, smul_zero]
  have htop : (matPolyEquiv (q.twistPoly L m P)).coeff m = 1 := by
    rw [← hm]
    simp [coeff_matPolyEquiv_twistPoly, hp.coeff_natDegree, ← mul_pow, Units.mul_inv]
  refine ⟨monic_of_natDegree_le_of_coeff_eq_one m hle htop, ?_⟩
  cases subsingleton_or_nontrivial (Matrix n n R) with
  | inl h => rw [← hm, Subsingleton.elim (matPolyEquiv (q.twistPoly L _ P)) (matPolyEquiv P)]
  | inr h =>
    exact natDegree_eq_of_le_of_coeff_ne_zero hle (htop.trans_ne one_ne_zero)


/-- The twist preserves multiplication when the grades are added. -/
theorem twistPoly_mul (q : Rˣ) (L : (Matrix n n R)ˣ) (m k : ℕ) (P Q : Matrix n n R[X]) :
    q.twistPoly L (m + k) (P * Q) = q.twistPoly L m P * q.twistPoly L k Q := by
  simp only [twistPoly_def, smul_mul_smul_comm, pow_add, Matrix.map_mul]
  congr 1
  simp only [mul_assoc]
  have hL : (↑L⁻¹ : Matrix n n R).map C * (L : Matrix n n R).map C = 1 := by
    rw [← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ C_0 C_1]
  rw [← mul_assoc ((↑L⁻¹ : Matrix n n R).map C), hL, one_mul]

@[simp] theorem twistPoly_one_one (m : ℕ) (P : Matrix n n R[X]) : Units.twistPoly 1 1 m P = P := by
  simp [twistPoly_def]

/-- Twists compose by multiplication of their unit parameters. -/
@[simp] theorem twistPoly_twistPoly (q₁ q₂ : Rˣ) (L₁ L₂ : (Matrix n n R)ˣ) (m : ℕ)
    (P : Matrix n n R[X]) :
    q₁.twistPoly L₁ m (q₂.twistPoly L₂ m P) = (q₁ * q₂).twistPoly (L₁ * L₂) m P := by
  let φ (q : Rˣ) := Polynomial.compRingHom (C ((q⁻¹ : Rˣ) : R) * (Polynomial.X : R[X]))
  have hC (A : Matrix n n R) : (A.map C).map (φ q₁) = A.map C := by
    ext i j
    simp [φ]
  have hsmul (c : R) (A : Matrix n n R[X]) : (c • A).map (φ q₁) = c • A.map (φ q₁) :=
    Matrix.map_smul _ _ (fun p ↦ by
      simpa only [φ, Polynomial.coe_compRingHom_apply] using Polynomial.smul_comp c p _) A
  have hcomp : (P.map (φ q₂)).map (φ q₁) = P.map (φ (q₁ * q₂)) := by
    ext i j
    simp only [Matrix.map_apply, φ, Polynomial.coe_compRingHom_apply, Polynomial.comp_assoc,
      Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp, ← mul_assoc, ← C_mul,
      _root_.mul_inv_rev, Units.val_mul]
  dsimp only [φ] at hC hsmul hcomp
  simp only [twistPoly_def, hsmul, Matrix.map_mul, hC, hcomp, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, ← mul_pow, _root_.mul_inv_rev, Units.val_mul, mul_assoc]

private abbrev twistDistribMulAction : DistribMulAction (Rˣ × ConjAct (Matrix n n R)ˣ)
    (Matrix n n R) := DistribMulAction.prodOfSMulCommClass _ _ _

attribute [local instance] twistDistribMulAction

/-- The matrix twist as an additive equivalence, with inverse obtained by inverting both units. -/
def twistMatrixAddEquiv (q : Rˣ) (L : (Matrix n n R)ˣ) : AddAut (Matrix n n R) :=
  DistribMulAction.toAddEquiv _ (q, ConjAct.toConjAct L)

@[simp] theorem twistMatrixAddEquiv_apply (q : Rˣ) (L : (Matrix n n R)ˣ) (M : Matrix n n R) :
    q.twistMatrixAddEquiv L M = q.twistMatrix L M := by
  rw [twistMatrixAddEquiv, DistribMulAction.toAddEquiv_apply]
  -- The product action applies conjugation first and then scales by the scalar unit.
  change q • (ConjAct.toConjAct L • M) = q.twistMatrix L M
  rw [ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct, Units.smul_def, twistMatrix_def]

/-- Applying the inverse additive equivalence twists by the inverse parameters. -/
@[simp] theorem twistMatrixAddEquiv_symm_apply (q : Rˣ) (L : (Matrix n n R)ˣ)
    (M : Matrix n n R) : (q.twistMatrixAddEquiv L).symm M = q⁻¹.twistMatrix L⁻¹ M := by
  apply (q.twistMatrixAddEquiv L).injective
  simp only [AddEquiv.apply_symm_apply, twistMatrixAddEquiv_apply, twistMatrix_twistMatrix,
    mul_inv_cancel, twistMatrix_one_one]

/-- Iterating the additive equivalence raises each unit parameter to the corresponding power. -/
theorem twistMatrixAddEquiv_zsmul_apply (q : Rˣ) (L : (Matrix n n R)ˣ) (k : ℤ)
    (M : Matrix n n R) :
    (k • q.twistMatrixAddEquiv L : AddAut (Matrix n n R)) M = (q ^ k).twistMatrix (L ^ k) M := by
  have h := congrArg Multiplicative.toAdd
    (map_zpow (DistribMulAction.toAddAut (Rˣ × ConjAct (Matrix n n R)ˣ) (Matrix n n R))
      (q, ConjAct.toConjAct L) k).symm
  have hparams : ((q, ConjAct.toConjAct L) : Rˣ × ConjAct (Matrix n n R)ˣ) ^ k =
      (q ^ k, ConjAct.toConjAct (L ^ k)) :=
    Prod.ext rfl (map_zpow ConjAct.toConjAct L k).symm
  rw [toAdd_zpow, hparams] at h
  have hact (u : Rˣ) (G : (Matrix n n R)ˣ) :
      ((DistribMulAction.toAddAut (Rˣ × ConjAct (Matrix n n R)ˣ) (Matrix n n R))
        (u, ConjAct.toConjAct G)).toAdd = u.twistMatrixAddEquiv G := by
    -- The additive automorphism is `toAddEquiv` with its type tagged by `Multiplicative`.
    rw [DistribMulAction.toAddAut_apply, twistMatrixAddEquiv]
    rfl
  rw [hact, hact] at h
  rw [← twistMatrixAddEquiv_apply]
  exact DFunLike.congr_fun h M

end Twist

section TwistCharpoly
variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- The characteristic polynomial of a twisted matrix equals that of the scaled matrix. -/
@[simp] theorem charpoly_twistMatrix (q : Rˣ) (L : (Matrix n n R)ˣ) (M : Matrix n n R) :
    (twistMatrix q L M).charpoly = ((q : R) • M).charpoly := by
  rw [twistMatrix, show (q : R) • ((L : Matrix n n R) * M * (↑L⁻¹ : Matrix n n R)) =
    (L : Matrix n n R) * ((q : R) • M) * (↑L⁻¹ : Matrix n n R) by simp,
    Matrix.coe_units_inv, Matrix.charpoly_units_conj]

/-- Twisting a product of monic linear factors twists their matrix parameters individually. -/
theorem twistPoly_charmatrixProd {d : ℕ} (q : Rˣ) (L : (Matrix n n R)ˣ)
    (X : Fin d → Matrix n n R) :
    twistPoly q L d (charmatrixProd X) = charmatrixProd (fun i ↦ twistMatrix q L (X i)) := by
  unfold twistPoly twistMatrix
  have hconj := charmatrixProd_units_conj L (fun i ↦ (q : R) • X i)
  have hterm : (fun i ↦ (L : Matrix n n R) * ((q : R) • X i) * (↑L⁻¹ : Matrix n n R)) =
      fun i ↦ (q : R) • ((L : Matrix n n R) * X i * (↑L⁻¹ : Matrix n n R)) := by
    funext i; simp
  rw [hterm] at hconj
  rw [hconj, ← q.charmatrixProd_map_comp_C_mul_X X, Matrix.mul_smul, Matrix.smul_mul]

/-- Multiplication by `L` on the left carries the inverse conjugations in a twisted product
across the product, leaving the inverse scalar twists on the factors. -/
theorem map_C_mul_charmatrixProd_twistMatrix {d : ℕ} (q : Rˣ) (L : (Matrix n n R)ˣ)
    (X : Fin d → Matrix n n R) :
    (L : Matrix n n R).map C * charmatrixProd (fun i ↦ twistMatrix q⁻¹ L⁻¹ (X i)) =
      charmatrixProd (fun i ↦ ((q⁻¹ : Rˣ) : R) • X i) * (L : Matrix n n R).map C := by
  have hc := charmatrixProd_units_conj L⁻¹ (fun i ↦ ((q⁻¹ : Rˣ) : R) • X i)
  simp only [inv_inv, Matrix.mul_smul, Matrix.smul_mul] at hc
  simp only [twistMatrix, inv_inv]
  rw [hc, ← mul_assoc, ← mul_assoc, Matrix.coe_units_inv,
    Matrix.GeneralLinearGroup.coe_map_mul_map_inv, one_mul]

end TwistCharpoly

section TwistedSeq
variable {R n : Type*} [CommSemiring R] [Fintype n] [DecidableEq n] {d : ℕ} [NeZero d]

/-- The infinite sequence `Q : ℤ → Matrix n n R` agreeing with `X` at `0, …, d - 1` and
satisfying `Q_{t + d} = q • (L * Q_t * L⁻¹)`. -/
def twistedSeq (q : Rˣ) (L : (Matrix n n R)ˣ) (X : Fin d → Matrix n n R) (t : ℤ) :
    Matrix n n R :=
  (((q⁻¹.twistMatrixAddEquiv L⁻¹).twistedPeriodicEquiv d).symm X).val t

/-- Translating the index by `k` periods applies the `k`-fold matrix twist. -/
theorem twistedSeq_add_mul (q : Rˣ) (L : (Matrix n n R)ˣ) (X : Fin d → Matrix n n R) (t k : ℤ) :
    twistedSeq q L X (t + k * d) = twistMatrix (q ^ k) (L ^ k) (twistedSeq q L X t) := by
  unfold twistedSeq
  rw [add_comm t, AddEquiv.apply_mul_add_of_mem_twistedPeriodic
    (((q⁻¹.twistMatrixAddEquiv L⁻¹).twistedPeriodicEquiv d).symm X).property,
    twistMatrixAddEquiv_zsmul_apply]
  simp only [zpow_neg, inv_zpow, inv_inv]

@[simp] theorem twistedSeq_coe_fin (q : Rˣ) (L : (Matrix n n R)ˣ) (X : Fin d → Matrix n n R)
    (i : Fin d) : twistedSeq q L X i = X i :=
  AddEquiv.twistedPeriodicEquiv_symm_apply_coe X i

theorem twistedSeq_sub_period (q : Rˣ) (L : (Matrix n n R)ˣ) (X : Fin d → Matrix n n R) (t : ℤ) :
    twistedSeq q L X (t - d) = twistMatrix q⁻¹ L⁻¹ (twistedSeq q L X t) := by
  have h := twistedSeq_add_mul q L X t (-1)
  rw [show t + (-1 : ℤ) * d = t - d by ring, zpow_neg_one, zpow_neg_one] at h; exact h

theorem twistedSeq_add_period (q : Rˣ) (L : (Matrix n n R)ˣ) (X : Fin d → Matrix n n R) (t : ℤ) :
    twistedSeq q L X (t + d) = twistMatrix q L (twistedSeq q L X t) := by
  simpa using twistedSeq_add_mul q L X t 1

/-- The initial tuple and the twist recurrence uniquely determine the infinite sequence. -/
theorem eq_twistedSeq_of_coe_fin_eq_of_add_eq (q : Rˣ) (L : (Matrix n n R)ˣ)
    (X : Fin d → Matrix n n R)
    {Q : ℤ → Matrix n n R} (h0 : ∀ i : Fin d, Q i = X i)
    (hper : ∀ t, Q (t + d) = twistMatrix q L (Q t)) : Q = twistedSeq q L X := by
  let E := (q⁻¹.twistMatrixAddEquiv L⁻¹).twistedPeriodicEquiv d
  let Q' : (q⁻¹.twistMatrixAddEquiv L⁻¹).twistedPeriodic d :=
    ⟨Q, AddEquiv.mem_twistedPeriodic_iff.mpr fun t ↦ by
      rw [hper, twistMatrixAddEquiv_apply, twistMatrix_twistMatrix,
        inv_mul_cancel, inv_mul_cancel, twistMatrix_one_one]⟩
  have he : E Q' = X := by
    funext i
    exact (AddEquiv.twistedPeriodicEquiv_apply Q' i).trans (h0 i)
  exact congrArg Subtype.val (E.eq_symm_apply.mpr he)

/-- The window `Q_a, …, Q_{a + m - 1}` of the twisted sequence, starting at index `a`. -/
def twistedWindow (q : Rˣ) (L : (Matrix n n R)ˣ) (X : Fin d → Matrix n n R) (a : ℤ) (m : ℕ) :
    Fin m → Matrix n n R := fun r ↦ twistedSeq q L X (a + r)

@[simp] theorem twistedWindow_apply (q : Rˣ) (L : (Matrix n n R)ˣ) (X : Fin d → Matrix n n R)
    (a : ℤ) (m : ℕ) (j : Fin m) : q.twistedWindow L X a m j = q.twistedSeq L X (a + j) := (rfl)

/-- The twisted sequence extending a full window is the original sequence with shifted indices. -/
@[simp] theorem twistedSeq_twistedWindow (q : Rˣ) (L : (Matrix n n R)ˣ)
    (X : Fin d → Matrix n n R) (a t : ℤ) :
    twistedSeq q L (twistedWindow q L X a d) t = twistedSeq q L X (a + t) := by
  symm
  exact congrFun (eq_twistedSeq_of_coe_fin_eq_of_add_eq q L (twistedWindow q L X a d)
    (Q := fun u ↦ twistedSeq q L X (a + u))
    (fun i ↦ (twistedWindow_apply q L X a d i).symm)
    (fun u ↦ by simpa only [← add_assoc] using twistedSeq_add_period q L X (a + u))) t

end TwistedSeq

section TwistedProd
variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n] {d : ℕ} [NeZero d]

/-- Ordered product of monic linear factors over a length-`m` window of `twistedSeq`. -/
noncomputable def twistedProd (q : Rˣ) (L : (Matrix n n R)ˣ) (X : Fin d → Matrix n n R)
    (a : ℤ) (m : ℕ) : Matrix n n R[X] := charmatrixProd (twistedWindow q L X a m)

theorem twistedProd_def (q : Rˣ) (L : (Matrix n n R)ˣ) (X : Fin d → Matrix n n R)
    (a : ℤ) (m : ℕ) : q.twistedProd L X a m = charmatrixProd (q.twistedWindow L X a m) := (rfl)

@[simp] theorem twistedProd_zero (q : Rˣ) (L : (Matrix n n R)ˣ) (X : Fin d → Matrix n n R)
    (a : ℤ) : q.twistedProd L X a 0 = 1 := charmatrixProd_zero _

@[simp] theorem twistedProd_one (q : Rˣ) (L : (Matrix n n R)ˣ) (X : Fin d → Matrix n n R)
    (a : ℤ) : q.twistedProd L X a 1 = (q.twistedSeq L X a).charmatrix := by
  simp [twistedProd_def, twistedWindow_apply]

/-- Concatenating consecutive windows multiplies their ordered products. -/
theorem twistedProd_add (q : Rˣ) (L : (Matrix n n R)ˣ) (X : Fin d → Matrix n n R)
    (a : ℤ) (m₁ m₂ : ℕ) :
    twistedProd q L X a (m₁ + m₂) = twistedProd q L X a m₁ * twistedProd q L X (a + m₁) m₂ := by
  rw [twistedProd, twistedProd, twistedProd, ← charmatrixProd_append]; congr 1; funext r
  refine Fin.addCases (fun _ ↦ by simp [Fin.append_left, twistedWindow])
    (fun _ ↦ by simp [Fin.append_right, twistedWindow, add_assoc]) r

/-- Translating a window by `k` periods applies the `k`-fold twist at its length as grade. -/
theorem twistedProd_add_mul (q : Rˣ) (L : (Matrix n n R)ˣ) (X : Fin d → Matrix n n R)
    (a k : ℤ) (m : ℕ) :
    twistedProd q L X (a + k * d) m = twistPoly (q ^ k) (L ^ k) m (twistedProd q L X a m) := by
  simp only [twistedProd, twistPoly_charmatrixProd]; congr 1; funext r
  rw [twistedWindow, twistedWindow, show a + k * d + r = (a + r) + k * d by ring,
    twistedSeq_add_mul]

/-- Explicit step-equation form of `L * twistedProd q L X (k - d) d` for any `k ≤ d`. -/
theorem map_C_mul_twistedProd_sub_nat (q : Rˣ) (L : (Matrix n n R)ˣ)
    (X : Fin d → Matrix n n R) (k : ℕ) (hk : k ≤ d) :
    (L : Matrix n n R).map C * twistedProd q L X ((k : ℤ) - d) d =
      charmatrixProd (fun r : Fin (d - k) ↦ ((q⁻¹ : Rˣ) : R) • X ⟨k + r.val, by omega⟩) *
        (L : Matrix n n R).map C * charmatrixProd (fun r : Fin k ↦ X ⟨r.val, by omega⟩) := by
  have heq : twistedProd q L X ((k : ℤ) - d) d =
      twistedProd q L X ((k : ℤ) - d) (d - k) * twistedProd q L X 0 k := by
    have h := twistedProd_add q L X ((k : ℤ) - d) (d - k) k
    rwa [show d - k + k = d by omega, show (k : ℤ) - d + (d - k : ℕ) = 0 by omega] at h
  rw [heq, ← mul_assoc]
  have hl : twistedProd q L X ((k : ℤ) - d) (d - k) =
      charmatrixProd (fun r : Fin (d - k) ↦ twistMatrix q⁻¹ L⁻¹ (X ⟨k + r.val, by omega⟩)) := by
    unfold twistedProd; congr 1; funext r; simp only [twistedWindow]
    rw [show (k : ℤ) - d + r = ((k + r.val : ℕ) : ℤ) - d by push_cast; ring,
      twistedSeq_sub_period, twistedSeq_coe_fin q L X ⟨k + r.val, by omega⟩]
  have hr : twistedProd q L X 0 k = charmatrixProd (fun r : Fin k ↦ X ⟨r.val, by omega⟩) := by
    unfold twistedProd; congr 1; funext r; simp only [twistedWindow, zero_add]
    exact twistedSeq_coe_fin q L X ⟨r.val, by omega⟩
  rw [hl, hr, map_C_mul_charmatrixProd_twistMatrix]

/-- The ordered product over a window of the twisted sequence is a monic matrix polynomial. -/
theorem monic_matPolyEquiv_twistedProd (q : Rˣ) (L : (Matrix n n R)ˣ)
    (X : Fin d → Matrix n n R) (a : ℤ) (m : ℕ) :
    (matPolyEquiv (twistedProd q L X a m)).Monic := by
  rw [twistedProd_def]
  exact monic_matPolyEquiv_charmatrixProd _

/-- The ordered product over a window of length `m` of the twisted sequence has degree `m`. -/
@[simp] theorem natDegree_matPolyEquiv_twistedProd [Nontrivial R] [Nonempty n] (q : Rˣ)
    (L : (Matrix n n R)ˣ) (X : Fin d → Matrix n n R) (a : ℤ) (m : ℕ) :
    (matPolyEquiv (twistedProd q L X a m)).natDegree = m := by
  rw [twistedProd_def, natDegree_matPolyEquiv_charmatrixProd]

/-- The determinant of the ordered product over a window of the twisted sequence is the product
of the characteristic polynomials of its entries. -/
@[simp] theorem det_twistedProd (q : Rˣ) (L : (Matrix n n R)ˣ) (X : Fin d → Matrix n n R)
    (a : ℤ) (m : ℕ) :
    (twistedProd q L X a m).det = ∏ r : Fin m, (twistedSeq q L X (a + r)).charpoly := by
  simp [twistedProd_def]

end TwistedProd

section TwistedReindexPresentation
variable {R n : Type*} [CommSemiring R] [Fintype n] [DecidableEq n] {d : ℕ}

/-- Polynomial presentation (with denominator `1`) applying slotwise twists and reindexing. -/
noncomputable def twistedReindexPresentation (q : Rˣ) (L : (Matrix n n R)ˣ)
    (p : Fin d → ℤ) (e : Fin d → Fin d) :
    RationalMapPresentation (Fin d × n × n) (Fin d × n × n) R where
  denom := 1
  num := fun ⟨k, a, b⟩ ↦
    let φ : R →+* MvPolynomial (Fin d × n × n) R := MvPolynomial.C
    φ ((q ^ p k : Rˣ) : R) *
      ((((L ^ p k : (Matrix n n R)ˣ) : Matrix n n R).map φ *
        coordMatrix (Fin d) n n R (e k) *
        ((↑((L ^ p k)⁻¹) : Matrix n n R)).map φ) a b)

/-- The reindexing presentation has constant denominator `1`. -/
@[simp] theorem denom_twistedReindexPresentation (q : Rˣ) (L : (Matrix n n R)ˣ)
    (p : Fin d → ℤ) (e : Fin d → Fin d) : (twistedReindexPresentation q L p e).denom = 1 := (rfl)

/-- The numerator at `(k, a, b)` gives the `(a, b)` entry of the polynomial twist of the
coordinate matrix in slot `e k`. -/
theorem num_twistedReindexPresentation (q : Rˣ) (L : (Matrix n n R)ˣ)
    (p : Fin d → ℤ) (e : Fin d → Fin d) (k : Fin d) (a b : n) :
    (twistedReindexPresentation q L p e).num (k, a, b) =
      let φ : R →+* MvPolynomial (Fin d × n × n) R := MvPolynomial.C
      φ ((q ^ p k : Rˣ) : R) *
        ((((L ^ p k : (Matrix n n R)ˣ) : Matrix n n R).map φ *
          coordMatrix (Fin d) n n R (e k) *
          ((↑((L ^ p k)⁻¹) : Matrix n n R)).map φ) a b) := (rfl)

/-- All input tuples lie in the domain of the polynomial reindexing presentation. -/
@[simp] theorem dom_twistedReindexPresentation {K : Type*} [Semifield K] (q : Kˣ)
    (L : (Matrix n n K)ˣ) (p : Fin d → ℤ) (e : Fin d → Fin d) :
    (twistedReindexPresentation q L p e).dom = Set.univ := by
  ext x
  simp [RationalMapPresentation.mem_dom_iff]

/-- Evaluating the reindexing presentation applies the prescribed twist in each output slot. -/
theorem eval_twistedReindexPresentation {K : Type*} [Semifield K] (q : Kˣ)
    (L : (Matrix n n K)ˣ) (p : Fin d → ℤ) (e : Fin d → Fin d) (X : Fin d → Matrix n n K) :
    (twistedReindexPresentation q L p e).eval (matrixTupleCoords (Fin d) n n K X) =
      matrixTupleCoords (Fin d) n n K (fun k ↦ twistMatrix (q ^ p k) (L ^ p k) (X (e k))) := by
  ext ⟨k, a, b⟩
  let φ : K →+* MvPolynomial (Fin d × n × n) K := MvPolynomial.C
  simp only [RationalMapPresentation.eval_apply, num_twistedReindexPresentation,
    denom_twistedReindexPresentation, map_one, div_one,
    matrixTupleCoords_apply, twistMatrix, Matrix.smul_apply, smul_eq_mul, map_mul,
    MvPolynomial.eval_C]
  have hmat :
      ((((L ^ p k : (Matrix n n K)ˣ) : Matrix n n K).map φ *
          coordMatrix (Fin d) n n K (e k) *
          ((↑((L ^ p k)⁻¹) : Matrix n n K)).map φ).map
          (MvPolynomial.eval (matrixTupleCoords (Fin d) n n K X))) =
        ((L ^ p k : (Matrix n n K)ˣ) : Matrix n n K) * X (e k) *
          (↑((L ^ p k)⁻¹) : Matrix n n K) := by
    rw [Matrix.map_mul, Matrix.map_mul, map_eval_coordMatrix]
    congr 1; · congr 1; ext r s; simp [φ]
    · ext r s; simp [φ]
  have hev := congrFun (congrFun hmat a) b
  rw [Matrix.map_apply] at hev
  exact congrArg (((q ^ p k : Kˣ) : K) * ·) hev

end TwistedReindexPresentation

open Int (addFinDiv addFinMod)

section WindowReindex
variable {R n : Type*} [CommSemiring R] [Fintype n] [DecidableEq n] {d : ℕ} [NeZero d]

/-- A translated window reads each original slot at the remainder and twists it by the quotient. -/
theorem twistedWindow_eq_twistMatrix_addFinMod (q : Rˣ) (L : (Matrix n n R)ˣ)
    (a : ℤ) (X : Fin d → Matrix n n R) :
    twistedWindow q L X a d =
      fun k ↦ twistMatrix (q ^ addFinDiv a k) (L ^ addFinDiv a k) (X (addFinMod a k)) := by
  funext k
  simp only [twistedWindow]
  rw [← Int.addFinDiv_mul_add_addFinMod a k, add_comm, twistedSeq_add_mul,
    twistedSeq_coe_fin]

/-- The window starting at `r - d`, for `r ≤ d`, reads the final `d - r` factors
with the inverse twist, then the first `r` factors unchanged. -/
theorem twistedWindow_of_le (q : Rˣ) (L : (Matrix n n R)ˣ)
    {r : ℕ} (hr : r ≤ d) (C : Fin d → Matrix n n R) (k : Fin d) :
    twistedWindow q L C ((r : ℤ) - d) d k =
      if hlt : (k : ℕ) < d - r then twistMatrix q⁻¹ L⁻¹ (C ⟨r + k, by have := k.isLt; omega⟩)
      else C ⟨(k : ℕ) - (d - r), by have := k.isLt; omega⟩ := by
  have hk := k.isLt; split_ifs with hlt
  · rw [twistedWindow_apply, show (r : ℤ) - d + k = ((⟨r + k, by omega⟩ : Fin d) : ℤ) - d
      by simp; omega, twistedSeq_sub_period, twistedSeq_coe_fin]
  · rw [twistedWindow_apply, show (r : ℤ) - d + k = ((⟨(k : ℕ) - (d - r), by omega⟩ : Fin d) : ℤ)
      by simp; omega, twistedSeq_coe_fin]

/-- Twisted windows compose by addition of arbitrary integer offsets. -/
@[simp] theorem twistedWindow_twistedWindow (q : Rˣ) (L : (Matrix n n R)ˣ)
    (X : Fin d → Matrix n n R) (a b : ℤ) :
    twistedWindow q L (twistedWindow q L X a d) b d = twistedWindow q L X (a + b) d := by
  funext k
  simp only [twistedWindow_apply, twistedSeq_twistedWindow, add_assoc]

/-- Recover the original tuple by taking the window with the opposite offset. -/
def untwistWindow (q : Rˣ) (L : (Matrix n n R)ˣ) (a : ℤ) (U : Fin d → Matrix n n R) :
    Fin d → Matrix n n R :=
  twistedWindow q L U (-a) d

theorem untwistWindow_def (q : Rˣ) (L : (Matrix n n R)ˣ) (a : ℤ) (U : Fin d → Matrix n n R) :
    untwistWindow q L a U = twistedWindow q L U (-a) d := (rfl)

@[simp] theorem untwistWindow_apply (q : Rˣ) (L : (Matrix n n R)ˣ) (a : ℤ)
    (U : Fin d → Matrix n n R) (k : Fin d) :
    untwistWindow q L a U k = twistedSeq q L U (-a + k) :=
  twistedWindow_apply q L U (-a) d k

/-- Extending an untwisted window shifts the original sequence by the opposite offset. -/
@[simp] theorem twistedSeq_untwistWindow (q : Rˣ) (L : (Matrix n n R)ˣ)
    (a : ℤ) (U : Fin d → Matrix n n R) (t : ℤ) :
    twistedSeq q L (untwistWindow q L a U) t = twistedSeq q L U (-a + t) := by
  simp only [untwistWindow_def, twistedSeq_twistedWindow]

@[simp] theorem twistedWindow_zero (q : Rˣ) (L : (Matrix n n R)ˣ) (X : Fin d → Matrix n n R) :
    twistedWindow q L X 0 d = X := by
  funext k
  simp [twistedWindow]

@[simp] theorem twistedWindow_untwistWindow (q : Rˣ) (L : (Matrix n n R)ˣ)
    (a : ℤ) (U : Fin d → Matrix n n R) :
    twistedWindow q L (untwistWindow q L a U) a d = U := by
  rw [untwistWindow, twistedWindow_twistedWindow, neg_add_cancel, twistedWindow_zero]

@[simp] theorem untwistWindow_twistedWindow (q : Rˣ) (L : (Matrix n n R)ˣ)
    (a : ℤ) (X : Fin d → Matrix n n R) :
    untwistWindow q L a (twistedWindow q L X a d) = X := by
  rw [untwistWindow, twistedWindow_twistedWindow, add_neg_cancel, twistedWindow_zero]

/-- Equality in a length-`d` window at any fixed offset implies equality of the original tuples. -/
theorem eq_of_twistedWindow_eq (q : Rˣ) (L : (Matrix n n R)ˣ)
    {a : ℤ} {X Y : Fin d → Matrix n n R}
    (h : twistedWindow q L X a d = twistedWindow q L Y a d) : X = Y := by
  simpa only [untwistWindow_twistedWindow] using congrArg (untwistWindow q L a) h

end WindowReindex

section SchlesingerStep
variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n] {d : ℕ} [NeZero d]

private noncomputable def windowStepPresentation {R : Type*} [CommRing R]
    (q : Rˣ) (L : (Matrix n n R)ˣ) (a b : ℤ)
    (ω : List (Fin (d - 1))) : RationalMapPresentation (Fin d × n × n) (Fin d × n × n) R :=
  (twistedReindexPresentation q L (addFinDiv (-b)) (addFinMod (-b))).comp
    ((wordFactorSwapPresentation d n R ω).comp
      (twistedReindexPresentation q L (addFinDiv a) (addFinMod a)))

private lemma mem_dom_wordFactorSwap_comp_twistedReindexPresentation_iff
    (q : Kˣ) (L : (Matrix n n K)ˣ) (a : ℤ) (ω : List (Fin (d - 1)))
    (X : Fin d → Matrix n n K) :
    matrixTupleCoords (Fin d) n n K X ∈ ((wordFactorSwapPresentation d n K ω).comp
      (twistedReindexPresentation q L (addFinDiv a) (addFinMod a))).dom ↔
      List.CanWordFactorSwap ω (twistedWindow q L X a d) := by
  simp only [RationalMapPresentation.mem_dom_comp_iff, dom_twistedReindexPresentation,
    Set.mem_univ, true_and, eval_twistedReindexPresentation,
    ← twistedWindow_eq_twistMatrix_addFinMod, List.mem_dom_wordFactorSwapPresentation_iff]

private lemma mem_dom_windowStepPresentation_iff (q : Kˣ) (L : (Matrix n n K)ˣ)
    (a b : ℤ) (ω : List (Fin (d - 1))) (X : Fin d → Matrix n n K) :
    matrixTupleCoords (Fin d) n n K X ∈ (windowStepPresentation q L a b ω).dom ↔
      List.CanWordFactorSwap ω (twistedWindow q L X a d) := by
  rw [windowStepPresentation, RationalMapPresentation.mem_dom_comp_iff]
  simp only [dom_twistedReindexPresentation, Set.mem_univ, and_true,
    mem_dom_wordFactorSwap_comp_twistedReindexPresentation_iff]

private lemma eval_windowStepPresentation (q : Kˣ) (L : (Matrix n n K)ˣ)
    {a : ℤ} (b : ℤ) (ω : List (Fin (d - 1))) {X : Fin d → Matrix n n K}
    (h : List.CanWordFactorSwap ω (twistedWindow q L X a d)) :
    (windowStepPresentation q L a b ω).eval (matrixTupleCoords (Fin d) n n K X) =
      matrixTupleCoords (Fin d) n n K (untwistWindow q L b
        (List.wordFactorSwap ω (twistedWindow q L X a d))) := by
  have hm := (mem_dom_wordFactorSwap_comp_twistedReindexPresentation_iff q L a ω X).mpr h
  rw [windowStepPresentation, RationalMapPresentation.eval_comp _ _ hm,
    RationalMapPresentation.eval_comp _ _ (by simp)]
  simp only [eval_twistedReindexPresentation, ← twistedWindow_eq_twistMatrix_addFinMod,
    List.eval_wordFactorSwapPresentation _ h, untwistWindow_def]

/-- Starting with the window `[i - d, i - 1]`, the forward step requires each adjacent pair
to satisfy `Matrix.CanSwap` when its swap in `List.finRange (d - 1)` is applied. -/
def CanSchlesingerStep (q : Kˣ) (L : (Matrix n n K)ˣ) (i : Fin d)
    (X : Fin d → Matrix n n K) : Prop :=
  List.CanWordFactorSwap (List.finRange (d - 1)) (twistedWindow q L X ((i : ℤ) - d) d)

theorem canSchlesingerStep_iff (q : Kˣ) (L : (Matrix n n K)ˣ) (i : Fin d)
    (X : Fin d → Matrix n n K) :
    q.CanSchlesingerStep L i X ↔
      List.CanWordFactorSwap (List.finRange (d - 1)) (q.twistedWindow L X ((i : ℤ) - d) d) :=
  Iff.rfl

/-- The forward step refactors `[i - d, i - 1]` into `[i + 1 - d, i]` along the adjacent word
`List.finRange (d - 1)`. Under `CanSchlesingerStep`, it scales the spectrum in slot `i` by `q⁻¹`
and preserves the other spectra. The function is total. Its value describes this refactorization
when `CanSchlesingerStep q L i X` holds. -/
noncomputable def schlesingerStep (q : Kˣ) (L : (Matrix n n K)ˣ) (i : Fin d)
    (X : Fin d → Matrix n n K) : Fin d → Matrix n n K :=
  untwistWindow q L ((i : ℤ) + 1 - d)
    (List.wordFactorSwap (List.finRange (d - 1)) (twistedWindow q L X ((i : ℤ) - d) d))

/-- Polynomial presentation of the forward Schlesinger step `T_i`. -/
noncomputable def schlesingerStepPresentation {R : Type*} [CommRing R]
    (q : Rˣ) (L : (Matrix n n R)ˣ) (i : Fin d) :
    RationalMapPresentation (Fin d × n × n) (Fin d × n × n) R :=
  windowStepPresentation q L ((i : ℤ) - d) ((i : ℤ) + 1 - d) (List.finRange (d - 1))

/-- The forward presentation reindexes into the input window, swaps along the adjacent word,
then reindexes from the output window back to the original coordinates. -/
theorem schlesingerStepPresentation_def {R : Type*} [CommRing R]
    (q : Rˣ) (L : (Matrix n n R)ˣ) (i : Fin d) :
    schlesingerStepPresentation q L i =
      (twistedReindexPresentation q L (addFinDiv (-((i : ℤ) + 1 - d)))
        (addFinMod (-((i : ℤ) + 1 - d)))).comp
        ((wordFactorSwapPresentation d n R (List.finRange (d - 1))).comp
          (twistedReindexPresentation q L (addFinDiv ((i : ℤ) - d))
            (addFinMod ((i : ℤ) - d)))) := (rfl)

/-- Starting with the window `[i + 1 - d, i]`, the backward step requires each adjacent pair
to satisfy `Matrix.CanSwap` when its swap in the reversed word is applied. -/
def CanSchlesingerStepInv (q : Kˣ) (L : (Matrix n n K)ˣ) (i : Fin d)
    (X : Fin d → Matrix n n K) : Prop :=
  List.CanWordFactorSwap (List.finRange (d - 1)).reverse (twistedWindow q L X ((i : ℤ) + 1 - d) d)

theorem canSchlesingerStepInv_iff (q : Kˣ) (L : (Matrix n n K)ˣ) (i : Fin d)
    (X : Fin d → Matrix n n K) : q.CanSchlesingerStepInv L i X ↔
      List.CanWordFactorSwap (List.finRange (d - 1)).reverse
        (q.twistedWindow L X ((i : ℤ) + 1 - d) d) := Iff.rfl

/-- The backward step refactors `[i + 1 - d, i]` into `[i - d, i - 1]` along the reversed word.
Under `CanSchlesingerStepInv`, it scales the spectrum in slot `i` by `q` and preserves the other
spectra. The function is total. Its value describes this refactorization when
`CanSchlesingerStepInv q L i X` holds. -/
noncomputable def schlesingerStepInv (q : Kˣ) (L : (Matrix n n K)ˣ) (i : Fin d)
    (X : Fin d → Matrix n n K) : Fin d → Matrix n n K :=
  untwistWindow q L ((i : ℤ) - d)
    (List.wordFactorSwap (List.finRange (d - 1)).reverse (twistedWindow q L X ((i : ℤ) + 1 - d) d))

/-- Polynomial presentation of the backward Schlesinger step `T_i⁻¹`. -/
noncomputable def schlesingerStepInvPresentation {R : Type*} [CommRing R]
    (q : Rˣ) (L : (Matrix n n R)ˣ) (i : Fin d) :
    RationalMapPresentation (Fin d × n × n) (Fin d × n × n) R :=
  windowStepPresentation q L ((i : ℤ) + 1 - d) ((i : ℤ) - d) (List.finRange (d - 1)).reverse

/-- The backward presentation reindexes into the output window, swaps along the reversed word,
then reindexes from the input window back to the original coordinates. -/
theorem schlesingerStepInvPresentation_def {R : Type*} [CommRing R]
    (q : Rˣ) (L : (Matrix n n R)ˣ) (i : Fin d) :
    schlesingerStepInvPresentation q L i =
      (twistedReindexPresentation q L (addFinDiv (-((i : ℤ) - d)))
        (addFinMod (-((i : ℤ) - d)))).comp
        ((wordFactorSwapPresentation d n R (List.finRange (d - 1)).reverse).comp
          (twistedReindexPresentation q L (addFinDiv ((i : ℤ) + 1 - d))
            (addFinMod ((i : ℤ) + 1 - d)))) := (rfl)

/-- A tuple lies in the forward presentation domain exactly when the forward step is admissible. -/
@[simp] theorem mem_dom_schlesingerStepPresentation_iff (q : Kˣ) (L : (Matrix n n K)ˣ)
    (i : Fin d) (X : Fin d → Matrix n n K) :
    matrixTupleCoords (Fin d) n n K X ∈ (schlesingerStepPresentation q L i).dom ↔
      CanSchlesingerStep q L i X :=
  mem_dom_windowStepPresentation_iff q L _ _ _ X

/-- On the forward domain, the presentation evaluates to the forward Schlesinger step. -/
theorem eval_schlesingerStepPresentation (q : Kˣ) (L : (Matrix n n K)ˣ) (i : Fin d)
    {X : Fin d → Matrix n n K} (h : CanSchlesingerStep q L i X) :
    (schlesingerStepPresentation q L i).eval (matrixTupleCoords (Fin d) n n K X) =
      matrixTupleCoords (Fin d) n n K (schlesingerStep q L i X) :=
  eval_windowStepPresentation q L _ _ h

/-- The backward presentation domain consists of inputs admissible for the backward step. -/
@[simp] theorem mem_dom_schlesingerStepInvPresentation_iff (q : Kˣ) (L : (Matrix n n K)ˣ)
    (i : Fin d) (X : Fin d → Matrix n n K) :
    matrixTupleCoords (Fin d) n n K X ∈ (schlesingerStepInvPresentation q L i).dom ↔
      CanSchlesingerStepInv q L i X :=
  mem_dom_windowStepPresentation_iff q L _ _ _ X

/-- On the backward domain, the presentation evaluates to the backward Schlesinger step. -/
theorem eval_schlesingerStepInvPresentation (q : Kˣ) (L : (Matrix n n K)ˣ) (i : Fin d)
    {X : Fin d → Matrix n n K} (h : CanSchlesingerStepInv q L i X) :
    (schlesingerStepInvPresentation q L i).eval (matrixTupleCoords (Fin d) n n K X) =
      matrixTupleCoords (Fin d) n n K (schlesingerStepInv q L i X) :=
  eval_windowStepPresentation q L _ _ h

/-- The output window at `i + 1 - d` is the refactorization of the input window at `i - d`. -/
theorem twistedWindow_schlesingerStep (q : Kˣ) (L : (Matrix n n K)ˣ) (i : Fin d)
    (X : Fin d → Matrix n n K) :
    twistedWindow q L (schlesingerStep q L i X) ((i : ℤ) + 1 - d) d =
      List.wordFactorSwap (List.finRange (d - 1)) (twistedWindow q L X ((i : ℤ) - d) d) :=
  twistedWindow_untwistWindow q L ((i : ℤ) + 1 - d) _

/-- The backward output window at `i - d` is the reverse refactorization of the input window at
`i + 1 - d`. -/
theorem twistedWindow_schlesingerStepInv (q : Kˣ) (L : (Matrix n n K)ˣ) (i : Fin d)
    (X : Fin d → Matrix n n K) :
    twistedWindow q L (schlesingerStepInv q L i X) ((i : ℤ) - d) d =
      List.wordFactorSwap (List.finRange (d - 1)).reverse
        (twistedWindow q L X ((i : ℤ) + 1 - d) d) :=
  twistedWindow_untwistWindow q L ((i : ℤ) - d) _

/-- On `CanSchlesingerStep q L i X`, the twisted product over `[i + 1 - d, i]` equals the
original twisted product over `[i - d, i - 1]`. -/
theorem twistedProd_schlesingerStep (q : Kˣ) (L : (Matrix n n K)ˣ) (i : Fin d)
    {X : Fin d → Matrix n n K} (h : CanSchlesingerStep q L i X) :
    twistedProd q L (schlesingerStep q L i X) ((i : ℤ) + 1 - d) d =
      twistedProd q L X ((i : ℤ) - d) d := by
  rw [twistedProd, twistedWindow_schlesingerStep, List.charmatrixProd_wordFactorSwap h, twistedProd]

/-- The step equation of `T_i` extends to twisted windows of `m` periods translated by `k`
periods: the window of `T_i X` at `i + 1 - d + k d` has the same product as that of `X` at
`i - d + k d`. -/
theorem twistedProd_schlesingerStep_add_mul (q : Kˣ) (L : (Matrix n n K)ˣ) (i : Fin d)
    {X : Fin d → Matrix n n K} (h : CanSchlesingerStep q L i X) (k : ℤ) (m : ℕ) :
    twistedProd q L (schlesingerStep q L i X) ((i : ℤ) + 1 - d + k * d) (m * d) =
      twistedProd q L X ((i : ℤ) - d + k * d) (m * d) := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    have hstep : twistedProd q L (schlesingerStep q L i X) ((i : ℤ) + 1 - d + (k + m) * d) d =
        twistedProd q L X ((i : ℤ) - d + (k + m) * d) d := by
      rw [twistedProd_add_mul, twistedProd_add_mul q L X, twistedProd_schlesingerStep q L i h]
    rw [Nat.succ_mul, twistedProd_add, twistedProd_add, ih k,
      show (i : ℤ) + 1 - d + k * d + ((m * d : ℕ) : ℤ) = (i : ℤ) + 1 - d + (k + m) * d by
        push_cast; ring,
      show (i : ℤ) - d + k * d + ((m * d : ℕ) : ℤ) = (i : ℤ) - d + (k + m) * d by push_cast; ring,
      hstep]

/-- The explicit step equation for `T_i` with `L` in the middle. -/
theorem charmatrixProd_mul_map_C_mul_charmatrixProd_schlesingerStep (q : Kˣ)
    (L : (Matrix n n K)ˣ) (i : Fin d) {X : Fin d → Matrix n n K} (h : CanSchlesingerStep q L i X) :
    charmatrixProd (fun r : Fin (d - i.val) ↦ ((q⁻¹ : Kˣ) : K) • X ⟨i.val + r.val, by omega⟩) *
      (L : Matrix n n K).map C * charmatrixProd (fun r : Fin i.val ↦ X ⟨r.val, by omega⟩) =
    charmatrixProd (fun r : Fin (d - (i.val + 1)) ↦
      ((q⁻¹ : Kˣ) : K) • schlesingerStep q L i X ⟨i.val + 1 + r.val, by omega⟩) *
      (L : Matrix n n K).map C *
      charmatrixProd (fun r : Fin (i.val + 1) ↦ schlesingerStep q L i X ⟨r.val, by omega⟩) := by
  rw [← map_C_mul_twistedProd_sub_nat q L X i.val (Nat.le_of_lt i.isLt),
    ← map_C_mul_twistedProd_sub_nat q L (schlesingerStep q L i X) (i.val + 1) i.isLt]
  congr 1; simpa only [Nat.cast_add, Nat.cast_one] using (twistedProd_schlesingerStep q L i h).symm

/-- Characteristic polynomial shift of `T_i`: index `i` is scaled by `q⁻¹`, all others fixed. -/
theorem charpoly_schlesingerStep (q : Kˣ) (L : (Matrix n n K)ˣ) (i : Fin d)
    {X : Fin d → Matrix n n K} (h : CanSchlesingerStep q L i X) (j : Fin d) :
    (schlesingerStep q L i X j).charpoly =
      (if j = i then ((q⁻¹ : Kˣ) : K) • X j else X j).charpoly := by
  have hw (k : Fin d) :
      (twistedSeq q L (schlesingerStep q L i X) ((i : ℤ) + 1 - d + k)).charpoly =
      (twistedSeq q L X
        ((i : ℤ) - d + (permCoxeterSystem d).wordProd (List.finRange (d - 1)) k)).charpoly := by
    have hchar := List.charpoly_wordFactorSwap h k
    rwa [← twistedWindow_schlesingerStep q L i X] at hchar
  have hidx (k : Fin d) :
      ((permCoxeterSystem d).wordProd (List.finRange (d - 1)) k : ℤ) =
        if k.val + 1 = d then 0 else (k.val : ℤ) + 1 := by
    rw [permCoxeterSystem_wordProd_finRange, Fin.coe_finRotate_eq_ite]
    split_ifs <;> simp
  by_cases hj : i.val < j.val
  · have h1 := hw ⟨j.val - i.val - 1, by omega⟩
    simp only [hidx, ite_eq_right (by omega : j.val - i.val - 1 + 1 ≠ d)] at h1
    have hl : (i : ℤ) + 1 - d + ((j.val - i.val - 1 : ℕ) : ℤ) = (j.val : ℤ) - d := by omega
    have hr : (i : ℤ) - d + ((j.val - i.val - 1 : ℕ) : ℤ) + 1 = (j.val : ℤ) - d := by omega
    simp only [← add_assoc, hl, hr, twistedSeq_sub_period, twistedSeq_coe_fin,
      charpoly_twistMatrix] at h1
    rw [ite_eq_right (fun he ↦ by subst he; omega)]
    exact ((q⁻¹).charpoly_smul_inj _ _).mp h1
  · have h1 := hw ⟨j.val + d - i.val - 1, by omega⟩
    by_cases hji : j = i
    · subst hji
      simp only [hidx, ite_eq_left (by omega : j.val + d - j.val - 1 + 1 = d),
        add_zero] at h1
      have hl : (j : ℤ) + 1 - d + ((j.val + d - j.val - 1 : ℕ) : ℤ) = j.val := by omega
      simpa only [hl, twistedSeq_sub_period, twistedSeq_coe_fin, charpoly_twistMatrix, ite_true]
        using h1
    · simp only [hidx, ite_eq_right (by omega : j.val + d - i.val - 1 + 1 ≠ d)] at h1
      have hl : (i : ℤ) + 1 - d + ((j.val + d - i.val - 1 : ℕ) : ℤ) = j.val := by omega
      have hr : (i : ℤ) - d + ((j.val + d - i.val - 1 : ℕ) : ℤ) + 1 = j.val := by omega
      simpa only [← add_assoc, hl, hr, twistedSeq_coe_fin, ite_eq_right hji] using h1

/-- The entry of the twisted sequence of `T_i X` at `k d + r` has the characteristic polynomial of
the entry of the twisted sequence of `X` at the same place, except in slot `i`, where it is the
entry one period earlier. -/
theorem charpoly_twistedSeq_schlesingerStep (q : Kˣ) (L : (Matrix n n K)ˣ) (i : Fin d)
    {X : Fin d → Matrix n n K} (h : CanSchlesingerStep q L i X) (k : ℤ) (r : Fin d) :
    (twistedSeq q L (schlesingerStep q L i X) (k * d + r)).charpoly =
      (twistedSeq q L X ((if r = i then k - 1 else k) * d + r)).charpoly := by
  rw [add_comm (k * (d : ℤ)), twistedSeq_add_mul, twistedSeq_coe_fin, charpoly_twistMatrix,
    charpoly_smul_congr (charpoly_schlesingerStep q L i h r), add_comm _ (r : ℤ),
    twistedSeq_add_mul, twistedSeq_coe_fin, charpoly_twistMatrix]
  split_ifs
  · rw [smul_smul, ← Units.val_mul, ← zpow_sub_one]
  · rfl

/-- A forward step lands in the backward domain whenever the initial tuple is in the forward
domain. -/
theorem canSchlesingerStepInv_schlesingerStep (q : Kˣ) (L : (Matrix n n K)ˣ) (i : Fin d)
    {X : Fin d → Matrix n n K} (h : CanSchlesingerStep q L i X) :
    CanSchlesingerStepInv q L i (schlesingerStep q L i X) := by
  rw [CanSchlesingerStepInv, twistedWindow_schlesingerStep]; exact List.canWordFactorSwap_reverse h

/-- Taking a forward step followed by the backward step recovers any tuple in the forward
domain. -/
@[simp] theorem schlesingerStepInv_schlesingerStep (q : Kˣ) (L : (Matrix n n K)ˣ) (i : Fin d)
    {X : Fin d → Matrix n n K} (h : CanSchlesingerStep q L i X) :
    schlesingerStepInv q L i (schlesingerStep q L i X) = X := by
  refine eq_of_twistedWindow_eq q L (a := (i : ℤ) - d) ?_
  rw [twistedWindow_schlesingerStepInv, twistedWindow_schlesingerStep,
    List.wordFactorSwap_reverse_wordFactorSwap h]

/-- A backward step lands in the forward domain whenever the initial tuple is in the backward
domain. -/
theorem canSchlesingerStep_schlesingerStepInv (q : Kˣ) (L : (Matrix n n K)ˣ) (i : Fin d)
    {X : Fin d → Matrix n n K} (h : CanSchlesingerStepInv q L i X) :
    CanSchlesingerStep q L i (schlesingerStepInv q L i X) := by
  rw [CanSchlesingerStep, twistedWindow_schlesingerStepInv]
  simpa only [List.reverse_reverse] using List.canWordFactorSwap_reverse h

/-- Taking a backward step followed by the forward step recovers any tuple in the backward
domain. -/
@[simp] theorem schlesingerStep_schlesingerStepInv (q : Kˣ) (L : (Matrix n n K)ˣ) (i : Fin d)
    {X : Fin d → Matrix n n K} (h : CanSchlesingerStepInv q L i X) :
    schlesingerStep q L i (schlesingerStepInv q L i X) = X := by
  refine eq_of_twistedWindow_eq q L (a := (i : ℤ) + 1 - d) ?_
  rw [twistedWindow_schlesingerStep, twistedWindow_schlesingerStepInv]
  simpa only [List.reverse_reverse] using List.wordFactorSwap_reverse_wordFactorSwap h

/-- An admissible backward step preserves the twisted product as the window moves from
`[i + 1 - d, i]` back to `[i - d, i - 1]`. -/
theorem twistedProd_schlesingerStepInv (q : Kˣ) (L : (Matrix n n K)ˣ) (i : Fin d)
    {X : Fin d → Matrix n n K} (h : CanSchlesingerStepInv q L i X) :
    twistedProd q L (schlesingerStepInv q L i X) ((i : ℤ) - d) d =
      twistedProd q L X ((i : ℤ) + 1 - d) d := by
  have hprod := twistedProd_schlesingerStep q L i (canSchlesingerStep_schlesingerStepInv q L i h)
  rw [schlesingerStep_schlesingerStepInv q L i h] at hprod
  exact hprod.symm

/-- The explicit step equation for an admissible backward step, with `L` in the middle. -/
theorem charmatrixProd_mul_map_C_mul_charmatrixProd_schlesingerStepInv (q : Kˣ)
    (L : (Matrix n n K)ˣ) (i : Fin d) {X : Fin d → Matrix n n K}
    (h : CanSchlesingerStepInv q L i X) :
    charmatrixProd (fun r : Fin (d - (i.val + 1)) ↦
      ((q⁻¹ : Kˣ) : K) • X ⟨i.val + 1 + r.val, by omega⟩) *
      (L : Matrix n n K).map C * charmatrixProd (fun r : Fin (i.val + 1) ↦ X ⟨r.val, by omega⟩) =
    charmatrixProd (fun r : Fin (d - i.val) ↦
      ((q⁻¹ : Kˣ) : K) • schlesingerStepInv q L i X ⟨i.val + r.val, by omega⟩) *
      (L : Matrix n n K).map C *
      charmatrixProd (fun r : Fin i.val ↦ schlesingerStepInv q L i X ⟨r.val, by omega⟩) := by
  have hstep := charmatrixProd_mul_map_C_mul_charmatrixProd_schlesingerStep q L i
    (canSchlesingerStep_schlesingerStepInv q L i h)
  rw [schlesingerStep_schlesingerStepInv q L i h] at hstep
  exact hstep.symm

/-- Characteristic polynomial shift of `T_i⁻¹`: index `i` is scaled by `q`, all others fixed. -/
theorem charpoly_schlesingerStepInv (q : Kˣ) (L : (Matrix n n K)ˣ) (i : Fin d)
    {X : Fin d → Matrix n n K} (h : CanSchlesingerStepInv q L i X) (j : Fin d) :
    (schlesingerStepInv q L i X j).charpoly =
      (if j = i then (q : K) • X j else X j).charpoly := by
  have h1 := charpoly_schlesingerStep q L i (canSchlesingerStep_schlesingerStepInv q L i h) j
  rw [schlesingerStep_schlesingerStepInv q L i h] at h1
  by_cases hji : j = i
  · rw [ite_eq_left hji] at h1 ⊢
    have := charpoly_smul_congr h1 (q : K)
    rw [smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul] at this
    exact this.symm
  · rw [ite_eq_right hji] at h1 ⊢; exact h1.symm

/-- The step equation of `T_i⁻¹` extends to twisted windows of `m` periods translated by `k`
periods: the window of `T_i⁻¹ X` at `i - d + k d` has the same product as that of `X` at
`i + 1 - d + k d`. -/
theorem twistedProd_schlesingerStepInv_add_mul (q : Kˣ) (L : (Matrix n n K)ˣ) (i : Fin d)
    {X : Fin d → Matrix n n K} (h : CanSchlesingerStepInv q L i X) (k : ℤ) (m : ℕ) :
    twistedProd q L (schlesingerStepInv q L i X) ((i : ℤ) - d + k * d) (m * d) =
      twistedProd q L X ((i : ℤ) + 1 - d + k * d) (m * d) := by
  have hprod := twistedProd_schlesingerStep_add_mul q L i
    (canSchlesingerStep_schlesingerStepInv q L i h) k m
  rw [schlesingerStep_schlesingerStepInv q L i h] at hprod
  exact hprod.symm

/-- The entry of the twisted sequence of `T_i⁻¹ X` at `k d + r` has the characteristic polynomial
of the entry of the twisted sequence of `X` at the same place, except in slot `i`, where it is the
entry one period later. -/
theorem charpoly_twistedSeq_schlesingerStepInv (q : Kˣ) (L : (Matrix n n K)ˣ) (i : Fin d)
    {X : Fin d → Matrix n n K} (h : CanSchlesingerStepInv q L i X) (k : ℤ) (r : Fin d) :
    (twistedSeq q L (schlesingerStepInv q L i X) (k * d + r)).charpoly =
      (twistedSeq q L X ((if r = i then k + 1 else k) * d + r)).charpoly := by
  have h1 := charpoly_twistedSeq_schlesingerStep q L i
    (canSchlesingerStep_schlesingerStepInv q L i h) (if r = i then k + 1 else k) r
  rw [schlesingerStep_schlesingerStepInv q L i h] at h1
  split_ifs at h1 ⊢
  · rw [add_sub_cancel_right] at h1
    exact h1.symm
  · exact h1.symm

/-- A diagonal tuple with disjoint window spectra and commuting `L` is forward-admissible. -/
theorem canSchlesingerStep_diagonal_of_pairwise (q : Kˣ) (L : (Matrix n n K)ˣ)
    (i : Fin d) {a : Fin d → n → K} (hL : ∀ r, Commute (L : Matrix n n K) (diagonal (a r)))
    (h : Pairwise fun k l : Fin d ↦ ∀ α β,
      ((q ^ addFinDiv ((i : ℤ) - d) k : Kˣ) : K) * a (addFinMod ((i : ℤ) - d) k) α ≠
      ((q ^ addFinDiv ((i : ℤ) - d) l : Kˣ) : K) * a (addFinMod ((i : ℤ) - d) l) β) :
    CanSchlesingerStep q L i (fun r ↦ diagonal (a r)) := by
  rw [CanSchlesingerStep, twistedWindow_eq_twistMatrix_addFinMod q L ((i : ℤ) - d)]
  have hdiag : (fun k ↦ twistMatrix (q ^ addFinDiv ((i : ℤ) - d) k)
      (L ^ addFinDiv ((i : ℤ) - d) k)
      (diagonal (a (addFinMod ((i : ℤ) - d) k)))) =
      fun k ↦ diagonal fun α ↦ ((q ^ addFinDiv ((i : ℤ) - d) k : Kˣ) : K) *
        a (addFinMod ((i : ℤ) - d) k) α := by
    funext k
    rw [twistMatrix_def, ((hL (addFinMod ((i : ℤ) - d) k)).units_zpow_left _).eq,
      mul_assoc, Units.mul_inv, mul_one, ← Matrix.diagonal_smul]
    apply congrArg diagonal
    funext α
    rw [Pi.smul_apply, smul_eq_mul]
  rw [hdiag]; refine List.canWordFactorSwap_diagonal _ fun k₁ k₂ hk α β heq ↦ ?_
  exact h hk α β heq

/-- If shifted entries coincide only in the same slot and at exponent zero, a diagonal tuple
whose factors commute with `L` lies in the forward domain. -/
theorem canSchlesingerStep_diagonal (q : Kˣ) (L : (Matrix n n K)ˣ)
    (i : Fin d) {a : Fin d → n → K} (hL : ∀ r, Commute (L : Matrix n n K) (diagonal (a r)))
    (h : ∀ r s α β (m : ℤ), ((q ^ m : Kˣ) : K) * a r α = a s β → r = s ∧ m = 0) :
    CanSchlesingerStep q L i (fun r ↦ diagonal (a r)) := by
  refine canSchlesingerStep_diagonal_of_pairwise q L i hL fun k l hkl α β he ↦ hkl ?_
  obtain ⟨hi, hp⟩ := eq_and_eq_of_zpow_smul_eq_zpow_smul (g := q) h he
  exact Int.addFinMod_addFinDiv_injective ((i : ℤ) - d) (Prod.ext hi hp)

end SchlesingerStep

section OrbitsAndCommutation
variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n] {d : ℕ} [NeZero d]

/-- Pairwise coprimality of characteristic polynomials across all `q^ℤ`-shifts and slots. -/
def HasSeparatedOrbits (q : Rˣ) (X : Fin d → Matrix n n R) : Prop :=
  Pairwise fun (p₁ p₂ : Fin d × ℤ) ↦
    IsCoprime (((q ^ p₁.2 : Rˣ) : R) • X p₁.1).charpoly
      (((q ^ p₂.2 : Rˣ) : R) • X p₂.1).charpoly

omit [NeZero d] in
theorem hasSeparatedOrbits_iff (q : Rˣ) (X : Fin d → Matrix n n R) : q.HasSeparatedOrbits X ↔
    Pairwise fun i j : Fin d × ℤ ↦
      IsCoprime ((((q ^ i.2 : Rˣ) : R) • X i.1).charpoly)
        ((((q ^ j.2 : Rˣ) : R) • X j.1).charpoly) := Iff.rfl

omit [NeZero d] in
/-- A diagonal tuple has separated orbits if shifted entries can coincide only in the same slot
and at the same shift. -/
theorem hasSeparatedOrbits_diagonal {K : Type*} [Field K] (q : Kˣ) {a : Fin d → n → K}
    (h : ∀ i j α β (m : ℤ), ((q ^ m : Kˣ) : K) * a i α = a j β → i = j ∧ m = 0) :
    HasSeparatedOrbits q (fun i ↦ diagonal (a i)) := by
  intro ⟨i₁, m₁⟩ ⟨i₂, m₂⟩ hne
  have hsm (i : Fin d) (m : ℤ) : (((q ^ m : Kˣ) : K) • diagonal (a i)).charpoly =
      ∏ α : n, (Polynomial.X - C (((q ^ m : Kˣ) : K) * a i α)) := by
    rw [← Matrix.diagonal_smul, charpoly_diagonal]
    simp only [Pi.smul_apply, smul_eq_mul]
  rw [hsm, hsm]
  refine IsCoprime.prod_left fun α _ ↦ IsCoprime.prod_right fun β _ ↦
    Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun heq ↦ ?_))
  obtain ⟨hi, hm⟩ := eq_and_eq_of_zpow_smul_eq_zpow_smul (g := q) h heq
  exact hne (Prod.ext hi hm)

omit [NeZero d] in
/-- Shifting each slot by an arbitrary integral power of the unit preserves separation. -/
theorem HasSeparatedOrbits.of_shift {q : Rˣ} {X Y : Fin d → Matrix n n R}
    (hsep : HasSeparatedOrbits q X) (s : Fin d → ℤ)
    (hch : ∀ j, (Y j).charpoly = (((q ^ s j : Rˣ) : R) • X j).charpoly) :
    HasSeparatedOrbits q Y := by
  let shift := Equiv.prodCongrRight (fun i : Fin d ↦ Equiv.addRight (s i))
  have hchar (p : Fin d × ℤ) : (((q ^ p.2 : Rˣ) : R) • Y p.1).charpoly =
      (((q ^ (shift p).2 : Rˣ) : R) • X (shift p).1).charpoly := by
    rw [charpoly_smul_congr (hch p.1), smul_smul, ← Units.val_mul, ← zpow_add]
    cases p
    simp [shift]
  intro p₁ p₂ hne
  rw [hchar, hchar]
  exact hsep (shift.injective.ne hne)

omit [NeZero d] in
private lemma hasSeparatedOrbits_of_shift {q : Rˣ} {X Y : Fin d → Matrix n n R}
    (hsep : HasSeparatedOrbits q X) (i : Fin d) (s : ℤ)
    (hch : ∀ j, (Y j).charpoly = (if j = i then ((q ^ s : Rˣ) : R) • X j else X j).charpoly) :
    HasSeparatedOrbits q Y := by
  refine HasSeparatedOrbits.of_shift hsep (fun j ↦ if j = i then s else 0) fun j ↦ ?_
  rw [hch j]
  by_cases hj : j = i <;> simp [hj]


variable {K : Type*} [Field K]

/-- An admissible forward step preserves pairwise coprimality across all shifted slots. -/
theorem HasSeparatedOrbits.schlesingerStep {q : Kˣ} {L : (Matrix n n K)ˣ} {i : Fin d}
    {X : Fin d → Matrix n n K} (hsep : HasSeparatedOrbits q X)
    (hcan : CanSchlesingerStep q L i X) : HasSeparatedOrbits q (Units.schlesingerStep q L i X) :=
  hasSeparatedOrbits_of_shift hsep i (-1)
    (by simpa [zpow_neg_one] using charpoly_schlesingerStep q L i hcan)

/-- An admissible backward step preserves pairwise coprimality across all shifted slots. -/
theorem HasSeparatedOrbits.schlesingerStepInv {q : Kˣ} {L : (Matrix n n K)ˣ} {i : Fin d}
    {X : Fin d → Matrix n n K} (hsep : HasSeparatedOrbits q X)
    (hcan : CanSchlesingerStepInv q L i X) :
    HasSeparatedOrbits q (Units.schlesingerStepInv q L i X) :=
  hasSeparatedOrbits_of_shift hsep i 1
    (by simpa [zpow_one] using charpoly_schlesingerStepInv q L i hcan)

/-- A full twisted product at any offset determines its tuple once the characteristic
polynomials are fixed and those of the translated factors are pairwise coprime. -/
theorem eq_of_twistedProd_eq {q : Rˣ} {L : (Matrix n n R)ˣ} {a : ℤ}
    {X Y : Fin d → Matrix n n R} (hprod : twistedProd q L X a d = twistedProd q L Y a d)
    (hchar : ∀ j, (X j).charpoly = (Y j).charpoly)
    (hsep : Pairwise fun k l ↦ IsCoprime (twistedWindow q L X a d k).charpoly
      (twistedWindow q L X a d l).charpoly) : X = Y := by
  refine eq_of_twistedWindow_eq q L (a := a) ?_
  rw [twistedProd_def, twistedProd_def] at hprod
  refine eq_of_charmatrixProd_eq hprod (fun k ↦ ?_) hsep
  rw [twistedWindow_eq_twistMatrix_addFinMod, twistedWindow_eq_twistMatrix_addFinMod]
  simp only [charpoly_twistMatrix]
  exact charpoly_smul_congr (hchar _) _

/-- Separated orbits give pairwise coprimality at arbitrary distinct integer times. -/
theorem HasSeparatedOrbits.pairwise_twistedSeq {q : Rˣ} {X : Fin d → Matrix n n R}
    (h : HasSeparatedOrbits q X) (L : (Matrix n n R)ˣ) :
    Pairwise fun k l ↦ IsCoprime (twistedSeq q L X k).charpoly (twistedSeq q L X l).charpoly := by
  intro k l hkl
  obtain ⟨⟨a, i⟩, rfl⟩ := (Int.divModEquiv d).symm.surjective k
  obtain ⟨⟨b, j⟩, rfl⟩ := (Int.divModEquiv d).symm.surjective l
  simp only [Int.divModEquiv_symm_apply, add_comm (_ * _ : ℤ), twistedSeq_add_mul,
    twistedSeq_coe_fin, charpoly_twistMatrix]
  exact h (i := (i, a)) (j := (j, b)) fun he ↦ hkl (by cases he; rfl)

/-- Separated orbits give pairwise coprimality in every finite window, including windows
longer than a period. -/
theorem HasSeparatedOrbits.pairwise_twistedWindow {q : Rˣ} {X : Fin d → Matrix n n R}
    (h : HasSeparatedOrbits q X) (L : (Matrix n n R)ˣ) (a : ℤ) (m : ℕ) :
    Pairwise fun k l ↦ IsCoprime (twistedWindow q L X a m k).charpoly
      (twistedWindow q L X a m l).charpoly := by
  intro k l hkl
  rw [twistedWindow_apply, twistedWindow_apply]
  exact h.pairwise_twistedSeq L (by omega)

/-- On the forward domain, the step equation and shifted spectra determine the output if its
window has pairwise coprime characteristic polynomials. -/
theorem schlesingerStep_unique_of_pairwise {q : Kˣ} {L : (Matrix n n K)ˣ} {i : Fin d}
    {X Y : Fin d → Matrix n n K} (hsep : Pairwise fun k l ↦
      IsCoprime (twistedWindow q L Y ((i : ℤ) + 1 - d) d k).charpoly
        (twistedWindow q L Y ((i : ℤ) + 1 - d) d l).charpoly)
    (hcan : CanSchlesingerStep q L i X)
    (heq : charmatrixProd
        (fun r : Fin (d - i.val) ↦ ((q⁻¹ : Kˣ) : K) • X ⟨i.val + r.val, by omega⟩) *
      (L : Matrix n n K).map C * charmatrixProd (fun r : Fin i.val ↦ X ⟨r.val, by omega⟩) =
      charmatrixProd (fun r : Fin (d - (i.val + 1)) ↦
        ((q⁻¹ : Kˣ) : K) • Y ⟨i.val + 1 + r.val, by omega⟩) *
      (L : Matrix n n K).map C * charmatrixProd (fun r : Fin (i.val + 1) ↦ Y ⟨r.val, by omega⟩))
    (hchar : ∀ j, (Y j).charpoly = (if j = i then ((q⁻¹ : Kˣ) : K) • X j else X j).charpoly) :
    Y = schlesingerStep q L i X := by
  have hprod : twistedProd q L Y ((i : ℤ) + 1 - d) d =
      twistedProd q L (schlesingerStep q L i X) ((i : ℤ) + 1 - d) d := by
    have hL : (L : Matrix n n K).map C * twistedProd q L Y ((i : ℤ) + 1 - d) d =
        (L : Matrix n n K).map C * twistedProd q L (schlesingerStep q L i X) ((i : ℤ) + 1 - d) d :=
      by
        have h1 := map_C_mul_twistedProd_sub_nat q L Y (i.val + 1) i.isLt
        have h2 := map_C_mul_twistedProd_sub_nat q L (schlesingerStep q L i X) (i.val + 1) i.isLt
        simp only [Nat.cast_add, Nat.cast_one] at h1 h2
        rw [h1, ← heq, charmatrixProd_mul_map_C_mul_charmatrixProd_schlesingerStep q L i hcan, ← h2]
    exact (L.isUnit.map C.mapMatrix).mul_left_cancel hL
  exact eq_of_twistedProd_eq hprod (fun j ↦
    (hchar j).trans (charpoly_schlesingerStep q L i hcan j).symm) hsep

/-- For an admissible input with separated orbits, the step equation and shifted spectra determine
the output. -/
theorem schlesingerStep_unique {q : Kˣ} {L : (Matrix n n K)ˣ} {i : Fin d}
    {X Y : Fin d → Matrix n n K} (hsep : HasSeparatedOrbits q X)
    (hcan : CanSchlesingerStep q L i X)
    (heq : charmatrixProd
        (fun r : Fin (d - i.val) ↦ ((q⁻¹ : Kˣ) : K) • X ⟨i.val + r.val, by omega⟩) *
      (L : Matrix n n K).map C * charmatrixProd (fun r : Fin i.val ↦ X ⟨r.val, by omega⟩) =
      charmatrixProd (fun r : Fin (d - (i.val + 1)) ↦
        ((q⁻¹ : Kˣ) : K) • Y ⟨i.val + 1 + r.val, by omega⟩) *
      (L : Matrix n n K).map C * charmatrixProd (fun r : Fin (i.val + 1) ↦ Y ⟨r.val, by omega⟩))
    (hchar : ∀ j, (Y j).charpoly = (if j = i then ((q⁻¹ : Kˣ) : K) • X j else X j).charpoly) :
    Y = schlesingerStep q L i X := by
  have hy : HasSeparatedOrbits q Y := hasSeparatedOrbits_of_shift hsep i (-1)
    (by simpa only [zpow_neg_one] using hchar)
  exact schlesingerStep_unique_of_pairwise (hy.pairwise_twistedWindow L _ _) hcan heq hchar

/-- On the backward domain the inverse step is determined by its equation and shifted
spectra when the candidate output window has pairwise coprime characteristic polynomials. -/
theorem schlesingerStepInv_unique_of_pairwise {q : Kˣ} {L : (Matrix n n K)ˣ} {i : Fin d}
    {X Y : Fin d → Matrix n n K} (hsep : Pairwise fun k l ↦
      IsCoprime (twistedWindow q L Y ((i : ℤ) - d) d k).charpoly
        (twistedWindow q L Y ((i : ℤ) - d) d l).charpoly)
    (hcan : CanSchlesingerStepInv q L i X)
    (heq : charmatrixProd (fun r : Fin (d - (i.val + 1)) ↦
        ((q⁻¹ : Kˣ) : K) • X ⟨i.val + 1 + r.val, by omega⟩) *
      (L : Matrix n n K).map C * charmatrixProd (fun r : Fin (i.val + 1) ↦ X ⟨r.val, by omega⟩) =
      charmatrixProd (fun r : Fin (d - i.val) ↦
        ((q⁻¹ : Kˣ) : K) • Y ⟨i.val + r.val, by omega⟩) *
      (L : Matrix n n K).map C * charmatrixProd (fun r : Fin i.val ↦ Y ⟨r.val, by omega⟩))
    (hchar : ∀ j, (Y j).charpoly = (if j = i then (q : K) • X j else X j).charpoly) :
    Y = schlesingerStepInv q L i X := by
  refine eq_of_twistedProd_eq ?_ (fun j ↦
    (hchar j).trans (charpoly_schlesingerStepInv q L i hcan j).symm) hsep
  apply (L.isUnit.map C.mapMatrix).mul_left_cancel
  rw [RingHom.mapMatrix_apply, map_C_mul_twistedProd_sub_nat q L Y i.val i.isLt.le, ← heq,
    charmatrixProd_mul_map_C_mul_charmatrixProd_schlesingerStepInv q L i hcan,
    map_C_mul_twistedProd_sub_nat q L _ i.val i.isLt.le]

/-- For an input in the backward domain with separated orbits, the step equation and shifted
spectra determine the output. -/
theorem schlesingerStepInv_unique {q : Kˣ} {L : (Matrix n n K)ˣ} {i : Fin d}
    {X Y : Fin d → Matrix n n K} (hsep : HasSeparatedOrbits q X)
    (hcan : CanSchlesingerStepInv q L i X)
    (heq : charmatrixProd (fun r : Fin (d - (i.val + 1)) ↦
        ((q⁻¹ : Kˣ) : K) • X ⟨i.val + 1 + r.val, by omega⟩) *
      (L : Matrix n n K).map C * charmatrixProd (fun r : Fin (i.val + 1) ↦ X ⟨r.val, by omega⟩) =
      charmatrixProd (fun r : Fin (d - i.val) ↦
        ((q⁻¹ : Kˣ) : K) • Y ⟨i.val + r.val, by omega⟩) *
      (L : Matrix n n K).map C * charmatrixProd (fun r : Fin i.val ↦ Y ⟨r.val, by omega⟩))
    (hchar : ∀ j, (Y j).charpoly = (if j = i then (q : K) • X j else X j).charpoly) :
    Y = schlesingerStepInv q L i X := by
  have hy : HasSeparatedOrbits q Y := hasSeparatedOrbits_of_shift hsep i 1
    (by simpa only [zpow_one] using hchar)
  exact schlesingerStepInv_unique_of_pairwise (hy.pairwise_twistedWindow L _ _) hcan heq hchar

/-- Sequential application of `T_0, T_1, ..., T_{k - 1}`. -/
noncomputable def schlesingerStepPrefix (q : Kˣ) (L : (Matrix n n K)ˣ)
    (X : Fin d → Matrix n n K) : (k : ℕ) → k ≤ d → Fin d → Matrix n n K
  | 0, _ => X
  | k + 1, hk =>
    schlesingerStep q L ⟨k, hk⟩ (schlesingerStepPrefix q L X k (Nat.le_of_succ_le hk))

@[simp] theorem schlesingerStepPrefix_zero (q : Kˣ) (L : (Matrix n n K)ˣ)
    (X : Fin d → Matrix n n K) (h : 0 ≤ d) : q.schlesingerStepPrefix L X 0 h = X := (rfl)

@[simp] theorem schlesingerStepPrefix_succ (q : Kˣ) (L : (Matrix n n K)ˣ)
    (X : Fin d → Matrix n n K) (k : ℕ) (h : k + 1 ≤ d) :
    q.schlesingerStepPrefix L X (k + 1) h =
      q.schlesingerStep L ⟨k, h⟩ (q.schlesingerStepPrefix L X k (Nat.le_of_succ_le h)) := (rfl)

/-- After an admissible prefix of length `k`, the characteristic polynomial in each slot below
`k` is scaled by `q⁻¹` on the matrix argument. The remaining slots retain their polynomials. -/
theorem charpoly_schlesingerStepPrefix {q : Kˣ} {L : (Matrix n n K)ˣ}
    {X : Fin d → Matrix n n K} (k : ℕ) (hk : k ≤ d)
    (hcan : ∀ (l : ℕ) (hl : l < k),
      CanSchlesingerStep q L ⟨l, hl.trans_le hk⟩
        (schlesingerStepPrefix q L X l (Nat.le_of_lt (hl.trans_le hk)))) (j : Fin d) :
    (schlesingerStepPrefix q L X k hk j).charpoly =
      (if j.val < k then ((q⁻¹ : Kˣ) : K) • X j else X j).charpoly := by
  induction k generalizing j with
  | zero => simp [schlesingerStepPrefix]
  | succ k ih =>
    have hch (j : Fin d) := ih (Nat.le_of_succ_le hk)
      (fun l hl ↦ hcan l (Nat.lt_succ_of_lt hl)) j
    rw [schlesingerStepPrefix_succ, charpoly_schlesingerStep q L ⟨k, hk⟩
      (hcan k (Nat.lt_succ_self k)) j]
    by_cases hjk : j.val = k
    · have hjeq : j = ⟨k, hk⟩ := Fin.ext hjk
      subst hjeq
      simp only [↓reduceIte, charpoly_smul_congr (hch ⟨k, hk⟩), Nat.lt_irrefl, Nat.lt_succ_self]
    · rw [ite_eq_right (fun h ↦ hjk (congrArg Fin.val h)), hch j]
      by_cases hlt : j.val < k
      · rw [ite_eq_left hlt, ite_eq_left (Nat.lt_succ_of_lt hlt)]
      · rw [ite_eq_right hlt, ite_eq_right (by omega)]

/-- The factor product with `L` between the shifted tail and the prefix is preserved after
any admissible prefix of forward steps. -/
theorem charmatrixProd_mul_map_C_mul_charmatrixProd_schlesingerStepPrefix
    {q : Kˣ} {L : (Matrix n n K)ˣ} {X : Fin d → Matrix n n K} (k : ℕ) (hk : k ≤ d)
    (hcan : ∀ (l : ℕ) (hl : l < k),
      CanSchlesingerStep q L ⟨l, hl.trans_le hk⟩
        (schlesingerStepPrefix q L X l (Nat.le_of_lt (hl.trans_le hk)))) :
    charmatrixProd (fun r : Fin d ↦ ((q⁻¹ : Kˣ) : K) • X r) * (L : Matrix n n K).map C =
      charmatrixProd (fun r : Fin (d - k) ↦
          ((q⁻¹ : Kˣ) : K) • schlesingerStepPrefix q L X k hk ⟨k + r.val, by omega⟩) *
        (L : Matrix n n K).map C *
        charmatrixProd (fun r : Fin k ↦ schlesingerStepPrefix q L X k hk ⟨r.val, by omega⟩) := by
  induction k with
  | zero => simp [schlesingerStepPrefix]
  | succ k ih =>
    rw [schlesingerStepPrefix_succ]
    exact (ih (Nat.le_of_succ_le hk) (fun l hl ↦ hcan l (Nat.lt_succ_of_lt hl))).trans
      (charmatrixProd_mul_map_C_mul_charmatrixProd_schlesingerStep q L ⟨k, hk⟩
        (hcan k (Nat.lt_succ_self k)))

/-- If each successive step is admissible and the input characteristic polynomials are pairwise
coprime, applying `T_0, ..., T_{d - 1}` twists every input slot by `q⁻¹` and `L⁻¹`. -/
theorem schlesingerStepPrefix_self_eq_twistMatrix_of_pairwise {q : Kˣ} {L : (Matrix n n K)ˣ}
    {X : Fin d → Matrix n n K} (hsep : Pairwise fun j k ↦ IsCoprime (X j).charpoly (X k).charpoly)
    (hcan : ∀ (k : ℕ) (hk : k < d),
      CanSchlesingerStep q L ⟨k, hk⟩ (schlesingerStepPrefix q L X k (Nat.le_of_lt hk))) :
    schlesingerStepPrefix q L X d le_rfl = fun j ↦ twistMatrix q⁻¹ L⁻¹ (X j) := by
  have hch := charpoly_schlesingerStepPrefix d le_rfl hcan
  have hprod := charmatrixProd_mul_map_C_mul_charmatrixProd_schlesingerStepPrefix d le_rfl hcan
  rw [charmatrixProd_eq_one_of_eq_zero (Nat.sub_self d), one_mul] at hprod
  have hcprod : charmatrixProd (schlesingerStepPrefix q L X d le_rfl) =
      charmatrixProd (fun j ↦ twistMatrix q⁻¹ L⁻¹ (X j)) := by
    have hL : (L : Matrix n n K).map C * charmatrixProd (fun j ↦ twistMatrix q⁻¹ L⁻¹ (X j)) =
        (L : Matrix n n K).map C * charmatrixProd (schlesingerStepPrefix q L X d le_rfl) := by
      rw [map_C_mul_charmatrixProd_twistMatrix]; exact hprod
    exact (L.isUnit.map C.mapMatrix).mul_left_cancel hL.symm
  refine eq_of_charmatrixProd_eq hcprod (fun j ↦ by simpa [j.isLt] using hch j) (fun j₁ j₂ hj ↦ ?_)
  dsimp only
  rw [hch j₁, hch j₂]; simp only [j₁.isLt, j₂.isLt, ↓reduceIte]
  rw [charpoly_smul_eq_scaleRoots, charpoly_smul_eq_scaleRoots]
  exact isCoprime_scaleRoots _ _ _ (q⁻¹).isUnit (hsep hj)

/-- For an input with separated orbits, applying `T_0, ..., T_{d - 1}` twists every slot by `q⁻¹`
and `L⁻¹`, provided each step is admissible at its input. -/
theorem schlesingerStepPrefix_self_eq_twistMatrix {q : Kˣ} {L : (Matrix n n K)ˣ}
    {X : Fin d → Matrix n n K} (hsep : HasSeparatedOrbits q X)
    (hcan : ∀ (k : ℕ) (hk : k < d),
      CanSchlesingerStep q L ⟨k, hk⟩ (schlesingerStepPrefix q L X k (Nat.le_of_lt hk))) :
    schlesingerStepPrefix q L X d le_rfl = fun j ↦ twistMatrix q⁻¹ L⁻¹ (X j) := by
  refine schlesingerStepPrefix_self_eq_twistMatrix_of_pairwise ?_ hcan
  intro j₁ j₂ hj
  simpa using hsep (show (j₁, (0 : ℤ)) ≠ (j₂, (0 : ℤ)) by simp [hj])


end OrbitsAndCommutation

end Units
