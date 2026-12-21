/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.TwistedPeriodic
public import TauCeti.LinearAlgebra.Matrix.LinearFactor.Reorder
import TauCeti.LinearAlgebra.Matrix.Charpoly.Smul
import TauCeti.Logic.Equiv.Fin.Rotate

/-!
# Twisted sequences and elementary discrete Schlesinger steps

Given `q : Rˣ`, `L : (Matrix n n R)ˣ`, and `X : Fin d → Matrix n n R`, the twisted sequence
`Units.twistedSeq q L X : ℤ → Matrix n n R` extends `X` by `Q_{t + d} = q L Q_t L⁻¹`
(`Units.twistMatrix`). The degree-`m` component `Units.twistPoly` of the graded twist on monic
matrix polynomials sends `charmatrixProd` of a window to `charmatrixProd` of the shifted window.
Degrees add under multiplication.

Applying `List.wordFactorSwap` along `Nat.shiftWord d = List.finRange (d - 1)` (or its reverse)
defines the elementary discrete Schlesinger steps `Units.schlesingerStep` and
`Units.schlesingerStepInv` with polynomial rational-map presentations
`Units.schlesingerStepPresentation` and `Units.schlesingerStepInvPresentation`. We prove the
step equation, characteristic polynomial shift, uniqueness, and invertibility. Diagonal tuples
satisfying the separation hypothesis belong to the forward domain for `L = 1`. We also prove the
simultaneous shift identity `T_{d - 1} ∘ ⋯ ∘ T_0 = twistMatrix q⁻¹ L⁻¹`.

## References

* A. Borodin, *Isomonodromy transformations of linear systems of difference equations*, Ann. of
  Math. **160** (2004), Introduction (7q), §4(a)–(c), Proposition 4.8.
-/

public section

open Polynomial Matrix TauCeti TauCeti.BraidGroup

namespace Units

section Twist
variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- The matrix twist `M ↦ q • (L * M * L⁻¹)` defining quasi-periodicity of the twisted sequence. -/
def twistMatrix (q : Rˣ) (L : (Matrix n n R)ˣ) (M : Matrix n n R) : Matrix n n R :=
  (q : R) • ((L : Matrix n n R) * M * (↑L⁻¹ : Matrix n n R))

theorem twistMatrix_def (q : Rˣ) (L : (Matrix n n R)ˣ) (M : Matrix n n R) :
    q.twistMatrix L M = (q : R) • ((L : Matrix n n R) * M * (↑L⁻¹ : Matrix n n R)) := (rfl)

@[simp] theorem _root_.Matrix.twistMatrix_one (M : Matrix n n R) : Units.twistMatrix 1 1 M = M := by
  simp [Units.twistMatrix]

@[simp] theorem twistMatrix_twistMatrix (q₁ q₂ : Rˣ) (L₁ L₂ : (Matrix n n R)ˣ) (M : Matrix n n R) :
    twistMatrix q₁ L₁ (twistMatrix q₂ L₂ M) = twistMatrix (q₁ * q₂) (L₁ * L₂) M := by
  simp [twistMatrix, smul_smul, mul_assoc]

@[simp] theorem charpoly_twistMatrix (q : Rˣ) (L : (Matrix n n R)ˣ) (M : Matrix n n R) :
    (twistMatrix q L M).charpoly = ((q : R) • M).charpoly := by
  rw [twistMatrix, show (q : R) • ((L : Matrix n n R) * M * (↑L⁻¹ : Matrix n n R)) =
    (L : Matrix n n R) * ((q : R) • M) * (↑L⁻¹ : Matrix n n R) by simp,
    Matrix.coe_units_inv, Matrix.charpoly_units_conj]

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

/-- The twist preserves multiplication when the grades are added. -/
theorem twistPoly_mul (q : Rˣ) (L : (Matrix n n R)ˣ) (m k : ℕ) (P Q : Matrix n n R[X]) :
    q.twistPoly L (m + k) (P * Q) = q.twistPoly L m P * q.twistPoly L k Q := by
  simp only [twistPoly_def, smul_mul_smul_comm, pow_add, Matrix.map_mul]
  congr 1
  simp only [mul_assoc]
  rw [← mul_assoc ((↑L⁻¹ : Matrix n n R).map C), Matrix.coe_units_inv,
    Matrix.GeneralLinearGroup.coe_map_inv_mul_map, one_mul]

@[simp] theorem twistPoly_one (m : ℕ) (P : Matrix n n R[X]) : Units.twistPoly 1 1 m P = P := by
  simp [twistPoly_def]

/-- Twists compose by multiplication of their unit parameters. -/
@[simp] theorem twistPoly_twistPoly (q₁ q₂ : Rˣ) (L₁ L₂ : (Matrix n n R)ˣ) (m : ℕ)
    (P : Matrix n n R[X]) :
    q₁.twistPoly L₁ m (q₂.twistPoly L₂ m P) = (q₁ * q₂).twistPoly (L₁ * L₂) m P := by
  let φ (q : Rˣ) := Polynomial.compRingHom (C ((q⁻¹ : Rˣ) : R) * (Polynomial.X : R[X]))
  have hC (A : Matrix n n R) : (A.map C).map (φ q₁) = A.map C := by
    ext i j
    simp [φ]
  have hsmul (c : R) (p : R[X]) : φ q₁ (c • p) = c • φ q₁ p := by
    rw [Polynomial.smul_eq_C_mul, map_mul, Polynomial.smul_eq_C_mul]
    simp [φ]
  have hcomp : (P.map (φ q₂)).map (φ q₁) = P.map (φ (q₁ * q₂)) := by
    ext i j
    simp only [Matrix.map_apply, φ, Polynomial.coe_compRingHom_apply, Polynomial.comp_assoc,
      Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp, ← mul_assoc, ← C_mul,
      _root_.mul_inv_rev, Units.val_mul]
  change ((q₁ : R) ^ m) • ((L₁ : Matrix n n R).map C *
    (((q₂ : R) ^ m) • ((L₂ : Matrix n n R).map C * P.map (φ q₂) *
      (↑L₂⁻¹ : Matrix n n R).map C)).map (φ q₁) * (↑L₁⁻¹ : Matrix n n R).map C) = _
  rw [Matrix.map_smul _ _ (hsmul _), Matrix.map_mul, Matrix.map_mul, hC, hC, hcomp,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← mul_pow]
  simp only [twistPoly_def, φ, _root_.mul_inv_rev, Units.val_mul, Matrix.map_mul, mul_assoc]

/-- Inverting both unit parameters cancels the twist. -/
theorem twistPoly_inv_twistPoly (q : Rˣ) (L : (Matrix n n R)ˣ) (m : ℕ)
    (P : Matrix n n R[X]) : q⁻¹.twistPoly L⁻¹ m (q.twistPoly L m P) = P := by
  simp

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

theorem map_C_mul_charmatrixProd_twistMatrix {d : ℕ} (q : Rˣ) (L : (Matrix n n R)ˣ)
    (X : Fin d → Matrix n n R) :
    (L : Matrix n n R).map C * charmatrixProd (fun i ↦ twistMatrix q⁻¹ L⁻¹ (X i)) =
      charmatrixProd (fun i ↦ ((q⁻¹ : Rˣ) : R) • X i) * (L : Matrix n n R).map C := by
  have hc := charmatrixProd_units_conj L⁻¹ (fun i ↦ ((q⁻¹ : Rˣ) : R) • X i)
  simp only [inv_inv, Matrix.mul_smul, Matrix.smul_mul] at hc
  simp only [twistMatrix, inv_inv]
  rw [hc, ← mul_assoc, ← mul_assoc, Matrix.coe_units_inv,
    Matrix.GeneralLinearGroup.coe_map_mul_map_inv, one_mul]

/-- The matrix twist as an additive equivalence, with inverse obtained by inverting both units. -/
def twistMatrixAddEquiv (q : Rˣ) (L : (Matrix n n R)ˣ) : AddAut (Matrix n n R) where
  toFun := q.twistMatrix L
  invFun := q⁻¹.twistMatrix L⁻¹
  left_inv M := by simp
  right_inv M := by simp
  map_add' A B := by simp [twistMatrix, mul_add, add_mul, smul_add]

@[simp] theorem twistMatrixAddEquiv_apply (q : Rˣ) (L : (Matrix n n R)ˣ) (M : Matrix n n R) :
    q.twistMatrixAddEquiv L M = q.twistMatrix L M := (rfl)

private def twistMatrixHom : Rˣ × (Matrix n n R)ˣ →* Multiplicative (AddAut (Matrix n n R)) where
  toFun u := Multiplicative.ofAdd (u.1.twistMatrixAddEquiv u.2)
  map_one' := AddEquiv.ext twistMatrix_one
  map_mul' u v := AddEquiv.ext fun M ↦ (twistMatrix_twistMatrix u.1 v.1 u.2 v.2 M).symm

private theorem twistMatrixAddEquiv_zsmul_apply (q : Rˣ) (L : (Matrix n n R)ˣ) (k : ℤ)
    (M : Matrix n n R) :
    (k • q.twistMatrixAddEquiv L : AddAut (Matrix n n R)) M = (q ^ k).twistMatrix (L ^ k) M := by
  exact DFunLike.congr_fun
    (congrArg Multiplicative.toAdd (map_zpow twistMatrixHom (q, L) k).symm) M

end Twist

section TwistedSeq
variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n] {d : ℕ} [NeZero d]

/-- The infinite quasi-periodic sequence `Q : ℤ → Matrix n n R` with `Q_{t + d} = q L Q_t L⁻¹`. -/
def twistedSeq (q : Rˣ) (L : (Matrix n n R)ˣ) (X : Fin d → Matrix n n R) (t : ℤ) :
    Matrix n n R :=
  (((q⁻¹.twistMatrixAddEquiv L⁻¹).twistedPeriodicEquiv d).symm X).val t

theorem twistedSeq_add_mul (q : Rˣ) (L : (Matrix n n R)ˣ) (X : Fin d → Matrix n n R) (t k : ℤ) :
    twistedSeq q L X (t + k * d) = twistMatrix (q ^ k) (L ^ k) (twistedSeq q L X t) := by
  rw [add_comm t, twistedSeq, AddEquiv.apply_mul_add_of_mem_twistedPeriodic
    (((q⁻¹.twistMatrixAddEquiv L⁻¹).twistedPeriodicEquiv d).symm X).property,
    twistMatrixAddEquiv_zsmul_apply, zpow_neg, zpow_neg, inv_zpow, inv_zpow, inv_inv, inv_inv]
  rfl

@[simp] theorem twistedSeq_coe_fin (q : Rˣ) (L : (Matrix n n R)ˣ) (X : Fin d → Matrix n n R)
    (i : Fin d) : twistedSeq q L X i = X i :=
  AddEquiv.twistedPeriodicEquiv_symm_apply_coe X i

theorem twistedSeq_sub_nat (q : Rˣ) (L : (Matrix n n R)ˣ) (X : Fin d → Matrix n n R) (t : ℤ) :
    twistedSeq q L X (t - d) = twistMatrix q⁻¹ L⁻¹ (twistedSeq q L X t) := by
  have h := twistedSeq_add_mul q L X t (-1)
  rw [show t + (-1 : ℤ) * d = t - d by ring, zpow_neg_one, zpow_neg_one] at h; exact h

theorem twistedSeq_add_nat (q : Rˣ) (L : (Matrix n n R)ˣ) (X : Fin d → Matrix n n R) (t : ℤ) :
    twistedSeq q L X (t + d) = twistMatrix q L (twistedSeq q L X t) := by
  simpa using twistedSeq_add_mul q L X t 1

/-- A length-`m` contiguous window of `twistedSeq`. -/
def twistedWindow (q : Rˣ) (L : (Matrix n n R)ˣ) (X : Fin d → Matrix n n R) (a : ℤ) (m : ℕ) :
    Fin m → Matrix n n R := fun r ↦ twistedSeq q L X (a + r)

theorem twistedWindow_apply (q : Rˣ) (L : (Matrix n n R)ˣ) (X : Fin d → Matrix n n R)
    (a : ℤ) (m : ℕ) (j : Fin m) : q.twistedWindow L X a m j = q.twistedSeq L X (a + j) := (rfl)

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

theorem twistedProd_add (q : Rˣ) (L : (Matrix n n R)ˣ) (X : Fin d → Matrix n n R)
    (a : ℤ) (m₁ m₂ : ℕ) :
    twistedProd q L X a (m₁ + m₂) = twistedProd q L X a m₁ * twistedProd q L X (a + m₁) m₂ := by
  rw [twistedProd, twistedProd, twistedProd, ← charmatrixProd_append]; congr 1; funext r
  refine Fin.addCases (fun _ ↦ by simp [Fin.append_left, twistedWindow])
    (fun _ ↦ by simp [Fin.append_right, twistedWindow, add_assoc]) r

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
      twistedSeq_sub_nat, twistedSeq_coe_fin q L X ⟨k + r.val, by omega⟩]
  have hr : twistedProd q L X 0 k = charmatrixProd (fun r : Fin k ↦ X ⟨r.val, by omega⟩) := by
    unfold twistedProd; congr 1; funext r; simp only [twistedWindow, zero_add]
    exact twistedSeq_coe_fin q L X ⟨r.val, by omega⟩
  rw [hl, hr, map_C_mul_charmatrixProd_twistMatrix]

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

omit [NeZero d] in
@[simp] theorem dom_twistedReindexPresentation {K : Type*} [Field K] (q : Kˣ)
    (L : (Matrix n n K)ˣ) (p : Fin d → ℤ) (e : Fin d → Fin d) :
    (twistedReindexPresentation q L p e).dom = Set.univ := by
  ext x; simp [RationalMapPresentation.mem_dom_iff, twistedReindexPresentation]

omit [NeZero d] in
theorem eval_twistedReindexPresentation {K : Type*} [Field K] (q : Kˣ)
    (L : (Matrix n n K)ˣ) (p : Fin d → ℤ) (e : Fin d → Fin d) (X : Fin d → Matrix n n K) :
    (twistedReindexPresentation q L p e).eval (matrixTupleCoords (Fin d) n n K X) =
      matrixTupleCoords (Fin d) n n K (fun k ↦ twistMatrix (q ^ p k) (L ^ p k) (X (e k))) := by
  ext ⟨k, a, b⟩
  let φ : K →+* MvPolynomial (Fin d × n × n) K := MvPolynomial.C
  simp only [RationalMapPresentation.eval_apply, twistedReindexPresentation, map_one, div_one,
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

end TwistedSeq

section WindowReindex
variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n] {d : ℕ} [NeZero d]

/-- Number of twists at slot `k` in the window starting at `a`. -/
def _root_.Int.winPow (a : ℤ) (k : Fin d) : ℤ := (Int.divModEquiv d (a + k)).1

/-- Slot in the original tuple read at position `k` of the translated window. -/
def _root_.Int.winIdx (a : ℤ) (k : Fin d) : Fin d := (Int.divModEquiv d (a + k)).2

/-- Twist exponent for recovery from a window starting at any integer `a`. -/
def _root_.Int.unwinPow (a : ℤ) (k : Fin d) : ℤ := Int.winPow (-a) k

/-- Index for recovery from a window starting at any integer `a`. -/
def _root_.Int.unwinIdx (a : ℤ) (k : Fin d) : Fin d := Int.winIdx (-a) k

open Int (winPow winIdx unwinPow unwinIdx)

theorem _root_.Int.winPow_mul_add_winIdx (a : ℤ) (k : Fin d) :
    winPow a k * d + (winIdx a k).val = a + k.val := by
  simpa only [Int.divModEquiv_symm_apply, winPow, winIdx] using
    (Int.divModEquiv d).symm_apply_apply (a + k.val)

theorem twistedWindow_eq_reindex (q : Rˣ) (L : (Matrix n n R)ˣ)
    (a : ℤ) (X : Fin d → Matrix n n R) :
    twistedWindow q L X a d =
      fun k ↦ twistMatrix (q ^ winPow a k) (L ^ winPow a k) (X (winIdx a k)) := by
  funext k
  simp only [twistedWindow]
  rw [← Int.winPow_mul_add_winIdx a k, add_comm, twistedSeq_add_mul,
    twistedSeq_coe_fin]

/-- Twisted windows compose by addition of arbitrary integer offsets. -/
theorem twistedWindow_twistedWindow (q : Rˣ) (L : (Matrix n n R)ˣ)
    (X : Fin d → Matrix n n R) (a b : ℤ) :
    twistedWindow q L (twistedWindow q L X a d) b d = twistedWindow q L X (a + b) d := by
  rw [twistedWindow_eq_reindex q L b]
  funext k
  simp only [twistedWindow, ← twistedSeq_add_mul]
  rw [add_assoc, add_comm ((winIdx b k).val : ℤ), Int.winPow_mul_add_winIdx, add_assoc]

/-- Recover the original tuple by taking the window with the opposite offset. -/
def untwistWindow (q : Rˣ) (L : (Matrix n n R)ˣ) (a : ℤ) (U : Fin d → Matrix n n R) :=
  twistedWindow q L U (-a) d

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

theorem eq_of_twistedWindow_eq (q : Rˣ) (L : (Matrix n n R)ˣ)
    {a : ℤ} {X Y : Fin d → Matrix n n R}
    (h : twistedWindow q L X a d = twistedWindow q L Y a d) : X = Y := by
  simpa only [untwistWindow_twistedWindow] using congrArg (untwistWindow q L a) h

end WindowReindex

open Int (winPow winIdx unwinPow unwinIdx)

section SchlesingerStep
variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n] {d : ℕ} [NeZero d]

private noncomputable def windowStepPresentation {R : Type*} [CommRing R]
    (q : Rˣ) (L : (Matrix n n R)ˣ) (a b : ℤ)
    (ω : List (Fin (d - 1))) : RationalMapPresentation (Fin d × n × n) (Fin d × n × n) R :=
  (twistedReindexPresentation q L (unwinPow b) (unwinIdx b)).comp
    ((wordFactorSwapPresentation d n R ω).comp
      (twistedReindexPresentation q L (winPow a) (winIdx a)))

private lemma mem_dom_windowStepPresentation_iff (q : Kˣ) (L : (Matrix n n K)ˣ)
    (a b : ℤ) (ω : List (Fin (d - 1))) (X : Fin d → Matrix n n K) :
    matrixTupleCoords (Fin d) n n K X ∈ (windowStepPresentation q L a b ω).dom ↔
      List.CanWordFactorSwap ω (twistedWindow q L X a d) := by
  simp only [windowStepPresentation, RationalMapPresentation.mem_dom_comp_iff,
    dom_twistedReindexPresentation, Set.mem_univ, true_and, and_true,
    eval_twistedReindexPresentation, ← twistedWindow_eq_reindex,
    List.mem_dom_wordFactorSwapPresentation_iff]

private lemma eval_windowStepPresentation (q : Kˣ) (L : (Matrix n n K)ˣ)
    {a : ℤ} (b : ℤ) (ω : List (Fin (d - 1))) {X : Fin d → Matrix n n K}
    (h : List.CanWordFactorSwap ω (twistedWindow q L X a d)) :
    (windowStepPresentation q L a b ω).eval (matrixTupleCoords (Fin d) n n K X) =
      matrixTupleCoords (Fin d) n n K (untwistWindow q L b
        (List.wordFactorSwap ω (twistedWindow q L X a d))) := by
  have hm : matrixTupleCoords (Fin d) n n K X ∈
      ((wordFactorSwapPresentation d n K ω).comp
        (twistedReindexPresentation q L (winPow a) (winIdx a))).dom := by
    simp only [RationalMapPresentation.mem_dom_comp_iff, dom_twistedReindexPresentation,
      Set.mem_univ, true_and, eval_twistedReindexPresentation, ← twistedWindow_eq_reindex,
      List.mem_dom_wordFactorSwapPresentation_iff]; exact h
  rw [windowStepPresentation, RationalMapPresentation.eval_comp _ _ hm,
    RationalMapPresentation.eval_comp _ _ (by simp), eval_twistedReindexPresentation,
    ← twistedWindow_eq_reindex, List.eval_wordFactorSwapPresentation _ h,
    eval_twistedReindexPresentation]
  simp only [untwistWindow, twistedWindow_eq_reindex q L (-b), unwinPow, unwinIdx]

/-- Domain condition for the forward Schlesinger step `T_i`. -/
def CanSchlesingerStep (q : Kˣ) (L : (Matrix n n K)ˣ) (i : Fin d)
    (X : Fin d → Matrix n n K) : Prop :=
  List.CanWordFactorSwap (Nat.shiftWord d) (twistedWindow q L X ((i : ℤ) - d) d)

theorem canSchlesingerStep_iff (q : Kˣ) (L : (Matrix n n K)ˣ) (i : Fin d)
    (X : Fin d → Matrix n n K) :
    q.CanSchlesingerStep L i X ↔
      List.CanWordFactorSwap (Nat.shiftWord d) (q.twistedWindow L X ((i : ℤ) - d) d) := Iff.rfl

/-- The forward discrete Schlesinger step `T_i`. -/
noncomputable def schlesingerStep (q : Kˣ) (L : (Matrix n n K)ˣ) (i : Fin d)
    (X : Fin d → Matrix n n K) : Fin d → Matrix n n K :=
  untwistWindow q L ((i : ℤ) + 1 - d)
    (List.wordFactorSwap (Nat.shiftWord d) (twistedWindow q L X ((i : ℤ) - d) d))

/-- Polynomial presentation of the forward Schlesinger step `T_i`. -/
noncomputable def schlesingerStepPresentation {R : Type*} [CommRing R]
    (q : Rˣ) (L : (Matrix n n R)ˣ) (i : Fin d) :
    RationalMapPresentation (Fin d × n × n) (Fin d × n × n) R :=
  windowStepPresentation q L ((i : ℤ) - d) ((i : ℤ) + 1 - d) (Nat.shiftWord d)

/-- Domain condition for the backward Schlesinger step `T_i⁻¹`. -/
def CanSchlesingerStepInv (q : Kˣ) (L : (Matrix n n K)ˣ) (i : Fin d)
    (X : Fin d → Matrix n n K) : Prop :=
  List.CanWordFactorSwap (Nat.shiftWord d).reverse (twistedWindow q L X ((i : ℤ) + 1 - d) d)

theorem canSchlesingerStepInv_iff (q : Kˣ) (L : (Matrix n n K)ˣ) (i : Fin d)
    (X : Fin d → Matrix n n K) : q.CanSchlesingerStepInv L i X ↔
      List.CanWordFactorSwap (Nat.shiftWord d).reverse
        (q.twistedWindow L X ((i : ℤ) + 1 - d) d) := Iff.rfl

/-- The backward discrete Schlesinger step `T_i⁻¹`. -/
noncomputable def schlesingerStepInv (q : Kˣ) (L : (Matrix n n K)ˣ) (i : Fin d)
    (X : Fin d → Matrix n n K) : Fin d → Matrix n n K :=
  untwistWindow q L ((i : ℤ) - d)
    (List.wordFactorSwap (Nat.shiftWord d).reverse (twistedWindow q L X ((i : ℤ) + 1 - d) d))

/-- Polynomial presentation of the backward Schlesinger step `T_i⁻¹`. -/
noncomputable def schlesingerStepInvPresentation {R : Type*} [CommRing R]
    (q : Rˣ) (L : (Matrix n n R)ˣ) (i : Fin d) :
    RationalMapPresentation (Fin d × n × n) (Fin d × n × n) R :=
  windowStepPresentation q L ((i : ℤ) + 1 - d) ((i : ℤ) - d) (Nat.shiftWord d).reverse

@[simp] theorem mem_dom_schlesingerStepPresentation_iff (q : Kˣ) (L : (Matrix n n K)ˣ)
    (i : Fin d) (X : Fin d → Matrix n n K) :
    matrixTupleCoords (Fin d) n n K X ∈ (schlesingerStepPresentation q L i).dom ↔
      CanSchlesingerStep q L i X :=
  mem_dom_windowStepPresentation_iff q L _ _ _ X

theorem eval_schlesingerStepPresentation (q : Kˣ) (L : (Matrix n n K)ˣ) (i : Fin d)
    {X : Fin d → Matrix n n K} (h : CanSchlesingerStep q L i X) :
    (schlesingerStepPresentation q L i).eval (matrixTupleCoords (Fin d) n n K X) =
      matrixTupleCoords (Fin d) n n K (schlesingerStep q L i X) :=
  eval_windowStepPresentation q L _ _ h

@[simp] theorem mem_dom_schlesingerStepInvPresentation_iff (q : Kˣ) (L : (Matrix n n K)ˣ)
    (i : Fin d) (X : Fin d → Matrix n n K) :
    matrixTupleCoords (Fin d) n n K X ∈ (schlesingerStepInvPresentation q L i).dom ↔
      CanSchlesingerStepInv q L i X :=
  mem_dom_windowStepPresentation_iff q L _ _ _ X

theorem eval_schlesingerStepInvPresentation (q : Kˣ) (L : (Matrix n n K)ˣ) (i : Fin d)
    {X : Fin d → Matrix n n K} (h : CanSchlesingerStepInv q L i X) :
    (schlesingerStepInvPresentation q L i).eval (matrixTupleCoords (Fin d) n n K X) =
      matrixTupleCoords (Fin d) n n K (schlesingerStepInv q L i X) :=
  eval_windowStepPresentation q L _ _ h

theorem twistedWindow_schlesingerStep (q : Kˣ) (L : (Matrix n n K)ˣ) (i : Fin d)
    (X : Fin d → Matrix n n K) :
    twistedWindow q L (schlesingerStep q L i X) ((i : ℤ) + 1 - d) d =
      List.wordFactorSwap (Nat.shiftWord d) (twistedWindow q L X ((i : ℤ) - d) d) :=
  twistedWindow_untwistWindow q L ((i : ℤ) + 1 - d) _

theorem twistedWindow_schlesingerStepInv (q : Kˣ) (L : (Matrix n n K)ˣ) (i : Fin d)
    (X : Fin d → Matrix n n K) :
    twistedWindow q L (schlesingerStepInv q L i X) ((i : ℤ) - d) d =
      List.wordFactorSwap (Nat.shiftWord d).reverse (twistedWindow q L X ((i : ℤ) + 1 - d) d) :=
  twistedWindow_untwistWindow q L ((i : ℤ) - d) _

/-- On `CanSchlesingerStep q L i X`, the twisted product over `[i + 1 - d, i]` equals the
original twisted product over `[i - d, i - 1]`. -/
theorem twistedProd_schlesingerStep (q : Kˣ) (L : (Matrix n n K)ˣ) (i : Fin d)
    {X : Fin d → Matrix n n K} (h : CanSchlesingerStep q L i X) :
    twistedProd q L (schlesingerStep q L i X) ((i : ℤ) + 1 - d) d =
      twistedProd q L X ((i : ℤ) - d) d := by
  rw [twistedProd, twistedWindow_schlesingerStep, List.charmatrixProd_wordFactorSwap h, twistedProd]

/-- The explicit step equation for `T_i` with `L` in the middle. -/
theorem schlesingerStep_eq (q : Kˣ) (L : (Matrix n n K)ˣ) (i : Fin d)
    {X : Fin d → Matrix n n K} (h : CanSchlesingerStep q L i X) :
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
        ((i : ℤ) - d + (permCoxeterSystem d).wordProd (Nat.shiftWord d) k)).charpoly := by
    have hchar := List.charpoly_wordFactorSwap h k
    rwa [← twistedWindow_schlesingerStep q L i X] at hchar
  have hidx (k : Fin d) :
      ((permCoxeterSystem d).wordProd (Nat.shiftWord d) k : ℤ) =
        if k.val + 1 = d then 0 else (k.val : ℤ) + 1 := by
    rw [Nat.shiftWord, permCoxeterSystem_wordProd_finRange, Fin.coe_finRotate_eq_ite]
    split_ifs <;> simp
  by_cases hj : i.val < j.val
  · have h1 := hw ⟨j.val - i.val - 1, by omega⟩
    simp only [hidx, ite_eq_right (by omega : j.val - i.val - 1 + 1 ≠ d)] at h1
    have hl : (i : ℤ) + 1 - d + ((j.val - i.val - 1 : ℕ) : ℤ) = (j.val : ℤ) - d := by omega
    have hr : (i : ℤ) - d + ((j.val - i.val - 1 : ℕ) : ℤ) + 1 = (j.val : ℤ) - d := by omega
    simp only [← add_assoc, hl, hr, twistedSeq_sub_nat, twistedSeq_coe_fin,
      charpoly_twistMatrix] at h1
    rw [ite_eq_right (fun he ↦ by subst he; omega)]
    exact (Matrix.charpoly_units_smul_eq_iff q⁻¹ _ _).mp h1
  · have h1 := hw ⟨j.val + d - i.val - 1, by omega⟩
    by_cases hji : j = i
    · subst hji
      simp only [hidx, ite_eq_left (by omega : j.val + d - j.val - 1 + 1 = d),
        add_zero] at h1
      have hl : (j : ℤ) + 1 - d + ((j.val + d - j.val - 1 : ℕ) : ℤ) = j.val := by omega
      simpa only [hl, twistedSeq_sub_nat, twistedSeq_coe_fin, charpoly_twistMatrix, ite_true]
        using h1
    · simp only [hidx, ite_eq_right (by omega : j.val + d - i.val - 1 + 1 ≠ d)] at h1
      have hl : (i : ℤ) + 1 - d + ((j.val + d - i.val - 1 : ℕ) : ℤ) = j.val := by omega
      have hr : (i : ℤ) - d + ((j.val + d - i.val - 1 : ℕ) : ℤ) + 1 = j.val := by omega
      simpa only [← add_assoc, hl, hr, twistedSeq_coe_fin, ite_eq_right hji] using h1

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

private lemma eq_of_shifted_entries_eq {I J : Type*} {a : I → J → K} {q : Kˣ}
    (h : ∀ i j α β (m : ℤ), ((q ^ m : Kˣ) : K) * a i α = a j β → i = j ∧ m = 0)
    {i₁ i₂ : I} {α β : J} {m₁ m₂ : ℤ}
    (heq : ((q ^ m₁ : Kˣ) : K) * a i₁ α = ((q ^ m₂ : Kˣ) : K) * a i₂ β) :
    i₁ = i₂ ∧ m₁ = m₂ := by
  have hmul : ((q ^ (-m₂) : Kˣ) : K) * (((q ^ m₁ : Kˣ) : K) * a i₁ α) =
      ((q ^ (-m₂) : Kˣ) : K) * (((q ^ m₂ : Kˣ) : K) * a i₂ β) := congrArg _ heq
  rw [← mul_assoc, ← mul_assoc, ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add] at hmul
  simp only [neg_add_cancel, zpow_zero, Units.val_one, one_mul, neg_add_eq_sub] at hmul
  obtain ⟨rfl, hm⟩ := h i₁ i₂ α β (m₁ - m₂) hmul
  exact ⟨rfl, sub_eq_zero.mp hm⟩

/-- A diagonal tuple with disjoint shifted spectra lies in `CanSchlesingerStep q 1 i`. -/
theorem canSchlesingerStep_diagonal_of_pairwise (q : Kˣ) (i : Fin d) {a : Fin d → n → K}
    (h : Pairwise fun k l : Fin d ↦ ∀ α β,
      ((q ^ winPow ((i : ℤ) - d) k : Kˣ) : K) * a (winIdx ((i : ℤ) - d) k) α ≠
      ((q ^ winPow ((i : ℤ) - d) l : Kˣ) : K) * a (winIdx ((i : ℤ) - d) l) β) :
    CanSchlesingerStep q 1 i (fun r ↦ diagonal (a r)) := by
  rw [CanSchlesingerStep, twistedWindow_eq_reindex q 1 ((i : ℤ) - d)]
  have hdiag : (fun k ↦ twistMatrix (q ^ winPow ((i : ℤ) - d) k)
      ((1 : (Matrix n n K)ˣ) ^ winPow ((i : ℤ) - d) k)
      (diagonal (a (winIdx ((i : ℤ) - d) k)))) =
      fun k ↦ diagonal fun α ↦ ((q ^ winPow ((i : ℤ) - d) k : Kˣ) : K) *
        a (winIdx ((i : ℤ) - d) k) α := by
    funext k
    simp [twistMatrix, ← Matrix.diagonal_smul, Pi.smul_def]
  rw [hdiag]; refine List.canWordFactorSwap_diagonal _ fun k₁ k₂ hk α β heq ↦ ?_
  exact h hk α β heq

/-- A diagonal tuple with disjoint shifted spectra lies in `CanSchlesingerStep q 1 i`. -/
theorem canSchlesingerStep_diagonal (q : Kˣ) (i : Fin d) {a : Fin d → n → K}
    (h : ∀ r s α β (m : ℤ), ((q ^ m : Kˣ) : K) * a r α = a s β → r = s ∧ m = 0) :
    CanSchlesingerStep q 1 i (fun r ↦ diagonal (a r)) := by
  refine canSchlesingerStep_diagonal_of_pairwise q i fun k l hkl α β he ↦ hkl ?_
  obtain ⟨hi, hp⟩ := eq_of_shifted_entries_eq h he
  have hk := Int.winPow_mul_add_winIdx ((i : ℤ) - d) k
  rw [hi, hp, Int.winPow_mul_add_winIdx] at hk
  exact Fin.ext (by omega)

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
    rfl
  rw [hsm, hsm]
  refine IsCoprime.prod_left fun α _ ↦ IsCoprime.prod_right fun β _ ↦
    Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun heq ↦ ?_))
  obtain ⟨hi, hm⟩ := eq_of_shifted_entries_eq h heq
  exact hne (Prod.ext hi hm)

variable {K : Type*} [Field K]

omit [NeZero d] in
private lemma hasSeparatedOrbits_of_shift {q : Kˣ} {X Y : Fin d → Matrix n n K}
    (hsep : HasSeparatedOrbits q X) (i : Fin d) (s : ℤ)
    (hch : ∀ j, (Y j).charpoly = (if j = i then ((q ^ s : Kˣ) : K) • X j else X j).charpoly) :
    HasSeparatedOrbits q Y := by
  intro p₁ p₂ hne
  let e (p : Fin d × ℤ) : Fin d × ℤ := (p.1, if p.1 = i then p.2 + s else p.2)
  have hchar (p : Fin d × ℤ) : (((q ^ p.2 : Kˣ) : K) • Y p.1).charpoly =
      (((q ^ (e p).2 : Kˣ) : K) • X (e p).1).charpoly := by
    rw [charpoly_smul_congr (hch p.1)]; dsimp only [e]
    by_cases hp : p.1 = i
    · simp only [hp, ↓reduceIte, smul_smul, ← Units.val_mul, ← zpow_add]
    · simp [hp]
  rw [hchar, hchar]
  have hne' : e p₁ ≠ e p₂ := fun he ↦ by
    dsimp only [e] at he
    obtain ⟨h1, h2⟩ := Prod.mk.inj he
    rw [h1] at h2
    exact hne (Prod.ext h1 (by split_ifs at h2 <;> omega))
  exact hsep hne'

theorem HasSeparatedOrbits.schlesingerStep {q : Kˣ} {L : (Matrix n n K)ˣ} {i : Fin d}
    {X : Fin d → Matrix n n K} (hsep : HasSeparatedOrbits q X)
    (hcan : CanSchlesingerStep q L i X) : HasSeparatedOrbits q (Units.schlesingerStep q L i X) :=
  hasSeparatedOrbits_of_shift hsep i (-1)
    (by simpa [zpow_neg_one] using charpoly_schlesingerStep q L i hcan)

theorem HasSeparatedOrbits.schlesingerStepInv {q : Kˣ} {L : (Matrix n n K)ˣ} {i : Fin d}
    {X : Fin d → Matrix n n K} (hsep : HasSeparatedOrbits q X)
    (hcan : CanSchlesingerStepInv q L i X) :
    HasSeparatedOrbits q (Units.schlesingerStepInv q L i X) :=
  hasSeparatedOrbits_of_shift hsep i 1
    (by simpa [zpow_one] using charpoly_schlesingerStepInv q L i hcan)

/-- Uniqueness of the forward Schlesinger step from its step equation and shifted spectra. -/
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
        rw [h1, ← heq, schlesingerStep_eq q L i hcan, ← h2]
    simpa only [← mul_assoc, Matrix.coe_units_inv,
      Matrix.GeneralLinearGroup.coe_map_inv_mul_map, one_mul] using
      congrArg ((↑L⁻¹ : Matrix n n K).map C * ·) hL
  refine eq_of_twistedWindow_eq q L (a := (i : ℤ) + 1 - d) ?_
  refine eq_of_charmatrixProd_eq hprod (fun k ↦ ?_) hsep
  rw [twistedWindow_eq_reindex q L ((i : ℤ) + 1 - d),
    twistedWindow_eq_reindex q L ((i : ℤ) + 1 - d)]
  simp only [charpoly_twistMatrix]
  exact charpoly_smul_congr ((hchar _).trans (charpoly_schlesingerStep q L i hcan _).symm) _

/-- Uniqueness of the forward Schlesinger step from its step equation and shifted spectra. -/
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
  refine schlesingerStep_unique_of_pairwise ?_ hcan heq hchar
  intro k l hkl
  rw [twistedWindow_eq_reindex q L ((i : ℤ) + 1 - d)]
  simp only [charpoly_twistMatrix]
  let a := (i : ℤ) + 1 - d
  refine hy (i := (winIdx a k, winPow a k)) (j := (winIdx a l, winPow a l)) fun he ↦ hkl ?_
  obtain ⟨hi, hp⟩ := Prod.mk.inj he
  have hk := Int.winPow_mul_add_winIdx a k
  rw [hi, hp, Int.winPow_mul_add_winIdx] at hk
  exact Fin.ext (by omega)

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

/-- Simultaneous shift identity: applying `T_0, ..., T_{d - 1}` transforms `X` into
`fun j ↦ twistMatrix q⁻¹ L⁻¹ (X j)`. -/
theorem schlesingerStepPrefix_self_eq_twistMatrix_of_pairwise {q : Kˣ} {L : (Matrix n n K)ˣ}
    {X : Fin d → Matrix n n K} (hsep : Pairwise fun j k ↦
      IsCoprime (((q⁻¹ : Kˣ) : K) • X j).charpoly (((q⁻¹ : Kˣ) : K) • X k).charpoly)
    (hcan : ∀ (k : ℕ) (hk : k < d),
      CanSchlesingerStep q L ⟨k, hk⟩ (schlesingerStepPrefix q L X k (Nat.le_of_lt hk))) :
    schlesingerStepPrefix q L X d le_rfl = fun j ↦ twistMatrix q⁻¹ L⁻¹ (X j) := by
  have hinv : ∀ (k : ℕ) (hk : k ≤ d),
      (∀ j : Fin d, (schlesingerStepPrefix q L X k hk j).charpoly =
        (if j.val < k then ((q⁻¹ : Kˣ) : K) • X j else X j).charpoly) ∧
      (charmatrixProd (fun r : Fin d ↦ ((q⁻¹ : Kˣ) : K) • X r) * (L : Matrix n n K).map C =
        charmatrixProd (fun r : Fin (d - k) ↦
            ((q⁻¹ : Kˣ) : K) • schlesingerStepPrefix q L X k hk ⟨k + r.val, by omega⟩) *
          (L : Matrix n n K).map C *
          charmatrixProd (fun r : Fin k ↦ schlesingerStepPrefix q L X k hk ⟨r.val, by omega⟩)) := by
    intro k hk; induction k with
    | zero => exact ⟨fun j ↦ by simp [schlesingerStepPrefix], by simp [schlesingerStepPrefix]⟩
    | succ k ih =>
      obtain ⟨hch, hprod⟩ := ih (Nat.le_of_succ_le hk)
      refine ⟨fun j ↦ ?_, hprod.trans (schlesingerStep_eq q L ⟨k, hk⟩ (hcan k hk))⟩
      rw [schlesingerStepPrefix, charpoly_schlesingerStep q L ⟨k, hk⟩ (hcan k hk) j]
      by_cases hjk : j.val = k
      · have hjeq : j = ⟨k, hk⟩ := Fin.ext hjk; subst hjeq
        simp only [↓reduceIte, charpoly_smul_congr (hch ⟨k, hk⟩), Nat.lt_irrefl,
          Nat.lt_succ_self]
      · rw [ite_eq_right (fun h ↦ hjk (congrArg Fin.val h)), hch j]
        by_cases hlt : j.val < k
        · rw [ite_eq_left hlt, ite_eq_left (Nat.lt_succ_of_lt hlt)]
        · rw [ite_eq_right hlt, ite_eq_right (by omega)]
  obtain ⟨hch, hprod⟩ := hinv d le_rfl
  rw [charmatrixProd_eq_one_of_eq_zero (Nat.sub_self d), one_mul] at hprod
  have hcprod : charmatrixProd (schlesingerStepPrefix q L X d le_rfl) =
      charmatrixProd (fun j ↦ twistMatrix q⁻¹ L⁻¹ (X j)) := by
    have hL : (L : Matrix n n K).map C * charmatrixProd (fun j ↦ twistMatrix q⁻¹ L⁻¹ (X j)) =
        (L : Matrix n n K).map C * charmatrixProd (schlesingerStepPrefix q L X d le_rfl) := by
      rw [map_C_mul_charmatrixProd_twistMatrix]; exact hprod
    simpa only [← mul_assoc, Matrix.coe_units_inv,
      Matrix.GeneralLinearGroup.coe_map_inv_mul_map, one_mul] using
      congrArg ((↑L⁻¹ : Matrix n n K).map C * ·) hL.symm
  refine eq_of_charmatrixProd_eq hcprod (fun j ↦ by simpa [j.isLt] using hch j) (fun j₁ j₂ hj ↦ ?_)
  dsimp only
  rw [hch j₁, hch j₂]; simp only [j₁.isLt, j₂.isLt, ↓reduceIte]
  exact hsep hj

/-- Simultaneous shift identity: applying `T_0, ..., T_{d - 1}` transforms `X` into
`fun j ↦ twistMatrix q⁻¹ L⁻¹ (X j)`. -/
theorem schlesingerStepPrefix_self_eq_twistMatrix {q : Kˣ} {L : (Matrix n n K)ˣ}
    {X : Fin d → Matrix n n K} (hsep : HasSeparatedOrbits q X)
    (hcan : ∀ (k : ℕ) (hk : k < d),
      CanSchlesingerStep q L ⟨k, hk⟩ (schlesingerStepPrefix q L X k (Nat.le_of_lt hk))) :
    schlesingerStepPrefix q L X d le_rfl = fun j ↦ twistMatrix q⁻¹ L⁻¹ (X j) := by
  refine schlesingerStepPrefix_self_eq_twistMatrix_of_pairwise ?_ hcan
  intro j₁ j₂ hj
  simpa [zpow_neg_one] using hsep (show (j₁, (-1 : ℤ)) ≠ (j₂, (-1 : ℤ)) by simp [hj])


end OrbitsAndCommutation

end Units
