/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Prod
public import TauCeti.LinearAlgebra.QuadraticForm.Matrix

/-!
# The standard split quadratic form

For `l : ℕ` and a commutative ring `R`, the standard split quadratic form on `Rˡ` is

`q_l(x) = Σ_{2i < l} x_i x_{l-1-i}`,

that is `x₀ x_{2n-1} + ⋯ + x_{n-1} x_n` for `l = 2n` and `x₀ x_{2n} + ⋯ + x_{n-1} x_{n+1} + x_n²`
for `l = 2n + 1`. It is defined over every commutative ring, with no assumption on `2`, and its
coefficients are integers, so base change carries `q_l` over `R` to `q_l` over every `R`-algebra.

## Main declarations

* `TauCeti.QuadraticForm.splitForm`: the split form `q_l`, with `splitForm_apply`.
* `TauCeti.QuadraticForm.baseChangeForm_splitForm`: the form with the coefficients of `q_l` over an
  `R`-algebra `A` is `q_l` over `A`.
* `TauCeti.QuadraticForm.coefficientMatrix_splitForm_map`: the coefficients of `q_l` over `R` map to
  those of `q_l` over `A`, the hypothesis of the base-change results for orthogonal group schemes.
* `TauCeti.QuadraticForm.splitForm_two`: `q₂ = xy`.
* `TauCeti.QuadraticForm.splitForm_two_mul_add_one_apply`,
  `TauCeti.QuadraticForm.splitFormTwoMulAddOneIsometryEquivProdSq`: `q_{2n+1}` is the orthogonal
  sum of `q_{2n}` in the outer coordinates and the square of the middle coordinate.
* `TauCeti.QuadraticForm.polar_splitForm_single`,
  `TauCeti.QuadraticForm.polarBilin_splitForm_single`: the polar form of `q_l` on coordinate
  vectors.
* `TauCeti.QuadraticForm.splitForm_add_two_apply`: `q_{l+2}(x) = x₀ x_{l+1} + q_l(x₁, …, x_l)`.
* `TauCeti.QuadraticForm.map_splitForm`, `TauCeti.QuadraticForm.map_polar_splitForm`: `q_l` and its
  polar form commute with ring homomorphisms.
* `TauCeti.QuadraticForm.mul_rev_eq_one_of_splitForm_diagonal_mulVec`: a diagonal matrix preserving
  `q_l` has mutually inverse entries in mirror-image positions.
-/

public section

open Matrix
open QuadraticForm (baseChangeForm)

namespace TauCeti.QuadraticForm

variable (R : Type*) [CommRing R] (l : ℕ)

/-- The **standard split quadratic form** `q_l(x) = Σ_{2i < l} x_i x_{l-1-i}` on `Rˡ`: the
hyperbolic pairs `x_i x_{l-1-i}` for `2i + 1 < l`, and for odd `l` the middle square. -/
noncomputable def splitForm : _root_.QuadraticForm R (Fin l → R) :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin l ↦ 2 * (i : ℕ) < l), QuadraticMap.proj i i.rev

variable {R l} in
/-- Evaluation of the split form. -/
theorem splitForm_apply (x : Fin l → R) :
    splitForm R l x = ∑ i : Fin l, if 2 * (i : ℕ) < l then x i * x i.rev else 0 := by
  simp only [splitForm, Finset.sum_filter, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp

/-- The form with the coefficients of `q_l` over an `R`-algebra `A` is `q_l` over `A`. -/
@[simp]
theorem baseChangeForm_splitForm (A : Type*) [CommRing A] [Algebra R A] :
    baseChangeForm (splitForm R l) A = splitForm A l := by
  simp only [splitForm, QuadraticForm.baseChangeForm_sum, QuadraticForm.baseChangeForm_proj]

/-- The coefficients of `q_l` over `R` map to those of `q_l` over an `R`-algebra `A`. -/
theorem coefficientMatrix_splitForm_map (A : Type*) [CommRing A] [Algebra R A] :
    (QuadraticForm.coefficientMatrix (splitForm R l) (Pi.basisFun R (Fin l))).map (algebraMap R A) =
      QuadraticForm.coefficientMatrix (splitForm A l) (Pi.basisFun A (Fin l)) := by
  rw [← QuadraticForm.coefficientMatrix_baseChangeForm, baseChangeForm_splitForm]

/-- **The split form of rank two** is `q₂ = xy`, the product of the two coordinates. -/
theorem splitForm_two : splitForm R 2 = QuadraticMap.proj 0 1 := by
  ext x
  rw [splitForm_apply, Fin.sum_univ_two]
  have h0 : (Fin.rev 0 : Fin 2) = 1 := by decide
  simp [h0]

/-- The split form `q_{2n+1}` is `q_{2n}` in the outer coordinates plus the square of the middle
coordinate `x_n`. -/
theorem splitForm_two_mul_add_one_apply {n : ℕ} (x : Fin (2 * n + 1) → R) :
    splitForm R (2 * n + 1) x =
      splitForm R (2 * n) (fun i ↦ x ((⟨n, by omega⟩ : Fin (2 * n + 1)).succAbove i)) +
        x ⟨n, by omega⟩ * x ⟨n, by omega⟩ := by
  set m : Fin (2 * n + 1) := ⟨n, by omega⟩ with hm
  have hrev_m : m.rev = m := by
    ext
    simp only [hm, Fin.val_rev]
    omega
  have hlt (i : Fin (2 * n)) : 2 * (m.succAbove i : ℕ) < 2 * n + 1 ↔ 2 * (i : ℕ) < 2 * n := by
    simp only [Fin.succAbove, hm, Fin.lt_def, Fin.val_castSucc]
    split_ifs with h
    · simp only [Fin.val_castSucc]
      omega
    · simp only [Fin.val_succ]
      omega
  have hrev (i : Fin (2 * n)) : (m.succAbove i).rev = m.succAbove i.rev := by
    rw [Fin.rev_succAbove, hrev_m]
  rw [splitForm_apply, splitForm_apply, Fin.sum_univ_succAbove _ m, hrev_m,
    ite_eq_left (by simp [hm]), add_comm]
  simp only [hlt, hrev]

/-- **The split form of odd rank is `q_{2n} ⊥ z²`.** The isometry separates the middle coordinate
`x_n` from the outer coordinates. -/
def splitFormTwoMulAddOneIsometryEquivProdSq (n : ℕ) :
    (splitForm R (2 * n + 1)).IsometryEquiv ((splitForm R (2 * n)).prod QuadraticMap.sq) where
  toLinearEquiv :=
    ((Fin.insertNthEquiv (fun _ ↦ R) (⟨n, by omega⟩ : Fin (2 * n + 1))).symm.toLinearEquiv
      { map_add := fun x y ↦ by ext <;> simp [Fin.removeNth]
        map_smul := fun c x ↦ by ext <;> simp [Fin.removeNth] }).trans (LinearEquiv.prodComm R _ _)
  map_app' x := by
    have hx : Fin.removeNth ⟨n, by omega⟩ x =
        fun i ↦ x ((⟨n, by omega⟩ : Fin (2 * n + 1)).succAbove i) := by
      ext i
      rw [Fin.removeNth_apply]
    simp [splitForm_two_mul_add_one_apply, Equiv.toLinearEquiv, hx]

/-- The isometry sends `x` to its outer coordinates and its middle coordinate. -/
@[simp]
theorem splitFormTwoMulAddOneIsometryEquivProdSq_apply (n : ℕ) (x : Fin (2 * n + 1) → R) :
    splitFormTwoMulAddOneIsometryEquivProdSq R n x =
      (fun i ↦ x ((⟨n, by omega⟩ : Fin (2 * n + 1)).succAbove i), x ⟨n, by omega⟩) :=
  (rfl)

/-! ### Values on coordinate vectors -/

section Single

variable {R : Type*} [CommRing R] {l : ℕ}

/-- The polar form of `q_l` pairs `x` with `b e_j` to `x_{j'} b`, and to `2 x_j b` for the middle
index `j = j'`. -/
theorem polar_splitForm_single (x : Fin l → R) (j : Fin l) (b : R) :
    QuadraticMap.polar (splitForm R l) x (Pi.single j b) =
      if j = j.rev then 2 * x j * b else x j.rev * b := by
  have h (y : Fin l → R) (i : Fin l) :
      ((if 2 * (i : ℕ) < l then (x + y) i * (x + y) i.rev else 0) -
          (if 2 * (i : ℕ) < l then x i * x i.rev else 0) -
          if 2 * (i : ℕ) < l then y i * y i.rev else 0) =
        (if 2 * (i : ℕ) < l then x i.rev * y i else 0) +
          if 2 * (i : ℕ) < l then x i * y i.rev else 0 := by
    simp only [Pi.add_apply]
    split_ifs <;> ring
  have hsum :
      ∑ i : Fin l, (if 2 * (i : ℕ) < l then x i.rev * (Pi.single j b : Fin l → R) i else 0) =
        if 2 * (j : ℕ) < l then x j.rev * b else 0 := by
    rw [Finset.sum_eq_single j
      (fun i _ hi ↦ by rw [Pi.single_eq_of_ne hi, mul_zero, ite_self]) (by simp), Pi.single_eq_same]
  have hsum' :
      ∑ i : Fin l, (if 2 * (i : ℕ) < l then x i * (Pi.single j b : Fin l → R) i.rev else 0) =
        if 2 * (j.rev : ℕ) < l then x j.rev * b else 0 := by
    rw [Finset.sum_eq_single j.rev (fun i _ hi ↦ by
        rw [Pi.single_eq_of_ne fun h ↦ hi (by rw [← h, Fin.rev_rev]), mul_zero, ite_self])
      (by simp), Fin.rev_rev, Pi.single_eq_same]
  rw [QuadraticMap.polar, splitForm_apply, splitForm_apply, splitForm_apply,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun i _ ↦ h _ i,
    Finset.sum_add_distrib, hsum, hsum']
  have hj := j.isLt
  have hrev : (j.rev : ℕ) = l - (j + 1) := Fin.val_rev j
  by_cases hm : j = j.rev
  · rw [ite_eq_left hm, ite_eq_left (by omega), ite_eq_left (by omega), ← hm]
    ring
  · have hm' : (j : ℕ) ≠ j.rev := fun h ↦ hm (Fin.ext h)
    rw [ite_eq_right hm]
    rcases lt_or_gt_of_ne hm' with h | h
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), add_zero]
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), zero_add]

/-- The polar form of `q_l` at the coordinate vector `e_i` is the coordinate form of index `i'`, and
twice the `i`-th coordinate form for the middle index `i = i'`. -/
theorem polarBilin_splitForm_single (i : Fin l) :
    (splitForm R l).polarBilin (Pi.single i 1) =
      if i = i.rev then (2 : R) • (Pi.basisFun R (Fin l)).coord i
      else (Pi.basisFun R (Fin l)).coord i.rev := by
  refine LinearMap.ext fun v ↦ ?_
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm, polar_splitForm_single]
  split_ifs <;> simp

/-- The value of `q_l` at `b e_j` is `b²` for the middle index `j = j'`, and `0` otherwise. -/
theorem splitForm_single (j : Fin l) (b : R) :
    splitForm R l (Pi.single j b) = if j = j.rev then b * b else 0 := by
  rw [splitForm_apply, Finset.sum_eq_single j]
  · by_cases hj : j = j.rev
    · have h := congrArg Fin.val hj
      rw [Fin.val_rev] at h
      rw [ite_eq_left (by omega), ite_eq_left hj, ← hj, Pi.single_eq_same]
    · simp [hj, Ne.symm hj]
  · intro i _ hij
    simp [hij]
  · simp

/-- **A diagonal matrix preserving `q_l` has mutually inverse entries in mirror-image positions**
`i` and `i.rev`. For the middle index `i = i.rev` this says that the square of the entry is one. -/
theorem mul_rev_eq_one_of_splitForm_diagonal_mulVec {d : Fin l → R}
    (hd : ∀ x, splitForm R l (diagonal d *ᵥ x) = splitForm R l x) (i : Fin l) :
    d i * d i.rev = 1 := by
  by_cases hi : i = i.rev
  · have h := hd (Pi.single i 1)
    rw [← hi]
    simpa [diagonal_mulVec_single, splitForm_single, ite_eq_left hi] using h
  · have hpol : QuadraticMap.polar (splitForm R l) (diagonal d *ᵥ Pi.single i.rev 1)
        (diagonal d *ᵥ Pi.single i 1) =
        QuadraticMap.polar (splitForm R l) (Pi.single i.rev 1) (Pi.single i 1) := by
      simp only [QuadraticMap.polar, ← mulVec_add, hd]
    rw [diagonal_mulVec_single, diagonal_mulVec_single, polar_splitForm_single,
      polar_splitForm_single, ite_eq_right hi, ite_eq_right hi] at hpol
    rw [mul_comm]
    simpa using hpol

end Single

/-! ### Rank `l + 2`, and ring homomorphisms -/

section Map

variable {A : Type*} [CommRing A] {l : ℕ}

/-- **The split form of rank `l + 2`** is `x₀ x_{l+1} + q_l(x₁, …, x_l)`. -/
theorem splitForm_add_two_apply (x : Fin (l + 2) → A) :
    splitForm A (l + 2) x =
      x 0 * x (Fin.last (l + 1)) + splitForm A l fun i ↦ x i.castSucc.succ := by
  rw [splitForm_apply, splitForm_apply, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have hlast : ¬ 2 * (((Fin.last l).succ : Fin (l + 2)) : ℕ) < l + 2 := by
    simp only [Fin.val_succ, Fin.val_last]
    omega
  rw [ite_eq_right hlast, add_zero, ite_eq_left (by simp), Fin.rev_zero]
  refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
  have hrev : (i.castSucc.succ : Fin (l + 2)).rev = i.rev.castSucc.succ := by
    ext
    simp only [Fin.val_rev, Fin.val_succ, Fin.val_castSucc]
    omega
  rw [hrev]
  refine if_congr ?_ rfl rfl
  simp only [Fin.val_succ, Fin.val_castSucc]
  omega

/-- The split form commutes with ring homomorphisms. -/
theorem map_splitForm {B : Type*} [CommRing B] (f : A →+* B) (x : Fin l → A) :
    f (splitForm A l x) = splitForm B l (f ∘ x) := by
  simp only [splitForm_apply, map_sum, Function.comp_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp

/-- The polar form of the split form commutes with ring homomorphisms. -/
theorem map_polar_splitForm {B : Type*} [CommRing B] (f : A →+* B) (x y : Fin l → A) :
    f (QuadraticMap.polar (splitForm A l) x y) =
      QuadraticMap.polar (splitForm B l) (f ∘ x) (f ∘ y) := by
  have hadd : f ∘ (x + y) = f ∘ x + f ∘ y := funext fun i ↦ map_add f _ _
  simp only [QuadraticMap.polar, map_sub, map_splitForm, hadd]

end Map

end TauCeti.QuadraticForm
