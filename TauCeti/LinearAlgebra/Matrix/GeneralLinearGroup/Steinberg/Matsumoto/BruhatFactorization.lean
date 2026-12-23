/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Steinberg.Matsumoto.MonomialLift
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Bruhat
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.DiagonalConjugation

/-!
# Lifts of monomial matrices and the Bruhat decomposition

Over a field, every invertible matrix has the form `u y u'` with `u` and `u'` upper unitriangular
and `y` monomial, and `y` is determined by the matrix. This file relates the operations on lifts of
monomial matrices from `TauCeti.Matsumoto.MonomialLift` to this factorization. Multiplying `u y u'`
by a simple Weyl element changes `y` by a left or right step, whose parameter is the entry of `u` or
`u'` at the corresponding simple root. That parameter is determined by the matrix in all cases where
the step depends on it.

## Main definitions

* `TauCeti.Matsumoto.MonomialLift.toGL`: the monomial matrix underlying a lift.

## Main results

* `TauCeti.Matsumoto.MonomialLift.entry_eq_and_perm_eq`: uniqueness of the monomial factor.
* `TauCeti.Matsumoto.MonomialLift.exists_weyl_mul_eq`,
  `TauCeti.Matsumoto.MonomialLift.exists_mul_weyl_eq`: multiplication by a simple Weyl element.
* `TauCeti.Matsumoto.MonomialLift.apply_eq_of_mul_toGL_mul_eq_left`,
  `TauCeti.Matsumoto.MonomialLift.apply_eq_of_mul_toGL_mul_eq_right`: the parameter of a step is
  well defined.

## References

* J. Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics Studies 72 (1971), §12.
-/

public section

noncomputable section

open Matrix

namespace TauCeti.Matsumoto

open SymbolGroup

variable {ι R : Type*} [Fintype ι] [LinearOrder ι] [CommRing R]

namespace MonomialLift

/-- The monomial matrix underlying a lift. -/
def toGL (y : MonomialLift ι R) : GL ι R :=
  GeneralLinearGroup.diagonal y.entry * permutationGL y.perm

/-- The monomial matrix underlying a lift, as a diagonal matrix times a permutation matrix. -/
theorem toGL_def (y : MonomialLift ι R) :
    y.toGL = GeneralLinearGroup.diagonal y.entry * permutationGL y.perm := (rfl)

/-- Translation does not change the underlying matrix. -/
theorem toGL_shift (c : SymbolGroup R) (y : MonomialLift ι R) : (shift c y).toGL = y.toGL := by
  rw [toGL, entry_shift, shift_perm, toGL]

/-- `leftDiag` lifts left multiplication by a diagonal matrix. -/
theorem toGL_leftDiag (e : ι → Rˣ) (y : MonomialLift ι R) :
    (leftDiag e y).toGL = GeneralLinearGroup.diagonal e * y.toGL := by
  rw [toGL, entry_leftDiag, leftDiag_perm, toGL, map_mul, mul_assoc]

/-- `rightDiag` lifts right multiplication by a diagonal matrix. -/
theorem toGL_rightDiag (e : ι → Rˣ) (y : MonomialLift ι R) :
    (rightDiag e y).toGL = y.toGL * GeneralLinearGroup.diagonal e := by
  rw [toGL, entry_rightDiag, rightDiag_perm, toGL, mul_assoc, permutationGL_mul_diagGL, map_mul,
    mul_assoc, Function.comp_def, Equiv.Perm.inv_def]

/-- `leftRefl` lifts left multiplication by the matrix `[0, -1; 1, 0]` in two adjacent rows. -/
theorem toGL_leftRefl {k l : ι} (h : k ⋖ l) (y : MonomialLift ι R) :
    (leftRefl k l y).toGL = transvectionWeylElement h.lt.ne' * y.toGL := by
  rw [toGL, entry_leftRefl h, leftRefl_perm, transvectionWeylElement_eq_diagGL_mul_permutationGL,
    toGL, map_mul, map_mul, Equiv.swap_comm l k, mul_assoc, mul_assoc,
    ← mul_assoc (permutationGL _) (GeneralLinearGroup.diagonal _), permutationGL_mul_diagGL,
    mul_assoc, Function.comp_def, Equiv.Perm.inv_def, Equiv.symm_swap]

/-- `rightRefl` lifts right multiplication by the matrix `[0, 1; -1, 0]` in two adjacent columns. -/
theorem toGL_rightRefl {m n : ι} (h : m ⋖ n) (y : MonomialLift ι R) :
    (rightRefl m n y).toGL = y.toGL * transvectionWeylElement h.lt.ne := by
  rw [toGL, entry_rightRefl h, rightRefl_perm, transvectionWeylElement_eq_diagGL_mul_permutationGL,
    toGL, map_mul, map_mul, mul_assoc, mul_assoc,
    ← mul_assoc (permutationGL _) (GeneralLinearGroup.diagonal _),
    permutationGL_mul_diagGL_mulSingle, mul_assoc]

/-- The entries of `y⁻¹ g y'` for monomial matrices `y` and `y'`. -/
theorem coe_toGL_inv_mul_mul_toGL_apply (y y' : MonomialLift ι R) (g : GL ι R) (i j : ι) :
    ((y.toGL⁻¹ * g * y'.toGL : GL ι R) : Matrix ι ι R) i j =
      ((y.entry (y.perm i))⁻¹ : Rˣ) * (g : Matrix ι ι R) (y.perm i) (y'.perm j) *
        y'.entry (y'.perm j) := by
  have h : y.toGL⁻¹ * g * y'.toGL = (permutationGL y.perm)⁻¹ *
      (GeneralLinearGroup.diagonal y.entry⁻¹ * g * GeneralLinearGroup.diagonal y'.entry) *
        permutationGL y'.perm := by
    simp only [toGL, _root_.mul_inv_rev, map_inv, mul_assoc]
  rw [h, coe_mul_permutationGL_apply, ← map_inv, Units.val_mul, permutationGL_coe, inv_inv]
  rw [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul]
  simp only [submatrix_apply, id, Units.val_mul, GeneralLinearGroup.coe_diagonal_apply,
    mul_diagonal, diagonal_mul, Pi.inv_apply]

/-- Moving a transvection from the left of a monomial matrix to its right. -/
theorem transvectionUnit_mul_toGL {k l : ι} (h : k ≠ l) (c : R) (y : MonomialLift ι R) :
    transvectionUnit h c * y.toGL = y.toGL * transvectionUnit (y.perm.symm.injective.ne h)
      (((y.entry k)⁻¹ : Rˣ) * c * y.entry l) := by
  rw [← inv_mul_eq_iff_eq_mul, ← mul_assoc]
  ext i j
  rw [coe_toGL_inv_mul_mul_toGL_apply, coe_transvectionUnit_eq_one_add_single,
    coe_transvectionUnit_eq_one_add_single]
  by_cases hij : i = j
  · subst hij
    have h1 : ¬(k = y.perm i ∧ l = y.perm i) := fun hh ↦ h (hh.1.trans hh.2.symm)
    have h2 : ¬(y.perm.symm k = i ∧ y.perm.symm l = i) := by
      simpa [Equiv.symm_apply_eq] using h1
    simp [h1, h2]
  · by_cases h1 : k = y.perm i ∧ l = y.perm j
    · obtain ⟨rfl, rfl⟩ := h1
      simp [hij]
    · have h2 : ¬(y.perm.symm k = i ∧ y.perm.symm l = j) := by
        simpa [Equiv.symm_apply_eq] using h1
      simp [h1, h2, hij]

/-- Moving a transvection from the right of a monomial matrix to its left. -/
theorem toGL_mul_transvectionUnit {m n : ι} (h : m ≠ n) (c : R) (y : MonomialLift ι R) :
    y.toGL * transvectionUnit h c = transvectionUnit (y.perm.injective.ne h)
      (y.entry (y.perm m) * c * ((y.entry (y.perm n))⁻¹ : Rˣ)) * y.toGL := by
  rw [transvectionUnit_mul_toGL]
  congr 1
  simp only [Equiv.symm_apply_apply]
  congr 1
  simp [mul_assoc]

/-- **Uniqueness in the Bruhat decomposition**: if `u y u' = v y' v'` with all of `u, u', v, v'`
upper unitriangular, then `y` and `y'` have the same underlying monomial matrix. -/
theorem entry_eq_and_perm_eq [Nontrivial R] {y y' : MonomialLift ι R} {u u' v v' : GL ι R}
    (hu : u ∈ upperUnitriangularGroup ι R) (hu' : u' ∈ upperUnitriangularGroup ι R)
    (hv : v ∈ upperUnitriangularGroup ι R) (hv' : v' ∈ upperUnitriangularGroup ι R)
    (h : u * y.toGL * u' = v * y'.toGL * v') : y.entry = y'.entry ∧ y.perm = y'.perm := by
  set w := u⁻¹ * v
  have hw : w ∈ upperUnitriangularGroup ι R := mul_mem (inv_mem hu) hv
  have he : y.toGL⁻¹ * w * y'.toGL = u' * v'⁻¹ := by
    have : u * y.toGL * (u' * v'⁻¹) = v * y'.toGL := by rw [← mul_assoc, h, mul_inv_cancel_right]
    rw [mul_assoc, show w * y'.toGL = y.toGL * (u' * v'⁻¹) by
      rw [mul_assoc, ← this, mul_assoc, inv_mul_cancel_left], inv_mul_cancel_left]
  have hdiag (i : ι) : (((y.entry (y.perm i))⁻¹ : Rˣ) : R) * (w : Matrix ι ι R) (y.perm i)
      (y'.perm i) * y'.entry (y'.perm i) = 1 := by
    rw [← coe_toGL_inv_mul_mul_toGL_apply, he]
    exact (UpperUnitriangularGroup.mem_iff.1 (mul_mem hu' (inv_mem hv'))).apply_diag i
  have hle (i : ι) : y.perm i ≤ y'.perm i := by
    by_contra hlt
    have h0 := (UpperUnitriangularGroup.mem_iff.1 hw).isUpperTriangular (not_le.1 hlt)
    simpa [h0] using hdiag i
  have hperm : y.perm = y'.perm := by
    ext j
    obtain ⟨j, rfl⟩ := y.perm.symm.surjective j
    induction j using WellFoundedGT.induction with
    | ind j ih =>
      refine le_antisymm (hle _) (not_lt.1 fun hlt ↦ ?_)
      rw [Equiv.apply_symm_apply] at hlt
      have := ih _ hlt
      rw [Equiv.apply_symm_apply] at this
      exact hlt.ne (by simpa using y'.perm.injective this)
  refine ⟨funext fun j ↦ ?_, hperm⟩
  have h1 := hdiag (y.perm.symm j)
  rw [← hperm, Equiv.apply_symm_apply,
    (UpperUnitriangularGroup.mem_iff.1 hw).apply_diag j, mul_one] at h1
  exact inv_mul_eq_one.1 (Units.ext (by simpa using h1))

end MonomialLift

section Weyl

variable {k l : ι}

/-- The rank-one identity `[0, -1; 1, a] = [1, -a⁻¹; 0, 1] [a⁻¹, 0; 0, a] [1, 0; a⁻¹, 1]`, in the
rows and columns `k, l`. -/
theorem transvectionWeylElement_mul_transvectionUnit (h : k ≠ l) (a : Rˣ) :
    transvectionWeylElement h.symm * transvectionUnit h (a : R) =
      transvectionUnit h (-(a⁻¹ : Rˣ) : R) * GeneralLinearGroup.diagonal (coroot k l a⁻¹) *
        transvectionUnit h.symm ((a⁻¹ : Rˣ) : R) := by
  have hd : GeneralLinearGroup.diagonal (Pi.mulSingle k (-1)) *
        transvectionUnit h ((a⁻¹ : Rˣ) : R) =
      transvectionUnit h (-(a⁻¹ : Rˣ) : R) * GeneralLinearGroup.diagonal (Pi.mulSingle k (-1)) := by
    rw [transvectionUnit_mul_diagGL]
    simp [h.symm]
  have hc : coroot k l a⁻¹ =
      Pi.mulSingle k (-1) * (Pi.mulSingle k (-a⁻¹) * Pi.mulSingle l a) := by
    rw [coroot_eq_mulSingle_mul_mulSingle, ← mul_assoc, ← Pi.mulSingle_mul]
    simp
  rw [transvectionWeylElement_eq_diagGL_mul_permutationGL, Equiv.swap_comm, mul_assoc,
    permutationGL_swap_mul_transvectionUnit, hc, map_mul, ← mul_assoc, ← mul_assoc, hd]
  simp only [map_mul, mul_assoc]

/-- The rank-one identity `[-b, 1; -1, 0] = [1, 0; b⁻¹, 1] [-b, 0; 0, -b⁻¹] [1, -b⁻¹; 0, 1]`, in the
rows and columns `k, l`. -/
theorem transvectionUnit_mul_transvectionWeylElement (h : k ≠ l) (b : Rˣ) :
    transvectionUnit h (b : R) * transvectionWeylElement h =
      transvectionUnit h.symm ((b⁻¹ : Rˣ) : R) *
        GeneralLinearGroup.diagonal (coroot k l (-b)) *
        transvectionUnit h (-(b⁻¹ : Rˣ) : R) := by
  have := congrArg (·⁻¹) (transvectionWeylElement_mul_transvectionUnit h (-b))
  simpa [_root_.mul_inv_rev, transvectionWeylElement_inv, ← map_inv, coroot_inv,
    mul_assoc] using this

end Weyl

namespace MonomialLift

open UpperUnitriangularGroup

variable {F : Type*} [Field F] {k l m n : ι} {u u' v v' : GL ι F}

private theorem coe_transvectionUnit_apply_of_ne {i j : ι} (hij : i ≠ j) (hmn : m ≠ n) (c : F) :
    (transvectionUnit hij c : Matrix ι ι F) m n = if i = m ∧ j = n then c else 0 := by
  rw [coe_transvectionUnit_eq_one_add_single, Matrix.add_apply, one_apply_ne hmn, zero_add,
    single_apply]

private theorem transvectionWeylElement_mul_symm (h : k ≠ l) :
    transvectionWeylElement (A := F) h * transvectionWeylElement h.symm = 1 := by
  rw [← transvectionWeylElement_inv h.symm, inv_mul_cancel]

/-- Splitting off the transvection at an adjacent pair of indices on the right. -/
private theorem exists_eq_mul_transvectionUnit (hkl : k ⋖ l)
    (hu : u ∈ upperUnitriangularGroup ι F) :
    ∃ u₀ ∈ upperUnitriangularGroup ι F, (u₀ : Matrix ι ι F) k l = 0 ∧
      u = u₀ * transvectionUnit hkl.lt.ne ((u : Matrix ι ι F) k l) := by
  refine ⟨u * transvectionUnit hkl.lt.ne (-(u : Matrix ι ι F) k l),
    mul_mem hu (transvectionUnit_mem_upperUnitriangularGroup hkl.lt _), ?_, ?_⟩
  · rw [mul_apply_of_covBy_of_mem hu (transvectionUnit_mem_upperUnitriangularGroup hkl.lt _) hkl,
      coe_transvectionUnit_apply_same, add_neg_cancel]
  · rw [mul_assoc, ← transvectionUnit_add, neg_add_cancel, transvectionUnit_zero, mul_one]

/-- **A left step lifts left multiplication by a simple Weyl element**: multiplying `u y u'` on the
left by the Weyl element gives `v y₁ v'`, where `y₁` is the left step of `y` with parameter the
`(k, l)` entry of `u`, and the simple entries of `v'` are those of `u'` corrected by
`leftCorrection`. -/
theorem exists_weyl_mul_eq (hkl : k ⋖ l) (y : MonomialLift ι F)
    (hu : u ∈ upperUnitriangularGroup ι F) (hu' : u' ∈ upperUnitriangularGroup ι F) :
    ∃ v ∈ upperUnitriangularGroup ι F, ∃ v' ∈ upperUnitriangularGroup ι F,
      transvectionWeylElement hkl.lt.ne' * (u * y.toGL * u') =
          v * (leftStep k l ((u : Matrix ι ι F) k l) y).toGL * v' ∧
        ∀ m n, m ⋖ n → (v' : Matrix ι ι F) m n =
          (u' : Matrix ι ι F) m n + leftCorrection k l m n ((u : Matrix ι ι F) k l) y := by
  obtain ⟨u₀, hu₀, h0, hu₁⟩ := exists_eq_mul_transvectionUnit hkl hu
  set a := (u : Matrix ι ι F) k l
  have hS := transvectionWeylElement_mul_mul_mem hkl hu₀ h0
  have hSS := transvectionWeylElement_mul_symm (F := F) hkl.lt.ne
  by_cases hp : y.perm.symm k < y.perm.symm l
  · refine ⟨_, hS, _, mul_mem (transvectionUnit_mem_upperUnitriangularGroup hp
      (((y.entry k)⁻¹ : Fˣ) * a * y.entry l)) hu', ?_, fun m n hmn ↦ ?_⟩
    · rw [leftStep_of_lt a hp, toGL_leftRefl hkl, hu₁]
      simp only [mul_assoc]
      rw [← mul_assoc (transvectionWeylElement _) (transvectionWeylElement _), hSS, one_mul,
        ← mul_assoc _ y.toGL u', transvectionUnit_mul_toGL]
      simp only [mul_assoc]
    · rw [mul_apply_of_covBy_of_mem (transvectionUnit_mem_upperUnitriangularGroup hp _) hu' hmn,
        add_comm, coe_transvectionUnit_apply_of_ne _ hmn.lt.ne, leftCorrection_of_lt hmn.lt a hp]
  rcases eq_or_ne a 0 with ha | ha
  · refine ⟨_, hS, u', hu', ?_, fun m n _ ↦ by rw [ha, leftCorrection_zero, add_zero]⟩
    rw [ha, leftStep_zero, toGL_leftRefl hkl, hu₁, ha, transvectionUnit_zero, mul_one]
    simp only [mul_assoc]
    rw [← mul_assoc (transvectionWeylElement _) (transvectionWeylElement _), hSS, one_mul]
  have hp' : y.perm.symm l < y.perm.symm k :=
    lt_of_le_of_ne (not_lt.1 hp) (y.perm.symm.injective.ne hkl.lt.ne')
  lift a to Fˣ using ha.isUnit with a ha'
  refine ⟨_, mul_mem hS (transvectionUnit_mem_upperUnitriangularGroup hkl.lt (-(a⁻¹ : Fˣ) : F)), _,
    mul_mem (transvectionUnit_mem_upperUnitriangularGroup hp'
      (((y.entry l)⁻¹ : Fˣ) * ((a⁻¹ : Fˣ) : F) * y.entry k)) hu', ?_, fun m n hmn ↦ ?_⟩
  · rw [leftStep_coe a hp, toGL_leftDiag, hu₁]
    have h1 := transvectionWeylElement_mul_transvectionUnit hkl.lt.ne a
    have h2 := transvectionUnit_mul_toGL hkl.lt.ne' ((a⁻¹ : Fˣ) : F) y
    calc _ = transvectionWeylElement hkl.lt.ne' * u₀ * (transvectionWeylElement hkl.lt.ne *
          transvectionWeylElement hkl.lt.ne') * transvectionUnit hkl.lt.ne (a : F) *
            y.toGL * u' := by
          rw [hSS]; simp only [mul_assoc, mul_one]
      _ = transvectionWeylElement hkl.lt.ne' * u₀ * transvectionWeylElement hkl.lt.ne *
          (transvectionWeylElement hkl.lt.ne' * transvectionUnit hkl.lt.ne (a : F)) *
            y.toGL * u' := by
          simp only [mul_assoc]
      _ = _ := by
          rw [h1]
          simp only [mul_assoc]
          rw [← mul_assoc _ y.toGL u', h2]
          simp only [mul_assoc]
  · rw [mul_apply_of_covBy_of_mem (transvectionUnit_mem_upperUnitriangularGroup hp' _) hu' hmn,
      add_comm, coe_transvectionUnit_apply_of_ne _ hmn.lt.ne, leftCorrection_of_gt hmn.lt _ hp',
      Units.val_inv_eq_inv_val a]

/-- Splitting off the transvection at an adjacent pair of indices on the left. -/
private theorem exists_eq_transvectionUnit_mul (hmn : m ⋖ n)
    (hu : u ∈ upperUnitriangularGroup ι F) :
    ∃ u₀ ∈ upperUnitriangularGroup ι F, (u₀ : Matrix ι ι F) m n = 0 ∧
      u = transvectionUnit hmn.lt.ne ((u : Matrix ι ι F) m n) * u₀ := by
  refine ⟨transvectionUnit hmn.lt.ne (-(u : Matrix ι ι F) m n) * u,
    mul_mem (transvectionUnit_mem_upperUnitriangularGroup hmn.lt _) hu, ?_, ?_⟩
  · rw [mul_apply_of_covBy_of_mem (transvectionUnit_mem_upperUnitriangularGroup hmn.lt _) hu hmn,
      coe_transvectionUnit_apply_same, neg_add_cancel]
  · rw [← mul_assoc, ← transvectionUnit_add, add_neg_cancel, transvectionUnit_zero, one_mul]

/-- **A right step lifts right multiplication by a simple Weyl element**: multiplying `u y u'` on
the right by the Weyl element gives `v y₁ v'`, where `y₁` is the right step of `y` with parameter
the `(m, n)` entry of `u'`, and the simple entries of `v` are those of `u` corrected by
`rightCorrection`. -/
theorem exists_mul_weyl_eq (hmn : m ⋖ n) (y : MonomialLift ι F)
    (hu : u ∈ upperUnitriangularGroup ι F) (hu' : u' ∈ upperUnitriangularGroup ι F) :
    ∃ v ∈ upperUnitriangularGroup ι F, ∃ v' ∈ upperUnitriangularGroup ι F,
      u * y.toGL * u' * transvectionWeylElement hmn.lt.ne =
          v * (rightStep m n ((u' : Matrix ι ι F) m n) y).toGL * v' ∧
        ∀ k l, k ⋖ l → (v : Matrix ι ι F) k l =
          (u : Matrix ι ι F) k l + rightCorrection k l m n ((u' : Matrix ι ι F) m n) y := by
  obtain ⟨u₀, hu₀, h0, hu₁⟩ := exists_eq_transvectionUnit_mul hmn hu'
  set b := (u' : Matrix ι ι F) m n
  have hS := transvectionWeylElement_mul_mul_mem hmn hu₀ h0
  have hSS : u₀ * transvectionWeylElement (A := F) hmn.lt.ne = transvectionWeylElement hmn.lt.ne *
      (transvectionWeylElement hmn.lt.ne' * u₀ * transvectionWeylElement hmn.lt.ne) := by
    rw [← transvectionWeylElement_inv hmn.lt.ne', mul_assoc, inv_mul_cancel_left]
  by_cases hp : y.perm m < y.perm n
  · refine ⟨_, mul_mem hu (transvectionUnit_mem_upperUnitriangularGroup hp
      (y.entry (y.perm m) * b * ((y.entry (y.perm n))⁻¹ : Fˣ))), _, hS, ?_, fun k l hkl ↦ ?_⟩
    · rw [rightStep_of_lt b hp, toGL_rightRefl hmn, hu₁, mul_assoc, mul_assoc, mul_assoc, hSS,
        ← mul_assoc y.toGL, toGL_mul_transvectionUnit]
      simp only [mul_assoc]
    · rw [mul_apply_of_covBy_of_mem hu (transvectionUnit_mem_upperUnitriangularGroup hp _) hkl,
        coe_transvectionUnit_apply_of_ne _ hkl.lt.ne, rightCorrection_of_lt hkl.lt b hp]
  rcases eq_or_ne b 0 with hb | hb
  · refine ⟨u, hu, _, hS, ?_, fun k l _ ↦ by rw [hb, rightCorrection_zero, add_zero]⟩
    rw [hb, rightStep_zero, toGL_rightRefl hmn, hu₁, hb, transvectionUnit_zero, one_mul, mul_assoc,
      hSS]
    simp only [mul_assoc]
  have hp' : y.perm n < y.perm m :=
    lt_of_le_of_ne (not_lt.1 hp) (y.perm.injective.ne hmn.lt.ne')
  lift b to Fˣ using hb.isUnit with b hb'
  refine ⟨_, mul_mem hu (transvectionUnit_mem_upperUnitriangularGroup hp'
      (y.entry (y.perm n) * ((b⁻¹ : Fˣ) : F) * ((y.entry (y.perm m))⁻¹ : Fˣ))), _,
    mul_mem (transvectionUnit_mem_upperUnitriangularGroup hmn.lt (-(b⁻¹ : Fˣ) : F)) hS, ?_,
    fun k l hkl ↦ ?_⟩
  · rw [rightStep_coe b hp, rightCoroot_eq, toGL_shift, toGL_rightDiag, hu₁, mul_assoc, mul_assoc,
      mul_assoc, hSS, ← mul_assoc (transvectionUnit _ _),
      transvectionUnit_mul_transvectionWeylElement, mul_assoc (transvectionUnit _ _), mul_assoc
      (transvectionUnit _ _), ← mul_assoc y.toGL, toGL_mul_transvectionUnit]
    simp only [mul_assoc]
  · rw [mul_apply_of_covBy_of_mem hu (transvectionUnit_mem_upperUnitriangularGroup hp' _) hkl,
      coe_transvectionUnit_apply_of_ne _ hkl.lt.ne, rightCorrection_of_gt hkl.lt _ hp',
      Units.val_inv_eq_inv_val b]
    simp only [and_comm]

/-- If the permutation reverses the adjacent pair of rows `k, l`, then the `(k, l)` entry of `u` is
determined by the product `u y u'` and by `y`. -/
theorem apply_eq_of_mul_toGL_mul_eq_left {u u' v v' : GL ι R} (hkl : k ⋖ l)
    {y : MonomialLift ι R}
    (hu : u ∈ upperUnitriangularGroup ι R) (hu' : u' ∈ upperUnitriangularGroup ι R)
    (hv : v ∈ upperUnitriangularGroup ι R) (hv' : v' ∈ upperUnitriangularGroup ι R)
    (hp : y.perm.symm l < y.perm.symm k) (h : u * y.toGL * u' = v * y.toGL * v') :
    (u : Matrix ι ι R) k l = (v : Matrix ι ι R) k l := by
  have he : y.toGL⁻¹ * (v⁻¹ * u) * y.toGL = v' * u'⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, mul_assoc, mul_assoc, mul_assoc, ← mul_assoc u, h]
    group
  have h0 := coe_toGL_inv_mul_mul_toGL_apply y y (v⁻¹ * u) (y.perm.symm k) (y.perm.symm l)
  rw [he, (UpperUnitriangularGroup.mem_iff.1 (mul_mem hv' (inv_mem hu'))).isUpperTriangular hp,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    mul_apply_of_covBy_of_mem (inv_mem hv) hu hkl,
    UpperUnitriangularGroup.inv_apply_of_covBy_of_mem hv hkl] at h0
  have h1 : -(v : Matrix ι ι R) k l + (u : Matrix ι ι R) k l = 0 := by simpa using h0.symm
  linear_combination h1

/-- If the permutation reverses the adjacent pair of columns `m, n`, then the `(m, n)` entry of `u'`
is determined by the product `u y u'` and by `y`. -/
theorem apply_eq_of_mul_toGL_mul_eq_right {u u' v v' : GL ι R} (hmn : m ⋖ n)
    {y : MonomialLift ι R}
    (hu : u ∈ upperUnitriangularGroup ι R) (hu' : u' ∈ upperUnitriangularGroup ι R)
    (hv : v ∈ upperUnitriangularGroup ι R) (hv' : v' ∈ upperUnitriangularGroup ι R)
    (hp : y.perm n < y.perm m) (h : u * y.toGL * u' = v * y.toGL * v') :
    (u' : Matrix ι ι R) m n = (v' : Matrix ι ι R) m n := by
  have he : y.toGL⁻¹ * (u⁻¹ * v) * y.toGL = u' * v'⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, mul_assoc, mul_assoc, mul_assoc, ← mul_assoc v, ← h]
    group
  have h0 := coe_toGL_inv_mul_mul_toGL_apply y y (u⁻¹ * v) m n
  rw [he, (UpperUnitriangularGroup.mem_iff.1 (mul_mem (inv_mem hu) hv)).isUpperTriangular hp,
    mul_apply_of_covBy_of_mem hu' (inv_mem hv') hmn,
    UpperUnitriangularGroup.inv_apply_of_covBy_of_mem hv' hmn] at h0
  linear_combination h0

end MonomialLift

end TauCeti.Matsumoto
