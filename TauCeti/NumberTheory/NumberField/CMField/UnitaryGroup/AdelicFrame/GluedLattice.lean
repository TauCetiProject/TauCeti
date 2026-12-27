/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.GluedBasis
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.Grading
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame

/-!
# Hermitian spaces spanning a glued lattice

Let `V = (J, x)` be a hermitian space with an adelic frame over a CM field `E`, graded by `X ⊕ Unit`
(the block `X` and a last vector) and a string of length `m`. `V` *spans the glued lattice* for
`u`, `a`, `π` if, read in the grading, its finite frame is the glued basis
`TauCeti.gradedGluedBasis` times a matrix of `GL_n(Ô)`: the closure `x_f Ô^n` of the lattice of `V`
is then the `Ô`-span of the glued basis, and the lattice of `V` consists of the vectors whose
coordinates in the glued basis are integral.

## Main definitions

* `TauCeti.FramedHermitianSpace.gradeZeroRows V Y`: the rows of the finite frame of `V` at the
  definite (grade-zero) basis indices of a grading `Y`.
* `TauCeti.FramedHermitianSpace.SpansGluedLattice V Y u a π`: `V` spans the glued lattice for `u`,
  `a`, `π`.

## Main results

* `TauCeti.FramedHermitianSpace.conjTranspose_gradeZeroRows`: the adjoint of `gradeZeroRows` is
  the block of columns of the inverse finite frame at the definite indices.
* `TauCeti.FramedHermitianSpace.SpansGluedLattice.forall_inv_frame_snd_mulVec_mem_integralAdeles_iff`:
  membership of a finite adelic vector in the closure of the lattice of `V`, in the coordinates of
  the glued basis.
* `TauCeti.FramedHermitianSpace.SpansGluedLattice.mem_lattice_iff`: the lattice of `V` in the
  coordinates of the glued basis.
* `TauCeti.FramedHermitianSpace.SpansGluedLattice.forall_inv_frame_snd_mulVec_mem_integralAdeles_iff_of_odd`:
  for an odd string, membership of a vector supported on `X ⊕ Unit` and the middle string vector
  in the closure of the glued lattice.
* `TauCeti.FramedHermitianSpace.SpansGluedLattice.gradeZeroRows_apply_mem_integralAdeles`: for an
  even string, the grade-zero rows of the finite frame of a space spanning the glued lattice are
  integral.

## References

The predicate is the counterpart of `New.Grading.SpansLattice` in
`grh/src/New/UpperBound/Seesaw/AdmissibleCombinations.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) (revision `72fead1`, Apache 2.0, Copyright 2026
Anthropic, PBC). The odd-string membership test and the grade-zero row results are adapted from
`New.Seesaw.inv_xFin_mulVec_mem_of_spansLattice`, `New.Grading.gradeZeroRows`,
`New.Grading.isIntMatrix_gradeZeroRows` and `New.Grading.conjTranspose_gradeZeroRows` in
`grh/src/New/UpperBound/Seesaw/AdmissibleEvaluation.lean` of the same repository.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

namespace FramedHermitianSpace

section GradeZeroRows

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)
  {X : Type*} [DecidableEq X] {m : ℕ} {N c : E} (Y : V.gram.Grading X m N c)

/-- The rows of the finite frame `V.frame.2` at the definite (grade-zero) basis indices `X` of a
grading `Y`. -/
def gradeZeroRows : Matrix X ι 𝔸ᶠ[E] :=
  (V.frame.2 : Matrix ι ι 𝔸ᶠ[E]).submatrix (Y.indexEquiv.symm ∘ Sum.inl) id

/-- The `(i, j)` entry of `gradeZeroRows` is the `(Y.indexEquiv.symm (.inl i), j)` entry of the
finite frame. -/
@[simp]
theorem gradeZeroRows_apply (i : X) (j : ι) :
    V.gradeZeroRows Y i j = (V.frame.2 : Matrix ι ι 𝔸ᶠ[E]) (Y.indexEquiv.symm (.inl i)) j :=
  (rfl)

/-- The conjugate transpose of the grade-zero rows of the finite frame consists of the columns of
the inverse finite frame at the definite indices `X`, because the Gram matrix is the identity on
`X`. -/
theorem conjTranspose_gradeZeroRows :
    (V.gradeZeroRows Y)ᴴ =
      (↑V.frame.2⁻¹ : Matrix ι ι 𝔸ᶠ[E]).submatrix id (Y.indexEquiv.symm ∘ Sum.inl) := by
  refine Matrix.ext fun j i ↦ ?_
  have h := congrFun (congrFun V.star_inv_frame_snd (Y.indexEquiv.symm (.inl i))) j
  have hmul := (Y.map (algebraMap E 𝔸ᶠ[E])).gram_mul_apply_symm_inl
    (↑V.frame.2 : Matrix ι ι 𝔸ᶠ[E]) i j
  rw [star_eq_conjTranspose, conjTranspose_apply] at h
  simp only [Matrix.Grading.map_indexEquiv] at hmul
  rw [hmul] at h
  have h' := congrArg star h
  simpa [conjTranspose_apply, submatrix_apply, gradeZeroRows_apply] using h'.symm

end GradeZeroRows

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)
  {X : Type*} [Fintype X] [DecidableEq X] {m : ℕ} {N c : E}
  (Y : V.gram.Grading (X ⊕ Unit) m N c)

/-- **`V` spans the glued lattice** for `u`, `a`, `π` (along the grading `Y`): read in the
grading, the finite frame of `V` is the glued basis `gradedGluedBasis X m u a π` times a matrix of
`GL_n(Ô)`. Equivalently, the closure `x_f Ô^n` of the lattice of `V` is the `Ô`-span of the glued
basis. -/
def SpansGluedLattice (u : unitary 𝔸ᶠ[E]) (a π : 𝔸ᶠ[E]ˣ) : Prop :=
  ∃ k : GL ((X ⊕ Unit) ⊕ Fin m) (integralAdeles (𝓞 E) E),
    (V.frame.2 : Matrix ι ι 𝔸ᶠ[E]).submatrix Y.indexEquiv.symm Y.indexEquiv.symm =
      gradedGluedBasis X m u a π * (integralGL E _ k : Matrix _ _ 𝔸ᶠ[E])

variable {V Y} {u : unitary 𝔸ᶠ[E]} {a π : 𝔸ᶠ[E]ˣ}

/-- The defining property of `SpansGluedLattice`, for use without unfolding the definition. -/
theorem spansGluedLattice_iff : V.SpansGluedLattice Y u a π ↔
    ∃ k : GL ((X ⊕ Unit) ⊕ Fin m) (integralAdeles (𝓞 E) E),
      (V.frame.2 : Matrix ι ι 𝔸ᶠ[E]).submatrix Y.indexEquiv.symm Y.indexEquiv.symm =
        gradedGluedBasis X m u a π * (integralGL E _ k : Matrix _ _ 𝔸ᶠ[E]) :=
  Iff.rfl

/-- If `V` spans the glued lattice, a finite adelic vector lies in the closure `x_f Ô^n` of the
lattice of `V` exactly when its coordinates in the glued basis, read in the grading, are integral
finite adeles. -/
theorem SpansGluedLattice.forall_inv_frame_snd_mulVec_mem_integralAdeles_iff
    (hV : V.SpansGluedLattice Y u a π) {vec : ι → 𝔸ᶠ[E]} :
    (∀ i, ((↑V.frame.2⁻¹ : Matrix ι ι 𝔸ᶠ[E]) *ᵥ vec) i ∈ integralAdeles (𝓞 E) E) ↔
      ∀ i, ((gradedGluedBasis X m u a π)⁻¹ *ᵥ (vec ∘ Y.indexEquiv.symm)) i ∈
        integralAdeles (𝓞 E) E := by
  obtain ⟨k, hk⟩ := spansGluedLattice_iff.1 hV
  set e := Y.indexEquiv
  let k' : GL ι 𝔸ᶠ[E] := integralGL E ι (GeneralLinearGroup.reindex _ e.symm k)
  have hx : (V.frame.2 : Matrix ι ι 𝔸ᶠ[E]) = (gradedGluedBasis X m u a π).submatrix e e * k' := by
    have h := congrArg (·.submatrix e e) hk
    simp only [submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id] at h
    rw [h, ← submatrix_mul_equiv _ _ _ e]
    simp [k', integralGL_def, GeneralLinearGroup.reindex_apply, submatrix_map]
  have hB : ((gradedGluedBasis X m u a π).submatrix e e) =
      ((V.frame.2 * k'⁻¹ : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) := by
    rw [Units.val_mul, hx, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.mul_one]
  have hinv : ((gradedGluedBasis X m u a π).submatrix e e)⁻¹ *ᵥ vec =
      (k' : Matrix ι ι 𝔸ᶠ[E]) *ᵥ ((↑V.frame.2⁻¹ : Matrix ι ι 𝔸ᶠ[E]) *ᵥ vec) := by
    rw [hB, ← Matrix.coe_units_inv, _root_.mul_inv_rev, inv_inv, Units.val_mul, mulVec_mulVec]
  rw [← (forall_mulVec_mem_integralAdeles_iff (g := k') ⟨_, rfl⟩), ← hinv, inv_submatrix_equiv,
    ← e.symm.forall_congr_right]
  simp [submatrix_mulVec_equiv, Function.comp_def]

/-- If `V` spans the glued lattice, its lattice consists of the vectors whose coordinates in the
glued basis, read in the grading, are integral finite adeles. -/
theorem SpansGluedLattice.mem_lattice_iff (hV : V.SpansGluedLattice Y u a π) {y : ι → E} :
    y ∈ V.lattice ↔ ∀ i, ((gradedGluedBasis X m u a π)⁻¹ *ᵥ
      (algebraMap E 𝔸ᶠ[E] ∘ y ∘ Y.indexEquiv.symm)) i ∈ integralAdeles (𝓞 E) E :=
  V.mem_lattice_iff.trans hV.forall_inv_frame_snd_mulVec_mem_integralAdeles_iff

/-- **Membership in an odd glued lattice.** Let `V` span the glued lattice for `u`, `a`, `π` along
a grading `Y` with odd string length `m`. Let `vec` have component `x` on `X ⊕ Unit`, coordinate
`u * (π⁻¹ * x (Sum.inr ()) + w)` at the middle string vector, and `0` at all other string vectors.
Then `vec` lies in the closure `x_f Ô^n` of the lattice of `V` if and only if `x` is integral on
`X`, `star π * x (Sum.inr ())` is integral, and `w` is integral. -/
theorem SpansGluedLattice.forall_inv_frame_snd_mulVec_mem_integralAdeles_iff_of_odd
    (hV : V.SpansGluedLattice Y u a π) (hm : Odd m) {x : X ⊕ Unit → 𝔸ᶠ[E]} {w : 𝔸ᶠ[E]}
    {vec : ι → 𝔸ᶠ[E]}
    (h_gradeZero : ∀ i : X ⊕ Unit, vec (Y.indexEquiv.symm (.inl i)) = x i)
    (h_string : ∀ b : Fin m, vec (Y.indexEquiv.symm (.inr b)) =
      if 2 * b.val + 1 = m then (u : 𝔸ᶠ[E]) * (↑π⁻¹ * x (.inr ()) + w) else 0) :
    (∀ i, ((↑V.frame.2⁻¹ : Matrix ι ι 𝔸ᶠ[E]) *ᵥ vec) i ∈ integralAdeles (𝓞 E) E) ↔
      (∀ i : X, x (.inl i) ∈ integralAdeles (𝓞 E) E) ∧
        star (π : 𝔸ᶠ[E]) * x (.inr ()) ∈ integralAdeles (𝓞 E) E ∧
        w ∈ integralAdeles (𝓞 E) E := by
  let y : (X ⊕ Unit) ⊕ Fin m → 𝔸ᶠ[E] :=
    Sum.elim (Sum.elim (fun i ↦ x (.inl i)) fun _ ↦ star (π : 𝔸ᶠ[E]) * x (.inr ()))
      fun b ↦ if 2 * b.val + 1 = m then w else 0
  have h_cancel : star (↑π⁻¹ : 𝔸ᶠ[E]) * star (π : 𝔸ᶠ[E]) = 1 := by
    rw [← star_mul, Units.mul_inv, star_one]
  have h_basis : gradedGluedBasis X m u a π *ᵥ y = vec ∘ Y.indexEquiv.symm := by
    funext i
    rcases i with (i | ⟨⟩) | b
    · simp [gradedGluedBasis_mulVec_inl_inl, y, h_gradeZero]
    · rw [gradedGluedBasis_mulVec_inl_inr_of_odd hm]
      simp [y, h_gradeZero, ← mul_assoc, h_cancel]
    · rw [gradedGluedBasis_mulVec_inr_of_odd hm]
      by_cases hb : 2 * b.val + 1 = m
      · have h_glue : (u : 𝔸ᶠ[E]) * (↑π⁻¹ * star (↑π⁻¹ : 𝔸ᶠ[E])) *
            (star (π : 𝔸ᶠ[E]) * x (.inr ())) = (u : 𝔸ᶠ[E]) * (↑π⁻¹ * x (.inr ())) := by
          rw [mul_assoc, mul_assoc, ← mul_assoc (star (↑π⁻¹ : 𝔸ᶠ[E])), h_cancel, one_mul,
            ← mul_assoc]
        simp only [y, h_string, hb, ↓reduceIte, Sum.elim_inr, Sum.elim_inl, Function.comp_apply,
          h_glue, mul_add]
        exact add_comm _ _
      · simp [y, h_string, hb]
  rw [hV.forall_inv_frame_snd_mulVec_mem_integralAdeles_iff, ← h_basis,
    mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 (isUnit_gradedGluedBasis u a π)),
    one_mulVec]
  constructor
  · intro hy
    refine ⟨fun i ↦ hy (.inl (.inl i)), hy (.inl (.inr ())), ?_⟩
    have hmid := hy (.inr ⟨m / 2, by obtain ⟨r, rfl⟩ := hm; omega⟩)
    simpa [y, Nat.two_mul_div_two_add_one_of_odd hm] using hmid
  · rintro ⟨hx, hlast, hw⟩ ((i | ⟨⟩) | b)
    · exact hx i
    · exact hlast
    · simp only [y, Sum.elim_inr]
      split_ifs
      · exact hw
      · exact zero_mem _

/-- **Integrality of the grade-zero rows for an even glued lattice.** If `V` spans the glued
lattice for `u`, `a`, `π` along a grading `Y` with even string length `m`, then the rows of the
finite frame of `V` at the definite indices `X ⊕ Unit` have integral entries. -/
theorem SpansGluedLattice.gradeZeroRows_apply_mem_integralAdeles
    (hV : V.SpansGluedLattice Y u a π) (hm : Even m) (i : X ⊕ Unit) (j : ι) :
    V.gradeZeroRows Y i j ∈ integralAdeles (𝓞 E) E := by
  obtain ⟨k, hk⟩ := spansGluedLattice_iff.1 hV
  have h := congrFun (congrFun hk (.inl i)) (Y.indexEquiv j)
  simp only [submatrix_apply, Equiv.symm_apply_apply, Matrix.mul_apply,
    gradedGluedBasis_apply_inl_of_even hm, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, integralGL_apply] at h
  rw [gradeZeroRows_apply, h]
  exact (k.val (.inl i) (Y.indexEquiv j)).property

end FramedHermitianSpace

end TauCeti
