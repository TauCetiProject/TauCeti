/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.GluedBasis
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.Grading
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse

/-!
# Hermitian spaces spanning a glued lattice

Let `V = (J, x)` be a hermitian space with an adelic frame over a CM field `E`, graded by `X ⊕ Unit`
(the block `X` and a last vector) and a string of length `m`. `V` *spans the glued lattice* for
`u`, `a`, `π` if, read in the grading, its finite frame is the glued basis
`TauCeti.gradedGluedBasis` times a matrix of `GL_n(Ô)`: the closure `x_f Ô^n` of the lattice of `V`
is then the `Ô`-span of the glued basis, and the lattice of `V` consists of the vectors whose
coordinates in the glued basis are integral. For an even string, the closure is the product of
the integral definite coordinates and the individually scaled integral string coordinates.

## Main definitions

* `TauCeti.FramedHermitianSpace.SpansGluedLattice V Y u a π`: `V` spans the glued lattice for `u`,
  `a`, `π`.

## Main results

*
  `TauCeti.FramedHermitianSpace.SpansGluedLattice.forall_inv_frame_snd_mulVec_mem_integralAdeles_iff`:
  membership of a finite adelic vector in the closure of the lattice of `V`, in the coordinates of
  the glued basis.
* `TauCeti.FramedHermitianSpace.SpansGluedLattice.mem_lattice_iff`: the lattice of `V` in the
  coordinates of the glued basis.
* `SpansGluedLattice.forall_inv_frame_snd_mulVec_mem_integralAdeles_iff_of_even`:
  the line-by-line membership test for the even glued lattice.
*
  `TauCeti.FramedHermitianSpace.SpansGluedLattice.forall_inv_frame_snd_mulVec_mem_integralAdeles_iff_of_odd`:
  for an odd string, membership of a finite adelic vector in the closure of the glued lattice in
  terms of its definite and string coordinates.
* `TauCeti.FramedHermitianSpace.SpansGluedLattice.definiteRows_apply_mem_integralAdeles`: for an
  even string, the definite rows of the finite frame of a space spanning the glued lattice are
  integral.

## References

The predicate is the counterpart of `New.Grading.SpansLattice` in
`grh/src/New/UpperBound/Seesaw/AdmissibleCombinations.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) (revision `72fead1`, Apache 2.0, Copyright 2026
Anthropic, PBC). The odd-string membership test and the integrality of the definite rows are
adapted from `New.Seesaw.inv_xFin_mulVec_mem_of_spansLattice` and
`New.Grading.isIntMatrix_gradeZeroRows` in
`grh/src/New/UpperBound/Seesaw/AdmissibleEvaluation.lean` of the same repository.
The even membership formula follows the string-line descriptions in
`grh/src/New/UpperBound/Seesaw/StandardLines.lean` of the same repository.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

namespace FramedHermitianSpace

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
  have hx : (V.frame.2 : Matrix ι ι 𝔸ᶠ[E]) = (gradedGluedBasis X m u a π).submatrix e e *
      (integralGL E ι (GeneralLinearGroup.reindex _ e.symm k) : Matrix ι ι 𝔸ᶠ[E]) := by
    have h := congrArg (·.submatrix e e) hk
    simp only [submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id] at h
    rw [h, ← submatrix_mul_equiv _ _ _ e]
    simp [integralGL_def, GeneralLinearGroup.reindex_apply, submatrix_map]
  rw [forall_inv_mulVec_mem_integralAdeles_iff_of_eq_mul ⟨_, rfl⟩ hx,
    inv_submatrix_equiv, ← e.symm.forall_congr_right]
  simp [submatrix_mulVec_equiv, Function.comp_def]

/-- If `V` spans the glued lattice, its lattice consists of the vectors whose coordinates in the
glued basis, read in the grading, are integral finite adeles. -/
theorem SpansGluedLattice.mem_lattice_iff (hV : V.SpansGluedLattice Y u a π) {y : ι → E} :
    y ∈ V.lattice ↔ ∀ i, ((gradedGluedBasis X m u a π)⁻¹ *ᵥ
      (algebraMap E 𝔸ᶠ[E] ∘ y ∘ Y.indexEquiv.symm)) i ∈ integralAdeles (𝓞 E) E :=
  V.mem_lattice_iff.trans hV.forall_inv_frame_snd_mulVec_mem_integralAdeles_iff

/-- **Membership in an even glued lattice.** If `V` spans the glued lattice for `u`, `a`, `π`
along a grading `Y` of even string length `m`, an adelic vector lies in the lattice closure if and
only if its definite coordinates are integral and its string coordinates are integral multiples
of `u * a⁻¹` in the first half and `u * star a` in the second half. -/
theorem SpansGluedLattice.forall_inv_frame_snd_mulVec_mem_integralAdeles_iff_of_even
    (hV : V.SpansGluedLattice Y u a π) (hm : Even m) {vec : ι → 𝔸ᶠ[E]} :
    (∀ i, ((↑V.frame.2⁻¹ : Matrix ι ι 𝔸ᶠ[E]) *ᵥ vec) i ∈
        integralAdeles (𝓞 E) E) ↔
      (∀ i : X ⊕ Unit, vec (Y.indexEquiv.symm (.inl i)) ∈ integralAdeles (𝓞 E) E) ∧
        ∀ b : Fin m, ∃ t ∈ integralAdeles (𝓞 E) E,
          vec (Y.indexEquiv.symm (.inr b)) =
            ((u : 𝔸ᶠ[E]) * (if b.val < m / 2 then ↑a⁻¹ else star (a : 𝔸ᶠ[E]))) * t := by
  let B := gradedGluedBasis X m u a π
  let v := vec ∘ Y.indexEquiv.symm
  let d (b : Fin m) : 𝔸ᶠ[E] :=
    (u : 𝔸ᶠ[E]) * (if b.val < m / 2 then ↑a⁻¹ else star (a : 𝔸ᶠ[E]))
  have hdet : IsUnit B.det := (isUnit_iff_isUnit_det B).1 (isUnit_gradedGluedBasis u a π)
  have hcoords (y : (X ⊕ Unit) ⊕ Fin m → 𝔸ᶠ[E]) : B *ᵥ y = v ↔
      (∀ i : X ⊕ Unit, y (.inl i) = v (.inl i)) ∧
        ∀ b : Fin m, d b * y (.inr b) = v (.inr b) := by
    dsimp only [B]
    rw [gradedGluedBasis_eq_diagonal_of_even hm, funext_iff, Sum.forall]
    simp only [mulVec_diagonal, one_mul, d]
  rw [hV.forall_inv_frame_snd_mulVec_mem_integralAdeles_iff]
  -- Use the local names for the glued basis and the reordered vector.
  change (∀ i, (B⁻¹ *ᵥ v) i ∈ integralAdeles (𝓞 E) E) ↔ _
  constructor
  · intro hy
    obtain ⟨hl, hr⟩ := (hcoords (B⁻¹ *ᵥ v)).1 (mulVec_nonsing_inv_mulVec hdet v)
    refine ⟨fun i ↦ ?_, fun b ↦ ⟨_, hy (.inr b), (hr b).symm⟩⟩
    have hi : v (.inl i) ∈ integralAdeles (𝓞 E) E := by
      rw [← hl i]
      exact hy (.inl i)
    simpa only [v, Function.comp_apply] using hi
  · rintro ⟨hl, hr⟩
    choose w hw hEq using hr
    let y : (X ⊕ Unit) ⊕ Fin m → 𝔸ᶠ[E] := Sum.elim (v ∘ Sum.inl) w
    have hBy : B *ᵥ y = v := by
      refine (hcoords y).2 ⟨?_, ?_⟩
      · intro i
        simp only [y, Sum.elim_inl, Function.comp_apply]
      · intro b
        simpa only [y, v, d, Sum.elim_inr, Function.comp_apply] using (hEq b).symm
    rw [← hBy, nonsing_inv_mulVec_mulVec hdet y, Sum.forall]
    simpa only [y, v, Sum.elim_inl, Sum.elim_inr, Function.comp_apply] using And.intro hl hw

/-- **Membership in an odd glued lattice.** Let `V` span the glued lattice for `u`, `a`, `π` along
a grading `Y` with odd string length `m`. Let `vec` have component `x` on `X ⊕ Unit` and string
coordinates `u * (π⁻¹ * x (Sum.inr ()) + w b)` at the middle string vector `2 * b + 1 = m` and
`u * w b` at all other string vectors. Then `vec` lies in the closure `x_f Ô^n` of the lattice of
`V` if and only if `x` is integral on `X`, `star π * x (Sum.inr ())` is integral, and `w` is
integral on `Fin m`. -/
theorem SpansGluedLattice.forall_inv_frame_snd_mulVec_mem_integralAdeles_iff_of_odd
    (hV : V.SpansGluedLattice Y u a π) (hm : Odd m) {x : X ⊕ Unit → 𝔸ᶠ[E]} {w : Fin m → 𝔸ᶠ[E]}
    {vec : ι → 𝔸ᶠ[E]}
    (h_definite : ∀ i : X ⊕ Unit, vec (Y.indexEquiv.symm (.inl i)) = x i)
    (h_string : ∀ b : Fin m, vec (Y.indexEquiv.symm (.inr b)) =
      (u : 𝔸ᶠ[E]) * ((if 2 * b.val + 1 = m then ↑π⁻¹ * x (.inr ()) else 0) + w b)) :
    (∀ i, ((↑V.frame.2⁻¹ : Matrix ι ι 𝔸ᶠ[E]) *ᵥ vec) i ∈ integralAdeles (𝓞 E) E) ↔
      (∀ i : X, x (.inl i) ∈ integralAdeles (𝓞 E) E) ∧
        star (π : 𝔸ᶠ[E]) * x (.inr ()) ∈ integralAdeles (𝓞 E) E ∧
        ∀ b : Fin m, w b ∈ integralAdeles (𝓞 E) E := by
  let y : (X ⊕ Unit) ⊕ Fin m → 𝔸ᶠ[E] :=
    Sum.elim (Sum.elim (fun i ↦ x (.inl i)) fun _ ↦ star (π : 𝔸ᶠ[E]) * x (.inr ())) w
  have h_cancel : star (↑π⁻¹ : 𝔸ᶠ[E]) * (star (π : 𝔸ᶠ[E]) * x (.inr ())) = x (.inr ()) := by
    simpa [Units.coe_star_inv, Units.coe_star] using (star π).inv_mul_cancel_left (x (.inr ()))
  have h_basis : gradedGluedBasis X m u a π *ᵥ y = vec ∘ Y.indexEquiv.symm := by
    funext i
    rcases i with (i | ⟨⟩) | b
    · simp [y, h_definite]
    · rw [gradedGluedBasis_mulVec_inl_inr_of_odd hm]
      simp [y, h_definite, h_cancel]
    · rw [gradedGluedBasis_mulVec_inr_of_odd hm]
      by_cases hb : 2 * b.val + 1 = m
      · have h_glue : (u : 𝔸ᶠ[E]) * (↑π⁻¹ * star (↑π⁻¹ : 𝔸ᶠ[E])) *
            (star (π : 𝔸ᶠ[E]) * x (.inr ())) = (u : 𝔸ᶠ[E]) * (↑π⁻¹ * x (.inr ())) := by
          rw [mul_assoc, mul_assoc, h_cancel]
        simp only [y, h_string, hb, ↓reduceIte, Sum.elim_inr, Sum.elim_inl, Function.comp_apply,
          h_glue, mul_add]
        exact add_comm _ _
      · simp [y, h_string, hb]
  rw [hV.forall_inv_frame_snd_mulVec_mem_integralAdeles_iff, ← h_basis,
    nonsing_inv_mulVec_mulVec ((isUnit_iff_isUnit_det _).1 (isUnit_gradedGluedBasis u a π))]
  simp [y, Sum.forall, and_assoc]

/-- **Integrality of the definite rows for an even glued lattice.** If `V` spans the glued
lattice for `u`, `a`, `π` along a grading `Y` with even string length `m`, then the rows of the
finite frame of `V` at the definite indices `X ⊕ Unit` have integral entries. -/
theorem SpansGluedLattice.definiteRows_apply_mem_integralAdeles
    (hV : V.SpansGluedLattice Y u a π) (hm : Even m) (i : X ⊕ Unit) (j : ι) :
    V.definiteRows Y i j ∈ integralAdeles (𝓞 E) E := by
  obtain ⟨k, hk⟩ := spansGluedLattice_iff.1 hV
  have h := congrFun (congrFun hk (.inl i)) (Y.indexEquiv j)
  simp only [submatrix_apply, Equiv.symm_apply_apply, Matrix.mul_apply,
    gradedGluedBasis_apply_inl_of_even hm, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, integralGL_apply] at h
  rw [definiteRows_apply, h]
  exact (k.val (.inl i) (Y.indexEquiv j)).property

end FramedHermitianSpace

end TauCeti
