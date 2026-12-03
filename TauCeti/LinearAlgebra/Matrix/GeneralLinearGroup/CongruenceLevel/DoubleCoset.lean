/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.CongruenceLevel
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
public import TauCeti.NumberTheory.HeckeRing.GLn.FractionRing
import TauCeti.GroupTheory.DoubleCoset.RightCoset
-- the swap `diag(π, 1) ↦ diag(1, π)` is used only inside the `T_v` proofs
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer

/-!
# Right coset decompositions of the double coset of `diag(π, 1)`

Let `R` be a commutative ring, `K` a commutative `R`-algebra into which `R` injects, and `ϖ ∈ R`
an element whose image `π` in `K` is a unit: for instance the valuation ring of a
nonarchimedean local field, a uniformizer, and the fraction field. Inside `GL₂(K)` consider the
images of the congruence levels `K₀(ρ)` and `K₁(ρ)` of `GL₂(R)` (`TauCeti.GL2K0`,
`TauCeti.GL2K1`) for `ρ ∈ R`, and the element `η = diag(π, 1)`. This file computes the right
cosets `U x` making up the double coset `U η U` for these levels `U`. They index the Hecke
operators that act on the right on forms of level `U`, `φ ↦ ∑ φ ∣ x`: the operator `U_v` at the
levels `K₀(ϖᵗ)` and `K₁(ϖᵗ)` with `t ≥ 1`, and the operator `T_v` at the maximal level `GL₂(R)`.

The representatives are the lower triangular matrices `x_c = !![π, 0; c, 1] = η !![1, 0; c, 1]`
(`TauCeti.lowerTriRep`). The computation rests on conjugation by `η`: for `w ∈ GL₂(R)`, the matrix
`η w η⁻¹` has entries `w₀₀, ϖ w₀₁, w₁₀ / ϖ, w₁₁`, so it lies in `K₀(I)` exactly when
`w₁₀ ∈ ϖ I` (`TauCeti.diagGL_mul_map_mul_inv_mem_map_GL2K0_iff`). In particular
`U ∩ η⁻¹ U η` is cut out by `w₁₀ ∈ ϖ ρ R`.

* **The operator `U_v`.** If `ϖ ∣ ρ` and the residues modulo `ϖ` of a family `α i` enumerate
  `R ⧸ ϖ`, then `U η U` is the disjoint union of the right cosets `U x_{ρ α i}`, for `U` the image
  of `K₀(ρ)` (`TauCeti.GL2K0.doubleCoset_diagGL_eq_iUnion_rightCoset_lowerTriRep`,
  `TauCeti.GL2K0.pairwise_disjoint_rightCoset_lowerTriRep`) and for `U` the image of `K₁(ρ)`
  (the same names in `TauCeti.GL2K1`). Covering needs only that every residue occurs, and
  disjointness only that residues are distinct and `ρ` is a nonzerodivisor; any section of
  `R → R ⧸ ϖ` may be used. Over a local field with residue field of `q` elements and `ρ = ϖᵗ`,
  `t ≥ 1`, these are the `q` cosets `U !![π, 0; ϖᵗ α, 1]`.
* **The operator `T_v`.** If `ϖ R` is maximal, then `GL₂(R) η GL₂(R)` is the union of the cosets
  `GL₂(R) x_{α i}` and `GL₂(R) diag(1, π)`
  (`TauCeti.doubleCoset_diagGL_eq_iUnion_rightCoset_lowerTriRep_union_rightCoset`), which are
  pairwise disjoint when the residues of `α` are distinct and `ϖ` is not a unit
  (`TauCeti.pairwise_disjoint_rightCoset_lowerTriRep`,
  `TauCeti.disjoint_rightCoset_lowerTriRep_rightCoset_diagGL`): `q + 1` cosets over a local
  field. At level `K₀(ϖᵗ)` with `t ≥ 1` there are `q` cosets instead, so `U_v` is not the
  specialisation of `T_v` to a deeper level.

The central element `π` normalizes every level, so its double coset is the single coset `U π`
(`DoubleCoset.doubleCoset_eq_rightCoset_of_mem_normalizer`).

## References

* D. Jacobs, *Slopes of compact Hecke operators*, PhD thesis, Imperial College London (2003),
  §1.6, for the operator `U_p` as a sum over right coset representatives, over `ℚ`.
* F. Diamond and J. Shurman, *A First Course in Modular Forms*, GTM 228, §5.2, for the
  decomposition of `Γ diag(1, p) Γ` into right cosets.
-/

public section

open Function Matrix MulOpposite DoubleCoset
open scoped Pointwise

namespace TauCeti

variable {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]

/-! ### The representatives -/

/-- The lower triangular matrix `!![π, 0; c, 1]` of `GL₂(K)`, for a unit `π` of `K` and `c ∈ R`,
written as `diag(π, 1) !![1, 0; c, 1]`. With `c = ϖᵗ α` for `α` running over representatives of
the residues modulo `ϖ`, these are the right coset representatives of the double coset of
`diag(π, 1)` at the levels `K₀(ϖᵗ)` and `K₁(ϖᵗ)`. -/
def lowerTriRep (π : Kˣ) (c : R) : GL (Fin 2) K :=
  diagGL ![π, 1] * GeneralLinearGroup.map (algebraMap R K)
    (transvectionUnit (one_ne_zero : (1 : Fin 2) ≠ 0) c)

/-- `TauCeti.lowerTriRep π c` is `diag(π, 1) !![1, 0; c, 1]`. -/
theorem lowerTriRep_def (π : Kˣ) (c : R) :
    lowerTriRep π c = diagGL ![π, 1] * GeneralLinearGroup.map (algebraMap R K)
      (transvectionUnit (one_ne_zero : (1 : Fin 2) ≠ 0) c) :=
  (rfl)

/-- The matrix of `TauCeti.lowerTriRep π c` is `!![π, 0; c, 1]`. -/
@[simp]
theorem coe_lowerTriRep (π : Kˣ) (c : R) :
    (lowerTriRep π c : Matrix (Fin 2) (Fin 2) K) = !![(π : K), 0; algebraMap R K c, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lowerTriRep_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transvection]

/-- Two representatives differ by the conjugate under `diag(π, 1)` of a lower unipotent matrix:
`x_c x_{c'}⁻¹ = diag(π, 1) !![1, 0; c - c', 1] diag(π, 1)⁻¹`. -/
theorem lowerTriRep_mul_inv_lowerTriRep (π : Kˣ) (c c' : R) :
    lowerTriRep π c * (lowerTriRep π c')⁻¹ =
      diagGL ![π, 1] * GeneralLinearGroup.map (algebraMap R K)
        (transvectionUnit (one_ne_zero : (1 : Fin 2) ≠ 0) (c - c')) * (diagGL ![π, 1])⁻¹ := by
  rw [lowerTriRep_def, lowerTriRep_def, _root_.mul_inv_rev, ← map_inv, transvectionUnit_inv,
    sub_eq_add_neg, transvectionUnit_add, map_mul]
  simp only [mul_assoc]

/-! ### Conjugation by `diag(π, 1)` -/

variable [FaithfulSMul R K] {ϖ : R} {π : Kˣ}

/-- **Conjugating an integral matrix by `diag(π, 1)`.** For `w, w' ∈ GL₂(R)`, the image of `w'`
in `GL₂(K)` is `diag(π, 1) w diag(π, 1)⁻¹` exactly when `w'` has entries
`w₀₀, ϖ w₀₁, w₁₀ / ϖ, w₁₁`. -/
theorem map_eq_diagGL_mul_map_mul_inv_iff (hπ : algebraMap R K ϖ = π)
    {w w' : GL (Fin 2) R} :
    GeneralLinearGroup.map (algebraMap R K) w' =
        diagGL ![π, 1] * GeneralLinearGroup.map (algebraMap R K) w * (diagGL ![π, 1])⁻¹ ↔
      (w' : Matrix (Fin 2) (Fin 2) R) 0 0 = (w : Matrix (Fin 2) (Fin 2) R) 0 0 ∧
      (w' : Matrix (Fin 2) (Fin 2) R) 0 1 = ϖ * (w : Matrix (Fin 2) (Fin 2) R) 0 1 ∧
      ϖ * (w' : Matrix (Fin 2) (Fin 2) R) 1 0 = (w : Matrix (Fin 2) (Fin 2) R) 1 0 ∧
      (w' : Matrix (Fin 2) (Fin 2) R) 1 1 = (w : Matrix (Fin 2) (Fin 2) R) 1 1 := by
  have hinj := FaithfulSMul.algebraMap_injective R K
  rw [GeneralLinearGroup.ext_iff]
  have hconj (a : K) : (π : K) * a * ((π⁻¹ : Kˣ) : K) = a := by
    rw [mul_comm (π : K), Units.mul_inv_cancel_right]
  have h10 (a b : R) : algebraMap R K a = algebraMap R K b * ((π⁻¹ : Kˣ) : K) ↔ ϖ * a = b := by
    rw [Units.eq_mul_inv_iff_mul_eq, mul_comm, ← hπ, ← map_mul, hinj.eq_iff]
  simp only [Fin.forall_fin_two, diagGL_mul_mul_inv_apply, GeneralLinearGroup.map_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_one, inv_one, one_mul, mul_one, hconj]
  simp only [h10, ← hπ, ← map_mul, hinj.eq_iff, and_assoc]

/-- If `ϖ c` is the lower left entry of `w ∈ GL₂(R)`, then `diag(π, 1) w diag(π, 1)⁻¹` is the
image of a matrix of `GL₂(R)` with lower row `(c, w₁₁)`. -/
private theorem exists_map_eq_diagGL_mul_map_mul_inv (hπ : algebraMap R K ϖ = π) {w : GL (Fin 2) R}
    {c : R} (hc : ϖ * c = (w : Matrix (Fin 2) (Fin 2) R) 1 0) :
    ∃ w' : GL (Fin 2) R, GeneralLinearGroup.map (algebraMap R K) w' =
        diagGL ![π, 1] * GeneralLinearGroup.map (algebraMap R K) w * (diagGL ![π, 1])⁻¹ ∧
      (w' : Matrix (Fin 2) (Fin 2) R) 1 0 = c ∧
      (w' : Matrix (Fin 2) (Fin 2) R) 1 1 = (w : Matrix (Fin 2) (Fin 2) R) 1 1 := by
  set A := (w : Matrix (Fin 2) (Fin 2) R)
  have hdet : (!![A 0 0, ϖ * A 0 1; c, A 1 1] : Matrix (Fin 2) (Fin 2) R).det = A.det := by
    rw [Matrix.det_fin_two_of, Matrix.det_fin_two, ← hc]
    ring
  refine ⟨GeneralLinearGroup.mk'' !![A 0 0, ϖ * A 0 1; c, A 1 1]
    (by rw [hdet]; exact isUnits_det_units w), ?_, rfl, rfl⟩
  exact (map_eq_diagGL_mul_map_mul_inv_iff hπ).mpr ⟨rfl, rfl, hc, rfl⟩

/-- **Conjugation into `K₀(I)`.** For `w ∈ GL₂(R)`, the conjugate `diag(π, 1) w diag(π, 1)⁻¹` lies
in the image of `K₀(I)` in `GL₂(K)` exactly when the lower left entry of `w` lies in `ϖ I`. -/
theorem diagGL_mul_map_mul_inv_mem_map_GL2K0_iff (hπ : algebraMap R K ϖ = π) (I : Ideal R)
    (w : GL (Fin 2) R) :
    diagGL ![π, 1] * GeneralLinearGroup.map (algebraMap R K) w * (diagGL ![π, 1])⁻¹ ∈
        (GL2K0 I).map (GeneralLinearGroup.map (algebraMap R K)) ↔
      (w : Matrix (Fin 2) (Fin 2) R) 1 0 ∈ Ideal.span {ϖ} * I := by
  rw [Ideal.mem_span_singleton_mul]
  constructor
  · rintro ⟨w', hw', h⟩
    exact ⟨_, GL2K0.mem_iff.mp hw', ((map_eq_diagGL_mul_map_mul_inv_iff hπ).mp h).2.2.1⟩
  · rintro ⟨c, hc, h10⟩
    obtain ⟨w', h, h'10, -⟩ := exists_map_eq_diagGL_mul_map_mul_inv hπ h10
    exact ⟨w', GL2K0.mem_iff.mpr (h'10 ▸ hc), h⟩

/-- **Conjugation into `K₁(I)`.** For `w ∈ GL₂(R)`, the conjugate `diag(π, 1) w diag(π, 1)⁻¹` lies
in the image of `K₁(I)` in `GL₂(K)` exactly when the lower left entry of `w` lies in `ϖ I` and its
lower right entry is `1` modulo `I`. -/
theorem diagGL_mul_map_mul_inv_mem_map_GL2K1_iff (hπ : algebraMap R K ϖ = π) (I : Ideal R)
    (w : GL (Fin 2) R) :
    diagGL ![π, 1] * GeneralLinearGroup.map (algebraMap R K) w * (diagGL ![π, 1])⁻¹ ∈
        (GL2K1 I).map (GeneralLinearGroup.map (algebraMap R K)) ↔
      (w : Matrix (Fin 2) (Fin 2) R) 1 0 ∈ Ideal.span {ϖ} * I ∧
        (w : Matrix (Fin 2) (Fin 2) R) 1 1 - 1 ∈ I := by
  rw [Ideal.mem_span_singleton_mul]
  constructor
  · rintro ⟨w', hw', h⟩
    obtain ⟨-, -, h10, h11⟩ := (map_eq_diagGL_mul_map_mul_inv_iff hπ).mp h
    exact ⟨⟨_, (GL2K1.mem_iff.mp hw').1, h10⟩, h11 ▸ (GL2K1.mem_iff.mp hw').2⟩
  · rintro ⟨⟨c, hc, h10⟩, h11⟩
    obtain ⟨w', h, h'10, h'11⟩ := exists_map_eq_diagGL_mul_map_mul_inv hπ h10
    exact ⟨w', GL2K1.mem_iff.mpr ⟨h'10 ▸ hc, h'11 ▸ h11⟩, h⟩

/-- **Conjugation into `GL₂(R)`.** For `w ∈ GL₂(R)`, the conjugate `diag(π, 1) w diag(π, 1)⁻¹`
lies in the image of `GL₂(R)` exactly when `ϖ` divides the lower left entry of `w`. -/
theorem diagGL_mul_map_mul_inv_mem_integralGL_iff (hπ : algebraMap R K ϖ = π)
    (w : GL (Fin 2) R) :
    diagGL ![π, 1] * GeneralLinearGroup.map (algebraMap R K) w * (diagGL ![π, 1])⁻¹ ∈
        HeckeRing.GLn.integralGL R K (Fin 2) ↔
      ϖ ∣ (w : Matrix (Fin 2) (Fin 2) R) 1 0 := by
  rw [HeckeRing.GLn.integralGL, MonoidHom.range_eq_map, ← GL2K0_top,
    diagGL_mul_map_mul_inv_mem_map_GL2K0_iff hπ, Ideal.mul_top, Ideal.mem_span_singleton]

/-! ### The operator `U_v` at the levels `K₀(ρ)` and `K₁(ρ)` -/

variable {ι : Type*} {ρ : R} {α : ι → R}

/-- If the lower right entry of `w ∈ GL₂(R)` is a unit modulo `ϖ` and its lower left entry is
`r ρ`, then for some `i` the matrix `w !![1, 0; ρ α i, 1]⁻¹` has lower left entry in `ϖ ρ R`:
take `α i ≡ r / w₁₁` modulo `ϖ`. -/
private theorem exists_lowerLeft_mul_transvectionUnit_mem_of_isUnit
    (hα : Surjective fun i ↦ Ideal.Quotient.mk (Ideal.span {ϖ}) (α i)) {w : GL (Fin 2) R}
    {r : R} (hr : r * ρ = (w : Matrix (Fin 2) (Fin 2) R) 1 0)
    (hu : IsUnit (Ideal.Quotient.mk (Ideal.span {ϖ}) ((w : Matrix (Fin 2) (Fin 2) R) 1 1))) :
    ∃ i, ((w * transvectionUnit (one_ne_zero : (1 : Fin 2) ≠ 0) (-(ρ * α i)) : GL (Fin 2) R) :
      Matrix (Fin 2) (Fin 2) R) 1 0 ∈ Ideal.span {ϖ} * Ideal.span {ρ} := by
  set mk := Ideal.Quotient.mk (Ideal.span {ϖ})
  obtain ⟨i, hi⟩ := hα (mk r * ↑hu.unit⁻¹)
  have hs : mk (r - (w : Matrix (Fin 2) (Fin 2) R) 1 1 * α i) = 0 := by
    simp only [map_sub, map_mul, hi]
    rw [mul_left_comm, IsUnit.mul_val_inv, mul_one, sub_self]
  obtain ⟨s, hs⟩ := (Ideal.Quotient.eq_zero_iff_dvd _ _).mp hs
  refine ⟨i, Ideal.mem_span_singleton_mul.mpr ⟨ρ * s, Ideal.mul_mem_right _ _
    (Ideal.mem_span_singleton_self ρ), ?_⟩⟩
  simp only [coe_mul_transvectionUnit_apply, ↓reduceIte]
  linear_combination hr - ρ * hs

/-- On `K₀(ρ)` with `ϖ ∣ ρ` the lower right entry is a unit modulo `ϖ`, so
`exists_lowerLeft_mul_transvectionUnit_mem_of_isUnit` applies. -/
private theorem exists_lowerLeft_mul_transvectionUnit_mem (hρ : ϖ ∣ ρ)
    (hα : Surjective fun i ↦ Ideal.Quotient.mk (Ideal.span {ϖ}) (α i)) {w : GL (Fin 2) R}
    (hw : w ∈ GL2K0 (Ideal.span {ρ})) :
    ∃ i, ((w * transvectionUnit (one_ne_zero : (1 : Fin 2) ≠ 0) (-(ρ * α i)) : GL (Fin 2) R) :
      Matrix (Fin 2) (Fin 2) R) 1 0 ∈ Ideal.span {ϖ} * Ideal.span {ρ} := by
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (GL2K0.mem_iff.mp hw)
  refine exists_lowerLeft_mul_transvectionUnit_mem_of_isUnit hα hr ?_
  -- the lower right entry is a unit modulo `ϖ`, because the lower left entry vanishes there
  have hdet := (isUnits_det_units w).map (Ideal.Quotient.mk (Ideal.span {ϖ}))
  have hc : Ideal.Quotient.mk (Ideal.span {ϖ}) ((w : Matrix (Fin 2) (Fin 2) R) 1 0) = 0 :=
    (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr (by rw [← hr]; exact dvd_mul_of_dvd_right hρ r)
  rw [Matrix.det_fin_two, map_sub, map_mul, map_mul, hc, mul_zero, sub_zero] at hdet
  exact isUnit_of_mul_isUnit_right hdet

/-- **The right cosets of the `U_v` double coset at level `K₀(ρ)`.** If `ϖ ∣ ρ` and every residue
modulo `ϖ` is the residue of some `α i`, then for `U` the image of `K₀(ρ)` in `GL₂(K)`, the double
coset `U diag(π, 1) U` is the union of the right cosets `U !![π, 0; ρ α i, 1]`. -/
theorem GL2K0.doubleCoset_diagGL_eq_iUnion_rightCoset_lowerTriRep (hπ : algebraMap R K ϖ = π)
    (hρ : ϖ ∣ ρ) (hα : Surjective fun i ↦ Ideal.Quotient.mk (Ideal.span {ϖ}) (α i)) :
    doubleCoset (diagGL ![π, 1])
        ((GL2K0 (Ideal.span {ρ})).map (GeneralLinearGroup.map (algebraMap R K)) :
          Set (GL (Fin 2) K))
        ((GL2K0 (Ideal.span {ρ})).map (GeneralLinearGroup.map (algebraMap R K))) =
      ⋃ i, op (lowerTriRep π (ρ * α i)) •
        ((GL2K0 (Ideal.span {ρ})).map (GeneralLinearGroup.map (algebraMap R K)) :
          Set (GL (Fin 2) K)) := by
  refine Subgroup.doubleCoset_eq_iUnion_rightCosets _ _ (fun i ↦ mem_doubleCoset.mpr
    ⟨1, Subgroup.one_mem _, _, ⟨transvectionUnit (one_ne_zero : (1 : Fin 2) ≠ 0) (ρ * α i),
      GL2K0.mem_iff.mpr ?_, rfl⟩, by rw [one_mul, lowerTriRep_def]⟩) ?_
  · simpa using Ideal.mul_mem_right (α i) _ (Ideal.mem_span_singleton_self ρ)
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨i, hi⟩ := exists_lowerLeft_mul_transvectionUnit_mem hρ hα hw
    refine ⟨i, ?_⟩
    rw [lowerTriRep_def, _root_.mul_inv_rev, ← map_inv, transvectionUnit_inv, ← mul_assoc,
      mul_assoc _ (GeneralLinearGroup.map _ w), ← map_mul]
    exact (diagGL_mul_map_mul_inv_mem_map_GL2K0_iff hπ _ _).mpr hi

/-- **The right cosets of the `U_v` double coset at level `K₀(ρ)` are distinct.** If `ρ` is a
nonzerodivisor and the `α i` have distinct residues modulo `ϖ`, then for `U` the image of `K₀(ρ)`
in `GL₂(K)` the right cosets `U !![π, 0; ρ α i, 1]` are pairwise disjoint. -/
theorem GL2K0.pairwise_disjoint_rightCoset_lowerTriRep (hπ : algebraMap R K ϖ = π)
    (hρ : ρ ∈ nonZeroDivisors R)
    (hα : Injective fun i ↦ Ideal.Quotient.mk (Ideal.span {ϖ}) (α i)) :
    Pairwise (Disjoint on fun i ↦ op (lowerTriRep π (ρ * α i)) •
      ((GL2K0 (Ideal.span {ρ})).map (GeneralLinearGroup.map (algebraMap R K)) :
        Set (GL (Fin 2) K))) := by
  refine Subgroup.pairwise_disjoint_rightCoset _ fun i j hij ↦ hα ?_
  rw [lowerTriRep_mul_inv_lowerTriRep, diagGL_mul_map_mul_inv_mem_map_GL2K0_iff hπ,
    coe_transvectionUnit_apply_same, Ideal.mem_span_singleton_mul] at hij
  obtain ⟨_, hc, h⟩ := hij
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hc
  refine Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton'.mpr ⟨c, ?_⟩)
  refine (sub_eq_zero.mp ((mul_right_mem_nonZeroDivisors_eq_zero_iff hρ).mp ?_)).symm
  linear_combination -h

/-- **The right cosets of the `U_v` double coset at level `K₁(ρ)`.** If `ϖ ∣ ρ` and every residue
modulo `ϖ` is the residue of some `α i`, then for `U` the image of `K₁(ρ)` in `GL₂(K)`, the double
coset `U diag(π, 1) U` is the union of the right cosets `U !![π, 0; ρ α i, 1]`. -/
theorem GL2K1.doubleCoset_diagGL_eq_iUnion_rightCoset_lowerTriRep (hπ : algebraMap R K ϖ = π)
    (hρ : ϖ ∣ ρ) (hα : Surjective fun i ↦ Ideal.Quotient.mk (Ideal.span {ϖ}) (α i)) :
    doubleCoset (diagGL ![π, 1])
        ((GL2K1 (Ideal.span {ρ})).map (GeneralLinearGroup.map (algebraMap R K)) :
          Set (GL (Fin 2) K))
        ((GL2K1 (Ideal.span {ρ})).map (GeneralLinearGroup.map (algebraMap R K))) =
      ⋃ i, op (lowerTriRep π (ρ * α i)) •
        ((GL2K1 (Ideal.span {ρ})).map (GeneralLinearGroup.map (algebraMap R K)) :
          Set (GL (Fin 2) K)) := by
  refine Subgroup.doubleCoset_eq_iUnion_rightCosets _ _ (fun i ↦ mem_doubleCoset.mpr
    ⟨1, Subgroup.one_mem _, _, ⟨transvectionUnit (one_ne_zero : (1 : Fin 2) ≠ 0) (ρ * α i),
      GL2K1.mem_iff.mpr ⟨?_, by simp [Matrix.transvection]⟩, rfl⟩,
      by rw [one_mul, lowerTriRep_def]⟩) ?_
  · simpa using Ideal.mul_mem_right (α i) _ (Ideal.mem_span_singleton_self ρ)
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨i, hi⟩ := exists_lowerLeft_mul_transvectionUnit_mem hρ hα (GL2K1.le_GL2K0 _ hw)
    refine ⟨i, ?_⟩
    rw [lowerTriRep_def, _root_.mul_inv_rev, ← map_inv, transvectionUnit_inv, ← mul_assoc,
      mul_assoc _ (GeneralLinearGroup.map _ w), ← map_mul]
    refine (diagGL_mul_map_mul_inv_mem_map_GL2K1_iff hπ _ _).mpr ⟨hi, ?_⟩
    simpa [coe_mul_transvectionUnit_apply] using (GL2K1.mem_iff.mp hw).2

/-- **The right cosets of the `U_v` double coset at level `K₁(ρ)` are distinct.** If `ρ` is a
nonzerodivisor and the `α i` have distinct residues modulo `ϖ`, then for `U` the image of `K₁(ρ)`
in `GL₂(K)` the right cosets `U !![π, 0; ρ α i, 1]` are pairwise disjoint. -/
theorem GL2K1.pairwise_disjoint_rightCoset_lowerTriRep (hπ : algebraMap R K ϖ = π)
    (hρ : ρ ∈ nonZeroDivisors R)
    (hα : Injective fun i ↦ Ideal.Quotient.mk (Ideal.span {ϖ}) (α i)) :
    Pairwise (Disjoint on fun i ↦ op (lowerTriRep π (ρ * α i)) •
      ((GL2K1 (Ideal.span {ρ})).map (GeneralLinearGroup.map (algebraMap R K)) :
        Set (GL (Fin 2) K))) := fun _ _ hij ↦
  (GL2K0.pairwise_disjoint_rightCoset_lowerTriRep hπ hρ hα hij).mono
    (Set.smul_set_mono (Subgroup.map_mono (GL2K1.le_GL2K0 _)))
    (Set.smul_set_mono (Subgroup.map_mono (GL2K1.le_GL2K0 _)))

/-! ### The operator `T_v` at the maximal level `GL₂(R)` -/

omit [FaithfulSMul R K] in
/-- `diag(1, π)` is the conjugate of `diag(π, 1)` by the permutation matrix of the swap. -/
private theorem diagGL_one_pi_eq (π : Kˣ) :
    diagGL ![1, π] = GeneralLinearGroup.map (algebraMap R K)
        (permutationGL (Equiv.swap (0 : Fin 2) 1)) * diagGL ![π, 1] *
      (GeneralLinearGroup.map (algebraMap R K) (permutationGL (Equiv.swap (0 : Fin 2) 1)))⁻¹ := by
  rw [map_permutationGL, permutationGL_mul_diagGL_mul_inv]
  congr 1
  funext i
  fin_cases i <;> simp

/-- **The right cosets of the `T_v` double coset.** If `ϖ R` is a maximal ideal and every residue
modulo `ϖ` is the residue of some `α i`, then for `U` the image of `GL₂(R)` in `GL₂(K)`, the
double coset `U diag(π, 1) U` is the union of the right cosets `U !![π, 0; α i, 1]` and
`U diag(1, π)`. -/
theorem doubleCoset_diagGL_eq_iUnion_rightCoset_lowerTriRep_union_rightCoset
    [(Ideal.span {ϖ}).IsMaximal] (hπ : algebraMap R K ϖ = π)
    (hα : Surjective fun i ↦ Ideal.Quotient.mk (Ideal.span {ϖ}) (α i)) :
    doubleCoset (diagGL ![π, 1])
        (HeckeRing.GLn.integralGL R K (Fin 2) : Set (GL (Fin 2) K))
        (HeckeRing.GLn.integralGL R K (Fin 2)) =
      (⋃ i, op (lowerTriRep π (α i)) •
          (HeckeRing.GLn.integralGL R K (Fin 2) : Set (GL (Fin 2) K))) ∪
        op (diagGL ![1, π]) •
          (HeckeRing.GLn.integralGL R K (Fin 2) : Set (GL (Fin 2) K)) := by
  set ι := GeneralLinearGroup.map (n := Fin 2) (algebraMap R K)
  set s := permutationGL (k := R) (Equiv.swap (0 : Fin 2) 1)
  rw [Set.union_comm]
  -- index the cosets by `Option`, with `none` for `diag(1, π)`
  refine (Subgroup.doubleCoset_eq_iUnion_rightCosets _ _ (fun o ↦ ?_) ?_).trans
    (Set.iUnion_option fun o ↦ op (o.elim (diagGL ![1, π])
      fun i ↦ lowerTriRep π (α i)) • (ι.range : Set (GL (Fin 2) K)))
  · cases o with
    | none => exact mem_doubleCoset.mpr ⟨ι s, ⟨s, rfl⟩, (ι s)⁻¹, ι.range.inv_mem ⟨s, rfl⟩,
        diagGL_one_pi_eq (R := R) π⟩
    | some i => exact mem_doubleCoset.mpr ⟨1, ι.range.one_mem, _,
        ⟨transvectionUnit (one_ne_zero : (1 : Fin 2) ≠ 0) (α i), rfl⟩,
        by rw [Option.elim_some, one_mul, lowerTriRep_def]⟩
  · rintro _ ⟨w, rfl⟩
    by_cases h : ϖ ∣ (w : Matrix (Fin 2) (Fin 2) R) 1 1
    · -- the bottom row of `w` is `(*, 0)` modulo `ϖ`: the coset of `diag(1, π)`
      refine ⟨none, ?_⟩
      have hw : ϖ ∣ ((w * s : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0 := by
        simpa [s, coe_mul_permutationGL_apply] using h
      have := ι.range.mul_mem ((diagGL_mul_map_mul_inv_mem_integralGL_iff hπ _).mpr hw)
        (ι.range.inv_mem ⟨s, rfl⟩)
      rw [Option.elim_none, diagGL_one_pi_eq (R := R) π]
      convert this using 1
      simp only [ι, s, map_mul, _root_.mul_inv_rev, inv_inv, mul_assoc]
    · -- the bottom row of `w` is `(*, unit)` modulo `ϖ`: the coset of some `lowerTriRep`
      let := Ideal.Quotient.field (Ideal.span {ϖ})
      have hu : IsUnit (Ideal.Quotient.mk (Ideal.span {ϖ}) ((w : Matrix (Fin 2) (Fin 2) R) 1 1)) :=
        isUnit_iff_ne_zero.mpr (mt (Ideal.Quotient.eq_zero_iff_dvd _ _).mp h)
      obtain ⟨i, hi⟩ := exists_lowerLeft_mul_transvectionUnit_mem_of_isUnit (ρ := 1) hα
        (mul_one _) hu
      refine ⟨some i, ?_⟩
      rw [Ideal.span_singleton_one, Ideal.mul_top, one_mul, Ideal.mem_span_singleton] at hi
      have := (diagGL_mul_map_mul_inv_mem_integralGL_iff hπ _).mpr hi
      rw [Option.elim_some, lowerTriRep_def]
      convert this using 1
      simp only [map_mul, _root_.mul_inv_rev, ← map_inv, transvectionUnit_inv, mul_assoc]

/-- **The cosets `GL₂(R) !![π, 0; α i, 1]` are distinct.** If the `α i` have distinct residues
modulo `ϖ`, the right cosets `U !![π, 0; α i, 1]` of the image `U` of `GL₂(R)` in `GL₂(K)` are
pairwise disjoint. -/
theorem pairwise_disjoint_rightCoset_lowerTriRep (hπ : algebraMap R K ϖ = π)
    (hα : Injective fun i ↦ Ideal.Quotient.mk (Ideal.span {ϖ}) (α i)) :
    Pairwise (Disjoint on fun i ↦ op (lowerTriRep π (α i)) •
      (HeckeRing.GLn.integralGL R K (Fin 2) : Set (GL (Fin 2) K))) := by
  simpa [Ideal.span_singleton_one, GL2K0_top, ← MonoidHom.range_eq_map] using
    GL2K0.pairwise_disjoint_rightCoset_lowerTriRep hπ (one_mem _) hα

/-- **The coset `GL₂(R) diag(1, π)` is distinct from the others.** If `ϖ` is not a unit, then for
`U` the image of `GL₂(R)` in `GL₂(K)` the right cosets `U !![π, 0; c, 1]` and `U diag(1, π)` are
disjoint. -/
theorem disjoint_rightCoset_lowerTriRep_rightCoset_diagGL (hπ : algebraMap R K ϖ = π)
    (hϖ : ¬IsUnit ϖ) (c : R) :
    Disjoint (op (lowerTriRep π c) •
        (HeckeRing.GLn.integralGL R K (Fin 2) : Set (GL (Fin 2) K)))
      (op (diagGL ![1, π]) •
        (HeckeRing.GLn.integralGL R K (Fin 2) : Set (GL (Fin 2) K))) := by
  set ι := GeneralLinearGroup.map (n := Fin 2) (algebraMap R K)
  set s := permutationGL (k := R) (Equiv.swap (0 : Fin 2) 1)
  refine Set.disjoint_left.mpr fun y hy hy' ↦ hϖ ?_
  rw [mem_rightCoset_iff] at hy hy'
  have h := ι.range.mul_mem (ι.range.mul_mem (ι.range.inv_mem hy) hy') ⟨s, rfl⟩
  rw [diagGL_one_pi_eq (R := R) π] at h
  have h' : diagGL ![π, 1] * ι (transvectionUnit (one_ne_zero : (1 : Fin 2) ≠ 0) c * s) *
      (diagGL ![π, 1])⁻¹ ∈ ι.range := by
    convert h using 1
    simp only [ι, s, lowerTriRep_def, map_mul, _root_.mul_inv_rev, inv_inv, mul_assoc,
      inv_mul_cancel_left, inv_mul_cancel, mul_one]
  rw [diagGL_mul_map_mul_inv_mem_integralGL_iff hπ] at h'
  exact isUnit_iff_dvd_one.mpr
    (by simpa [s, coe_mul_permutationGL_apply, Matrix.transvection] using h')

end TauCeti
