/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Rademacher.Basic
public import TauCeti.Probability.LatticeFieldTheory.RescaledField

/-!
# Rescaled fields of independent spins, and the direction of the coordinate symmetries

These examples test the normalisation and the symmetry of the rescaled lattice field.

* For independent `±1` spins the block second moment at the scale `L` is the number
  `(2 ⌊L⌋ + 1) ^ d` of sites in the block, and `⟨T_f²⟩ = ∑_{x ∈ V_R} f (x / L)² / (2 ⌊L⌋ + 1) ^ d`.
  At the scale `L = 3 / 2` in dimension one, the block is `{-1, 0, 1}` and its second moment is
  `3`.
* For the quarter-turn `g (y₁, y₂) = (-y₂, y₁)` of the plane and the indicator function `f` of
  `e₁`, the field of `f ∘ g` reads the spin at `g⁻¹ e₁ = -e₂`, not at `g e₁ = e₂`.
-/

public section

noncomputable section

open MeasureTheory TauCeti.LatticeFieldTheory TauCeti.Probability

namespace TauCeti.Examples.LatticeFieldTheory

variable {d : ℕ}

/-- Without coupling, the Gibbs measure on a box for the Ising single-site measure is the law of
independent signs, extended by zero. -/
theorem boxGibbs_zero_rademacherMeasure (R : ℕ) :
    boxGibbs d 0 rademacherMeasure R =
      (Measure.pi fun _ : Finset.Icc (-(R : Fin d → ℤ)) R ↦ rademacherMeasure).map
        fun φ ↦ Function.extend Subtype.val φ (0 : (Fin d → ℤ) → ℝ) := by
  rw [boxGibbs_def, show (0 : Sym2 (Fin d → ℤ) → ℝ) ∘
    Sym2.map ((↑) : Finset.Icc (-(R : Fin d → ℤ)) R → Fin d → ℤ) = 0 from rfl,
    gibbsMeasure_zero_left]

/-- Independent signs have second moments. -/
theorem memLp_apply_boxGibbs_zero_rademacherMeasure (R : ℕ) (x : Fin d → ℤ) :
    MemLp (fun ω ↦ ω x) 2 (boxGibbs d 0 rademacherMeasure R) := by
  refine memLp_apply_boxGibbs (fun x ↦ ?_) x
  rw [show (0 : Sym2 (Fin d → ℤ) → ℝ) ∘
    Sym2.map ((↑) : Finset.Icc (-(R : Fin d → ℤ)) R → Fin d → ℤ) = 0 from rfl,
    gibbsMeasure_zero_left,
    memLp_two_iff_integrable_sq (measurable_pi_apply x).aestronglyMeasurable]
  exact (measurePreserving_eval (fun _ : Finset.Icc (-(R : Fin d → ℤ)) R ↦ rademacherMeasure) x)
    |>.integrable_comp_of_integrable (g := fun t ↦ t ^ 2) (integrable_rademacherMeasure _)

/-- The two-point function of independent signs. -/
theorem integral_mul_boxGibbs_zero_rademacherMeasure {R : ℕ} {x y : Fin d → ℤ}
    (hx : x ∈ Finset.Icc (-(R : Fin d → ℤ)) R) (hy : y ∈ Finset.Icc (-(R : Fin d → ℤ)) R) :
    ∫ ω, ω x * ω y ∂boxGibbs d 0 rademacherMeasure R = if x = y then 1 else 0 := by
  rw [boxGibbs_zero_rademacherMeasure, integral_map (by fun_prop) (by fun_prop)]
  have h (φ : Finset.Icc (-(R : Fin d → ℤ)) R → ℝ) :
      Function.extend Subtype.val φ 0 x * Function.extend Subtype.val φ 0 y =
        ∏ z, φ z ^ ((Pi.single ⟨x, hx⟩ 1 + Pi.single ⟨y, hy⟩ 1 :
          Finset.Icc (-(R : Fin d → ℤ)) R → ℕ) z) := by
    simp_rw [Pi.add_apply, pow_add, Finset.prod_mul_distrib, Pi.single_apply, pow_ite, pow_one,
      pow_zero, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
    rw [Function.extend_val_apply hx, Function.extend_val_apply hy]
  simp_rw [h]
  rw [integral_fintype_prod_eq_prod (fun z t ↦ t ^ _)]
  simp_rw [integral_pow_rademacherMeasure]
  split_ifs with hxy
  · subst hxy
    exact Finset.prod_eq_one fun z _ ↦ ite_eq_left (by simp [← two_mul])
  · refine Finset.prod_eq_zero (Finset.mem_univ ⟨x, hx⟩) (ite_eq_right ?_)
    simp [hxy]

/-- The block second moment of independent signs is the number of sites in the block. -/
theorem blockSecondMoment_zero_rademacherMeasure {L : ℝ} {R : ℕ} (hR : ⌊L⌋₊ ≤ R) :
    blockSecondMoment d 0 rademacherMeasure L R = (2 * ⌊L⌋₊ + 1) ^ d := by
  rw [blockSecondMoment_eq_sum L (memLp_apply_boxGibbs_zero_rademacherMeasure R)]
  have hc : (⌊L⌋₊ : Fin d → ℤ) ≤ R := fun _ ↦ by simpa using hR
  have hsub := Finset.Icc_subset_Icc (neg_le_neg hc) hc
  have h : ∀ x ∈ Finset.Icc (-(⌊L⌋₊ : Fin d → ℤ)) ⌊L⌋₊,
      ∑ y ∈ Finset.Icc (-(⌊L⌋₊ : Fin d → ℤ)) ⌊L⌋₊,
        ∫ ω, ω x * ω y ∂boxGibbs d 0 rademacherMeasure R = 1 := fun x hx ↦ by
    rw [Finset.sum_congr rfl fun y hy ↦ integral_mul_boxGibbs_zero_rademacherMeasure
      (hsub hx) (hsub hy), Finset.sum_ite_eq, ite_eq_left hx]
  have hcard : (Finset.Icc (-(⌊L⌋₊ : Fin d → ℤ)) ⌊L⌋₊).card = (2 * ⌊L⌋₊ + 1) ^ d :=
    (Pi.card_Icc_neg_natCast fun _ : Fin d ↦ ⌊L⌋₊).trans (by simp)
  rw [Finset.sum_congr rfl h, Finset.sum_const, hcard]
  simp

/-- At the non-integer scale `L = 3 / 2` in dimension one, the block is `{-1, 0, 1}`. -/
theorem blockSecondMoment_zero_rademacherMeasure_three_halves {R : ℕ} (hR : 1 ≤ R) :
    blockSecondMoment 1 0 rademacherMeasure (3 / 2) R = 3 := by
  have h : ⌊(3 / 2 : ℝ)⌋₊ = 1 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  rw [blockSecondMoment_zero_rademacherMeasure (h.trans_le hR), h]
  norm_num

/-- The second moment of the normalised field of independent signs. -/
theorem integral_rescaledField_sq_zero_rademacherMeasure {L : ℝ} {R : ℕ} (hR : ⌊L⌋₊ ≤ R)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ ω, rescaledField L R (blockSecondMoment d 0 rademacherMeasure L R) f ω ^ 2
        ∂boxGibbs d 0 rademacherMeasure R =
      (∑ x ∈ Finset.Icc (-(R : Fin d → ℤ)) R, f (latticePoint L x) ^ 2) /
        (2 * ⌊L⌋₊ + 1) ^ d := by
  simp_rw [sq (rescaledField _ _ _ _ _)]
  rw [integral_rescaledField_mul L f f (memLp_apply_boxGibbs_zero_rademacherMeasure R)
    (blockSecondMoment_nonneg _ _ _ _), blockSecondMoment_zero_rademacherMeasure hR,
    div_eq_inv_mul]
  congr 1
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Finset.sum_congr rfl fun y hy ↦ by
    rw [integral_mul_boxGibbs_zero_rademacherMeasure hx hy]]
  simp [hx, sq]

/-- For the quarter-turn `g (y₁, y₂) = (-y₂, y₁)` and the indicator function `f` of `e₁`, the field
of `f ∘ g` reads the spin at `g⁻¹ e₁ = -e₂`. -/
theorem rescaledField_quarterTurn (ω : (Fin 2 → ℤ) → ℝ) :
    rescaledField 1 1 1
      (fun y ↦ ({latticePoint 1 ![1, 0]} : Set (EuclideanSpace ℝ (Fin 2))).indicator 1
        (WithLp.toLp 2 ![-y 1, y 0])) ω = ω ![0, -1] := by
  have hg (y : EuclideanSpace ℝ (Fin 2)) : (WithLp.toLp 2 ![-y 1, y 0] : EuclideanSpace ℝ (Fin 2)) =
      WithLp.toLp 2 fun i ↦ (((![-1, 1] : Fin 2 → ℤˣ) i : ℤ) : ℝ) * y (Equiv.swap 0 1 i) := by
    ext i
    fin_cases i <;> simp
  have hpt (x : Fin 2 → ℤ) : latticePoint 1 x = latticePoint 1 ![1, 0] ↔ x = ![1, 0] := by
    refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
    ext i
    simpa using congrArg (· i) h
  simp_rw [hg]
  rw [rescaledField_comp_signedPerm 1 1 1
    (({latticePoint 1 ![1, 0]} : Set (EuclideanSpace ℝ (Fin 2))).indicator 1), rescaledField_def,
    Finset.sum_eq_single_of_mem ![1, 0]
      (Finset.mem_Icc_neg_iff_forall_abs_le.mpr (by simp [Fin.forall_fin_two]))]
  · have : (fun i ↦ ((![-1, 1] : Fin 2 → ℤˣ) ((Equiv.swap 0 1).symm i) : ℤ) *
        (![1, 0] : Fin 2 → ℤ) ((Equiv.swap 0 1).symm i)) = ![0, -1] := by
      ext i
      fin_cases i <;> simp
    rw [this]
    simp
  · intro x _ hx
    simp [Set.indicator, hpt, hx]

end TauCeti.Examples.LatticeFieldTheory
