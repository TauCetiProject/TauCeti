/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LatticeFieldTheory.GibbsMeasure

/-!
# Lattice boxes and their Gibbs measures

The box `V_R = [-R, R]^d ∩ ℤ^d` is the standard finite volume of a lattice field on `ℤ^d`. For a
coupling `J` on `ℤ^d` and a single-site measure `ρ`, the finite-volume Gibbs measure on `V_R` with
free boundary conditions is `gibbsMeasure` for the restriction of `J` to `V_R`. To compare
different volumes, configurations on `V_R` are extended by zero to `ℤ^d`, so that all these
measures live on the one space `(Fin d → ℤ) → ℝ`.

## Main declarations

* `TauCeti.LatticeFieldTheory.box d R`: the box `[-R, R]^d ∩ ℤ^d`, a finite set with
  `(2 R + 1) ^ d` points (`card_box`).
* `TauCeti.LatticeFieldTheory.extendBox d R`: extension of configurations on the box by zero.
* `TauCeti.LatticeFieldTheory.boxGibbs d J ρ R`: the free-boundary Gibbs measure on the box, as a
  measure on the configurations of `ℤ^d`. Its restriction to the box is the finite-volume Gibbs
  measure (`boxGibbs_map_restrict`), and almost every configuration vanishes off the box
  (`ae_boxGibbs_apply_eq_zero`). Expectations are computed by `integral_boxGibbs`.

## References

* M. Aizenman, H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D Ising
  and φ⁴₄ models*, Ann. of Math. 194 (2021), (1.8) and (1.11).
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TauCeti.LatticeFieldTheory

variable {d : ℕ}

/-- The box `V_R = [-R, R]^d ∩ ℤ^d`. -/
def box (d R : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ ↦ Finset.Icc (-(R : ℤ)) R

/-- A lattice point lies in the box `V_R` exactly when all its coordinates are at most `R` in
absolute value. -/
@[simp]
theorem mem_box {R : ℕ} {x : Fin d → ℤ} : x ∈ box d R ↔ ∀ i, |x i| ≤ R := by
  simp [box, abs_le]

/-- The origin lies in every box. -/
theorem zero_mem_box (d R : ℕ) : 0 ∈ box d R := by
  simp

/-- Every box is nonempty. -/
theorem box_nonempty (d R : ℕ) : (box d R).Nonempty :=
  ⟨0, zero_mem_box d R⟩

/-- The boxes increase with their radius. -/
theorem box_mono (d : ℕ) : Monotone (box d) := fun _ _ h x hx ↦
  mem_box.mpr fun i ↦ (mem_box.mp hx i).trans (by exact_mod_cast h)

/-- The intersection of two boxes is the smaller one. -/
@[simp]
theorem box_inter_box (d R R' : ℕ) : box d R ∩ box d R' = box d (min R R') := by
  ext x
  simp [← forall_and]

/-- The box `V_R` has `(2 R + 1) ^ d` points. -/
@[simp]
theorem card_box (d R : ℕ) : (box d R).card = (2 * R + 1) ^ d := by
  simp only [box, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  congr 1
  omega

/-- Extension of a configuration on the box `V_R` by zero to a configuration on `ℤ^d`. -/
def extendBox (d R : ℕ) (φ : box d R → ℝ) (x : Fin d → ℤ) : ℝ :=
  if h : x ∈ box d R then φ ⟨x, h⟩ else 0

variable {R : ℕ}

/-- On the box, the extension by zero agrees with the given configuration. -/
@[simp]
theorem extendBox_coe (φ : box d R → ℝ) (x : box d R) : extendBox d R φ x = φ x :=
  dite_eq_left x.property

/-- Off the box, the extension by zero vanishes. -/
theorem extendBox_of_notMem (φ : box d R → ℝ) {x : Fin d → ℤ} (hx : x ∉ box d R) :
    extendBox d R φ x = 0 :=
  dite_eq_right hx

/-- Extension by zero is measurable. -/
@[fun_prop]
theorem measurable_extendBox (d R : ℕ) : Measurable (extendBox d R) := by
  refine measurable_pi_iff.mpr fun x ↦ ?_
  by_cases hx : x ∈ box d R
  · simpa only [extendBox, hx, dite_true] using measurable_pi_apply _
  · simp only [extendBox_of_notMem _ hx, measurable_const]

/-- The free-boundary Gibbs measure on the box `V_R` of a coupling `J` on `ℤ^d`, as a measure on
the configurations of `ℤ^d`: the image under extension by zero of the finite-volume Gibbs measure
of the restriction of `J` to `V_R`. -/
def boxGibbs (d : ℕ) (J : Sym2 (Fin d → ℤ) → ℝ) (ρ : Measure ℝ) (R : ℕ) :
    Measure ((Fin d → ℤ) → ℝ) :=
  (gibbsMeasure (J ∘ Sym2.map ((↑) : box d R → Fin d → ℤ)) ρ).map (extendBox d R)

variable (J : Sym2 (Fin d → ℤ) → ℝ) (ρ : Measure ℝ)

/-- The Gibbs measure on a box as the image of the finite-volume Gibbs measure under extension by
zero. -/
theorem boxGibbs_def (R : ℕ) :
    boxGibbs d J ρ R =
      (gibbsMeasure (J ∘ Sym2.map ((↑) : box d R → Fin d → ℤ)) ρ).map (extendBox d R) := by
  rw [boxGibbs]

/-- Restricted to the box, the Gibbs measure on the box is the finite-volume Gibbs measure. -/
theorem boxGibbs_map_restrict (R : ℕ) :
    (boxGibbs d J ρ R).map (box d R).restrict =
      gibbsMeasure (J ∘ Sym2.map ((↑) : box d R → Fin d → ℤ)) ρ := by
  rw [boxGibbs_def, Measure.map_map (by fun_prop) (by fun_prop)]
  convert Measure.map_id
  ext φ x
  simp

/-- Almost every configuration for the Gibbs measure on a box vanishes at a site off the box. -/
theorem ae_boxGibbs_apply_eq_zero {x : Fin d → ℤ} (hx : x ∉ box d R) :
    ∀ᵐ ω ∂boxGibbs d J ρ R, ω x = 0 := by
  rw [boxGibbs_def, ae_map_iff (by fun_prop) (measurableSet_eq_fun (by fun_prop) (by fun_prop))]
  exact ae_of_all _ fun φ ↦ extendBox_of_notMem φ hx

/-- For the Gibbs measure on the box `V_R`, the sum of the spins over the box `V_N` is almost surely
the sum over the smaller of the two boxes. -/
theorem ae_boxGibbs_sum_box_eq (N : ℕ) :
    ∀ᵐ ω ∂boxGibbs d J ρ R, ∑ x ∈ box d N, ω x = ∑ x ∈ box d (min N R), ω x := by
  have h : ∀ᵐ ω ∂boxGibbs d J ρ R, ∀ x ∈ box d N, x ∉ box d R → ω x = 0 := by
    refine (ae_ball_iff (box d N).countable_toSet).mpr fun x _ ↦ ?_
    by_cases hx : x ∈ box d R
    · exact ae_of_all _ fun _ h ↦ absurd hx h
    · exact (ae_boxGibbs_apply_eq_zero J ρ hx).mono fun _ h _ ↦ h
  filter_upwards [h] with ω hω
  rw [← box_inter_box]
  refine (Finset.sum_subset Finset.inter_subset_left fun x hx hx' ↦ hω x hx fun hR ↦ ?_).symm
  exact hx' (Finset.mem_inter.mpr ⟨hx, hR⟩)

/-- Expectations under the Gibbs measure on a box are expectations under the finite-volume Gibbs
measure. -/
theorem integral_boxGibbs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ((Fin d → ℤ) → ℝ) → E} (hF : AEStronglyMeasurable F (boxGibbs d J ρ R)) :
    ∫ ω, F ω ∂boxGibbs d J ρ R =
      ∫ φ, F (extendBox d R φ) ∂gibbsMeasure (J ∘ Sym2.map ((↑) : box d R → Fin d → ℤ)) ρ := by
  rw [boxGibbs_def] at hF ⊢
  exact integral_map (by fun_prop) hF

variable {J ρ}

/-- If the spins of the finite-volume Gibbs measure on the box have a finite `p`-th moment, so do
all the spins of the Gibbs measure on the box as a measure on the configurations of `ℤ^d`. -/
theorem memLp_apply_boxGibbs {p : ℝ≥0∞} (h : ∀ x : box d R, MemLp (fun φ : box d R → ℝ ↦ φ x) p
      (gibbsMeasure (J ∘ Sym2.map ((↑) : box d R → Fin d → ℤ)) ρ)) (x : Fin d → ℤ) :
    MemLp (fun ω ↦ ω x) p (boxGibbs d J ρ R) := by
  by_cases hx : x ∈ box d R
  · rw [boxGibbs_def]
    refine (memLp_map_measure_iff (g := fun ω : (Fin d → ℤ) → ℝ ↦ ω x)
      (measurable_pi_apply x).aestronglyMeasurable (by fun_prop)).mpr ?_
    exact (h ⟨x, hx⟩).ae_eq (ae_of_all _ fun φ ↦ (extendBox_coe φ ⟨x, hx⟩).symm)
  · exact MemLp.zero.ae_eq ((ae_boxGibbs_apply_eq_zero J ρ hx).mono fun ω hω ↦ hω.symm)

/-- For a stable triple and a nonzero σ-finite single-site measure, the Gibbs measure on a box is a
probability measure. -/
theorem isProbabilityMeasure_boxGibbs [SigmaFinite ρ] [NeZero ρ]
    (hZ : partitionFunction (J ∘ Sym2.map ((↑) : box d R → Fin d → ℤ)) ρ ≠ ∞) :
    IsProbabilityMeasure (boxGibbs d J ρ R) := by
  have := isProbabilityMeasure_gibbsMeasure hZ
  rw [boxGibbs_def]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr this

/-- For an admissible nonzero single-site measure, the Gibbs measure on every box is a probability
measure. -/
theorem IsAdmissible.isProbabilityMeasure_boxGibbs (hρ : IsAdmissible ρ) [NeZero ρ]
    (J : Sym2 (Fin d → ℤ) → ℝ) (R : ℕ) : IsProbabilityMeasure (boxGibbs d J ρ R) := by
  have := hρ.isFiniteMeasure
  exact LatticeFieldTheory.isProbabilityMeasure_boxGibbs (hρ.partitionFunction_ne_top _)

end TauCeti.LatticeFieldTheory
