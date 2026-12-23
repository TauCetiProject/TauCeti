/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Pi.Interval
public import TauCeti.MeasureTheory.MeasurableSpace.Pi.Basic
public import TauCeti.Probability.LatticeFieldTheory.GibbsMeasure

import TauCeti.Algebra.Order.Interval.Finset.Group

/-!
# Lattice boxes and their Gibbs measures

The box `V_R = [-R, R]^d ∩ ℤ^d`, which is `Finset.Icc (-R) R` in `Fin d → ℤ`, is the standard
finite volume of a lattice field on `ℤ^d`. Membership is described by
`Finset.mem_Icc_neg_iff_forall_abs_le` and the number `(2 R + 1) ^ d` of points by
`Pi.card_Icc_neg_natCast`. For a
coupling `J` on `ℤ^d` and a single-site measure `ρ`, the finite-volume Gibbs measure on `V_R` with
free boundary conditions is `gibbsMeasure` for the restriction of `J` to `V_R`. To compare
different volumes, configurations on `V_R` are extended by zero to `ℤ^d` with `Function.extend`,
so that all these measures live on the one space `(Fin d → ℤ) → ℝ`.

## Main declarations

* `TauCeti.LatticeFieldTheory.boxGibbs d J ρ R`: the free-boundary Gibbs measure on the box, as a
  measure on the configurations of `ℤ^d`. Its restriction to the box is the finite-volume Gibbs
  measure (`boxGibbs_map_restrict`), and almost every configuration vanishes off the box
  (`ae_boxGibbs_apply_eq_zero`). It has the same null sets as the product measure, extended by
  zero (`ae_boxGibbs_iff`), and is that measure without coupling (`boxGibbs_zero_left`).
  Expectations are computed by `integral_boxGibbs`.

## References

* M. Aizenman, H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D Ising
  and φ⁴₄ models*, Ann. of Math. 194 (2021), (1.8) and (1.11).
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TauCeti.LatticeFieldTheory

variable {d : ℕ} {R : ℕ}

/-- The free-boundary Gibbs measure on the box `V_R` of a coupling `J` on `ℤ^d`, as a measure on
the configurations of `ℤ^d`: the image under extension by zero of the finite-volume Gibbs measure
of the restriction of `J` to `V_R`. -/
def boxGibbs (d : ℕ) (J : Sym2 (Fin d → ℤ) → ℝ) (ρ : Measure ℝ) (R : ℕ) :
    Measure ((Fin d → ℤ) → ℝ) :=
  (gibbsMeasure (J ∘ Sym2.map ((↑) : Finset.Icc (-(R : Fin d → ℤ)) R → Fin d → ℤ)) ρ).map
    fun φ ↦ Function.extend Subtype.val φ 0

variable (J : Sym2 (Fin d → ℤ) → ℝ) (ρ : Measure ℝ)

/-- The Gibbs measure on a box as the image of the finite-volume Gibbs measure under extension by
zero. -/
theorem boxGibbs_def (R : ℕ) :
    boxGibbs d J ρ R =
      (gibbsMeasure (J ∘ Sym2.map ((↑) : Finset.Icc (-(R : Fin d → ℤ)) R → Fin d → ℤ)) ρ).map
        fun φ ↦ Function.extend Subtype.val φ (0 : (Fin d → ℤ) → ℝ) := by
  rw [boxGibbs]

/-- Restricted to the box, the Gibbs measure on the box is the finite-volume Gibbs measure. -/
theorem boxGibbs_map_restrict (R : ℕ) :
    (boxGibbs d J ρ R).map (Finset.Icc (-(R : Fin d → ℤ)) R).restrict =
      gibbsMeasure (J ∘ Sym2.map ((↑) : Finset.Icc (-(R : Fin d → ℤ)) R → Fin d → ℤ)) ρ := by
  rw [boxGibbs_def, Measure.map_map (by fun_prop) (by fun_prop)]
  convert Measure.map_id
  ext φ x
  simp

/-- Almost every configuration for the Gibbs measure on a box vanishes at a site off the box. -/
theorem ae_boxGibbs_apply_eq_zero {x : Fin d → ℤ} (hx : x ∉ Finset.Icc (-(R : Fin d → ℤ)) R) :
    ∀ᵐ ω ∂boxGibbs d J ρ R, ω x = 0 := by
  rw [boxGibbs_def, ae_map_iff (by fun_prop) (measurableSet_eq_fun (by fun_prop) (by fun_prop))]
  exact ae_of_all _ fun φ ↦ Function.extend_val_apply' hx

/-- For the Gibbs measure on the box `V_R`, the sum of the spins over the box `V_N` is almost surely
the sum over the smaller of the two boxes. -/
theorem ae_boxGibbs_sum_Icc_eq (N : ℕ) :
    ∀ᵐ ω ∂boxGibbs d J ρ R, ∑ x ∈ Finset.Icc (-(N : Fin d → ℤ)) N, ω x =
      ∑ x ∈ Finset.Icc (-((min N R : ℕ) : Fin d → ℤ)) (min N R : ℕ), ω x := by
  have h : ∀ᵐ ω ∂boxGibbs d J ρ R, ∀ x ∈ Finset.Icc (-(N : Fin d → ℤ)) N,
      x ∉ Finset.Icc (-(R : Fin d → ℤ)) R → ω x = 0 := by
    refine (ae_ball_iff (Finset.Icc (-(N : Fin d → ℤ)) N).countable_toSet).mpr fun x _ ↦ ?_
    by_cases hx : x ∈ Finset.Icc (-(R : Fin d → ℤ)) R
    · exact ae_of_all _ fun _ h ↦ absurd hx h
    · exact (ae_boxGibbs_apply_eq_zero J ρ hx).mono fun _ h _ ↦ h
  filter_upwards [h] with ω hω
  have hmin : ((min N R : ℕ) : Fin d → ℤ) = (N : Fin d → ℤ) ⊓ R := by ext; simp
  rw [hmin, ← Finset.Icc_neg_inter_Icc_neg]
  refine (Finset.sum_subset Finset.inter_subset_left fun x hx hx' ↦ hω x hx fun hR ↦ ?_).symm
  exact hx' (Finset.mem_inter.mpr ⟨hx, hR⟩)

/-- Expectations under the Gibbs measure on a box are expectations under the finite-volume Gibbs
measure. -/
theorem integral_boxGibbs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ((Fin d → ℤ) → ℝ) → E} (hF : AEStronglyMeasurable F (boxGibbs d J ρ R)) :
    ∫ ω, F ω ∂boxGibbs d J ρ R =
      ∫ φ, F (Function.extend Subtype.val φ 0)
        ∂gibbsMeasure (J ∘ Sym2.map ((↑) : Finset.Icc (-(R : Fin d → ℤ)) R → Fin d → ℤ)) ρ := by
  rw [boxGibbs_def] at hF ⊢
  exact integral_map (by fun_prop) hF

variable {J ρ}

/-- Without coupling, the Gibbs measure on a box is the law of independent spins with law `ρ` on
the box, extended by zero. -/
theorem boxGibbs_zero_left [IsProbabilityMeasure ρ] (R : ℕ) :
    boxGibbs d 0 ρ R =
      (Measure.pi fun _ : Finset.Icc (-(R : Fin d → ℤ)) R ↦ ρ).map
        fun φ ↦ Function.extend Subtype.val φ (0 : (Fin d → ℤ) → ℝ) := by
  rw [boxGibbs_def, Pi.zero_comp, gibbsMeasure_zero_left]

/-- For a stable triple, a measurable property holds almost surely for the Gibbs measure on a box
exactly when it holds almost surely for the extension by zero of independent spins with law `ρ` on
the box. -/
theorem ae_boxGibbs_iff
    (hZ : partitionFunction (J ∘ Sym2.map ((↑) : Finset.Icc (-(R : Fin d → ℤ)) R → Fin d → ℤ)) ρ ≠
      ∞)
    {p : ((Fin d → ℤ) → ℝ) → Prop} (hp : MeasurableSet {ω | p ω}) :
    (∀ᵐ ω ∂boxGibbs d J ρ R, p ω) ↔
      ∀ᵐ φ ∂Measure.pi fun _ : Finset.Icc (-(R : Fin d → ℤ)) R ↦ ρ,
        p (Function.extend Subtype.val φ 0) := by
  rw [boxGibbs_def, ae_map_iff (by fun_prop) hp, gibbsMeasure_def]
  exact ⟨fun h ↦ (absolutelyContinuous_tilted (partitionFunction_ne_top_iff.mp hZ)).ae_le h,
    fun h ↦ (tilted_absolutelyContinuous _ _).ae_le h⟩

/-- If the spins of the finite-volume Gibbs measure on the box have a finite `p`-th moment, so do
all the spins of the Gibbs measure on the box as a measure on the configurations of `ℤ^d`. -/
theorem memLp_apply_boxGibbs {p : ℝ≥0∞} (h : ∀ x : Finset.Icc (-(R : Fin d → ℤ)) R,
      MemLp (fun φ : Finset.Icc (-(R : Fin d → ℤ)) R → ℝ ↦ φ x) p
      (gibbsMeasure (J ∘ Sym2.map ((↑) : Finset.Icc (-(R : Fin d → ℤ)) R → Fin d → ℤ)) ρ))
    (x : Fin d → ℤ) :
    MemLp (fun ω ↦ ω x) p (boxGibbs d J ρ R) := by
  by_cases hx : x ∈ Finset.Icc (-(R : Fin d → ℤ)) R
  · rw [boxGibbs_def]
    refine (memLp_map_measure_iff (g := fun ω : (Fin d → ℤ) → ℝ ↦ ω x)
      (measurable_pi_apply x).aestronglyMeasurable (by fun_prop)).mpr ?_
    exact (h ⟨x, hx⟩).ae_eq (ae_of_all _ fun φ ↦ (Function.extend_val_apply hx).symm)
  · exact MemLp.zero.ae_eq ((ae_boxGibbs_apply_eq_zero J ρ hx).mono fun ω hω ↦ hω.symm)

/-- For a stable triple and a nonzero σ-finite single-site measure, the Gibbs measure on a box is a
probability measure. -/
theorem isProbabilityMeasure_boxGibbs [SigmaFinite ρ] [NeZero ρ]
    (hZ : partitionFunction (J ∘ Sym2.map ((↑) : Finset.Icc (-(R : Fin d → ℤ)) R → Fin d → ℤ)) ρ ≠
      ∞) :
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
