/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Torus.Degenerate
public import TauCeti.Geometry.Symplectic.Hamiltonian.Arnold
public import TauCeti.Geometry.Symplectic.Hamiltonian.ConstantOrbit.Manifold
public import TauCeti.Geometry.Symplectic.Manifold.Torus.Basic

/-!
# Fixed points of small autonomous Hamiltonians on the symplectic torus

Let `T = ∀ i : ι ⊕ ι, AddCircle (p i)` be the torus of dimension `2 |ι|` with its standard
symplectic form `ω_T` (`TauCeti.torusSymplecticForm`), and let `f = TauCeti.torusCos p` be its
cosine Morse function `x ↦ ∑ i, cos (2π xᵢ / pᵢ)`. For the two-torus this is the classical function
with one minimum, two saddles and one maximum, the critical structure of the height function of the
standard embedded torus. The function `f` has `2 ^ (2 |ι|)` critical points
(`TauCeti.totalCriticalCount_torusCos`), the total Betti number of `T`, since `f` is a perfect
Morse function (`TauCeti.isPerfectMorse_torusCos`).

For `ε > 0` small, the time-one map `φ_ε` of the autonomous Hamiltonian `ε f` has exactly these
`2 ^ (2 |ι|)` fixed points, and each of them is nondegenerate
(`TauCeti.exists_pos_forall_encard_fixedPoints_eq_and_isNondegenerateFixedPt_torusCos`). Indeed,
in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`, the fixed points of `φ_ε` are the
critical points of `f` (`exists_pos_forall_fixedPoints_timeDependentFlowOf_smul_eq_criticalPoints`),
and those are nondegenerate fixed points because `f` is Morse
(`exists_pos_forall_isNondegenerateFixedPt_timeDependentFlowOf_smul`). So the lower bound by the
total Betti number in the Arnold conjecture for nondegenerate Hamiltonian diffeomorphisms is
attained on every even-dimensional torus.

On the two-torus the degenerate lower bound is smaller. Every smooth function on `T²` has at least
`c(T²) = 3` critical points (`TauCeti.minCriticalCount_torus_of_card_eq_two`), and the critical
points of `f` are fixed by the time-one map of `ε f` for every `ε`
(`TauCeti.SmoothTwoForm.IsNondegenerate.criticalPoints_subset_fixedPoints_timeDependentFlowOf`).
So `φ_ε` has at least four fixed points, strictly more than the bound `c(T²) = 3` of the degenerate
Arnold comparison (`TauCeti.SmoothTwoForm.DegenerateArnoldCriticalNumberStatement`)
(`TauCeti.minCriticalCount_lt_encard_fixedPoints_timeDependentFlowOf_smul_torusCos`): on `T²` the
degenerate bound `3` and the total Betti number `4` are different numbers, and `ε f` meets the
second.

## Main results

* `TauCeti.exists_pos_forall_encard_fixedPoints_eq_and_isNondegenerateFixedPt_torusCos`: for small
  `ε > 0`, the time-one map of `ε f` has exactly `2 ^ (2 |ι|)` fixed points, all nondegenerate.
* `TauCeti.minCriticalCount_lt_encard_fixedPoints_timeDependentFlowOf_smul_torusCos`: on the
  two-torus (`ι` a single index), `c(T²) = 3` is strictly smaller than the number of fixed points
  of the time-one map of every multiple `ε f`.

## References

* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Graduate Texts in
  Mathematics 60, Springer, 1989, Appendix 9.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1 (the Hamiltonian `ε H` of a Morse function `H`).
* D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford, 2017,
  Chapter 11 (the Arnold conjecture and its degenerate form).
-/

public section

open Function Set
open scoped Manifold ContDiff

namespace TauCeti

variable {ι : Type*} [Fintype ι] (p : ι ⊕ ι → ℝ) [∀ i, Fact (0 < p i)]

/-- **Small multiples of the cosine function on a symplectic torus.** On the torus
`T = ∀ i : ι ⊕ ι, AddCircle (p i)` with its standard symplectic form, there is `ε₀ > 0` such that
for `0 < ε ≤ ε₀` the time-one map of the autonomous Hamiltonian `ε • torusCos p` has exactly
`2 ^ (2 |ι|)` fixed points, the total Betti number of `T`, and each of them is a nondegenerate fixed
point. -/
theorem exists_pos_forall_encard_fixedPoints_eq_and_isNondegenerateFixedPt_torusCos :
    ∃ ε₀ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ ε₀ →
      (fixedPoints (timeDependentFlowOf
          (fun _ ↦ (torusSymplecticForm p).hamiltonianVectorField (ε • torusCos p)) 0 1)).encard =
          2 ^ Fintype.card (ι ⊕ ι) ∧
        ∀ x ∈ fixedPoints (timeDependentFlowOf
            (fun _ ↦ (torusSymplecticForm p).hamiltonianVectorField (ε • torusCos p)) 0 1),
          IsNondegenerateFixedPt (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ))
            (timeDependentFlowOf
              (fun _ ↦ (torusSymplecticForm p).hamiltonianVectorField (ε • torusCos p)) 0 1) x := by
  have h := (isSymplectic_torusSymplecticForm p).isNondegenerate
  have hf := isMorse_torusCos p
  obtain ⟨ε₁, hε₁, hfix⟩ :=
    h.exists_pos_forall_fixedPoints_timeDependentFlowOf_smul_eq_criticalPoints
      (hf.contMDiff.of_le (by simp))
  obtain ⟨ε₂, hε₂, hnd⟩ := h.exists_pos_forall_isNondegenerateFixedPt_timeDependentFlowOf_smul hf
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε hεle ↦ ?_⟩
  rw [hfix ε hε (hεle.trans (min_le_left _ _)), ← totalCriticalCount_def,
    totalCriticalCount_torusCos]
  refine ⟨rfl, fun x hx ↦ ?_⟩
  -- The constant curve at a critical point is a `1`-periodic orbit of `ε • torusCos p`.
  exact hnd ε hε (hεle.trans (min_le_right _ _)) (fun _ ↦ x)
    (mem_periodicSolutions_const_iff.2
      ⟨(h.isMIntegralCurve_const_hamiltonianVectorField_smul_iff hε.ne').2 hx, fun _ ↦ rfl⟩)

/-- **The degenerate Arnold bound on the two-torus is not attained by the cosine function.** On the
standard symplectic two-torus `T² = ∀ i : ι ⊕ ι, AddCircle (p i)`, with `ι` a single index, for
instance `Unit`, the time-one map of the autonomous Hamiltonian `ε • torusCos p` fixes the four
critical points of `torusCos p` for every `ε`, so it has more fixed points than the minimal number
`c(T²) = 3` of critical points of a smooth function on `T²`. -/
theorem minCriticalCount_lt_encard_fixedPoints_timeDependentFlowOf_smul_torusCos
    (hι : Fintype.card ι = 1) (ε : ℝ) :
    minCriticalCount (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ)) (∀ i, AddCircle (p i)) <
      (fixedPoints (timeDependentFlowOf
        (fun _ ↦ (torusSymplecticForm p).hamiltonianVectorField (ε • torusCos p)) 0 1)).encard := by
  have h := (isSymplectic_torusSymplecticForm p).isNondegenerate
  -- Every critical point of `torusCos p` is a critical point of `ε • torusCos p`, hence fixed.
  have hsub : criticalPoints (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ)) (torusCos p) ⊆
      fixedPoints (timeDependentFlowOf
        (fun _ ↦ (torusSymplecticForm p).hamiltonianVectorField (ε • torusCos p)) 0 1) := by
    have hεf : ContMDiff (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ)) 𝓘(ℝ) 2 (ε • torusCos p) :=
      ((contDiff_const_smul ε).comp_contMDiff (contMDiff_torusCos p)).of_le (by simp)
    refine Subset.trans (fun x hx ↦ ?_)
      (h.criticalPoints_subset_fixedPoints_timeDependentFlowOf hεf 0 1)
    rw [mem_criticalPoints] at hx ⊢
    rw [mvfderiv_const_smul_field, hx, smul_zero]
  have hcard : Fintype.card (ι ⊕ ι) = 2 := by simp [hι]
  rw [minCriticalCount_torus_of_card_eq_two hcard p]
  calc (3 : ℕ∞) < 4 := by norm_num
    _ = (criticalPoints (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ)) (torusCos p)).encard := by
      rw [← totalCriticalCount_def, totalCriticalCount_torusCos, hcard]
      norm_num
    _ ≤ _ := encard_le_encard hsub

end TauCeti
