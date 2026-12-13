/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Symplectic
public import TauCeti.Geometry.Manifold.Morse.ComplexProjectiveSpace
public import TauCeti.Geometry.Symplectic.Hamiltonian.ConstantOrbit.Manifold
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.ComplexProjectiveSpace

/-!
# Fixed points of small autonomous Hamiltonians on `CPⁿ`

Let `CPⁿ` carry its Fubini–Study form `ω_FS` (`TauCeti.ComplexProjectiveSpace.fubiniStudyForm`),
and let `f = TauCeti.ComplexProjectiveSpace.momentFunction w` be its moment function
`[z] ↦ ∑ⱼ wⱼ ‖zⱼ‖²` on unit vectors `z`, for pairwise distinct weights `w`. It is a perfect Morse
function with the `n + 1` critical points `[eₖ]`, the classes of the unit coordinate vectors, and
the Betti numbers of `CPⁿ` with coefficients in any division ring add up to `n + 1`
(`TauCeti.ComplexProjectiveSpace.sum_bettiNumber`). It is the component along `i diag(w)` of the
moment map `TauCeti.ComplexProjectiveSpace.unitaryMomentMap` of `U(n + 1)` acting on `CPⁿ`
(`TauCeti.ComplexProjectiveSpace.momentFunction_eq_unitaryMomentMap`), which is a moment map for
the rescaled form `-2π ω_FS`, not for `ω_FS` itself.

For `ε > 0` small, the time-one map `φ_ε` of the autonomous Hamiltonian `ε f` fixes exactly the
points `[eₖ]` (`TauCeti.ComplexProjectiveSpace.exists_pos_forall_fixedPoints_eq_range_mk_single`),
and each of them is a nondegenerate fixed point
(`exists_pos_forall_encard_fixedPoints_eq_and_isNondegenerateFixedPt`, in the namespace
`TauCeti.ComplexProjectiveSpace`).
This is the statement for every Morse function on a closed symplectic manifold, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`
(`exists_pos_forall_encard_fixedPoints_eq_and_isNondegenerateFixedPt_timeDependentFlowOf_smul`),
applied to `f`: the fixed points of `φ_ε` are the critical points of `f`, the starting points of
the constant `1`-periodic orbits, which are contractible. So `φ_ε` has exactly as many fixed points
as the total Betti number of `CPⁿ`, all of them nondegenerate
(`TauCeti.ComplexProjectiveSpace.exists_pos_forall_encard_fixedPoints_eq_sum_bettiNumber`): the
lower bound by the total Betti number in the Arnold conjecture for nondegenerate Hamiltonian
diffeomorphisms is attained on `CPⁿ`, for every field of coefficients.

## Main results

* `TauCeti.ComplexProjectiveSpace.momentFunction_eq_unitaryMomentMap`: the moment function is a
  component of the unitary moment map.
* `TauCeti.ComplexProjectiveSpace.exists_pos_forall_fixedPoints_eq_range_mk_single`: for small
  `ε > 0`, the time-one map of `ε f` fixes exactly the points `[eₖ]`.
* `exists_pos_forall_encard_fixedPoints_eq_and_isNondegenerateFixedPt`, in the namespace
  `TauCeti.ComplexProjectiveSpace`: for small `ε > 0`, the time-one map of `ε f` has exactly
  `n + 1` fixed points, all nondegenerate.
* `TauCeti.ComplexProjectiveSpace.exists_pos_forall_encard_fixedPoints_eq_sum_bettiNumber`: their
  number is the total Betti number of `CPⁿ` with coefficients in any division ring.

## References

* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Graduate Texts in
  Mathematics 60, Springer, 1989, Appendix 9.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1 (the Hamiltonian `ε H` of a Morse function `H`).
* D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford, 2017,
  Chapter 11 (the Arnold conjecture).
-/

public section

open Function Set
open scoped Manifold ContDiff

namespace TauCeti.ComplexProjectiveSpace

variable {n : ℕ} {w : Fin (n + 1) → ℝ}

/-- **The moment function is a component of the unitary moment map.** The moment function with
weights `w` on `CPⁿ` is the component of the moment map
`TauCeti.ComplexProjectiveSpace.unitaryMomentMap` of `U(n + 1)` along the element `i diag(w)` of the
Lie algebra of the diagonal torus. That map is a moment map for the rescaled form `-2π ω_FS`, not
for the Fubini–Study form `ω_FS` used in the fixed-point theorems below. -/
theorem momentFunction_eq_unitaryMomentMap (w : Fin (n + 1) → ℝ) (x : ComplexProjectiveSpace n) :
    momentFunction w x = unitaryMomentMap n x (unitaryTorusLieMap (Fin (n + 1)) w) := by
  obtain ⟨y, rfl⟩ := mk_surjective n x
  rw [apply_unitaryTorusLieMap, unitaryTorusRestriction_unitaryMomentMap_mk, momentFunction_mk]

/-- **Small multiples of the moment function on `CPⁿ` fix the coordinate points.** For pairwise
distinct weights `w` there is `ε₀ > 0` such that for `0 < ε ≤ ε₀` the time-one map of the
autonomous Hamiltonian `ε • momentFunction w` on `CPⁿ` with its Fubini–Study form fixes exactly the
`n + 1` classes `[eₖ]` of the unit coordinate vectors. -/
theorem exists_pos_forall_fixedPoints_eq_range_mk_single (hw : Injective w) :
    ∃ ε₀ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ ε₀ →
      fixedPoints (timeDependentFlowOf
          (fun _ ↦ (fubiniStudyForm n).hamiltonianVectorField (ε • momentFunction w)) 0 1) =
        range fun k : Fin (n + 1) ↦ mk n ⟨EuclideanSpace.single k 1, by simp⟩ := by
  have h := (isSymplectic_fubiniStudyForm (n := n)).isNondegenerate
  simpa only [criticalPoints_momentFunction hw] using
    h.exists_pos_forall_fixedPoints_timeDependentFlowOf_smul_eq_criticalPoints
      (contMDiff_momentFunction w)

/-- **Small multiples of the moment function on `CPⁿ`.** For pairwise distinct weights `w` there is
`ε₀ > 0` such that for `0 < ε ≤ ε₀` the time-one map of the autonomous Hamiltonian
`ε • momentFunction w` on `CPⁿ` with its Fubini–Study form has exactly `n + 1` fixed points, and
each of them is a nondegenerate fixed point. -/
theorem exists_pos_forall_encard_fixedPoints_eq_and_isNondegenerateFixedPt (hw : Injective w) :
    ∃ ε₀ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ ε₀ →
      (fixedPoints (timeDependentFlowOf
          (fun _ ↦ (fubiniStudyForm n).hamiltonianVectorField (ε • momentFunction w)) 0 1)).encard =
          n + 1 ∧
        ∀ x ∈ fixedPoints (timeDependentFlowOf
            (fun _ ↦ (fubiniStudyForm n).hamiltonianVectorField (ε • momentFunction w)) 0 1),
          IsNondegenerateFixedPt 𝓘(ℝ, Fin n → ℂ) (timeDependentFlowOf
            (fun _ ↦ (fubiniStudyForm n).hamiltonianVectorField (ε • momentFunction w)) 0 1) x := by
  have h := (isSymplectic_fubiniStudyForm (n := n)).isNondegenerate
  simpa only [totalCriticalCount_momentFunction hw] using
    h.exists_pos_forall_encard_fixedPoints_eq_and_isNondegenerateFixedPt_timeDependentFlowOf_smul
      (isMorse_momentFunction hw)

/-- **The nondegenerate Arnold bound is sharp on `CPⁿ`.** For pairwise distinct weights `w` and
every division ring `k` there is `ε₀ > 0` such that for `0 < ε ≤ ε₀` the time-one map of the
autonomous Hamiltonian `ε • momentFunction w` on `CPⁿ` with its Fubini–Study form has all its fixed
points nondegenerate, and exactly as many of them as the total Betti number
`∑ j ≤ 2n, dim Hⱼ(CPⁿ; k)`. -/
theorem exists_pos_forall_encard_fixedPoints_eq_sum_bettiNumber (hw : Injective w) (k : Type)
    [DivisionRing k] :
    ∃ ε₀ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ ε₀ →
      (fixedPoints (timeDependentFlowOf
          (fun _ ↦ (fubiniStudyForm n).hamiltonianVectorField (ε • momentFunction w)) 0 1)).encard =
          ((∑ j ∈ Finset.range (2 * n + 1), bettiNumber k (ComplexProjectiveSpace n) j : ℕ) : ℕ∞) ∧
        ∀ x ∈ fixedPoints (timeDependentFlowOf
            (fun _ ↦ (fubiniStudyForm n).hamiltonianVectorField (ε • momentFunction w)) 0 1),
          IsNondegenerateFixedPt 𝓘(ℝ, Fin n → ℂ) (timeDependentFlowOf
            (fun _ ↦ (fubiniStudyForm n).hamiltonianVectorField (ε • momentFunction w)) 0 1) x := by
  rw [sum_bettiNumber n k]
  exact_mod_cast exists_pos_forall_encard_fixedPoints_eq_and_isNondegenerateFixedPt hw

end TauCeti.ComplexProjectiveSpace
