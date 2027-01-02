/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.NormalCone.Basic
public import TauCeti.Analysis.Convex.Polyhedron.Extreme
import TauCeti.Geometry.Convex.Cone.FiniteDuality

/-!
# Normal cones of a polyhedron and active constraints

Let `P = {x | c j ≤ f j x for every j}` be a polyhedron in a real topological vector space, cut out
by finitely many linear functionals `f j` (`TauCeti.polyhedron`). The normal cone of `P`
(`TauCeti.normalCone`) at a point `x` only depends on the constraints active at `x`
(`TauCeti.activeSet`), and it grows with the set of active constraints: a functional minimized over
`P` at `x` is a linear combination of the functionals active at `x`
(`TauCeti.mem_span_image_activeSet_of_isMinOn`), so it takes the same value at every point where
these constraints are active. It is even a nonnegative combination of them
(`TauCeti.exists_nonneg_sum_smul_eq_of_isMinOn`), by Farkas' lemma applied to the directions that
do not decrease the active constraints.

## Main results

* `TauCeti.exists_nonneg_sum_smul_eq_of_isMinOn`: a functional minimized over `P` at `x` is a
  nonnegative combination of the functionals active at `x`.
* `TauCeti.normalCone_polyhedron_mono`: a point of `P` at which more constraints are active has a
  larger normal cone.
* `TauCeti.normalCone_polyhedron_eq_of_activeSet_eq`: points of `P` with the same active constraints
  have the same normal cone.

## References

* A. Schrijver, *Theory of Linear and Integer Programming*, Wiley, 1986, Chapter 8.
-/

public section

open Module Set

namespace TauCeti

section Field

variable {𝕜 E ι : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup E]
  [Module 𝕜 E] [Fintype ι] {f : ι → Module.Dual 𝕜 E} {c : ι → 𝕜} {x : E}

/-- **Minimizing functionals are nonnegative combinations of the active constraints.** If a
linear functional `g` attains its minimum over a polyhedron cut out by finitely many half-spaces
at a point `x`, then `g = ∑ j, μ j • f j` with `μ ≥ 0` supported on the constraints active at
`x`. -/
theorem exists_nonneg_sum_smul_eq_of_isMinOn (hx : x ∈ polyhedron f c) {g : Module.Dual 𝕜 E}
    (hg : IsMinOn g (polyhedron f c) x) :
    ∃ μ : ι → 𝕜, 0 ≤ μ ∧ (∀ j ∉ activeSet f c x, μ j = 0) ∧ ∑ j, μ j • f j = g := by
  classical
  set s := activeSet f c x
  -- `g` is nonnegative on the directions that do not decrease the active constraints, since the
  -- inactive constraints leave room to move from `x` in such a direction.
  have hdir (w : E) (hw : ∀ j, s.indicator (-f) j w ≤ 0) : (-g) w ≤ 0 := by
    obtain ⟨t, ht, hmove⟩ := exists_pos_forall_add_smul_mem_polyhedron hx w
    have hmem := hmove t (abs_of_pos ht).le fun j hj ↦ by
      have := hw j
      rw [indicator_of_mem hj] at this
      simp only [Pi.neg_apply, LinearMap.neg_apply, neg_nonpos] at this
      exact mul_nonneg ht.le this
    have hle := isMinOn_iff.1 hg _ hmem
    simp only [map_add, map_smul, smul_eq_mul, le_add_iff_nonneg_right] at hle
    simpa using nonneg_of_mul_nonneg_right hle ht
  obtain ⟨μ, hμ, ν, hsum⟩ := (forall_apply_nonpos_iff_exists_sum_smul_add_sum_smul_eq
    (s.indicator (-f)) (Empty.elim : Empty → Module.Dual 𝕜 E) (-g)).1 fun w hw _ ↦ hdir w hw
  refine ⟨s.indicator μ, fun j ↦ ?_, fun j hj ↦ indicator_of_notMem hj μ, ?_⟩
  · by_cases hj : j ∈ s
    · simpa [indicator_of_mem hj] using hμ j
    · simp [indicator_of_notMem hj]
  · rw [← neg_neg g, ← hsum]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j ∈ s
    · simp [indicator_of_mem hj]
    · simp [indicator_of_notMem hj]

end Field

variable {ι V : Type*} [Finite ι] [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  {f : ι → Dual ℝ V} {c : ι → ℝ} {x y : V}

/-- **Normal cones of a polyhedron grow with the active constraints.** If every constraint active at
a point `x` of a polyhedron is active at `y`, then the functionals normal to the polyhedron at `x`
are normal at `y`. -/
theorem normalCone_polyhedron_mono (hx : x ∈ polyhedron f c)
    (h : activeSet f c x ⊆ activeSet f c y) :
    normalCone (polyhedron f c) x ≤ normalCone (polyhedron f c) y := by
  intro g hg
  have hgx (v : V) (hv : v ∈ polyhedron f c) : g v ≤ g x := by
    simpa using mem_normalCone_iff.1 hg v hv
  -- `-g` is minimized at `x`, so it is a combination of functionals which agree at `x` and `y`.
  have hspan : -(g : Dual ℝ V) ∈ Submodule.span ℝ (f '' activeSet f c x) :=
    mem_span_image_activeSet_of_isMinOn hx fun v hv ↦ by simpa using hgx v hv
  have hle : Submodule.span ℝ (f '' activeSet f c x) ≤ LinearMap.ker (Dual.eval ℝ V (x - y)) :=
    Submodule.span_le.2 <| forall_mem_image.2 fun j hj ↦ by
      simp [mem_activeSet.1 hj, mem_activeSet.1 (h hj)]
  have hxy : g x = g y := sub_eq_zero.1 <| by simpa [eq_comm] using hle hspan
  exact mem_normalCone_iff.2 fun v hv ↦ by simpa [← hxy] using hgx v hv

/-- **The normal cone of a polyhedron only depends on the active constraints**: points of a
polyhedron with the same active constraints have the same normal cone. -/
theorem normalCone_polyhedron_eq_of_activeSet_eq (hx : x ∈ polyhedron f c) (hy : y ∈ polyhedron f c)
    (h : activeSet f c x = activeSet f c y) :
    normalCone (polyhedron f c) x = normalCone (polyhedron f c) y :=
  le_antisymm (normalCone_polyhedron_mono hx h.subset) (normalCone_polyhedron_mono hy h.superset)

end TauCeti
