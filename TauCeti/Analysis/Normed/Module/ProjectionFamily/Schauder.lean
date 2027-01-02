/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.ProjectionFamily.Adjoint
public import TauCeti.Analysis.Normed.Module.ProjectionFamily.Randomized
import TauCeti.Analysis.LocallyConvex.StrongOperatorTopology.Basic

/-!
# Randomized adjoint tests for Schauder decompositions

For a Schauder decomposition it suffices to test the primal and adjoint Rademacher
estimates on initial segments, relative to the norms of the corresponding partial sums.
More generally, any sequence of finite projections converging pointwise to the identity
will do. No convergence of the adjoint projections is assumed.

The lower estimate from the adjoint test uses the uniform bound on the ordered
projections. Applying this estimate to a finite projection of the input deletes terms
from the randomized sum, so contraction gives control of arbitrary finite projections.
At exponent one the dual test bounds every choice of signs on the initial segment.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.1, Theorems 4.1.14–4.1.16, pp. 277–280.
-/

public section

open Filter Topology
open scoped NNReal

namespace TauCeti.ProjectionFamily

section

variable {ι 𝕜 E : Type*} [DecidableEq ι] [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedSpace 𝕜 E] (D : ProjectionFamily ι 𝕜 E)

/-- Two-sided Rademacher estimates relative to the partial sums along a net converging
pointwise to the identity imply unconditionality. The finite sets need not be nested. -/
theorem unconditional_of_tendsto_of_rademacherMoment_bounds {α : Type*} {l : Filter α}
    [l.NeBot] {s : α → Finset ι} (hs : ∀ x, Tendsto (fun n ↦ D.partialSum (s n) x) l (𝓝 x))
    {p : ℝ} (hp : 1 ≤ p) {A B : ℝ≥0}
    (hA : ∀ n (x : E),
      rademacherMoment p (fun i : s n ↦ D.component i x) ≤ A * ‖D.partialSum (s n) x‖)
    (hB : ∀ n (x : E),
      ‖D.partialSum (s n) x‖ ≤ B * rademacherMoment p (fun i : s n ↦ D.component i x)) :
    D.Unconditional := by
  have hd : Dense D.finiteSumsOfRanges := fun x ↦ mem_closure_of_tendsto (hs x)
    (.of_forall fun n ↦ D.partialSum_mem_finiteSumsOfRanges (s n) x)
  apply D.unconditional_of_dense_of_bound hd (C := B * A)
  intro t
  refine (D.partialSum t).opNorm_le_bound (by positivity) fun x ↦ ?_
  rw [mul_assoc]
  refine le_of_tendsto_of_tendsto' (hs (D.partialSum t x)).norm
    (((hs x).norm.const_mul (A : ℝ)).const_mul (B : ℝ)) fun n ↦ ?_
  refine (hB n _).trans (mul_le_mul_of_nonneg_left ?_ B.coe_nonneg)
  rw [D.rademacherMoment_partialSum]
  exact (rademacherMoment_subtype_monotone hp (fun i ↦ D.component i x)
    Finset.inter_subset_right).trans (hA n x)

end

variable {ι 𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E]
  [NormedSpace 𝕜 E] (D : ProjectionFamily ι 𝕜 E)
  [CompleteSpace E] {s : ℕ → Finset ι}
  (hs : ∀ x, Tendsto (fun n ↦ D.partialSum (s n) x) atTop (𝓝 x))

-- Absorb the uniform bound on the adjoint partial sums into the dual test constant.
include hs in
private theorem exists_mul_norm_comp_partialSum_le (B : ℝ≥0) :
    ∃ K : ℝ≥0, ∀ n (f : StrongDual 𝕜 E), B * ‖f.comp (D.partialSum (s n))‖ ≤ K * ‖f‖ := by
  obtain ⟨M, hM⟩ := ContinuousLinearMap.exists_norm_le_of_tendsto_pointwise
    (T := fun n ↦ D.partialSum (s n)) (T₀ := ContinuousLinearMap.id 𝕜 E) hs
  let L : ℝ≥0 := ⟨M, (norm_nonneg _).trans (hM 0)⟩
  refine ⟨B * L, fun n f ↦ ?_⟩
  rw [NNReal.coe_mul, mul_assoc, mul_comm (L : ℝ)]
  exact mul_le_mul_of_nonneg_left ((f.opNorm_comp_le _).trans
    (mul_le_mul_of_nonneg_left (hM n) (norm_nonneg _))) B.coe_nonneg

-- Restriction of a functional to a finite projection preserves its components there.
omit [CompleteSpace E] in
private theorem comp_partialSum_components (t : Finset ι) (f : StrongDual 𝕜 E) :
    (fun i : t ↦ (f.comp (D.partialSum t)).comp (D.component i)) =
      fun i : t ↦ f.comp (D.component i) := by
  classical
  funext i
  ext x
  simp only [ContinuousLinearMap.comp_apply, partialSum_component, i.property, ite_true]

variable [DecidableEq ι]

include hs

/-- For a Schauder decomposition (take `s := Finset.range`), upper Rademacher estimates
on the ordered primal and dual sums at conjugate exponents characterize unconditionality.
Both estimates are relative to the corresponding unrandomized sum. -/
theorem unconditional_iff_adjoint_rademacher_bounds_of_tendsto {p q : ℝ}
    (hpq : p.HolderConjugate q) :
    D.Unconditional ↔ ∃ A B : ℝ≥0,
      (∀ n (x : E),
        rademacherMoment p (fun i : s n ↦ D.component i x) ≤ A * ‖D.partialSum (s n) x‖) ∧
      (∀ n (f : StrongDual 𝕜 E),
        rademacherMoment q (fun i : s n ↦ f.comp (D.component i)) ≤
          B * ‖f.comp (D.partialSum (s n))‖) := by
  constructor
  · intro hD
    obtain ⟨-, A, B, hA, hB⟩ :=
      (D.unconditional_iff_dense_and_adjoint_rademacher_bounds hpq).mp hD
    refine ⟨A, B, fun n x ↦ ?_, fun n f ↦ ?_⟩
    · simpa only [D.component_partialSum, Finset.coe_mem, ↓reduceIte] using
        hA (s n) (D.partialSum (s n) x)
    · simpa only [D.comp_partialSum_components] using hB (s n) (f.comp (D.partialSum (s n)))
  · rintro ⟨A, B, hA, hB⟩
    let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
    obtain ⟨K, hK⟩ := D.exists_mul_norm_comp_partialSum_le hs B
    exact D.unconditional_of_tendsto_of_rademacherMoment_bounds hs hpq.lt.le hA
      fun n ↦ D.norm_partialSum_le_of_adjoint_rademacher_bound hpq (s n) (B := K)
        fun f ↦ (hB n f).trans (hK n f)

/-- At exponent one, the ordered adjoint test uses the maximum over the dual sign cube,
expressed as a uniform bound for all choices of signs. -/
theorem unconditional_iff_adjoint_sign_bounds_of_tendsto :
    D.Unconditional ↔ ∃ A B : ℝ≥0,
      (∀ n (x : E),
        rademacherMoment 1 (fun i : s n ↦ D.component i x) ≤ A * ‖D.partialSum (s n) x‖) ∧
      (∀ n (f : StrongDual 𝕜 E) (ε : s n → ℤˣ),
        ‖∑ i : s n, ε i • f.comp (D.component i)‖ ≤ B * ‖f.comp (D.partialSum (s n))‖) := by
  constructor
  · intro hD
    obtain ⟨A, B, hA, hB⟩ := hD.exists_rademacher_adjoint_sign_bounds zero_lt_one
    refine ⟨A, B, fun n x ↦ ?_, fun n f ε ↦ ?_⟩
    · simpa only [D.component_partialSum, Finset.coe_mem, ↓reduceIte] using
        hA (s n) (D.partialSum (s n) x)
    · have h := hB (s n) (f.comp (D.partialSum (s n))) ε
      simp only [congrFun (D.comp_partialSum_components (s n) f)] at h
      exact h
  · rintro ⟨A, B, hA, hB⟩
    let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
    obtain ⟨K, hK⟩ := D.exists_mul_norm_comp_partialSum_le hs B
    exact D.unconditional_of_tendsto_of_rademacherMoment_bounds hs le_rfl hA
      fun n ↦ D.norm_partialSum_le_of_adjoint_sign_bound (s n) (B := K)
        fun f ε ↦ (hB n f ε).trans (hK n f)

end TauCeti.ProjectionFamily
