/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.LimitOrbit
import TauCeti.Algebra.Order.Floor.Ring
import TauCeti.Geometry.Symplectic.Floer.Tameness

/-!
# The limit of continuation cylinders converges to an orbit at each end

Let `ω` be a nondegenerate two-form on a compact boundaryless manifold `M`, such as a closed
symplectic manifold, and let `H₀` and `H₁` be Hamiltonians of period one in time all of whose
`1`-periodic orbits are nondegenerate. Continuation maps between their Floer complexes count
continuation cylinders: solutions of the Floer equation
`∂ₛu + J_{(s, t)}(u) (∂ₜu - X_{H_{(s, t)}}(u)) = 0` of period one in `t`, for the continuation
homotopy `H_{(s, t)}` (`TauCeti.Floer.continuationHomotopy`), which is `H₀` for `s ≤ 0` and `H₁`
for `s ≥ 1`, and for structures `J_{(s, t)}` that are likewise independent of `s` for `s ≤ 0` and
for `s ≥ 1`. A sequence of continuation cylinders of bounded energy converges, along a
subsequence, off the translates `Z + (0, n)` of a finite set `Z` of bubbling points
(`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_continuationHomotopy`, in
the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`).

This file proves that a `C¹` continuation cylinder of finite energy off the translates of a finite
set, which is the form of such a limit once its regularity is known, converges along each of its
two whole ends to a single `1`-periodic orbit: there are orbits `x₀` of `H₀` and `x₁` of `H₁` such
that the loops `t ↦ v(s, t)` converge to `x₀` as `s → -∞` and to `x₁` as `s → ∞`, pointwise in
`M` and uniformly after an injective immersion `e : M → F` into a finite-dimensional normed space,
such as a Whitney embedding
(`exists_mem_periodicSolutions_tendstoUniformly_of_floer_off_translates_continuationHomotopy`, in
the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`). With `Z = ∅` it applies to every `C¹`
continuation cylinder of finite energy. So the limit is a continuation trajectory from `x₀` to
`x₁`, the asymptotic condition under which continuation cylinders are counted and under which a
continuation cylinder is matched with the Floer cylinders that break off along its ends.

The proof applies, at each end, the theorem for Floer data independent of `s` near that end
(`exists_mem_periodicSolutions_tendstoUniformly_atBot_of_floer_off_translates_of_ends` and
`exists_mem_periodicSolutions_tendstoUniformly_atTop_of_floer_off_translates_of_ends`, in
`TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.LimitOrbit`), with the end data `H₀`,
`J_{(0, t)}` at `s ≤ 0` and `H₁`, `J_{(1, t)}` at `s ≥ 1`. Only these two end structures need to
be `C³`, tame and of period one in `t`; nothing is assumed of `J` between the ends. Each end
structure is uniformly tame: its tameness constant over the compact interval `t ∈ [0, 1]`
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_mul_norm_mvfderiv_sq_le`) serves every
`t`, by periodicity in `t`.

The Floer cylinders that break off between the solutions and their limit along the two ends, and
the bubbles at the points of `Z`, are not treated here.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, on finite-energy Floer trajectories and their limits at
  nondegenerate orbits.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ω : SmoothTwoForm I M} {e : M → F}

/-- **The limit of continuation cylinders in a closed manifold converges to an orbit at each end.**
Let `ω` be a nondegenerate two-form on a compact boundaryless manifold `M`, let `H₀` and `H₁` be
`C⁴` Hamiltonians of period one in time, all of whose `1`-periodic orbits are nondegenerate, and
let `J(z, x)` be almost complex structures on the tangent spaces of `M`, independent of `s` for
`s ≤ 0` and for `s ≥ 1`, whose end structures `J(0, t)` and `J(1, t)` are `C³` in the charts of
`M`, tamed by `ω` and of period one in `t`. Nothing is assumed of `J` between the ends. Let
`e : M → F` be a `C¹` injective map with injective differential into a finite-dimensional normed
space, such as a Whitney embedding.

Let `Z` be a finite set and let `v` be `C¹` off the translates `Z + (0, n)` of `Z`, of period one
in `t`, solving the Floer equation `∂ₛv + J_z(v) (∂ₜv - X_{H_z}(v)) = 0` there for the continuation
homotopy `H_z` from `H₀` to `H₁`, with integrable energy density over the strip `ℝ × [0, 1)`. Then
there are a `1`-periodic orbit `x₀` of `H₀` such that the loops `t ↦ v(s, t)` converge to `x₀` as
`s → -∞`, and a `1`-periodic orbit `x₁` of `H₁` such that they converge to `x₁` as `s → ∞`, in both
cases pointwise in `M` and uniformly after applying `e`. -/
theorem exists_mem_periodicSolutions_tendstoUniformly_of_floer_off_translates_continuationHomotopy
    (hω : ω.IsNondegenerate) {H₀ H₁ : ℝ → M → ℝ}
    (hH₀ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry H₀))
    (hH₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry H₁)) (hH₀per : Periodic H₀ 1)
    (hH₁per : Periodic H₁ 1) {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ₀s : ∀ α, ContDiffOn ℝ 3 (Floer.almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J (0, z.2))
      (univ ×ˢ (extChartAt I α).target))
    (hJ₁s : ∀ α, ContDiffOn ℝ 3 (Floer.almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J (1, z.2))
      (univ ×ˢ (extChartAt I α).target))
    (hJ₀t : ∀ t x, (hω.symplecticFormAt x).Tames (J (0, t) x))
    (hJ₁t : ∀ t x, (hω.symplecticFormAt x).Tames (J (1, t) x))
    (hJ₀per : Periodic (fun t ↦ J (0, t)) 1) (hJ₁per : Periodic (fun t ↦ J (1, t)) 1)
    (hJ₀ : ∀ s t, s ≤ 0 → J (s, t) = J (0, t))
    (hJ₁ : ∀ s t, 1 ≤ s → J (s, t) = J (1, t)) (he : ContMDiff I 𝓘(ℝ, F) 1 e)
    (he_inj : Injective e) (hde : ∀ p, Injective (mvfderiv I e p))
    (hnd₀ : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₀ t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H₀ t)) 0 1)
        (x 0))
    (hnd₁ : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 0 1)
        (x 0))
    {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M}
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z})
    (hvper : ∀ s t, v (s, t + 1) = v (s, t))
    (hvfl : ∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) v y).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) v)
      (univ ×ˢ Ico 0 1)) :
    (∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₀ t)) 1,
      TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atBot ∧
        ∀ t, Tendsto (fun s ↦ v (s, t)) atBot (𝓝 (x t))) ∧
      ∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 1,
        TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atTop ∧
          ∀ t, Tendsto (fun s ↦ v (s, t)) atTop (𝓝 (x t)) := by
  -- Each end structure `t ↦ J (σ, t)` is uniformly tame: its tameness constant over `t ∈ [0, 1]`
  -- serves every `t`, by periodicity in `t`.
  have hJc (σ : ℝ) (hJσ : ∀ α, ContDiffOn ℝ 3
      (Floer.almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J (σ, z.2))
      (univ ×ˢ (extChartAt I α).target))
      (hJσt : ∀ t x, (hω.symplecticFormAt x).Tames (J (σ, t) x))
      (hJσper : Periodic (fun t ↦ J (σ, t)) 1) :
      ∃ c > 0, ∀ t x (w : TangentSpace I x),
        c * ‖mvfderiv I e x w‖ ^ 2 ≤ hω.symplecticFormAt x w (J (σ, t) x w) := by
    obtain ⟨c, hc, hJc⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le
      ((isCompact_singleton (x := (0 : ℝ))).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1)))
      isCompact_univ (fun α _ ↦ (hJσ α).continuousOn.mono (prod_mono (subset_univ _) subset_rfl))
      (fun z _ x _ ↦ hJσt z.2 x) he
    refine ⟨c, hc, fun t x w ↦ ?_⟩
    rw [← hJσper.apply_fract t]
    exact hJc (0, Int.fract t) ⟨rfl, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩ x (mem_univ x) w
  obtain ⟨c₀, hc₀, hJc₀⟩ := hJc 0 hJ₀s hJ₀t hJ₀per
  obtain ⟨c₁, hc₁, hJc₁⟩ := hJc 1 hJ₁s hJ₁t hJ₁per
  exact ⟨hω.exists_mem_periodicSolutions_tendstoUniformly_atBot_of_floer_off_translates_of_ends
      hH₀ hH₀per hJ₀s he he_inj hde hc₀ hJc₀ hnd₀ (a := 0)
      (fun _ _ ↦ rfl) (fun z hz ↦ funext (continuationHomotopy_of_nonpos hz))
      (fun z hz ↦ hJ₀ z.1 z.2 hz) hv hvper hvfl hint,
    hω.exists_mem_periodicSolutions_tendstoUniformly_atTop_of_floer_off_translates_of_ends
      hH₁ hH₁per hJ₁s he he_inj hde hc₁ hJc₁ hnd₁ (b := 1)
      (fun _ _ ↦ rfl) (fun z hz ↦ funext (continuationHomotopy_of_one_le hz))
      (fun z hz ↦ hJ₁ z.1 z.2 hz) hv hvper hvfl hint⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
