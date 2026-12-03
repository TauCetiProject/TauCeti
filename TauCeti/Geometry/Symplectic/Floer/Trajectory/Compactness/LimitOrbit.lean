/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Closed
import TauCeti.Geometry.Symplectic.Floer.Manifold.Regularity
import TauCeti.MeasureTheory.Measure.BubblingSet

/-!
# The limit of Floer cylinders in a closed manifold converges to an orbit at each end

Let `ω` be a nondegenerate two-form on a compact boundaryless manifold `M`, such as a closed
symplectic manifold, let `H` be a Hamiltonian of period one in time all of whose `1`-periodic
orbits are nondegenerate, and let `J_t` be almost complex structures on the tangent spaces of `M`.
A sequence of Floer cylinders `∂ₛu + J_t(u) (∂ₜu - X_{H_t}(u)) = 0` of bounded energy has a
subsequence converging in `C¹` off the translates `Z + (0, n)` of a finite set `Z` of bubbling
points in the strip `ℝ × [0, 1)`, and the limit `v` is a `C¹` Floer cylinder of finite energy off
those translates (in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_translates_cylindrical`,
in `TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Regularity`).

This file proves that such a limit converges along each of its two whole ends to a single
`1`-periodic orbit: there are orbits `x₋` and `x₊` of `H` such that the loops `t ↦ v(s, t)`
converge to `x₋` as `s → -∞` and to `x₊` as `s → ∞`, pointwise in `M` and uniformly after an
injective immersion `e : M → F` into a finite-dimensional normed space, such as a Whitney embedding
(`exists_mem_periodicSolutions_tendstoUniformly_atBot_of_floer_off_translates` and
`exists_mem_periodicSolutions_tendstoUniformly_atTop_of_floer_off_translates`, in the same
namespace). So the limit is a Floer trajectory from `x₋` to `x₊`, the asymptotic condition
under which Floer cylinders are counted and under which the levels of a broken trajectory are
matched along their common orbits.

* **Regularity.** The bubbling points lie in a bounded part of the strip, so for some `a` both
  half-cylinders `|s| > a` avoid the translates of `Z`
  (`TauCeti.exists_forall_lt_abs_fst_notMem`). There `v` is a `C¹` solution of the Floer
  equation, hence as regular as the data, by elliptic regularity
  (`TauCeti.SmoothTwoForm.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv`): for a `C⁴`
  Hamiltonian and structures `C³` in the charts of `M`, it is `C³`.
* **Energy.** The energy of `v` over the strip is finite, hence so is its energy over each
  half-cylinder.
* **The ends.** A `C³` finite-energy Floer half-cylinder with cylindrical data in a closed manifold
  converges along its whole end to a nondegenerate orbit, as `s → ∞`
  (`exists_mem_periodicSolutions_tendstoUniformly_atTop_of_floer_of_cylindrical`) and as `s → -∞`
  (`exists_mem_periodicSolutions_tendstoUniformly_atBot_of_floer_of_cylindrical`, through the
  reflection `(s, t) ↦ (-s, -t)`), both in
  `TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Closed`.

The Floer cylinders that break off between the solutions and their limit along the two ends, and
the bubbles at the points of `Z`, are not treated here.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611, on the compactness of spaces of connecting trajectories.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, on finite-energy Floer trajectories and their limits at
  nondegenerate orbits.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ}
  {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {e : M → F}

omit [I.Boundaryless] [CompactSpace M] in
/-- The Hamiltonian vector fields of a `C⁴` Hamiltonian `H_t dt`, read in the charts of `M`, are
`C³`. -/
private theorem contDiffOn_hamiltonianVectorFieldInChartAt_of_contMDiff_four
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 4 (uncurry H)) {n : ℕ∞}
    (hn : ((n + 1 : ℕ∞) : WithTop ℕ∞) ≤ 4) (α : M) :
    ContDiffOn ℝ n (ω.hamiltonianVectorFieldInChartAt α fun z : ℝ × ℝ ↦ H z.2)
      (univ ×ˢ (extChartAt I α).target) :=
  hω.contDiffOn_hamiltonianVectorFieldInChartAt (fun _ _ _ ↦ ((hH.of_le hn).comp
    ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)).contMDiffAt) α

omit [CompactSpace M] in
/-- By elliptic regularity a `C¹` Floer cylinder off the translates of `Z`, for a `C⁴` Hamiltonian
and structures `C³` in the charts of `M`, is `C³` there. -/
private theorem contMDiffOn_three_of_floer_off_translates (hω : ω.IsNondegenerate)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 4 (uncurry H))
    (hJ : ∀ α, ContDiffOn ℝ 3 (Floer.almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J z.2)
      (univ ×ˢ (extChartAt I α).target))
    {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M}
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z})
    (hvfl : ∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y.2 (v y))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) v y).toLinearMap) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} :=
  ω.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv (isOpen_setOf_fract_snd_notMem Z)
    (fun α ↦ (hJ α).mono (prod_mono (subset_univ _) subset_rfl))
    (fun α ↦ contDiffOn_hamiltonianVectorFieldInChartAt_zero ω α)
    (fun α ↦ (contDiffOn_hamiltonianVectorFieldInChartAt_of_contMDiff_four hω hH (n := 3)
      (by norm_num) α).mono (prod_mono (subset_univ _) subset_rfl)) hv hvfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- A Floer cylinder with integrable energy density over the strip `ℝ × [0, 1)` has finite energy
over `S × [0, 1]` for every `S`. -/
private theorem setLIntegral_floerEnergyDensity_ne_top {v : ℝ × ℝ → M}
    (hint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) v)
      (univ ×ˢ Ico 0 1)) (S : Set ℝ) :
    ∫⁻ z in S ×ˢ Icc 0 1, ENNReal.ofReal
      (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) v z) ≠ ⊤ := by
  refine ((lintegral_mono_set (prod_mono (subset_univ S) subset_rfl)).trans_lt ?_).ne
  rw [setLIntegral_congr (show (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 =ᵐ[volume] univ ×ˢ Ico 0 1 by
    rw [Measure.volume_eq_prod]; exact Measure.set_prod_ae_eq (by rfl) Ico_ae_eq_Icc.symm)]
  exact hint.lintegral_lt_top

/-- **The limit of Floer cylinders in a closed manifold converges to an orbit at its negative end.**
Let `ω` be a nondegenerate two-form on a compact boundaryless manifold `M`, `H` a `C⁴` Hamiltonian,
`1`-periodic in time, all of whose `1`-periodic orbits are nondegenerate, and `J_t` almost complex
structures, `C³` in the charts of `M`. Let `e : M → F` be a `C¹` injective map with injective
differential into a finite-dimensional normed space, such as a Whitney embedding, with the
structures uniformly tame with respect to `e`, `c ‖d e v‖² ≤ ω(v, J_t v)` with `c > 0`.

Let `Z` be a finite set and let `v` be `C¹` off the translates `Z + (0, n)` of `Z`, of period one
in `t`, solving the Floer equation `∂ₛv + J_t(v) (∂ₜv - X_{H_t}(v)) = 0` there, with integrable
energy density over the strip `ℝ × [0, 1)`. This is the limit of a sequence of Floer cylinders of
bounded energy given by
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_translates_cylindrical`.
Then there is a `1`-periodic orbit `x₋` of `H` such that the loops `t ↦ v(s, t)` converge to `x₋`
as `s → -∞`, pointwise in `M` and uniformly after applying `e`. -/
theorem exists_mem_periodicSolutions_tendstoUniformly_atBot_of_floer_off_translates
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 4 (uncurry H))
    (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 3 (Floer.almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J z.2)
      (univ ×ˢ (extChartAt I α).target))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ p, Injective (mvfderiv I e p)) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J t x v))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H t)) 0 1)
        (x 0))
    {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M}
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z})
    (hvper : ∀ s t, v (s, t + 1) = v (s, t))
    (hvfl : ∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y.2 (v y))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) v y).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) v)
      (univ ×ˢ Ico 0 1)) :
    ∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atBot ∧
        ∀ t, Tendsto (fun s ↦ v (s, t)) atBot (𝓝 (x t)) := by
  -- The half-cylinder `s < -a` avoids the translates of `Z`, so `v` is `C³` there.
  obtain ⟨a, ha⟩ := exists_forall_lt_abs_fst_notMem Z
  have hneg : Iio (-a) ×ˢ (univ : Set ℝ) ⊆ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} := fun y hy ↦
    ha y (lt_abs.2 (Or.inr (lt_neg_of_lt_neg hy.1)))
  exact hω.exists_mem_periodicSolutions_tendstoUniformly_atBot_of_floer_of_cylindrical
    (hH.of_le (by norm_num)) hHper (fun α ↦ (hJ α).of_le (by norm_num))
    (contDiffOn_hamiltonianVectorFieldInChartAt_of_contMDiff_four hω hH (n := 2) (by norm_num))
    he he_inj hde hc hJc hnd
    ((contMDiffOn_three_of_floer_off_translates hω hH hJ hv hvfl).mono hneg)
    (fun s _ t ↦ hvper s t) (fun y hy ↦ hvfl y (hneg hy))
    (setLIntegral_floerEnergyDensity_ne_top hint _)

/-- **The limit of Floer cylinders in a closed manifold converges to an orbit at its positive end.**
Under the hypotheses of
`exists_mem_periodicSolutions_tendstoUniformly_atBot_of_floer_off_translates` there is a
`1`-periodic orbit `x₊` of `H` such that the loops `t ↦ v(s, t)` converge to `x₊` as `s → ∞`,
pointwise in `M` and uniformly after applying `e`. -/
theorem exists_mem_periodicSolutions_tendstoUniformly_atTop_of_floer_off_translates
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 4 (uncurry H))
    (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 3 (Floer.almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J z.2)
      (univ ×ˢ (extChartAt I α).target))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ p, Injective (mvfderiv I e p)) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J t x v))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H t)) 0 1)
        (x 0))
    {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M}
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z})
    (hvper : ∀ s t, v (s, t + 1) = v (s, t))
    (hvfl : ∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y.2 (v y))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) v y).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) v)
      (univ ×ˢ Ico 0 1)) :
    ∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atTop ∧
        ∀ t, Tendsto (fun s ↦ v (s, t)) atTop (𝓝 (x t)) := by
  -- The half-cylinder `s > a` avoids the translates of `Z`, so `v` is `C³` there.
  obtain ⟨a, ha⟩ := exists_forall_lt_abs_fst_notMem Z
  have hpos : Ioi a ×ˢ (univ : Set ℝ) ⊆ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} := fun y hy ↦
    ha y (lt_abs.2 (Or.inl hy.1))
  exact hω.exists_mem_periodicSolutions_tendstoUniformly_atTop_of_floer_of_cylindrical
    (hH.of_le (by norm_num)) hHper (fun α ↦ (hJ α).of_le (by norm_num))
    (contDiffOn_hamiltonianVectorFieldInChartAt_of_contMDiff_four hω hH (n := 2) (by norm_num))
    he he_inj hde hc hJc hnd
    ((contMDiffOn_three_of_floer_off_translates hω hH hJ hv hvfl).mono hpos)
    (fun s _ t ↦ hvper s t) (fun y hy ↦ hvfl y (hpos hy))
    (setLIntegral_floerEnergyDensity_ne_top hint _)

end TauCeti.SmoothTwoForm.IsNondegenerate
