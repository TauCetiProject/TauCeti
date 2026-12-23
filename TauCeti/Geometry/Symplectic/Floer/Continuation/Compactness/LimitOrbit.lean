/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.LimitOrbit
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Geometry.Symplectic.Floer.Manifold.Reflection
import TauCeti.Geometry.Symplectic.Floer.Tameness
import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit
import TauCeti.MeasureTheory.Measure.BubblingSet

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
structure is uniformly tame: its tameness constant over the compact interval `t ∈ [0, 1]` serves
every `t`, by periodicity in `t` (`exists_pos_forall_mul_norm_mvfderiv_sq_le_of_periodic_of_snd`, in
the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`). The positive end alone, which needs only
the end data `H₁` and `J_{(1, t)}`, is
`exists_mem_periodicSolutions_tendstoUniformly_atTop_of_floer_off_translates_continuationHomotopy`.

The negative end is also treated with the nondegeneracy of the orbits of `H₀` replaced by that of
the reflected Hamiltonian `-H₀(-t)`, the form of the hypothesis taken along the negative end by
`TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.Breaking`
(`…_tendstoUniformly_atBot_of_floer_off_translates_neg_continuationHomotopy`, and with the positive
end `…_tendstoUniformly_of_floer_off_translates_neg_continuationHomotopy`). The
reflected limit `w ↦ v(-w)` is, on `s ≥ 0`, a Floer half-cylinder of `-H₀(-t)` and `J(0, -t)`
off the reflected bubbling points (`TauCeti.Geometry.Symplectic.Floer.Manifold.Reflection`), so its
loops converge to an orbit of `-H₀(-t)` as `s → ∞`.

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

/-- **The limit of continuation cylinders converges to an orbit at its positive end.** The
positive-end half of
`exists_mem_periodicSolutions_tendstoUniformly_of_floer_off_translates_continuationHomotopy`: only
the end data `H₁` and `J(1, t)` at `s ≥ 1` need to be regular and nondegenerate, and the loops of
`v` converge to a one-periodic orbit of `H₁` as `s → ∞`. -/
theorem
    exists_mem_periodicSolutions_tendstoUniformly_atTop_of_floer_off_translates_continuationHomotopy
    (hω : ω.IsNondegenerate) {H₀ H₁ : ℝ → M → ℝ}
    (hH₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry H₁)) (hH₁per : Periodic H₁ 1)
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ₁s : ∀ α, ContDiffOn ℝ 3 (Floer.almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J (1, z.2))
      (univ ×ˢ (extChartAt I α).target))
    (hJ₁t : ∀ t x, (hω.symplecticFormAt x).Tames (J (1, t) x))
    (hJ₁per : Periodic (fun t ↦ J (1, t)) 1) (hJ₁ : ∀ s t, 1 ≤ s → J (s, t) = J (1, t))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ p, Injective (mvfderiv I e p))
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
    ∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 1,
      TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atTop ∧
        ∀ t, Tendsto (fun s ↦ v (s, t)) atTop (𝓝 (x t)) := by
  -- The end structure `t ↦ J (1, t)` is uniformly tame, by periodicity in `t`.
  obtain ⟨c₁, hc₁, hJc₁⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_of_periodic_of_snd
    one_pos hJ₁per isCompact_univ (fun α _ ↦ (hJ₁s α).continuousOn) (fun t _ x _ ↦ hJ₁t t x) he
  exact hω.exists_mem_periodicSolutions_tendstoUniformly_atTop_of_floer_off_translates_of_ends
    hH₁ hH₁per hJ₁s he he_inj hde hc₁ (fun t x ↦ hJc₁ t x (mem_univ x)) hnd₁ (b := 1)
    (fun _ _ ↦ rfl) (fun z hz ↦ funext (continuationHomotopy_of_one_le hz))
    (fun z hz ↦ hJ₁ z.1 z.2 hz) hv hvper hvfl hint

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
  -- The end structure `t ↦ J (0, t)` is uniformly tame, by periodicity in `t`.
  obtain ⟨c₀, hc₀, hJc₀⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_of_periodic_of_snd
    one_pos hJ₀per isCompact_univ (fun α _ ↦ (hJ₀s α).continuousOn) (fun t _ x _ ↦ hJ₀t t x) he
  exact ⟨hω.exists_mem_periodicSolutions_tendstoUniformly_atBot_of_floer_off_translates_of_ends
      hH₀ hH₀per hJ₀s he he_inj hde hc₀ (fun t x ↦ hJc₀ t x (mem_univ x)) hnd₀ (a := 0)
      (fun _ _ ↦ rfl) (fun z hz ↦ funext (continuationHomotopy_of_nonpos hz))
      (fun z hz ↦ hJ₀ z.1 z.2 hz) hv hvper hvfl hint,
    exists_mem_periodicSolutions_tendstoUniformly_atTop_of_floer_off_translates_continuationHomotopy
      hω hH₁ hH₁per hJ₁s hJ₁t hJ₁per hJ₁ he he_inj hde hnd₁ hv hvper hvfl hint⟩

/-- **The limit of continuation cylinders converges to an orbit at its negative end, under the
reflected nondegeneracy hypothesis.** The negative-end half of
`exists_mem_periodicSolutions_tendstoUniformly_of_floer_off_translates_continuationHomotopy`,
with the nondegeneracy of the one-periodic orbits of `H₀` replaced by that of the reflected
Hamiltonian `-H₀(-t)`: the reflected limit `w ↦ v(-w)` is, on `s ≥ 0`, a Floer half-cylinder of
`-H₀(-t)` and `J(0, -t)` off the reflected bubbling points, so its loops converge to an orbit of
`-H₀(-t)` as `s → ∞`, and the loops of `v` to the reversed orbit as `s → -∞`. -/
theorem
exists_mem_periodicSolutions_tendstoUniformly_atBot_of_floer_off_translates_neg_continuationHomotopy
    (hω : ω.IsNondegenerate) {H₀ H₁ : ℝ → M → ℝ}
    (hH₀ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry H₀)) (hH₀per : Periodic H₀ 1)
    (hH₁per : Periodic H₁ 1) {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ₀s : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J (0, z.2))
      (univ ×ˢ (extChartAt I α).target))
    (hJ₀t : ∀ t x, (hω.symplecticFormAt x).Tames (J (0, t) x))
    (hJ₀per : Periodic (fun t ↦ J (0, t)) 1) (hJ₀ : ∀ s t, s ≤ 0 → J (s, t) = J (0, t))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H₀ (-t) y)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H₀ (-t) y)) 0 1) (x 0))
    {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M}
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z})
    (hvper : ∀ s t, v (s, t + 1) = v (s, t))
    (hvfl : ∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) v y).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) v)
      (univ ×ˢ Ico 0 1)) :
    ∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₀ t)) 1,
      TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atBot ∧
        ∀ t, Tendsto (fun s ↦ v (s, t)) atBot (𝓝 (x t)) := by
  -- The reflected end data, read on the strip; the reflected end structures are uniformly tame,
  -- by periodicity in `t`.
  obtain ⟨hH₀', hH₀per', hJ₀s'⟩ :=
    contMDiff_and_periodic_and_contDiffOn_almostComplexInChartAt_neg hH₀ hH₀per hJ₀s
  have hJ' (α : M) : ContDiffOn ℝ 3
      (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ (fun t ↦ J (0, -t)) z.2)
      (univ ×ˢ (extChartAt I α).target) :=
    contDiffOn_almostComplexInChartAt_comp (J := fun t ↦ J (0, -t)) (hJ₀s' α) contDiff_snd
      fun _ hp ↦ ⟨mem_univ _, hp.2⟩
  obtain ⟨c, hc, hJc⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_of_periodic_of_snd one_pos
    (J := fun t ↦ J (0, -t)) hJ₀per.comp_neg isCompact_univ (fun α _ ↦ (hJ' α).continuousOn)
    (fun t _ x _ ↦ hJ₀t _ x) he
  -- The reflected limit, off the reflected bubbling points.
  have hs : ∀ (w : ℝ × ℝ) (x : M), (fun _ _ ↦ (0 : ℝ)) w x = -(fun _ _ ↦ (0 : ℝ)) (-w) x :=
    fun _ _ ↦ neg_zero.symm
  have ht : ∀ (w : ℝ × ℝ) (x : M), (fun w x ↦ -continuationHomotopy H₀ H₁ (-w) x) w x =
      -continuationHomotopy H₀ H₁ (-w) x := fun _ _ ↦ rfl
  obtain ⟨x, hx, hconv, hpt⟩ :=
    hω.exists_mem_periodicSolutions_tendstoUniformly_atTop_of_floer_off_translates_of_ends
      (H := fun t y ↦ -H₀ (-t) y) (J := fun t ↦ J (0, -t))
      hH₀' hH₀per' hJ' he he_inj hde hc (fun t y w ↦ hJc t y (mem_univ y) w)
      hnd (Ks := fun _ _ ↦ 0) (Kt := fun w y ↦ -continuationHomotopy H₀ H₁ (-w) y)
      (Jz := fun w ↦ J (-w)) (b := 0) (fun _ _ ↦ rfl)
      (fun z hz ↦ funext fun y ↦ by
        rw [continuationHomotopy_of_nonpos (by simpa using hz), Prod.snd_neg])
      (fun z hz ↦ by
        have hJz := hJ₀ (-z).1 (-z).2 (by rw [Prod.fst_neg]; linarith)
        rwa [Prod.mk.eta, Prod.snd_neg] at hJz)
      (Z := Z.image fun z ↦ (-z.1, Int.fract (-z.2))) (v := fun w ↦ v (-w))
      (hv.comp contDiff_neg.contMDiff.contMDiffOn fun _ hy ↦ neg_mem_setOf_fract_snd_notMem hy)
      (fun s t ↦ by simpa using (hvper (-s) (-(t + 1))).symm)
      (fun y hy ↦ (ω.isComplexLinearMap_perturbedMFDeriv_comp_neg_iff v y _ hs ht).2
        (hvfl (-y) (neg_mem_setOf_fract_snd_notMem hy)))
      ((ω.integrableOn_floerEnergyDensity_comp_neg_univ_prod_Ico_iff v hs ht hvper
        (fun _ _ ↦ rfl) (continuationHomotopy_add_one hH₀per hH₁per)).2 hint)
  -- The loops of `v` at `s` are the reversed loops of the reflection at `-s`.
  refine ⟨fun t ↦ x (-t), (comp_neg_mem_periodicSolutions_hamiltonianVectorField_iff ω H₀).2 hx,
    fun U hU ↦ (tendsto_neg_atBot_atTop.eventually (hconv U hU)).mono fun s hs t ↦ ?_,
    fun t ↦ ?_⟩
  · simpa only [comp_apply, Prod.neg_mk, neg_neg] using hs (-t)
  · simpa only [comp_def, Prod.neg_mk, neg_neg] using (hpt (-t)).comp tendsto_neg_atBot_atTop

/-- **The limit of continuation cylinders converges to an orbit at each end, under the reflected
nondegeneracy hypothesis at its negative end.** The form of
`exists_mem_periodicSolutions_tendstoUniformly_of_floer_off_translates_continuationHomotopy` taken
along the ends of breaking continuation cylinders: the one-periodic orbits of the reflected
Hamiltonian `-H₀(-t)` and of `H₁` are nondegenerate, and the loops of `v` converge to a one-periodic
orbit of `H₀` as `s → -∞` and to a one-periodic orbit of `H₁` as `s → ∞`. -/
theorem
    exists_mem_periodicSolutions_tendstoUniformly_of_floer_off_translates_neg_continuationHomotopy
    (hω : ω.IsNondegenerate) {H₀ H₁ : ℝ → M → ℝ}
    (hH₀ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry H₀))
    (hH₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry H₁)) (hH₀per : Periodic H₀ 1)
    (hH₁per : Periodic H₁ 1) {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ₀s : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J (0, z.2))
      (univ ×ˢ (extChartAt I α).target))
    (hJ₁s : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J (1, z.2))
      (univ ×ˢ (extChartAt I α).target))
    (hJ₀t : ∀ t x, (hω.symplecticFormAt x).Tames (J (0, t) x))
    (hJ₁t : ∀ t x, (hω.symplecticFormAt x).Tames (J (1, t) x))
    (hJ₀per : Periodic (fun t ↦ J (0, t)) 1) (hJ₁per : Periodic (fun t ↦ J (1, t)) 1)
    (hJ₀ : ∀ s t, s ≤ 0 → J (s, t) = J (0, t))
    (hJ₁ : ∀ s t, 1 ≤ s → J (s, t) = J (1, t)) (he : ContMDiff I 𝓘(ℝ, F) 1 e)
    (he_inj : Injective e) (hde : ∀ p, Injective (mvfderiv I e p))
    (hnd₀ : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H₀ (-t) y)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H₀ (-t) y)) 0 1) (x 0))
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
  refine ⟨?_,
    exists_mem_periodicSolutions_tendstoUniformly_atTop_of_floer_off_translates_continuationHomotopy
      hω hH₁ hH₁per hJ₁s hJ₁t hJ₁per hJ₁ he he_inj hde hnd₁ hv hvper hvfl hint⟩
  -- The name of the negative-end theorem fills a whole line, so it starts at the first column.
  exact
exists_mem_periodicSolutions_tendstoUniformly_atBot_of_floer_off_translates_neg_continuationHomotopy
    hω hH₀ hH₀per hH₁per hJ₀s hJ₀t hJ₀per hJ₀ he he_inj hde hnd₀ hv hvper hvfl hint

end TauCeti.SmoothTwoForm.IsNondegenerate
