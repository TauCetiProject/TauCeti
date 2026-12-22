/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.CylinderAction
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Neck

/-!
# The continuation cylinder breaking off along a long continuation neck in a closed manifold

Some necks of the families of Floer data used to compare pair-of-pants products carry a
continuation homotopy: on the ends of the pair-of-pants continuation family
(`TauCeti.Floer.pairOfPantsContinuationPerturbation`), in the signed end coordinates `(σ, t)` of
an end `q` the datum is the continuation homotopy `H_{(s, t)} = H₀(t) + β(s) (H₁(t) - H₀(t))`
(`TauCeti.Floer.continuationHomotopy`) from the inner to the outer Hamiltonian of `q`, at
`(σ - L_q, t)` for the neck position `L_q`. As the neck positions go to infinity, a solution of the
family read from the neck position is a solution of the continuation homotopy on bands
`σₖ ≤ s ≤ τₖ` with `σₖ → -∞` and `τₖ → ∞`.

This file shows that such solutions break off a continuation cylinder between two orbits. Let `ω`
be a nondegenerate two-form on a compact boundaryless manifold `M`, let `H₀`, `H₁` be `C⁴`
Hamiltonians of period one in time all of whose `1`-periodic orbits are nondegenerate, and let
`J(z, x)` be almost complex structures tamed by `ω`, of period one in `t` and independent of `s`
for `s ≤ 0` and for `s ≥ 1`. Let `uₖ` be smooth maps of period one in `t` solving the continuation
equation `∂ₛu + J_z(u) (∂ₜu - X_{H_z}(u)) = 0` on the bands, with Floer energy at most `E₀` over the
rectangles `[σₖ, τₖ] × [0, 1)`. A subsequence converges, locally uniformly after an injective
immersion `e : M → F` into a finite-dimensional normed space such as a Whitney embedding, off the
translates `Z + (0, n)` of a finite set `Z` of bubbling points, to a `C¹` continuation cylinder `v`
from `H₀` to `H₁` on the whole cylinder off those translates, whose energy plus `#Z * δ` is at most
`E₀`, for a threshold `δ > 0` depending only on the data. The loops `t ↦ v(s, t)` converge to a
`1`-periodic orbit of `H₀` as `s → -∞` and to a `1`-periodic orbit of `H₁` as `s → ∞`. This is
`exists_pos_forall_exists_mem_periodicSolutions_subseq_off_translates_Icc_continuationHomotopy`, in
the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`.

It is the case `a = 0`, `b = 1` of the theorem for data cylindrical near the two ends,
`exists_pos_forall_exists_mem_periodicSolutions_subseq_off_translates_Icc_of_ends`
(`TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Neck`): the continuation homotopy of
`C³` Hamiltonians is `C³` (`TauCeti.Floer.contMDiff_uncurry_continuationHomotopy`), of period one in
`t` (`TauCeti.Floer.continuationHomotopy_add_one`), and equal to `H₀` for `s ≤ 0` and to `H₁` for
`s ≥ 1` (`TauCeti.Floer.continuationHomotopy_of_nonpos`,
`TauCeti.Floer.continuationHomotopy_of_one_le`).
For solutions on the whole cylinder the convergence is
`TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.Regularity`, and the orbits at the ends
of the limit are `TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.LimitOrbit`.

Matching the end orbits of the limit with those of the neighbouring levels, choosing the heights so
that no energy is lost between the levels, and the bubbles at the points of `Z` are not treated
here.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lectures 2 and 3, on continuation cylinders and Floer breaking.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the compatibility of the pair-of-pants product with continuation maps.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off finitely many points).
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ω : SmoothTwoForm I M} {e : M → F} {H₀ H₁ : ℝ → M → ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- **Continuation solutions on long necks in a closed manifold break off a continuation cylinder
between two orbits.** Let `ω` be a nondegenerate two-form on a compact boundaryless manifold `M`,
let `H₀` and `H₁` be `C⁴` Hamiltonians of period one in time, all of whose `1`-periodic orbits are
nondegenerate, and let `J(z, x)` be almost complex structures on the tangent spaces of `M`, tamed by
`ω`, `C²` in the charts of `M`, of period one in `t`, and independent of `s` for `s ≤ 0` and for
`s ≥ 1`, whose end structures `J(0, t)` and `J(1, t)` are `C³` in the charts of `M`. Let
`e : M → F` be a `C¹` injective map with injective differential into a finite-dimensional normed
space, such as a Whitney embedding. There is a threshold `δ > 0` with the following property. Let
`σₖ → -∞` and `τₖ → ∞`, and let `uₖ : ℝ × ℝ → M` be smooth maps of period one in `t` which solve
the Floer equation `∂ₛu + J_z(u) (∂ₜu - X_{H_z}(u)) = 0` of the continuation homotopy `H_z` from
`H₀` to `H₁` on the bands `σₖ ≤ s ≤ τₖ`, with integrable Floer energy density over the rectangles
`[σₖ, τₖ] × [0, 1)` and Floer energy over them at most `E₀`. Then there are a subsequence `φ`, a
finite set `Z` in the strip `ℝ × [0, 1)` with `#Z * δ ≤ E₀` and a map `v` of period one in `t`
such that, writing `G` for the complement of the translates `Z + (0, n)` of `Z`,

* `v` is `C¹` on `G` and solves the Floer equation of the continuation homotopy there;
* along `φ` the solutions converge to `v` on `G`, locally uniformly after applying `e`;
* the energy density of `v` is integrable over the strip `ℝ × [0, 1)`, and the energy of `v` over
  the strip plus `#Z * δ` is at most `E₀`;
* there are a `1`-periodic orbit `x₀` of `H₀` and a `1`-periodic orbit `x₁` of `H₁` such that the
  loops `t ↦ v(s, t)` converge to `x₀` as `s → -∞` and to `x₁` as `s → ∞`, pointwise in `M` and
  uniformly after applying `e`. -/
theorem
    exists_pos_forall_exists_mem_periodicSolutions_subseq_off_translates_Icc_continuationHomotopy
    (hω : ω.IsNondegenerate) (hH₀ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry H₀))
    (hH₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry H₁)) (hH₀per : Periodic H₀ 1)
    (hH₁per : Periodic H₁ 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJ₀s : ∀ α, ContDiffOn ℝ 3 (Floer.almostComplexInChartAt I α fun t ↦ J (0, t))
      (univ ×ˢ (extChartAt I α).target))
    (hJ₁s : ∀ α, ContDiffOn ℝ 3 (Floer.almostComplexInChartAt I α fun t ↦ J (1, t))
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
    (hJper : ∀ s t, J (s, t + 1) = J (s, t)) (hJ₀ : ∀ s t, s ≤ 0 → J (s, t) = J (0, t))
    (hJ₁ : ∀ s t, 1 ≤ s → J (s, t) = J (1, t)) (he : ContMDiff I 𝓘(ℝ, F) 1 e)
    (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd₀ : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₀ t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H₀ t)) 0 1)
        (x 0))
    (hnd₁ : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 0 1)
        (x 0)) :
    ∃ δ > 0, ∀ ⦃σ τ : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄, Tendsto σ atTop atBot →
      Tendsto τ atTop atTop → (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k s t, u k (s, t + 1) = u k (s, t)) →
      (∀ k z, z.1 ∈ Icc (σ k) (τ k) → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J z (u k z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u k) z).toLinearMap) →
      (∀ k, IntegrableOn
        (ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u k))
        (Icc (σ k) (τ k) ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in Icc (σ k) (τ k) ×ˢ Ico 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u k) z ≤ E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) v)
          (univ ×ˢ Ico 0 1) ∧
        (∫ y in univ ×ˢ Ico 0 1,
            ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) v y) +
          Z.card * δ ≤ E₀ ∧
        (∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₀ t)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atBot ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atBot (𝓝 (x t))) ∧
        ∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atTop (𝓝 (x t)) :=
  hω.exists_pos_forall_exists_mem_periodicSolutions_subseq_off_translates_Icc_of_ends
    contMDiff_const
    (contMDiff_uncurry_continuationHomotopy (n := 3) (hH₀.of_le (by norm_num))
      (hH₁.of_le (by norm_num)))
    hJ hJt (fun _ _ ↦ rfl) (continuationHomotopy_add_one hH₀per hH₁per) hJper hH₀ hH₁ hJ₀s hJ₁s
    (a := 0) (b := 1) (fun _ _ ↦ rfl) (fun _ hz ↦ funext (continuationHomotopy_of_nonpos hz))
    (fun z hz ↦ hJ₀ z.1 z.2 hz) (fun _ _ ↦ rfl)
    (fun _ hz ↦ funext (continuationHomotopy_of_one_le hz)) (fun z hz ↦ hJ₁ z.1 z.2 hz) he
    he_inj hde hnd₀ hnd₁

end TauCeti.SmoothTwoForm.IsNondegenerate
