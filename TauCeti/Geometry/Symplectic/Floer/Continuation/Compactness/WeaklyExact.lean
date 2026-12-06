/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.CylinderAction
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.WeaklyExact

/-!
# Compactness of continuation cylinders in a closed weakly exact manifold

Let `ω` be a nondegenerate two-form on a closed manifold `M` that is weakly exact, its integral over
every sphere vanishing (`TauCeti.IsWeaklyExact`), as for the symplectic form of a closed
symplectically aspherical manifold. Continuation maps between the Floer complexes of two
period-one Hamiltonians `H₀` and `H₁` count continuation cylinders: maps `u : ℝ × ℝ → M` of period
one in `t` solving `∂ₛu + J_{(s, t)}(u) (∂ₜu - X_{H_{(s, t)}}(u)) = 0` for the continuation
homotopy `H_{(s, t)} = H₀(t) + β(s) (H₁(t) - H₀(t))` (`TauCeti.Floer.continuationHomotopy`) and
almost complex structures `J_{(s, t)}` independent of `s` for `s ≤ 0` and for `s ≥ 1`. They are
also the levels that break off along the necks of the families of pairs of pants comparing the
pair-of-pants products of two choices of Floer data.

In a closed manifold, a sequence of continuation cylinders of bounded energy converges, along a
subsequence, off a finite set of bubbling points, each carrying a plane holomorphic for the
structure frozen there, whose area lies between a positive quantum and the mass lost there (in the
namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_pos_forall_exists_rescale_lintegral_eval₂_le_subseq_off_finset_continuationHomotopy`). In a
weakly exact manifold such a plane of finite area has area zero, so no sphere bubbles off. This file
draws the consequence, in the same namespace.

* **Compactness without bubbling**
  (`exists_tendstoLocallyUniformly_comp_subseq_continuationHomotopy_of_isWeaklyExact`). A
  sequence of continuation cylinders of energy at most `E₀` has a subsequence whose energy densities
  are bounded on compact sets and which converges in `C¹` on compact sets, on the whole cylinder,
  to a `C¹` continuation cylinder `v` of energy at most `E₀`.

It is the case `a = 0`, `b = 1` of compactness without bubbling for Floer data independent of `s`
near the ends (`exists_tendstoLocallyUniformly_comp_subseq_of_ends_of_isWeaklyExact`). The energy
may still escape along the ends `s → ±∞`, where Floer cylinders of `H₀` and of `H₁` break off; that
breaking is not treated here.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611 (Floer homology of symplectically aspherical manifolds, where no sphere bubbles occur).
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on the compactness of continuation cylinders.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {e : M → F}
  {H₀ H₁ : ℝ → M → ℝ} {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- **Compactness of continuation cylinders in a closed weakly exact manifold.** Let `ω` be a
nondegenerate two-form on a closed manifold `M` that is weakly exact, its integral over every
sphere vanishing (`TauCeti.IsWeaklyExact`). Let `H₀` and `H₁` be `C³` Hamiltonians of period one
in time, and let `J(z, x)` be almost complex structures on the tangent spaces of `M`, tamed by `ω`,
`C²` in the charts of `M`, of period one in `t`, independent of `s` for `s ≤ 0` and for `s ≥ 1`,
with every frozen structure `J_z` a smooth almost complex structure. Let `e : M → F` be an
injective `C¹` map into a normed space, such as the Whitney embedding. Let `uₖ : ℝ × ℝ → M` be
smooth continuation cylinders, solutions of the Floer equation for the continuation homotopy
`H_{(s, t)}` of `H₀` and `H₁` (`TauCeti.Floer.continuationHomotopy`), of period one in `t`, with
integrable Floer energy density over the strip `ℝ × [0, 1)` and Floer energy over it at most `E₀`.
Then no bubbling occurs: there are a subsequence `φ` and a map `v` of period one in `t` such that,
along `φ`,

* the energy densities are uniformly bounded on every compact set;
* `v` is `C¹`, and the solutions converge to `v` locally uniformly after applying `e`, and
  pointwise in `M`;
* the convergence holds in `C¹`: for every `α ∈ M`, the derivatives of the coordinate expressions
  `extChartAt I α ∘ u_{φ n}` converge to the derivative of `extChartAt I α ∘ v` locally uniformly
  on the open set of points at which `v` lies in the source of the chart at `α`;
* `v` is a continuation cylinder, with integrable energy density over the strip and energy at most
  `E₀`. -/
theorem exists_tendstoLocallyUniformly_comp_subseq_continuationHomotopy_of_isWeaklyExact
    (hω : ω.IsNondegenerate) (hW : IsWeaklyExact ω.val)
    (hH₀ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H₀))
    (hH₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H₁)) (hH₀per : Periodic H₀ 1)
    (hH₁per : Periodic H₁ 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
    (hJper : ∀ s t, J (s, t + 1) = J (s, t)) (hJ₀ : ∀ s t, s ≤ 0 → J (s, t) = J (0, t))
    (hJ₁ : ∀ s t, 1 ≤ s → J (s, t) = J (1, t))
    (hJs : ∀ z, ∃ J' : SmoothAlmostComplexStructure I M, ∀ x v, J z x v = J' x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) {u : ℕ → ℝ × ℝ → M} {E₀ : ℝ}
    (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k))
    (hper : ∀ k s t, u k (s, t + 1) = u k (s, t))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u k) z).toLinearMap)
    (hint : ∀ k, IntegrableOn
      (ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u k)) (univ ×ˢ Ico 0 1))
    (hE : ∀ k, ∫ z in univ ×ˢ Ico 0 1,
      ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u k) z ≤ E₀) :
    ∃ (φ : ℕ → ℕ) (v : ℝ × ℝ → M), StrictMono φ ∧
      (∀ C, IsCompact C → ∃ A, ∀ n, ∀ y ∈ C,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u (φ n)) y ≤ A) ∧
      ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 v ∧ (∀ s t, v (s, t + 1) = v (s, t)) ∧
      TendstoLocallyUniformly (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop ∧
      (∀ z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
      (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
        (fderiv ℝ (extChartAt I α ∘ v)) atTop (v ⁻¹' (extChartAt I α).source)) ∧
      (∀ y, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) v y).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) v)
        (univ ×ˢ Ico 0 1) ∧
      ∫ y in univ ×ˢ Ico 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) v y ≤ E₀ :=
  hω.exists_tendstoLocallyUniformly_comp_subseq_of_ends_of_isWeaklyExact hW contMDiff_const
    (contMDiff_uncurry_continuationHomotopy hH₀ hH₁) hJ hJt hJs (fun _ _ ↦ rfl)
    (continuationHomotopy_add_one hH₀per hH₁per) hJper (a := 0) (b := 1) (fun _ _ _ ↦ rfl)
    (fun _ t hs ↦ continuationHomotopy_eq_of_nonpos hs t) hJ₀ (fun _ _ _ ↦ rfl)
    (fun _ t hs ↦ continuationHomotopy_eq_of_one_le hs t) hJ₁ he he_inj hu hper hfl hint hE

end TauCeti.SmoothTwoForm.IsNondegenerate
