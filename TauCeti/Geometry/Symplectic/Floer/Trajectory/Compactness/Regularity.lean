/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Bubbling
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Closed
import TauCeti.Geometry.Symplectic.Floer.Manifold.Translation
import TauCeti.MeasureTheory.Measure.BubblingSet
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# The limit of Floer cylinders in a closed manifold is a Floer cylinder of finite energy

Let `ω` be a nondegenerate two-form on a closed manifold `M`, such as a closed symplectic manifold,
let `H` be a Hamiltonian of period one in time and `J_t` almost complex structures of period one in
`t`, tamed by `ω`. A Floer cylinder is a map `u : ℝ × ℝ → M` of period one in `t` solving
`∂ₛu + J_t(u) (∂ₜu - X_{H_t}(u)) = 0`, that is, the Floer equation for the cylindrical perturbation
`K = H_t dt`; its energy is the integral of the Floer energy density `ρ(u)` over the strip
`ℝ × [0, 1)`. A sequence of Floer cylinders of energy at most `E₀` has a subsequence converging off
the translates `Z + (0, n)` of a finite set `Z` of bubbling points in the strip, locally uniformly
after an injective `C¹` map `e : M → F` into a normed space, such as the Whitney embedding. In the
namespace `TauCeti.SmoothTwoForm.IsNondegenerate`, this is
`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_translates_cylindrical`.

This file proves that for smooth solutions the limit `v` is itself a Floer cylinder of finite
energy off the bubbling points, and accounts for the energy lost at them. It does so for Floer data
`K = K_s ds + K_t dt` and `J(z, x)` of period one in `t` and independent of `s` for `s ≤ a` and for
`s ≥ b`, the data of the compactness theorem
`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_translates_of_ends`
(`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_translates_of_ends`,
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_translates_of_ends`).
Such data include the continuation homotopies between two Floer data, whose solutions are the
continuation cylinders of `TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.Regularity`.
For the cylindrical data `K = H_t dt` and `J_t` of Floer cylinders, in the same namespace:

* `exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_translates_cylindrical`:
  the limit `v` is `C¹` off the translates of `Z`, solves the Floer equation there, and the
  solutions converge to it in `C¹`: in the chart at every point of `M`, the derivatives of the
  coordinate expressions converge locally uniformly where `v` lies in the chart source.
* The energy of the limit,
  `exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_translates_cylindrical`:
  along a further subsequence every bubbling point `z ∈ Z` carries a mass `m z ≥ δ`, the limit of
  the energies of small discs about `z` minus the energy of `v` over the punctured disc, and
  `∫_{ℝ × [0, 1)} ρ(v) + ∑ m z ≤ E₀`. So `v` has finite energy, at most `E₀ - #Z * δ`.

The `C¹` statement applies the elliptic `C¹` convergence theorem for Floer solutions in a manifold,
`contMDiffOn_and_isComplexLinearMap_of_tendstoLocallyUniformlyOn` in the same namespace, on the
open set of points off the translates of `Z` (`TauCeti.isOpen_setOf_fract_snd_notMem`), where the
compactness theorem bounds the energy densities on compact sets. The energy densities then converge
off the translates of `Z`
(`TauCeti.SmoothTwoForm.tendstoLocallyUniformlyOn_floerEnergyDensity_of_mapsTo`), and the energy
accounting on the cylinder
(`TauCeti.exists_strictMono_tendsto_setIntegral_ball_and_setIntegral_add_sum_le_of_periodic`)
gives the masses, the energy densities having period one in `t`
(`TauCeti.SmoothTwoForm.floerEnergyDensity_add_one_of_periodic`). These are the inputs of Floer
breaking along the ends of the limit and of the bubbles at the points of `Z`, which are not treated
here.

The same holds for smooth maps which solve the Floer equation only on half-cylinders `s ≥ σₖ` with
`σₖ → -∞`, with energy at most `E₀` over the half-strips `[σₖ, ∞) × [0, 1)`
(`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_translates_of_ends_Ici`):
the limit is a `C¹` solution off the translates of `Z`, and its energy over the strip is at most
`E₀`. Every compact set lies in all but finitely many of the half-cylinders, so the elliptic `C¹`
convergence theorem applies to a tail of the sequence on each half-cylinder `s > -m`, and the
energy bound is Fatou's lemma for the energy densities cut off below `σₖ`. Such sequences are the
pieces of a broken limit read in coordinates moving along an end, such as the translated ends of
PSS planes in `TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.Breaking`.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611, on the compactness of spaces of connecting trajectories.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off finitely many points) and Appendix B (elliptic regularity).
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {e : M → F}

section OfEnds

variable {Ks Kt : ℝ × ℝ → M → ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- **Floer cylinders in a closed manifold with data independent of `s` near the ends converge in
`C¹` off finitely many bubbling points.** Let `ω` be a nondegenerate two-form on a compact
boundaryless manifold `M`. Let `K = K_s ds + K_t dt` have `C³` components and let `J(z, x)` be
almost complex structures tamed by `ω` and `C²` in the charts of `M`, all of period one in `t` and
independent of `s` for `s ≤ a` and for `s ≥ b`, as for a continuation homotopy. Let `e : M → F` be
an injective `C¹` map into a normed space, such as the Whitney embedding. There is a threshold
`δ > 0` with the following property. Let `uₖ : ℝ × ℝ → M` be smooth solutions of the Floer
equation `(du - X_K)^{0,1} = 0` for `J(z, u)`, of period one in `t`, with integrable Floer energy
density over the strip `ℝ × [0, 1)` and Floer energy over it at most `E₀`. Then there are a
subsequence `φ`, a finite set `Z` in the strip with `#Z * δ ≤ E₀`, and a map `v` of period one in
`t` such that, along `φ`, writing `G` for the complement of the translates `Z + (0, n)` of `Z`,

* every disc about a point of `Z` eventually carries Floer energy at least `δ`;
* the energy densities are uniformly bounded on every compact subset of `G`;
* `v` is `C¹` on `G`, and the solutions converge to `v` on `G`, locally uniformly after applying
  `e` and pointwise in `M`;
* the convergence holds in `C¹`: for every `α ∈ M`, the derivatives of the coordinate expressions
  `extChartAt I α ∘ u_{φ n}` converge to the derivative of `extChartAt I α ∘ v` locally uniformly
  on the open set of points of `G` at which `v` lies in the source of the chart at `α`;
* `v` solves the Floer equation `(dv - X_K)^{0,1} = 0` for `J(z, v)` on `G`. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_translates_of_ends
    (hω : ω.IsNondegenerate) (hKs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry Ks))
    (hKt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry Kt))
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
    (hKsper : ∀ s t, Ks (s, t + 1) = Ks (s, t)) (hKtper : ∀ s t, Kt (s, t + 1) = Kt (s, t))
    (hJper : ∀ s t, J (s, t + 1) = J (s, t)) {a b : ℝ}
    (hKsa : ∀ s t, s ≤ a → Ks (s, t) = Ks (a, t)) (hKta : ∀ s t, s ≤ a → Kt (s, t) = Kt (a, t))
    (hJa : ∀ s t, s ≤ a → J (s, t) = J (a, t)) (hKsb : ∀ s t, b ≤ s → Ks (s, t) = Ks (b, t))
    (hKtb : ∀ s t, b ≤ s → Kt (s, t) = Kt (b, t)) (hJb : ∀ s t, b ≤ s → J (s, t) = J (b, t))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄, (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k s t, u k (s, t + 1) = u k (s, t)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
        (ω.perturbedMFDeriv Ks Kt (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity Ks Kt (u k)) (univ ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in univ ×ˢ Ico 0 1, ω.floerEnergyDensity Ks Kt (u k) z ≤ E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop,
          δ ≤ ∫ y in ball z ε, ω.floerEnergyDensity Ks Kt (u (φ n)) y) ∧
        (∀ C, IsCompact C → C ⊆ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} →
          ∃ A, ∀ n, ∀ y ∈ C, ω.floerEnergyDensity Ks Kt (u (φ n)) y ≤ A) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ({y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∩ v ⁻¹' (extChartAt I α).source)) ∧
        ∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
            (ω.perturbedMFDeriv Ks Kt v y).toLinearMap := by
  obtain ⟨δ, hδ, h0⟩ :=
    hω.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_translates_of_ends hKs
      hKt hJ hJt hKsper hKtper hJper hKsa hKta hJa hKsb hKtb hJb he he_inj
  refine ⟨δ, hδ, fun u E₀ hu hper hfl hint hE ↦ ?_⟩
  obtain ⟨φ, Z, v, hφ, hZ, hcard, hconc, hbd, hv, hvper, hconv, hpt⟩ :=
    h0 (fun k ↦ (hu k).of_le (by norm_cast)) hper hfl hint hE
  -- Off the translates of `Z` the energy densities are bounded on compact sets, so the elliptic
  -- `C¹` convergence theorem applies there.
  have hX {K : ℝ × ℝ → M → ℝ} (hK : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry K))
      (α : M) : ContDiffOn ℝ 1 (ω.hamiltonianVectorFieldInChartAt α K)
        ({y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ×ˢ (extChartAt I α).target) :=
    ((hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 2) (fun _ _ _ ↦ hK.contMDiffAt) α).mono
      (prod_mono (subset_univ _) subset_rfl)).of_le one_le_two
  obtain ⟨hvC1, hdconv, hvfl⟩ := hω.contMDiffOn_and_isComplexLinearMap_of_tendstoLocallyUniformlyOn
    (isOpen_setOf_fract_snd_notMem Z) isCompact_univ
    (fun α _ ↦ ((hJ α).mono (prod_mono (subset_univ _) subset_rfl)).of_le one_le_two)
    (fun α _ ↦ hX hKs α) (fun α _ ↦ hX hKt α) he.continuous.continuousOn he_inj.injOn
    (fun z _ ↦ hJt z) (fun n ↦ (hu (φ n)).contMDiffOn) (fun _ ↦ mapsTo_univ _ _)
    (fun n z _ ↦ hfl (φ n) z) hbd hv (mapsTo_univ _ _) hconv hpt
  exact ⟨φ, Z, v, hφ, hZ, hcard, hconc, hbd, hvC1, hvper, hconv, hpt,
    fun α ↦ hdconv α (mem_univ α), hvfl⟩

/-- **The energy of the limit of Floer cylinders with data independent of `s` near the ends, and of
its bubbling points.** Under the hypotheses of
`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_translates_of_ends`, there is
a threshold `δ > 0` with the following property. Let `uₖ : ℝ × ℝ → M` be smooth solutions of the
Floer equation `(du - X_K)^{0,1} = 0` for `J(z, u)`, of period one in `t`, with integrable Floer
energy density over the strip `ℝ × [0, 1)` and Floer energy over it at most `E₀`. Then there are a
subsequence `φ`, a finite set `Z` in the strip with `#Z * δ ≤ E₀`, a map `v` of period one in `t`
and masses `m` such that, along `φ`, writing `G` for the complement of the translates `Z + (0, n)`
of `Z`, the conclusions of that theorem hold, and

* the energy density of `v` is integrable over the strip;
* every point `z ∈ Z` carries a mass `m z ≥ δ`: for every small `ε > 0` the energy of `u_{φ n}`
  over the disc `B_ε(z)` converges to `m z` plus the energy of `v` over the punctured disc;
* the energy of `v` over the strip and the masses together are at most `E₀`.

In particular the limit `v` is a solution of finite energy, at most `E₀ - #Z * δ`, off the
translates of the bubbling points. -/
theorem exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_translates_of_ends
    (hω : ω.IsNondegenerate) (hKs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry Ks))
    (hKt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry Kt))
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
    (hKsper : ∀ s t, Ks (s, t + 1) = Ks (s, t)) (hKtper : ∀ s t, Kt (s, t + 1) = Kt (s, t))
    (hJper : ∀ s t, J (s, t + 1) = J (s, t)) {a b : ℝ}
    (hKsa : ∀ s t, s ≤ a → Ks (s, t) = Ks (a, t)) (hKta : ∀ s t, s ≤ a → Kt (s, t) = Kt (a, t))
    (hJa : ∀ s t, s ≤ a → J (s, t) = J (a, t)) (hKsb : ∀ s t, b ≤ s → Ks (s, t) = Ks (b, t))
    (hKtb : ∀ s t, b ≤ s → Kt (s, t) = Kt (b, t)) (hJb : ∀ s t, b ≤ s → J (s, t) = J (b, t))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄, (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k s t, u k (s, t + 1) = u k (s, t)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
        (ω.perturbedMFDeriv Ks Kt (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity Ks Kt (u k)) (univ ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in univ ×ˢ Ico 0 1, ω.floerEnergyDensity Ks Kt (u k) z ≤ E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop,
          δ ≤ ∫ y in ball z ε, ω.floerEnergyDensity Ks Kt (u (φ n)) y) ∧
        (∀ C, IsCompact C → C ⊆ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} →
          ∃ A, ∀ n, ∀ y ∈ C, ω.floerEnergyDensity Ks Kt (u (φ n)) y ≤ A) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ({y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
            (ω.perturbedMFDeriv Ks Kt v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity Ks Kt v) (univ ×ˢ Ico 0 1) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
            ω.floerEnergyDensity Ks Kt (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity Ks Kt v y))) ∧
        (∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity Ks Kt v y) + ∑ z ∈ Z, m z ≤ E₀ := by
  obtain ⟨δ, hδ, h1⟩ :=
    hω.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_translates_of_ends hKs
      hKt hJ hJt hKsper hKtper hJper hKsa hKta hJa hKsb hKtb hJb he he_inj
  refine ⟨δ, hδ, fun u E₀ hu hper hfl hint hE ↦ ?_⟩
  obtain ⟨φ, Z, v, hφ, hZ, hcard, hconc, hbd, hv, hvper, hconv, hpt, hdconv, hvfl⟩ :=
    h1 hu hper hfl hint hE
  -- Off the translates of `Z` the energy densities converge to that of `v`.
  have hX {K : ℝ × ℝ → M → ℝ} (hK : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry K))
      (α : M) : ContinuousOn (ω.hamiltonianVectorFieldInChartAt α K)
        (univ ×ˢ (extChartAt I α).target) :=
    (hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 2) (fun _ _ _ ↦ hK.contMDiffAt)
      α).continuousOn
  have hdens := tendstoLocallyUniformlyOn_floerEnergyDensity_of_mapsTo (U := univ) isCompact_univ
    (fun α _ ↦ hX hKs α) (fun α _ ↦ hX hKt α) he.continuous.continuousOn he_inj.injOn
    (isOpen_setOf_fract_snd_notMem Z) (subset_univ _)
    (fun n ↦ ((hu (φ n)).mdifferentiable (by simp)).mdifferentiableOn)
    (fun _ ↦ mapsTo_univ _ _) hv (mapsTo_univ _ _) hconv fun α _ ↦ hdconv α
  -- The energy densities are nonnegative and of period one in `t`, so the energy is accounted
  -- for on the cylinder.
  obtain ⟨ψ, m, hψ, hvint, hδm, hm, hmE⟩ :=
    exists_strictMono_tendsto_setIntegral_ball_and_setIntegral_add_sum_le_of_periodic hZ
      (fun k y ↦ floerEnergyDensity_nonneg hω (hJt _ _) (hfl _ _))
      (fun k ↦ ω.floerEnergyDensity_add_one_of_periodic hKsper hKtper (hper (φ k)))
      (ω.floerEnergyDensity_add_one_of_periodic hKsper hKtper hvper) (fun k ↦ hint (φ k))
      (fun k ↦ hE (φ k)) hdens hconc
  exact ⟨φ ∘ ψ, Z, v, m, hφ.comp hψ, hZ, hcard,
    fun z hz ε hε ↦ hψ.tendsto_atTop.eventually (hconc z hz ε hε),
    fun C hC hCZ ↦ (hbd C hC hCZ).imp fun _ h n ↦ h (ψ n), hv, hvper,
    hconv.comp_tendsto hψ.tendsto_atTop, fun y hy ↦ (hpt y hy).comp hψ.tendsto_atTop,
    fun α ↦ (hdconv α).comp_tendsto hψ.tendsto_atTop, hvfl, hvint, hδm, hm, hmE⟩

/-! ### Solutions on half-cylinders

The solutions need only solve the Floer equation on half-cylinders `s ≥ σₖ` with `σₖ → -∞`, as
in `exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_translates_of_ends_Ici`.
Every compact set of the cylinder then lies in all but finitely many of the half-cylinders, so the
elliptic `C¹` convergence theorem applies to a tail of the sequence on each half-cylinder
`s > -m`, and the energy of the limit is bounded by Fatou's lemma. -/

/-- **`C¹` convergence of Floer solutions on half-cylinders.** If smooth maps `uₙ` solve the Floer
equation on the half-cylinders `s ≥ σₙ`, with `σₙ → -∞`, and converge on an open set `S` to a map
`v`, locally uniformly after applying `e` and pointwise in `M`, with energy densities bounded on
every compact subset of `S`, then `v` is `C¹` on `S`, the coordinate expressions of the `uₙ`
converge to those of `v` in `C¹` on `S`, and `v` solves the Floer equation on `S`. -/
private theorem contMDiffOn_and_isComplexLinearMap_of_tendstoLocallyUniformlyOn_of_Ici
    (hω : ω.IsNondegenerate) (hKs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry Ks))
    (hKt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry Kt))
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x)) (he : ContMDiff I 𝓘(ℝ, F) 1 e)
    (he_inj : Injective e) {σ : ℕ → ℝ} (hσ : Tendsto σ atTop atBot) {u : ℕ → ℝ × ℝ → M}
    {v : ℝ × ℝ → M} {S : Set (ℝ × ℝ)} (hS : IsOpen S)
    (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k))
    (hfl : ∀ k z, σ k ≤ z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J z (u k z)) (ω.perturbedMFDeriv Ks Kt (u k) z).toLinearMap)
    (hbd : ∀ C, IsCompact C → C ⊆ S → ∃ A, ∀ n, ∀ y ∈ C, ω.floerEnergyDensity Ks Kt (u n) y ≤ A)
    (hv : ContinuousOn v S) (hconv : TendstoLocallyUniformlyOn (fun n ↦ e ∘ u n) (e ∘ v) atTop S)
    (hpt : ∀ z ∈ S, Tendsto (fun n ↦ u n z) atTop (𝓝 (v z))) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v S ∧
      (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u n))
        (fderiv ℝ (extChartAt I α ∘ v)) atTop (S ∩ v ⁻¹' (extChartAt I α).source)) ∧
      ∀ y ∈ S, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
        (ω.perturbedMFDeriv Ks Kt v y).toLinearMap := by
  have hX {K : ℝ × ℝ → M → ℝ} (hK : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry K))
      (α : M) (T : Set (ℝ × ℝ)) :
      ContDiffOn ℝ 1 (ω.hamiltonianVectorFieldInChartAt α K) (T ×ˢ (extChartAt I α).target) :=
    ((hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 2) (fun _ _ _ ↦ hK.contMDiffAt) α).mono
      (prod_mono (subset_univ _) subset_rfl)).of_le one_le_two
  -- On the half-cylinder `s > -m`, the tail of solutions with `σₙ ≤ -m` solves the Floer equation,
  -- and the elliptic `C¹` convergence theorem applies to it.
  have hloc (m : ℕ) : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (S ∩ Ioi (-(m : ℝ)) ×ˢ univ) ∧
      (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u n))
        (fderiv ℝ (extChartAt I α ∘ v)) atTop
        (S ∩ Ioi (-(m : ℝ)) ×ˢ univ ∩ v ⁻¹' (extChartAt I α).source)) ∧
      ∀ y ∈ S ∩ Ioi (-(m : ℝ)) ×ˢ univ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J y (v y)) (ω.perturbedMFDeriv Ks Kt v y).toLinearMap := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hσ.eventually (eventually_le_atBot (-(m : ℝ))))
    obtain ⟨hvC1, hdconv, hvfl⟩ :=
      hω.contMDiffOn_and_isComplexLinearMap_of_tendstoLocallyUniformlyOn
        (hS.inter (isOpen_Ioi.prod isOpen_univ)) isCompact_univ
      (fun α _ ↦ ((hJ α).mono (prod_mono (subset_univ _) subset_rfl)).of_le one_le_two)
      (fun α _ ↦ hX hKs α _) (fun α _ ↦ hX hKt α _) he.continuous.continuousOn he_inj.injOn
      (fun z _ ↦ hJt z) (u := fun n ↦ u (n + N)) (fun n ↦ (hu (n + N)).contMDiffOn)
      (fun _ ↦ mapsTo_univ _ _)
      (fun n z hz ↦ hfl (n + N) z ((hN (n + N) (Nat.le_add_left N n)).trans hz.2.1.le))
      (fun C hC hCS ↦ (hbd C hC (hCS.trans inter_subset_left)).imp fun _ h n ↦ h (n + N))
      (hv.mono inter_subset_left) (mapsTo_univ _ _)
      ((hconv.mono inter_subset_left).comp_tendsto (tendsto_add_atTop_nat N))
      (fun z hz ↦ (hpt z hz.1).comp (tendsto_add_atTop_nat N))
    refine ⟨hvC1, fun α ↦ ?_, hvfl⟩
    -- Convergence of the tail is convergence of the sequence.
    rw [← map_add_atTop_eq_nat N]
    exact tendstoLocallyUniformlyOn_map_iff.2 (hdconv α (mem_univ α))
  -- The half-cylinders `s > -m` cover the cylinder.
  have hcover (y : ℝ × ℝ) : ∃ m : ℕ, y ∈ Ioi (-(m : ℝ)) ×ˢ (univ : Set ℝ) := by
    obtain ⟨m, hm⟩ := exists_nat_gt (-y.1)
    exact ⟨m, neg_lt.1 hm, mem_univ _⟩
  refine ⟨contMDiffOn_of_locally_contMDiffOn fun y _ ↦ ?_, fun α ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨m, hm⟩ := hcover y
    exact ⟨_, isOpen_Ioi.prod isOpen_univ, hm, (hloc m).1⟩
  · refine (tendstoLocallyUniformlyOn_iUnion (fun m ↦ (hloc m).1.continuousOn.isOpen_inter_preimage
      (hS.inter (isOpen_Ioi.prod isOpen_univ)) (isOpen_extChartAt_source α))
      fun m ↦ (hloc m).2.1 α).mono fun y hy ↦ ?_
    obtain ⟨m, hm⟩ := hcover y
    exact mem_iUnion.2 ⟨m, ⟨hy.1, hm⟩, hy.2⟩
  · obtain ⟨m, hm⟩ := hcover y
    exact (hloc m).2.2 y ⟨hy, hm⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- **The energy of a limit of Floer solutions on half-cylinders.** Let `uₙ` solve the Floer
equation on the half-cylinders `s ≥ σₙ`, with `σₙ → -∞`, with integrable energy densities and
energy at most `E₀` over the half-strips `[σₙ, ∞) × [0, 1)`. If `v` solves the Floer equation off
the translates `Z + (0, n)` of a finite set `Z`, and the energy densities of the `uₙ` converge to
that of `v` there, then the energy density of `v` is integrable over the strip `ℝ × [0, 1)` with
integral at most `E₀`. This is Fatou's lemma for the densities cut off below `σₙ`. -/
private theorem integrableOn_and_setIntegral_floerEnergyDensity_le_of_Ici
    (hω : ω.IsNondegenerate) (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
    {σ : ℕ → ℝ} (hσ : Tendsto σ atTop atBot) {u : ℕ → ℝ × ℝ → M} {v : ℝ × ℝ → M}
    {Z : Finset (ℝ × ℝ)} {E₀ : ℝ}
    (hfl : ∀ k z, σ k ≤ z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J z (u k z)) (ω.perturbedMFDeriv Ks Kt (u k) z).toLinearMap)
    (hint : ∀ k, IntegrableOn (ω.floerEnergyDensity Ks Kt (u k)) (Ici (σ k) ×ˢ Ico 0 1))
    (hE : ∀ k, ∫ z in Ici (σ k) ×ˢ Ico 0 1, ω.floerEnergyDensity Ks Kt (u k) z ≤ E₀)
    (hvfl : ∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
        (ω.perturbedMFDeriv Ks Kt v y).toLinearMap)
    (hlim : ∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
      Tendsto (fun n ↦ ω.floerEnergyDensity Ks Kt (u n) y) atTop
        (𝓝 (ω.floerEnergyDensity Ks Kt v y))) :
    IntegrableOn (ω.floerEnergyDensity Ks Kt v) (univ ×ˢ Ico 0 1) ∧
      ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity Ks Kt v y ≤ E₀ := by
  have : NullSingletonClass (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hm (k : ℕ) : MeasurableSet (Ici (σ k) ×ˢ Ico (0 : ℝ) 1) :=
    measurableSet_Ici.prod measurableSet_Ico
  have hnn (k : ℕ) {y : ℝ × ℝ} (hy : y ∈ Ici (σ k) ×ˢ Ico (0 : ℝ) 1) :
      0 ≤ ω.floerEnergyDensity Ks Kt (u k) y :=
    floerEnergyDensity_nonneg hω (hJt _ _) (hfl k y hy.1)
  -- The energy densities cut off below `σₖ`, and their energies.
  set g : ℕ → ℝ × ℝ → ℝ :=
    fun k ↦ (Ici (σ k) ×ˢ Ico 0 1).indicator (ω.floerEnergyDensity Ks Kt (u k))
  have hgm (k : ℕ) : AEStronglyMeasurable (g k) volume :=
    (aestronglyMeasurable_indicator_iff (hm k)).2 (hint k).aestronglyMeasurable
  have hgE (k : ℕ) : ∫⁻ y, ENNReal.ofReal (g k y) ≤ ENNReal.ofReal E₀ := by
    rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_indicator_iff (hm k)).2 (hint k))
      (ae_of_all _ fun y ↦ indicator_nonneg (fun y hy ↦ hnn k hy) y), integral_indicator (hm k)]
    exact ENNReal.ofReal_le_ofReal (hE k)
  -- Off `Z`, every point of the strip lies in all but finitely many of the half-strips, so the cut
  -- off densities converge to the density of `v` there.
  have hZ : ∀ᵐ y ∂(volume : Measure (ℝ × ℝ)), y ∉ (Z : Set (ℝ × ℝ)) :=
    measure_eq_zero_iff_ae_notMem.1 (Z.finite_toSet.measure_zero _)
  have hT : ∀ᵐ y ∂(volume.restrict (univ ×ˢ Ico (0 : ℝ) 1)), y ∉ (Z : Set (ℝ × ℝ)) ∧
      0 ≤ ω.floerEnergyDensity Ks Kt v y ∧
      Tendsto (fun k ↦ g k y) atTop (𝓝 (ω.floerEnergyDensity Ks Kt v y)) := by
    refine (ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ico)).2
      (hZ.mono fun y hy hyT ↦ ?_)
    have hyG : (y.1, Int.fract y.2) ∉ Z := by rwa [Int.fract_eq_self.2 hyT.2]
    refine ⟨hy, floerEnergyDensity_nonneg hω (hJt _ _) (hvfl y hyG),
      (hlim y hyG).congr' ((hσ.eventually (eventually_le_atBot y.1)).mono fun k hk ↦ ?_)⟩
    exact (indicator_of_mem (show y ∈ Ici (σ k) ×ˢ Ico (0 : ℝ) 1 from ⟨hk, hyT.2⟩) _).symm
  have hvm : AEStronglyMeasurable (ω.floerEnergyDensity Ks Kt v)
      (volume.restrict (univ ×ˢ Ico (0 : ℝ) 1)) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ (hgm k).restrict)
      (hT.mono fun _ hy ↦ hy.2.2)
  -- Fatou's lemma.
  have hlin : ∫⁻ y in univ ×ˢ Ico (0 : ℝ) 1, ENNReal.ofReal (ω.floerEnergyDensity Ks Kt v y) ≤
      ENNReal.ofReal E₀ :=
    (lintegral_congr_ae (hT.mono fun _ hy ↦
      (((ENNReal.continuous_ofReal.tendsto _).comp hy.2.2).liminf_eq).symm)).trans_le
      ((lintegral_liminf_le' fun k ↦ (hgm k).restrict.aemeasurable.ennreal_ofReal).trans
        (liminf_le_of_frequently_le' (Frequently.of_forall fun k ↦
          (setLIntegral_le_lintegral _ _).trans (hgE k))))
  have hE₀ : 0 ≤ E₀ := (setIntegral_nonneg (hm 0) fun y hy ↦ hnn 0 hy).trans (hE 0)
  have hvnn : 0 ≤ᵐ[volume.restrict (univ ×ˢ Ico (0 : ℝ) 1)] ω.floerEnergyDensity Ks Kt v :=
    hT.mono fun _ hy ↦ hy.2.1
  refine ⟨⟨hvm, (hasFiniteIntegral_iff_ofReal hvnn).2 (hlin.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hvnn hvm]
  exact ENNReal.toReal_le_of_le_ofReal hE₀ hlin

/-- **Floer solutions on half-cylinders with data independent of `s` near the ends converge in
`C¹` off finitely many bubbling points, to a solution of finite energy.** Let `ω` be a
nondegenerate two-form on a compact boundaryless manifold `M`. Let `K = K_s ds + K_t dt` have `C³`
components and let `J(z, x)` be almost complex structures tamed by `ω` and `C²` in the charts of
`M`, all of period one in `t` and independent of `s` for `s ≤ a` and for `s ≥ b`. Let `e : M → F`
be an injective `C¹` map into a normed space, such as the Whitney embedding. There is a threshold
`δ > 0` with the following property. Let `σₖ → -∞`, and let `uₖ : ℝ × ℝ → M` be smooth maps of
period one in `t` which solve the Floer equation `(du - X_K)^{0,1} = 0` for `J(z, u)` on the
half-cylinders `s ≥ σₖ`, with integrable Floer energy density over the half-strips
`[σₖ, ∞) × [0, 1)` and Floer energy over them at most `E₀`. Then there are a subsequence `φ`, a
finite set `Z` in the strip with `#Z * δ ≤ E₀`, and a map `v` of period one in `t` such that, along
`φ`, writing `G` for the complement of the translates `Z + (0, n)` of `Z`,

* every disc about a point of `Z` eventually carries Floer energy at least `δ`;
* the energy densities are uniformly bounded on every compact subset of `G`;
* `v` is `C¹` on `G`, and the solutions converge to `v` on `G`, locally uniformly after applying
  `e` and pointwise in `M`;
* the convergence holds in `C¹`: for every `α ∈ M`, the derivatives of the coordinate expressions
  `extChartAt I α ∘ u_{φ n}` converge to the derivative of `extChartAt I α ∘ v` locally uniformly
  on the open set of points of `G` at which `v` lies in the source of the chart at `α`;
* `v` solves the Floer equation `(dv - X_K)^{0,1} = 0` for `J(z, v)` on `G`;
* the energy density of `v` is integrable over the strip `ℝ × [0, 1)`, with integral at most
  `E₀`.

Such sequences arise when a piece of a broken limit is read in coordinates that move along an
end, such as the translated ends of PSS planes. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_translates_of_ends_Ici
    (hω : ω.IsNondegenerate) (hKs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry Ks))
    (hKt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry Kt))
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
    (hKsper : ∀ s t, Ks (s, t + 1) = Ks (s, t)) (hKtper : ∀ s t, Kt (s, t + 1) = Kt (s, t))
    (hJper : ∀ s t, J (s, t + 1) = J (s, t)) {a b : ℝ}
    (hKsa : ∀ s t, s ≤ a → Ks (s, t) = Ks (a, t)) (hKta : ∀ s t, s ≤ a → Kt (s, t) = Kt (a, t))
    (hJa : ∀ s t, s ≤ a → J (s, t) = J (a, t)) (hKsb : ∀ s t, b ≤ s → Ks (s, t) = Ks (b, t))
    (hKtb : ∀ s t, b ≤ s → Kt (s, t) = Kt (b, t)) (hJb : ∀ s t, b ≤ s → J (s, t) = J (b, t))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃σ : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄, Tendsto σ atTop atBot →
      (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k s t, u k (s, t + 1) = u k (s, t)) →
      (∀ k z, σ k ≤ z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
        (ω.perturbedMFDeriv Ks Kt (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity Ks Kt (u k)) (Ici (σ k) ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in Ici (σ k) ×ˢ Ico 0 1, ω.floerEnergyDensity Ks Kt (u k) z ≤ E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop,
          δ ≤ ∫ y in ball z ε, ω.floerEnergyDensity Ks Kt (u (φ n)) y) ∧
        (∀ C, IsCompact C → C ⊆ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} →
          ∃ A, ∀ n, ∀ y ∈ C, ω.floerEnergyDensity Ks Kt (u (φ n)) y ≤ A) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ({y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
            (ω.perturbedMFDeriv Ks Kt v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity Ks Kt v) (univ ×ˢ Ico 0 1) ∧
        ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity Ks Kt v y ≤ E₀ := by
  obtain ⟨δ, hδ, h0⟩ :=
    hω.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_translates_of_ends_Ici
      hKs hKt hJ hJt hKsper hKtper hJper hKsa hKta hJa hKsb hKtb hJb he he_inj
  refine ⟨δ, hδ, fun σ u E₀ hσ hu hper hfl hint hE ↦ ?_⟩
  obtain ⟨φ, Z, v, hφ, hZ, hcard, hconc, hbd, hv, hvper, hconv, hpt⟩ :=
    h0 hσ (fun k ↦ (hu k).of_le (by norm_cast)) hper hfl hint hE
  have hσφ := hσ.comp hφ.tendsto_atTop
  have hG := isOpen_setOf_fract_snd_notMem Z
  obtain ⟨hvC1, hdconv, hvfl⟩ :=
    contMDiffOn_and_isComplexLinearMap_of_tendstoLocallyUniformlyOn_of_Ici hω hKs hKt hJ hJt he
      he_inj hσφ hG (fun k ↦ hu (φ k)) (fun k ↦ hfl (φ k)) hbd hv hconv hpt
  -- Off the translates of `Z` the energy densities converge to that of `v`.
  have hX {K : ℝ × ℝ → M → ℝ} (hK : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry K))
      (α : M) : ContinuousOn (ω.hamiltonianVectorFieldInChartAt α K)
        (univ ×ˢ (extChartAt I α).target) :=
    (hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 2) (fun _ _ _ ↦ hK.contMDiffAt)
      α).continuousOn
  have hdens := tendstoLocallyUniformlyOn_floerEnergyDensity_of_mapsTo (U := univ) isCompact_univ
    (fun α _ ↦ hX hKs α) (fun α _ ↦ hX hKt α) he.continuous.continuousOn he_inj.injOn hG
    (subset_univ _) (fun n ↦ ((hu (φ n)).mdifferentiable (by simp)).mdifferentiableOn)
    (fun _ ↦ mapsTo_univ _ _) hvC1 (mapsTo_univ _ _) hconv fun α _ ↦ hdconv α
  obtain ⟨hvint, hvE⟩ := integrableOn_and_setIntegral_floerEnergyDensity_le_of_Ici hω hJt hσφ
    (fun k ↦ hfl (φ k)) (fun k ↦ hint (φ k)) (fun k ↦ hE (φ k)) hvfl
    fun y hy ↦ hdens.tendsto_at hy
  exact ⟨φ, Z, v, hφ, hZ, hcard, hconc, hbd, hvC1, hvper, hconv, hpt, hdconv, hvfl, hvint, hvE⟩

end OfEnds

section Cylindrical

variable {H : ℝ → M → ℝ} {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- **Floer cylinders in a closed manifold converge in `C¹` off finitely many bubbling points, to a
Floer cylinder.** Let `ω` be a nondegenerate two-form on a compact boundaryless manifold `M`, let
`H` be a `C³` Hamiltonian of period one in time, and let `J_t(x)` be almost complex structures on
the tangent spaces of `M`, of period one in `t`, tamed by `ω` and `C²` in the charts of `M`. Let
`e : M → F` be an injective `C¹` map into a normed space, such as the Whitney embedding. There is a
threshold `δ > 0` with the following property. Let `uₖ : ℝ × ℝ → M` be smooth solutions of the
Floer equation `∂ₛu + J_t(u) (∂ₜu - X_{H_t}(u)) = 0`, of period one in `t`, with integrable Floer
energy density over the strip `ℝ × [0, 1)` and Floer energy over it at most `E₀`. Then there are a
subsequence `φ`, a finite set `Z` in the strip with `#Z * δ ≤ E₀`, and a map `v` of period one in
`t` such that, along `φ`, writing `G` for the complement of the translates `Z + (0, n)` of `Z`,

* every disc about a point of `Z` eventually carries Floer energy at least `δ`;
* the energy densities are uniformly bounded on every compact subset of `G`;
* `v` is `C¹` on `G`, and the solutions converge to `v` on `G`, locally uniformly after applying
  `e` and pointwise in `M`;
* the convergence holds in `C¹`: for every `α ∈ M`, the derivatives of the coordinate expressions
  `extChartAt I α ∘ u_{φ n}` converge to the derivative of `extChartAt I α ∘ v` locally uniformly
  on the open set of points of `G` at which `v` lies in the source of the chart at `α`;
* `v` solves the Floer equation `∂ₛv + J_t(v) (∂ₜv - X_{H_t}(v)) = 0` on `G`. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_translates_cylindrical
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H))
    (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄, (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k s t, u k (s, t + 1) = u k (s, t)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k))
        (univ ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in univ ×ˢ Ico 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k) z ≤ E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤
          ∫ y in ball z ε, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u (φ n)) y) ∧
        (∀ C, IsCompact C → C ⊆ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} →
          ∃ A, ∀ n, ∀ y ∈ C,
            ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u (φ n)) y ≤ A) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ({y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∩ v ⁻¹' (extChartAt I α).source)) ∧
        ∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y.2 (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) v y).toLinearMap :=
  hω.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_translates_of_ends
    (Ks := fun _ _ ↦ 0) (Kt := fun z ↦ H z.2) (J := fun z ↦ J z.2) contMDiff_const
    (hH.comp ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))
    (fun α ↦ (hω.contDiffOn_almostComplexInChartAt_and_hamiltonianVectorFieldInChartAt_cylindrical
      (n := 2) hH hJ α).1) (fun z ↦ hJt z.2) (fun _ _ ↦ rfl) (fun _ t ↦ hHper t) (fun _ t ↦ hJper t)
    (a := 0) (b := 0) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) he he_inj

/-- **The energy of the limit of Floer cylinders in a closed manifold, and of its bubbling
points.** Under the hypotheses of
`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_translates_cylindrical`, there
is a threshold `δ > 0` with the following property. Let `uₖ : ℝ × ℝ → M` be smooth solutions of the
Floer equation `∂ₛu + J_t(u) (∂ₜu - X_{H_t}(u)) = 0`, of period one in `t`, with integrable Floer
energy density over the strip `ℝ × [0, 1)` and Floer energy over it at most `E₀`. Then there are a
subsequence `φ`, a finite set `Z` in the strip with `#Z * δ ≤ E₀`, a map `v` of period one in `t`
and masses `m` such that, along `φ`, writing `G` for the complement of the translates `Z + (0, n)`
of `Z`, the conclusions of that theorem hold, and

* the energy density of `v` is integrable over the strip;
* every point `z ∈ Z` carries a mass `m z ≥ δ`: for every small `ε > 0` the energy of `u_{φ n}`
  over the disc `B_ε(z)` converges to `m z` plus the energy of `v` over the punctured disc;
* the energy of `v` over the strip and the masses together are at most `E₀`.

In particular the limit `v` is a Floer cylinder of finite energy, at most `E₀ - #Z * δ`, off the
translates of the bubbling points. -/
theorem
    exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_translates_cylindrical
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H))
    (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄, (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k s t, u k (s, t + 1) = u k (s, t)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k))
        (univ ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in univ ×ˢ Ico 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k) z ≤ E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤
          ∫ y in ball z ε, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u (φ n)) y) ∧
        (∀ C, IsCompact C → C ⊆ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} →
          ∃ A, ∀ n, ∀ y ∈ C,
            ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u (φ n)) y ≤ A) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ({y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y.2 (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) v)
          (univ ×ˢ Ico 0 1) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
            ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z},
            ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) v y))) ∧
        (∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) v y) +
          ∑ z ∈ Z, m z ≤ E₀ :=
  hω.exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_translates_of_ends
    (Ks := fun _ _ ↦ 0) (Kt := fun z ↦ H z.2) (J := fun z ↦ J z.2) contMDiff_const
    (hH.comp ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))
    (fun α ↦ (hω.contDiffOn_almostComplexInChartAt_and_hamiltonianVectorFieldInChartAt_cylindrical
      (n := 2) hH hJ α).1) (fun z ↦ hJt z.2) (fun _ _ ↦ rfl) (fun _ t ↦ hHper t) (fun _ t ↦ hJper t)
    (a := 0) (b := 0) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) he he_inj

end Cylindrical

end TauCeti.SmoothTwoForm.IsNondegenerate
