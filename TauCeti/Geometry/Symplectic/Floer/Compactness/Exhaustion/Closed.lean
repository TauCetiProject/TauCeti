/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.CompactSet
import TauCeti.Geometry.Symplectic.Floer.Compactness.Bubbling
import TauCeti.Geometry.Symplectic.Floer.Compactness.MovingDomain
import TauCeti.MeasureTheory.Integral.EnergyConcentration
import TauCeti.MeasureTheory.Measure.BubblingSet
import TauCeti.Order.Filter.AtTopBot
import TauCeti.Topology.Compactness.SigmaCompact
import TauCeti.Topology.DiscreteSubset
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Compactness of Floer solutions in a closed manifold on a whole domain

Let `ω` be a nondegenerate two-form on a compact boundaryless manifold `M`, such as a closed
symplectic manifold. The compactness theorem of
`TauCeti.Geometry.Symplectic.Floer.Compactness.CompactSet`
(`IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset` in the
namespace `TauCeti.SmoothTwoForm`) works on a compact window `D` of the domain, with an energy
threshold `δ > 0` depending on the window. On a domain `Ω` that is not relatively compact, such
as a punctured Riemann surface, it applies on each window of an exhaustion of `Ω` by open sets
with compact closures, and a diagonal subsequence (`TauCeti.extraction_forall_of_antitone`)
converges on all of `Ω`
(`IsNondegenerate.exists_tendstoLocallyUniformlyOn_comp_subseq_off_discrete`). This is the
closed-manifold counterpart of the theorem for a symplectic vector space target in
`TauCeti.Geometry.Symplectic.Floer.Compactness.Exhaustion`, with no condition on the images of the
solutions.

As there, sizes in `M` are measured through an injective differentiable map `e : M → F` into a
normed space, such as the Whitney embedding of `M`, and the solutions may live on open sets `Uₖ`
that only eventually contain each compact subset of `Ω`, as on domains whose necks stretch. The
uniform tameness of the structures with respect to `e` and the bounds on the pushforwards of the
Hamiltonian vector fields are only required over each compact subset of `Ω`.

A point of `Ω` is a bubbling point when it is a bubbling point of every window containing it.
Off these points the limits on the windows agree, since `M` is Hausdorff, as `e` maps it
injectively and continuously into `F`, so they glue to one limit in `M`. The bubbling points form
a set meeting each compact subset of `Ω` in finitely many points, each carrying a positive amount
of energy (`TauCeti.exists_bubblingSet_of_forall_window`). Without an energy threshold uniform
over `Ω`, which on cylindrical ends needs the translation invariance of the data there, this set is
not shown to be finite.

For smooth solutions the limit is a `C¹` Floer solution off the bubbling points, and the
convergence holds in `C¹` there
(`IsNondegenerate.exists_tendstoLocallyUniformlyOn_fderiv_subseq_off_discrete`). Each point of
`Ω` off the bubbling set has a closed disc about it, off the bubbling set, on which the energy
densities are eventually bounded, so the elliptic `C¹` convergence theorem for fixed data
(`IsNondegenerate.contMDiffOn_and_isComplexLinearMap_of_tendstoLocallyUniformlyOn`) applies on the
open disc to a tail of the subsequence. No energy is created in the limit: the energy of `v` on
`Ω \ Z` is at most the bound on the energies of the solutions over their domains, by Fatou's lemma
along the domains (in the namespace `TauCeti.SmoothTwoForm`,
`integrableOn_floerEnergyDensity_and_setIntegral_le_of_eventually_subset`).

When a sequence of solutions breaks into several pieces, such as the two pairs of pants into which
plumbed four-punctured spheres break as their neck stretches, the solutions read on the pieces have
energies which are together at most a common bound. The limits on the pieces then have energies
which are together at most that bound
(`IsNondegenerate.forall_integrableOn_floerEnergyDensity_and_sum_setIntegral_le_of_tendsto`), by the
energy accounting for finitely many sequences of densities with a joint bound
(`TauCeti.exists_strictMono_forall_tendsto_setIntegral_ball_and_sum_setIntegral_add_sum_le`).

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off finitely many points on a noncompact domain, through an exhaustion by compact
  sets).
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ω : SmoothTwoForm I M} {Ks Kt : ℝ × ℝ → M → ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- The diagonal step of the exhaustion argument. For open windows `O j` with compact closures in
`Ω`, each eventually contained in the domains `Uₖ` of the solutions, there are thresholds
`δ j > 0` and one subsequence `φ` converging on every window `O j` off a finite set of bubbling
points, through a diagonal extraction (`TauCeti.extraction_forall_of_antitone`). -/
private theorem IsNondegenerate.exists_subseq_forall_window (hω : ω.IsNondegenerate) {e : M → F}
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (Ω ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (Ω ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (Ω ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ Ω, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (hJc : ∀ C, IsCompact C → C ⊆ Ω → ∃ c > 0, ∀ z ∈ C, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hB : ∀ C, IsCompact C → C ⊆ Ω → ∃ B, ∀ z ∈ C, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks z) x)‖ ≤ B ∧
        ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B)
    {O : ℕ → Set (ℝ × ℝ)} (hO : ∀ j, IsOpen (O j)) (hOc : ∀ j, IsCompact (closure (O j)))
    (hOΩ : ∀ j, closure (O j) ⊆ Ω) {U : ℕ → Set (ℝ × ℝ)} {u : ℕ → ℝ × ℝ → M} {E₀ : ℝ}
    (hU : ∀ k, IsOpen (U k)) (hOU : ∀ j, ∀ᶠ k in atTop, closure (O j) ⊆ U k)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) (U k))
    (hfl : ∀ k, ∀ y ∈ U k, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (u k y))
      (ω.perturbedMFDeriv Ks Kt (u k) y).toLinearMap)
    (hint : ∀ k, IntegrableOn (ω.floerEnergyDensity Ks Kt (u k)) (U k))
    (hE : ∀ k, ∫ y in U k, ω.floerEnergyDensity Ks Kt (u k) y ≤ E₀)
    (hf0 : ∀ k, ∀ y ∈ U k, 0 ≤ ω.floerEnergyDensity Ks Kt (u k) y) :
    ∃ (δ : ℕ → ℝ) (φ : ℕ → ℕ), (∀ j, 0 < δ j) ∧ StrictMono φ ∧
      ∀ j, ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M),
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop,
          δ j ≤ ∫ y in ball z ε ∩ O j, ω.floerEnergyDensity Ks Kt (u (φ n)) y) ∧
        (∀ C, IsCompact C → C ⊆ O j \ ↑Z →
          ∃ A, ∀ᶠ n in atTop, ∀ y ∈ C, ω.floerEnergyDensity Ks Kt (u (φ n)) y ≤ A) ∧
        ContinuousOn v (O j \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop (O j \ ↑Z) ∧
        ∀ y ∈ O j \ ↑Z, Tendsto (fun n ↦ u (φ n) y) atTop (𝓝 (v y)) := by
  -- The thresholds of the compactness theorem on the windows.
  choose c hc hJc' using fun j ↦ hJc _ (hOc j) (hOΩ j)
  choose B hB' using fun j ↦ hB _ (hOc j) (hOΩ j)
  choose δ hδ hconv using fun j ↦
    hω.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset he he_inj hΩ (hOc j)
      (hOΩ j) hJ hXs hXt (fun z hz ↦ hJt z (hOΩ j hz)) (hc j) (hJc' j)
      (fun z hz x ↦ (hB' j z hz x).1) fun z hz x ↦ (hB' j z hz x).2
  -- The properties of the filter of a subsequence on the window `j`; they pass to finer filters.
  let P : ℕ → Filter ℕ → Prop := fun j l ↦ ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M),
    (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ k in l,
      δ j ≤ ∫ y in ball z ε ∩ O j, ω.floerEnergyDensity Ks Kt (u k) y) ∧
    (∀ C, IsCompact C → C ⊆ O j \ ↑Z →
      ∃ A, ∀ᶠ k in l, ∀ y ∈ C, ω.floerEnergyDensity Ks Kt (u k) y ≤ A) ∧
    ContinuousOn v (O j \ ↑Z) ∧
    TendstoLocallyUniformlyOn (fun k ↦ e ∘ u k) (e ∘ v) l (O j \ ↑Z) ∧
    ∀ y ∈ O j \ ↑Z, Tendsto (fun k ↦ u k y) l (𝓝 (v y))
  -- Every subsequence has a further subsequence converging on the window `j`, so a diagonal
  -- subsequence `φ` converges on every window.
  obtain ⟨φ, hφ, hP⟩ := extraction_forall_of_antitone (P := P)
    (fun j _ _ hl ⟨Z, v, hconc, hbd, hvc, hlim, hpt⟩ ↦ ⟨Z, v,
      fun z hz ε hε ↦ (hconc z hz ε hε).filter_mono hl,
      fun C hC hCZ ↦ (hbd C hC hCZ).imp fun _ hA ↦ hA.filter_mono hl, hvc,
      hlim.comp_tendsto (tendsto_id'.2 hl), fun y hy ↦ (hpt y hy).mono_left hl⟩) fun j ψ hψ ↦ by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hOU j)
    have hsub (n : ℕ) : O j ⊆ U (ψ (n + N)) :=
      subset_closure.trans (hN _ ((Nat.le_add_left N n).trans (hψ.id_le _)))
    obtain ⟨φ, hφ, Z, -, -, hZ, hbd, v, hv, hlim, hpt⟩ := hconv j (hO j) subset_closure
      (u := fun n ↦ u (ψ (n + N))) (E₀ := E₀) (fun n ↦ (hu _).mono (hsub n))
      (fun n y hy ↦ hfl _ y (hsub n hy)) (fun n ↦ (hint _).mono_set (hsub n))
      (fun n ↦ (setIntegral_mono_set (hint _)
        (ae_restrict_of_forall_mem (hU _).measurableSet (hf0 _)) (hsub n).eventuallySubset).trans
          (hE _))
    exact ⟨fun n ↦ φ n + N, fun a b hab ↦ Nat.add_lt_add_right (hφ hab) N, Z, v,
      fun z hz ε hε ↦ eventually_map.2 (hZ z hz ε hε),
      fun C hC hCZ ↦ (hbd C hC hCZ).imp fun _ hA ↦ eventually_map.2 (.of_forall hA), hv,
      tendstoLocallyUniformlyOn_map_iff.2 hlim, fun y hy ↦ tendsto_map'_iff.2 (hpt y hy)⟩
  refine ⟨δ, φ, hδ, hφ, fun j ↦ ?_⟩
  obtain ⟨Z, v, hconc, hbd, hvc, hlim, hpt⟩ := hP j
  exact ⟨Z, v, fun z hz ε hε ↦ eventually_map.1 (hconc z hz ε hε),
    fun C hC hCZ ↦ (hbd C hC hCZ).imp fun _ hA ↦ eventually_map.1 hA, hvc,
    tendstoLocallyUniformlyOn_map_iff.1 hlim, fun y hy ↦ tendsto_map'_iff.1 (hpt y hy)⟩

/-- **Floer solutions of bounded energy on a whole domain in a closed manifold converge off a
discrete set.** Let `ω` be a nondegenerate two-form on a compact boundaryless manifold `M`, such as
a closed symplectic manifold. Let the structures `J(z, x)` and the Hamiltonian vector fields of
`K_s` and `K_t`, read in the chart at every point, be `C²` on `Ω × (extChartAt I α).target` for an
open domain `Ω ⊆ ℝ × ℝ`, with `J(z, x)` tamed by `ω` for `z ∈ Ω`. Let `e : M → F` be an injective
differentiable map into a normed space, such as the Whitney embedding, and over each compact subset
of `Ω` let the structures be uniformly tame with respect to `e`, `c ‖d e v‖² ≤ ω(v, J v)` with
`c > 0`, and the pushforwards `d e (X_{K_s})`, `d e (X_{K_t})` bounded. Let `uₖ` be `C³` solutions
of the Floer equation `(du - X_K)^{0,1} = 0` on open sets `Uₖ ⊆ Ω` which eventually contain every
compact subset of `Ω`, with integrable Floer energy densities `ρₖ` and Floer energy
`∫_{Uₖ} ρₖ ≤ E₀`. Then there are a subsequence `φ`, a set `Z ⊆ Ω` of bubbling points meeting every
compact subset of `Ω` in a finite set, and a map `v`, continuous on `Ω \ Z`, such that along `φ`

* every disc about a point of `Z` eventually carries energy at least some `δ > 0` depending on the
  point;
* the energy densities are eventually uniformly bounded on every compact subset of `Ω \ Z`;
* the solutions converge to `v` on `Ω \ Z`, locally uniformly after applying `e` and pointwise in
  `M`.

No condition is put on the images of the solutions. -/
theorem IsNondegenerate.exists_tendstoLocallyUniformlyOn_comp_subseq_off_discrete
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (Ω ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (Ω ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (Ω ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ Ω, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (hJc : ∀ C, IsCompact C → C ⊆ Ω → ∃ c > 0, ∀ z ∈ C, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hB : ∀ C, IsCompact C → C ⊆ Ω → ∃ B, ∀ z ∈ C, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks z) x)‖ ≤ B ∧
        ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B)
    {U : ℕ → Set (ℝ × ℝ)} {u : ℕ → ℝ × ℝ → M} {E₀ : ℝ}
    (hU : ∀ k, IsOpen (U k)) (hUΩ : ∀ k, U k ⊆ Ω)
    (hUC : ∀ C, IsCompact C → C ⊆ Ω → ∀ᶠ k in atTop, C ⊆ U k)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) (U k))
    (hfl : ∀ k, ∀ y ∈ U k, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (u k y))
      (ω.perturbedMFDeriv Ks Kt (u k) y).toLinearMap)
    (hint : ∀ k, IntegrableOn (ω.floerEnergyDensity Ks Kt (u k)) (U k))
    (hE : ∀ k, ∫ y in U k, ω.floerEnergyDensity Ks Kt (u k) y ≤ E₀) :
    ∃ (φ : ℕ → ℕ) (Z : Set (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧ Z ⊆ Ω ∧
      (∀ C, IsCompact C → C ⊆ Ω → (Z ∩ C).Finite) ∧
      (∀ z ∈ Z, ∃ δ > 0, ∀ ε > 0, ∀ᶠ n in atTop,
        δ ≤ ∫ y in ball z ε ∩ U (φ n), ω.floerEnergyDensity Ks Kt (u (φ n)) y) ∧
      (∀ C, IsCompact C → C ⊆ Ω \ Z →
        ∃ A, ∀ᶠ n in atTop, ∀ y ∈ C, ω.floerEnergyDensity Ks Kt (u (φ n)) y ≤ A) ∧
      ContinuousOn v (Ω \ Z) ∧
      TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop (Ω \ Z) ∧
      ∀ y ∈ Ω \ Z, Tendsto (fun n ↦ u (φ n) y) atTop (𝓝 (v y)) := by
  have hf0 (k : ℕ) : ∀ y ∈ U k, 0 ≤ ω.floerEnergyDensity Ks Kt (u k) y := fun y hy ↦
    floerEnergyDensity_nonneg hω (hJt y (hUΩ k hy) _) (hfl k y hy)
  -- Open windows `O j` exhausting `Ω`, with compact closures in `Ω`, and a subsequence `φ`
  -- converging on each of them.
  have := hΩ.locallyCompactSpace
  obtain ⟨O, hO, hOc, hOΩ, hmono, hUn⟩ := hΩ.exists_iUnion_isOpen_isCompact_closure
  obtain ⟨δ, φ, hδ, hφ, hPφ⟩ := hω.exists_subseq_forall_window he he_inj hΩ hJ hXs hXt hJt hJc hB
    hO hOc hOΩ hU (fun j ↦ hUC _ (hOc j) (hOΩ j)) hu hfl hint hE hf0
  choose Zj vj hconc hbd hvc hlim hpt using hPφ
  -- The bubbling points are the points of `Ω` lying off the regular part of every window.
  obtain ⟨Z, hZΩ, hΩZ, hZC, hZconc, hZbd⟩ := exists_bubblingSet_of_forall_window
    (U := fun n ↦ U (φ n)) (f := fun n ↦ ω.floerEnergyDensity Ks Kt (u (φ n)))
    (g := fun n ↦ ω.floerEnergyDensity Ks Kt (u (φ n))) hO hmono.directed_le hUn
    (fun _ ↦ (hU _).measurableSet) (fun _ ↦ hint _) (fun _ ↦ hf0 _)
    (fun j ↦ (hφ.tendsto_atTop.eventually (hUC _ (hOc j) (hOΩ j))).mono fun _ h ↦
      subset_closure.trans h) hδ hconc hbd
  have hG (j : ℕ) : IsOpen (O j \ ↑(Zj j)) := (hO j).sdiff (Zj j).finite_toSet.isClosed
  -- `M` is Hausdorff, since `e` maps it injectively into `F`, so the limits on the windows glue.
  have : T2Space M := .of_injective_continuous he_inj
    (continuous_iff_continuousAt.2 fun x ↦ (he x).continuousAt)
  have : Nonempty M := ⟨u 0 0⟩
  set v : ℝ × ℝ → M := fun y ↦ limUnder atTop fun n ↦ u (φ n) y
  have hv (j : ℕ) : EqOn v (vj j) (O j \ ↑(Zj j)) := fun y hy ↦ (hpt j y hy).limUnder_eq
  refine ⟨φ, Z, v, hφ, hZΩ, hZC, hZconc, hZbd,
    hΩZ ▸ ContinuousOn.iUnion_of_isOpen (fun j ↦ (hvc j).congr (hv j)) hG,
    hΩZ ▸ tendstoLocallyUniformlyOn_iUnion hG fun j ↦
      (hlim j).congr_right fun y hy ↦ by simp [hv j hy], fun y hy ↦ ?_⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hΩZ ▸ hy)
  exact hv j hj ▸ hpt j y hj

/-- **`C¹` limits on a disc.** Let smooth maps `wₙ` into `M` eventually solve on a closed disc
`D ⊆ Ω` the Floer equation for data that are `C²` on `Ω` in the charts of `M`, with structures
tamed by `ω` on `Ω`, with energy densities eventually bounded on `D`, and let them converge on `D`
to a map `v`, locally uniformly through an injective differentiable `e : M → F` and pointwise.
Then on the open disc `v` is `C¹`, solves the same Floer equation, and the convergence holds in
`C¹`. -/
private theorem IsNondegenerate.regularity_ball (hω : ω.IsNondegenerate) {e : M → F}
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {Ω : Set (ℝ × ℝ)}
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (Ω ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (Ω ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (Ω ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ Ω, ∀ x, (hω.symplecticFormAt x).Tames (J z x)) {y : ℝ × ℝ} {ρ : ℝ}
    (hDΩ : closedBall y ρ ⊆ Ω) {w : ℕ → ℝ × ℝ → M} {v : ℝ × ℝ → M}
    (hw : ∀ᶠ n in atTop, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (w n) (closedBall y ρ) ∧
      ∀ z ∈ closedBall y ρ, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (w n z))
        (ω.perturbedMFDeriv Ks Kt (w n) z).toLinearMap)
    (hbd : ∃ A, ∀ᶠ n in atTop, ∀ z ∈ closedBall y ρ, ω.floerEnergyDensity Ks Kt (w n) z ≤ A)
    (hv : ContinuousOn v (closedBall y ρ))
    (hconv : TendstoLocallyUniformlyOn (fun n ↦ e ∘ w n) (e ∘ v) atTop (closedBall y ρ))
    (hpt : ∀ z ∈ closedBall y ρ, Tendsto (fun n ↦ w n z) atTop (𝓝 (v z))) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (ball y ρ) ∧
      (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ w n))
        (fderiv ℝ (extChartAt I α ∘ v)) atTop (ball y ρ ∩ v ⁻¹' (extChartAt I α).source)) ∧
      ∀ z ∈ ball y ρ, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (v z))
        (ω.perturbedMFDeriv Ks Kt v z).toLinearMap := by
  -- Pass to a tail `n ↦ w (n + N)` along which the hypotheses hold on the disc.
  obtain ⟨A, hA⟩ := hbd
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hw.and hA)
  have hBΩ : ball y ρ ⊆ Ω := ball_subset_closedBall.trans hDΩ
  obtain ⟨hvC1, hdconv, hvfl⟩ :=
    hω.contMDiffOn_and_isComplexLinearMap_of_tendstoLocallyUniformlyOn isOpen_ball isCompact_univ
      (fun α _ ↦ ((hJ α).mono (prod_mono hBΩ subset_rfl)).of_le one_le_two)
      (fun α _ ↦ ((hXs α).mono (prod_mono hBΩ subset_rfl)).of_le one_le_two)
      (fun α _ ↦ ((hXt α).mono (prod_mono hBΩ subset_rfl)).of_le one_le_two)
      (fun x _ ↦ (he x).continuousAt.continuousWithinAt) he_inj.injOn
      (fun z hz ↦ hJt z (hBΩ hz)) (u := fun n ↦ w (n + N))
      (fun n ↦ (hN (n + N) (by omega)).1.1.mono ball_subset_closedBall)
      (fun _ ↦ mapsTo_univ _ _)
      (fun n z hz ↦ (hN (n + N) (by omega)).1.2 z (ball_subset_closedBall hz))
      (fun _ _ hCB ↦ ⟨A, fun n z hz ↦ (hN (n + N) (by omega)).2 z
        (ball_subset_closedBall (hCB hz))⟩)
      (hv.mono ball_subset_closedBall) (mapsTo_univ _ _)
      ((hconv.mono ball_subset_closedBall).comp_tendsto (tendsto_add_atTop_nat N))
      (fun z hz ↦ (hpt z (ball_subset_closedBall hz)).comp (tendsto_add_atTop_nat N))
  refine ⟨hvC1, fun α ↦ ?_, hvfl⟩
  -- Convergence along the tail is convergence along the whole sequence.
  have h := (tendstoLocallyUniformlyOn_map_iff
    (F := fun n ↦ fderiv ℝ (extChartAt I α ∘ w n)) (g := (· + N))).2 (hdconv α (mem_univ α))
  rwa [map_add_atTop_eq_nat] at h

omit [FiniteDimensional ℝ E] in
/-- **The energies of `C¹` limits of finitely many sequences of solutions with a joint energy
bound.** For each `i` of a finite type `ι`, let `uᵢₖ` be solutions of the Floer equation of data
`(Jᵢ, Kᵢ)` on measurable sets `Uᵢₖ ⊆ Ωᵢ`, whose Hamiltonian vector fields are continuous in the
charts of `M` and whose structures are tamed by `ω` on `Ωᵢ`, and let every compact subset of an open
set `Sᵢ` be eventually contained in the `Uᵢₖ`. Suppose that the energies of the solutions are
together at most `E₀`: `∑ᵢ ∫_{Uᵢₖ} ρᵢ(uᵢₖ) ≤ E₀` for every `k`, as for the pieces of one domain
into which a sequence of solutions breaks. If, for each `i`, the `uᵢₖ` converge in `C¹` on `Sᵢ` to a
`C¹` map `vᵢ`, through an injective differentiable `e : M → F` and in the charts at every point of
the compact manifold `M`, then the energy density of each `vᵢ` is integrable on `Sᵢ`, and the
energies of the limits are together at most `E₀`: no energy is created in the limit by the pieces
together. -/
theorem IsNondegenerate.forall_integrableOn_floerEnergyDensity_and_sum_setIntegral_le_of_tendsto
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {ι : Type*} [Fintype ι] {Ks Kt : ι → ℝ × ℝ → M → ℝ}
    {J : ι → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Ω : ι → Set (ℝ × ℝ)} (hΩ : ∀ i, IsOpen (Ω i)) {n : WithTop ℕ∞}
    (hXs : ∀ i α, ContDiffOn ℝ n (ω.hamiltonianVectorFieldInChartAt α (Ks i))
      (Ω i ×ˢ (extChartAt I α).target))
    (hXt : ∀ i α, ContDiffOn ℝ n (ω.hamiltonianVectorFieldInChartAt α (Kt i))
      (Ω i ×ˢ (extChartAt I α).target))
    (hJt : ∀ i, ∀ z ∈ Ω i, ∀ x, (hω.symplecticFormAt x).Tames (J i z x))
    {S : ι → Set (ℝ × ℝ)} (hS : ∀ i, IsOpen (S i)) {U : ι → ℕ → Set (ℝ × ℝ)}
    {u : ι → ℕ → ℝ × ℝ → M} {v : ι → ℝ × ℝ → M} {E₀ : ℝ}
    (hU : ∀ i k, MeasurableSet (U i k)) (hUΩ : ∀ i k, U i k ⊆ Ω i)
    (hUS : ∀ i C, IsCompact C → C ⊆ S i → ∀ᶠ k in atTop, C ⊆ U i k)
    (hu : ∀ i k, MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I (u i k) (U i k))
    (hfl : ∀ i k, ∀ y ∈ U i k, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J i y (u i k y)) (ω.perturbedMFDeriv (Ks i) (Kt i) (u i k) y).toLinearMap)
    (hint : ∀ i k, IntegrableOn (ω.floerEnergyDensity (Ks i) (Kt i) (u i k)) (U i k))
    (hE : ∀ k, ∑ i, ∫ y in U i k, ω.floerEnergyDensity (Ks i) (Kt i) (u i k) y ≤ E₀)
    (hv : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (v i) (S i))
    (hconv : ∀ i, TendstoLocallyUniformlyOn (fun k ↦ e ∘ u i k) (e ∘ v i) atTop (S i))
    (hdconv : ∀ i α, TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (extChartAt I α ∘ u i k))
      (fderiv ℝ (extChartAt I α ∘ v i)) atTop (S i ∩ v i ⁻¹' (extChartAt I α).source)) :
    (∀ i, IntegrableOn (ω.floerEnergyDensity (Ks i) (Kt i) (v i)) (S i)) ∧
      ∑ i, ∫ y in S i, ω.floerEnergyDensity (Ks i) (Kt i) (v i) y ≤ E₀ := by
  -- The energy densities of the solutions are nonnegative on their domains.
  have hnn (i : ι) (k : ℕ) (y : ℝ × ℝ) (hy : y ∈ U i k) :
      0 ≤ ω.floerEnergyDensity (Ks i) (Kt i) (u i k) y :=
    floerEnergyDensity_nonneg hω (hJt i y (hUΩ i k hy) _) (hfl i k y hy)
  -- Extended by zero off the domains, they converge locally uniformly on `Sᵢ`
  -- (`tendstoLocallyUniformlyOn_indicator_floerEnergyDensity_of_eventually_subset`): each piece
  -- is a family of data over the one-point parameter space `Unit`, on `W = univ × Ωᵢ`.
  have hlim (i : ι) : TendstoLocallyUniformlyOn
      (fun k ↦ (U i k).indicator (ω.floerEnergyDensity (Ks i) (Kt i) (u i k)))
      (ω.floerEnergyDensity (Ks i) (Kt i) (v i)) atTop (S i) := by
    have hπ (α : M) : MapsTo (fun q : (Unit × (ℝ × ℝ)) × E ↦ (q.1.2, q.2))
        ((univ ×ˢ Ω i) ×ˢ (extChartAt I α).target) (Ω i ×ˢ (extChartAt I α).target) :=
      fun q hq ↦ ⟨hq.1.2, hq.2⟩
    -- Every point of `Sᵢ` has a closed disc about it in `Sᵢ`, which eventually lies in the
    -- domains `Uᵢₖ ⊆ Ωᵢ`.
    have hN (y : ℝ × ℝ) (hy : y ∈ S i) : ∃ N ∈ 𝓝 y, ∀ᶠ k in atTop, N ⊆ U i k := by
      obtain ⟨ρ, hρ, hρS⟩ := nhds_basis_closedBall.mem_iff.1 ((hS i).mem_nhds hy)
      exact ⟨closedBall y ρ, closedBall_mem_nhds y hρ, hUS i _ (isCompact_closedBall y ρ) hρS⟩
    have hSΩ (z : ℝ × ℝ) (hz : z ∈ S i) : z ∈ Ω i :=
      let ⟨k, hk⟩ := (hUS i {z} isCompact_singleton (singleton_subset_iff.2 hz)).exists
      hUΩ i k (hk rfl)
    exact tendstoLocallyUniformlyOn_indicator_floerEnergyDensity_of_eventually_subset
      (Ks := fun _ : Unit ↦ Ks i) (Kt := fun _ : Unit ↦ Kt i) (W := univ ×ˢ Ω i) isCompact_univ
      (fun α _ ↦ (contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const (hXs i α)
        (hπ α)).continuousOn)
      (fun α _ ↦ (contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const (hXt i α)
        (hπ α)).continuousOn)
      (fun x _ ↦ (he x).continuousAt.continuousWithinAt) he_inj.injOn (hS i) (p := fun _ ↦ ())
      tendsto_const_nhds
      (fun z hz ↦ (isOpen_univ.prod (hΩ i)).mem_nhds ⟨mem_univ _, hSΩ z hz⟩) hN (hu i)
      (fun _ ↦ mapsTo_univ _ _) (hv i) (mapsTo_univ _ _) (hconv i) fun α _ ↦ hdconv i α
  -- The energies of the extensions over the sets `Sᵢ` are together at most `E₀`.
  have hle (i : ι) (k : ℕ) : ∫ y in S i, (U i k).indicator
      (ω.floerEnergyDensity (Ks i) (Kt i) (u i k)) y ≤
        ∫ y in U i k, ω.floerEnergyDensity (Ks i) (Kt i) (u i k) y := by
    rw [setIntegral_indicator (hU i k)]
    exact setIntegral_mono_set (hint i k) (ae_restrict_of_forall_mem (hU i k) (hnn i k))
      inter_subset_right.eventuallySubset
  -- The energy accounting for finitely many sequences of densities with a joint bound, with no
  -- concentration points, bounds the sum of the energies of the limits.
  obtain ⟨_, m, -, hf, -, hsum⟩ :=
    TauCeti.exists_strictMono_forall_tendsto_setIntegral_ball_and_sum_setIntegral_add_sum_le
      (μ := volume) (E := E₀) (Z := fun _ ↦ ∅) hS (fun _ ↦ by simp)
      (fun i k y _ ↦ indicator_nonneg (hnn i k) y)
      (fun i k ↦ ((hint i k).integrable_indicator (hU i k)).integrableOn)
      (fun k ↦ (Finset.sum_le_sum fun i _ ↦ hle i k).trans (hE k))
      (fun i ↦ by simpa only [Finset.coe_empty, sdiff_empty] using hlim i)
  simp only [Finset.coe_empty, sdiff_empty, Finset.sum_empty, add_zero] at hf hsum
  exact ⟨hf, hsum⟩

omit [FiniteDimensional ℝ E] in
/-- **The energy of a `C¹` limit of solutions on exhausting domains, for fixed data.** Let `uₖ` be
solutions of the Floer equation on measurable sets `Uₖ ⊆ Ω`, for data whose Hamiltonian vector
fields are continuous in the charts of `M` and structures tamed by `ω` on `Ω`, with energies at most
`E₀`, and let every compact subset of an open set `S` be eventually contained in the `Uₖ`.
If the `uₖ` converge in `C¹` on `S` to a `C¹` map `v`, through an injective differentiable
`e : M → F` and in the charts at every point of the compact manifold `M`, then the energy density of
`v` is integrable on `S` with energy at most `E₀`. This is the case of a single sequence in
`IsNondegenerate.forall_integrableOn_floerEnergyDensity_and_sum_setIntegral_le_of_tendsto`. -/
private theorem IsNondegenerate.integrableOn_floerEnergyDensity_and_setIntegral_le_of_tendsto
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {n : WithTop ℕ∞}
    (hXs : ∀ α, ContDiffOn ℝ n (ω.hamiltonianVectorFieldInChartAt α Ks)
      (Ω ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ n (ω.hamiltonianVectorFieldInChartAt α Kt)
      (Ω ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ Ω, ∀ x, (hω.symplecticFormAt x).Tames (J z x)) {S : Set (ℝ × ℝ)} (hS : IsOpen S)
    {U : ℕ → Set (ℝ × ℝ)} {u : ℕ → ℝ × ℝ → M} {v : ℝ × ℝ → M} {E₀ : ℝ}
    (hU : ∀ k, MeasurableSet (U k)) (hUΩ : ∀ k, U k ⊆ Ω)
    (hUS : ∀ C, IsCompact C → C ⊆ S → ∀ᶠ k in atTop, C ⊆ U k)
    (hu : ∀ k, MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I (u k) (U k))
    (hfl : ∀ k, ∀ y ∈ U k, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (u k y))
      (ω.perturbedMFDeriv Ks Kt (u k) y).toLinearMap)
    (hint : ∀ k, IntegrableOn (ω.floerEnergyDensity Ks Kt (u k)) (U k))
    (hE : ∀ k, ∫ y in U k, ω.floerEnergyDensity Ks Kt (u k) y ≤ E₀)
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v S)
    (hconv : TendstoLocallyUniformlyOn (fun k ↦ e ∘ u k) (e ∘ v) atTop S)
    (hdconv : ∀ α ∈ (univ : Set M), TendstoLocallyUniformlyOn
      (fun k ↦ fderiv ℝ (extChartAt I α ∘ u k)) (fderiv ℝ (extChartAt I α ∘ v)) atTop
      (S ∩ v ⁻¹' (extChartAt I α).source)) :
    IntegrableOn (ω.floerEnergyDensity Ks Kt v) S ∧
      ∫ y in S, ω.floerEnergyDensity Ks Kt v y ≤ E₀ := by
  obtain ⟨hf, hsum⟩ :=
    hω.forall_integrableOn_floerEnergyDensity_and_sum_setIntegral_le_of_tendsto (ι := Unit) he
      he_inj (fun _ ↦ hΩ) (fun _ ↦ hXs) (fun _ ↦ hXt) (fun _ ↦ hJt) (fun _ ↦ hS)
      (fun _ ↦ hU) (fun _ ↦ hUΩ) (fun _ ↦ hUS) (fun _ ↦ hu) (fun _ ↦ hfl) (fun _ ↦ hint)
      (fun k ↦ by simpa using hE k) (fun _ ↦ hv) (fun _ ↦ hconv) fun _ α ↦ hdconv α (mem_univ α)
  exact ⟨hf (), by simpa using hsum⟩

/-- **Smooth Floer solutions of bounded energy on a whole domain in a closed manifold converge in
`C¹` off a discrete set.** Under the hypotheses of
`IsNondegenerate.exists_tendstoLocallyUniformlyOn_comp_subseq_off_discrete`, for solutions `uₖ`
smooth on `Uₖ`, the subsequence `φ`, the set `Z ⊆ Ω` of bubbling points and the limit `v` can be
chosen with all the conclusions of that theorem and moreover:

* `v` is `C¹` on `Ω \ Z`;
* the convergence holds in `C¹`: in the chart at every `α ∈ M`, the derivatives of the coordinate
  expressions of the solutions converge to that of `v` locally uniformly where `v` lies in the
  source of the chart;
* `v` solves on `Ω \ Z` the Floer equation `(dv - X_K)^{0,1} = 0`;
* no energy is created in the limit: the energy density of `v` is integrable on `Ω \ Z`, with
  energy there at most the bound `E₀` on the energies of the solutions over their domains. -/
theorem IsNondegenerate.exists_tendstoLocallyUniformlyOn_fderiv_subseq_off_discrete
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (Ω ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (Ω ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (Ω ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ Ω, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (hJc : ∀ C, IsCompact C → C ⊆ Ω → ∃ c > 0, ∀ z ∈ C, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hB : ∀ C, IsCompact C → C ⊆ Ω → ∃ B, ∀ z ∈ C, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks z) x)‖ ≤ B ∧
        ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B)
    {U : ℕ → Set (ℝ × ℝ)} {u : ℕ → ℝ × ℝ → M} {E₀ : ℝ}
    (hU : ∀ k, IsOpen (U k)) (hUΩ : ∀ k, U k ⊆ Ω)
    (hUC : ∀ C, IsCompact C → C ⊆ Ω → ∀ᶠ k in atTop, C ⊆ U k)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) (U k))
    (hfl : ∀ k, ∀ y ∈ U k, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (u k y))
      (ω.perturbedMFDeriv Ks Kt (u k) y).toLinearMap)
    (hint : ∀ k, IntegrableOn (ω.floerEnergyDensity Ks Kt (u k)) (U k))
    (hE : ∀ k, ∫ y in U k, ω.floerEnergyDensity Ks Kt (u k) y ≤ E₀) :
    ∃ (φ : ℕ → ℕ) (Z : Set (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧ Z ⊆ Ω ∧
      (∀ C, IsCompact C → C ⊆ Ω → (Z ∩ C).Finite) ∧
      (∀ z ∈ Z, ∃ δ > 0, ∀ ε > 0, ∀ᶠ n in atTop,
        δ ≤ ∫ y in ball z ε ∩ U (φ n), ω.floerEnergyDensity Ks Kt (u (φ n)) y) ∧
      (∀ C, IsCompact C → C ⊆ Ω \ Z →
        ∃ A, ∀ᶠ n in atTop, ∀ y ∈ C, ω.floerEnergyDensity Ks Kt (u (φ n)) y ≤ A) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (Ω \ Z) ∧
      TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop (Ω \ Z) ∧
      (∀ y ∈ Ω \ Z, Tendsto (fun n ↦ u (φ n) y) atTop (𝓝 (v y))) ∧
      (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
        (fderiv ℝ (extChartAt I α ∘ v)) atTop ((Ω \ Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
      (∀ y ∈ Ω \ Z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
        (ω.perturbedMFDeriv Ks Kt v y).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity Ks Kt v) (Ω \ Z) ∧
      ∫ y in Ω \ Z, ω.floerEnergyDensity Ks Kt v y ≤ E₀ := by
  obtain ⟨φ, Z, v, hφ, hZΩ, hZC, hconc, hbd, hvc, hlim, hpt⟩ :=
    hω.exists_tendstoLocallyUniformlyOn_comp_subseq_off_discrete he he_inj hΩ hJ hXs hXt hJt hJc
      hB hU hUΩ hUC (fun k ↦ (hu k).of_le (by norm_cast)) hfl hint hE
  have hΩZ : IsOpen (Ω \ Z) := hΩ.sdiff_of_forall_finite_inter hZC
  -- On a closed disc about each point of `Ω \ Z`, eventually inside the domains of the solutions,
  -- the convergence holds in `C¹`.
  have hloc (y : ℝ × ℝ) (hy : y ∈ Ω \ Z) : ∃ ρ > 0,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (ball y ρ) ∧
      (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
        (fderiv ℝ (extChartAt I α ∘ v)) atTop (ball y ρ ∩ v ⁻¹' (extChartAt I α).source)) ∧
      ∀ z ∈ ball y ρ, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (v z))
        (ω.perturbedMFDeriv Ks Kt v z).toLinearMap := by
    obtain ⟨ρ, hρ, hρZ⟩ := nhds_basis_closedBall.mem_iff.1 (hΩZ.mem_nhds hy)
    have hev := hφ.tendsto_atTop.eventually
      (hUC _ (isCompact_closedBall y ρ) (hρZ.trans sdiff_subset))
    exact ⟨ρ, hρ, hω.regularity_ball he he_inj hJ hXs hXt hJt (hρZ.trans sdiff_subset)
      (hev.mono fun n hn ↦ ⟨(hu _).mono hn, fun z hz ↦ hfl _ z (hn hz)⟩)
      (hbd _ (isCompact_closedBall y ρ) hρZ) (hvc.mono hρZ) (hlim.mono hρZ)
      fun z hz ↦ hpt z (hρZ hz)⟩
  have hvC1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (Ω \ Z) :=
    contMDiffOn_of_locally_contMDiffOn fun y hy ↦ by
      obtain ⟨ρ, hρ, hvC1, -⟩ := hloc y hy
      exact ⟨ball y ρ, isOpen_ball, mem_ball_self hρ, hvC1.mono inter_subset_right⟩
  have hdconv (α : M) : TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
      (fderiv ℝ (extChartAt I α ∘ v)) atTop ((Ω \ Z) ∩ v ⁻¹' (extChartAt I α).source) := by
    -- Locally uniform convergence is local: near `y`, it holds on the disc about `y`.
    refine tendstoLocallyUniformlyOn_iff_filter.2 fun y hy ↦ ?_
    obtain ⟨ρ, hρ, -, hdconv, -⟩ := hloc y hy.1
    refine (tendstoLocallyUniformlyOn_iff_filter.1 (hdconv α) y
      ⟨mem_ball_self hρ, hy.2⟩).mono_right ?_
    rw [← nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds y hρ))]
    exact nhdsWithin_mono _ fun z hz ↦ ⟨hz.2, hz.1.2⟩
  -- No energy is created in the limit.
  refine ⟨φ, Z, v, hφ, hZΩ, hZC, hconc, hbd, hvC1, hlim, hpt, hdconv, fun y hy ↦ ?_,
    hω.integrableOn_floerEnergyDensity_and_setIntegral_le_of_tendsto he he_inj hΩ hXs hXt hJt hΩZ
      (fun _ ↦ (hU _).measurableSet) (fun _ ↦ hUΩ _)
      (fun C hC hCZ ↦ hφ.tendsto_atTop.eventually (hUC C hC (hCZ.trans sdiff_subset)))
      (fun _ ↦ (hu _).mdifferentiableOn (by simp)) (fun _ ↦ hfl _) (fun _ ↦ hint _)
      (fun _ ↦ hE _) hvC1 hlim fun α _ ↦ hdconv α⟩
  obtain ⟨ρ, hρ, -, -, hvfl⟩ := hloc y hy
  exact hvfl y (mem_ball_self hρ)

end TauCeti.SmoothTwoForm
