/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.Bubble.Tree
public import TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.Levels
public import TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.LimitOrbit
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# PSS planes in a closed manifold converge to a broken configuration

Let `ω` be a nondegenerate two-form on a closed manifold `M`, such as a closed symplectic
manifold, and let `K` be the perturbation `TauCeti.Floer.PSSPlane.perturbation` of a PSS plane `p`
with end sign `ε`, given by a period-one Hamiltonian `H` with `|H| ≤ B`. The
Piunikhin–Salamon–Schwarz maps, and the unit cycle of the pair-of-pants product, count solutions
`u : ℂ → M` of `(du - X_K)^{0,1} = 0` that converge along the end to a one-periodic orbit `x₁` of
the end Hamiltonian `ε H(ε t)`. This file proves that a sequence `uₖ` of such solutions, with
capped end actions `aₖ` bounded by `-ε aₖ ≤ A`, converges along one subsequence to a broken
configuration: a solution `v` on the plane, off finitely many bubbling points, followed along the
end by a chain of Floer cylinders of the end data running from the end orbit of `v` to `x₁`
(in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_pos_forall_exists_strictMono_levels_and_tendsto_comp_realChart_positive`).

Two theorems supply the pieces, each along its own subsequence.

* **The limit on the plane.** Along a subsequence the solutions converge in `C¹` off a finite set
  `Z` of bubbling points to a solution `v` of the same equation, with masses at the points of `Z`,
  and the loops of `v` along the end converge to one orbit `x` of `H`
  (`exists_pos_forall_exists_mem_periodicSolutions_atTop_subseq_off_finset_pssPlanePerturbation`,
  in `TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.LimitOrbit`).
* **The chain of levels along the end.** Read in the coordinates `ℓ(s, t) = exp (2π (s + i t))` of
  the positive plane, along a subsequence the solutions break into levels at heights where the
  energy concentrates, running between orbits `γ 0, …, γ m = x₁` of `ε H(ε t)`, and the chain
  starts at the end orbit of every limit of the solutions on the plane
  (`exists_pos_forall_exists_strictMono_levels_comp_realChart_positive`, in
  `TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.Levels`).

The assembly takes the chain first, along `φ`, and then the limit on the plane along a further
subsequence `ψ` of `u ∘ φ`. The heights, the window conditions and the convergence of the levels
pass to `φ ∘ ψ`, with heights `σ i (ψ n)`. The energy bound of the chain is `A + B`, the energy
bound of PSS planes with bounded end action (in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`,
`nonneg_and_lintegral_floerEnergyDensity_pssPlanePerturbation_le`).
Far out along the end, the points `ℓ(s, 0)` avoid the finite set `Z`, so the solutions converge
there to `v`, and the first orbit of the chain is the end orbit of `v`. Read in `ℓ`, that end orbit
is `t ↦ x(ε t)` (`TauCeti.Floer.PSSPlane.tendstoUniformly_comp_realChart_positive`): the loop of
the negative plane at angle `t` is the loop of the positive plane at angle `-t`, and reversing time
carries the orbits of `H` to those of `-H(-t)`
(`TauCeti.Floer.PSSPlane.mem_periodicSolutions_comp_endSign_mul`).

The orbits of `H` and of `ε H(ε t)` coincide for the positive plane and are each other's time
reversals for the negative plane. The statement assumes the nondegeneracy of both, since the limit
on the plane uses the first and the chain the second.

When every frozen structure `J(z, ·)` is a smooth almost complex structure, the broken limit also
carries the sphere bubbles at all its bubbling points
(`exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_pssPlanePerturbation`, in the same
namespace): along one subsequence, the limit plane `v` on the complement of `Z`, the masses
`μ z ≥ δ` lost at the points of `Z`, with `∫_{ℂ \ Z} ρ(v) + ∑ μ z ≤ A + B`, a bubble tree of mass
`μ z` at every `z ∈ Z` for the structure frozen at `z` (`TauCeti.SmoothTwoForm.IsBubbleTree`), and
the chain of levels along the end, starting at the end orbit of `v`, with a mass and a bubble tree
at every bubbling point of every level. The end structures `J_∞(t)` are the frozen structures
along a circle far out on the end, so they are smooth, and the chain with its level trees is
`exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_comp_realChart_positive` (in
`TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.Levels`). The assembly is that of the broken
limit, followed by the trees on the plane, found along a further subsequence
(`exists_strictMono_forall_mem_exists_isBubbleTree_pssPlanePerturbation`, in
`TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.Bubble.Tree`), to which the limit plane, its
masses, the levels and their trees pass. The energy carried by the necks between the plane and the
levels is not treated here.

## Main results

* `exists_pos_forall_exists_strictMono_levels_and_tendsto_comp_realChart_positive`, in the
  namespace `TauCeti.SmoothTwoForm.IsNondegenerate`: PSS planes in a closed manifold converge to a
  broken configuration, a limit plane followed by a chain of Floer cylinders along the end.
* `exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_pssPlanePerturbation`, in the same
  namespace: the same broken limit, with a bubble tree at every bubbling point of the limit plane
  and of the levels, all along one subsequence.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on compactness up to breaking.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 4.6 and the proof of Theorem 5.3.1 (the bubble
  tree at a point where energy concentrates) and Chapter 12 (the PSS isomorphism).
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology
open TauCeti.Complex (realChart)
open scoped ENNReal Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer Floer.PSSPlane

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {e : M → F}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] in
/-- **The chain of levels starts at the end orbit of the limit plane.** Let `γ₀` be a loop which, as
the chain of levels along the end of `uₖ` provides, is the end orbit `x` of every map `v` on the
plane to which a subsequence of `uₖ` converges at the points `ℓ(s, 0)` for all large `s`, read in
the end lift `ℓ` of the positive plane. If along `ψ` the solutions converge pointwise to `v` off a
finite set `Z`, and the end loops `t ↦ v(φ_p(ε R + i t))` of `v` converge to an orbit `x` of `H` as
`R → ∞`, pointwise in `M` and uniformly after applying `e`, then the loops `t ↦ v(ℓ(s, t))` converge
to `γ₀` as `s → ∞`, in the same two senses. -/
private theorem tendsto_comp_realChart_positive_of_forall_strictMono (p : PSSPlane)
    (he : Continuous e) {u : ℕ → ℝ × ℝ → M} {γ₀ : ℝ → M}
    (hstart : ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃v : ℝ × ℝ → M⦄,
      (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u (χ n) (realChart positive.cylindricalEndLift (s, 0))))
        atTop (𝓝 (e (v (realChart positive.cylindricalEndLift (s, 0)))))) →
      ∀ ⦃x : ℝ → M⦄, x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ p.endSign * H (p.endSign * t) y)) 1 →
      Tendsto (fun s ↦ e (v (realChart positive.cylindricalEndLift (s, 0)))) atTop
        (𝓝 (e (x 0))) → γ₀ = x)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M}
    (hpt : ∀ z ∈ (↑Z : Set (ℝ × ℝ))ᶜ, Tendsto (fun n ↦ u (ψ n) z) atTop (𝓝 (v z)))
    {x : ℝ → M} (hx : x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)
    (hxu : TendstoUniformly (fun R t ↦ e (v (equivRealProdCLM
      (p.cylindricalEndLift (↑(p.endSign * R) + ↑t * Complex.I))))) (e ∘ x) atTop)
    (hxp : ∀ t, Tendsto (fun R ↦ v (equivRealProdCLM
      (p.cylindricalEndLift (↑(p.endSign * R) + ↑t * Complex.I)))) atTop (𝓝 (x t))) :
    TendstoUniformly (fun s t ↦ e (v (realChart positive.cylindricalEndLift (s, t)))) (e ∘ γ₀)
      atTop ∧
    ∀ t, Tendsto (fun s ↦ v (realChart positive.cylindricalEndLift (s, t))) atTop (𝓝 (γ₀ t)) := by
  -- Read on the positive plane, the end orbit of `v` is the orbit `t ↦ x(ε t)` of `ε H(ε t)`.
  have hvu := p.tendstoUniformly_comp_realChart_positive (f := fun z ↦ e (v z)) hxu
  -- The chain starts at that orbit, since far out along the end the solutions converge to `v`.
  have hγ0 : γ₀ = fun t ↦ x (p.endSign * t) := by
    refine hstart hψ (v := v) ?_ (p.mem_periodicSolutions_comp_endSign_mul hx) (hvu.tendsto_at 0)
    obtain ⟨N, hN⟩ := exists_forall_le_fst_realChart_positive_cylindricalEndLift_notMem (↑Z)
      Z.finite_toSet.isCompact
    filter_upwards [eventually_ge_atTop N] with s hs
    exact (he.tendsto _).comp (hpt _ (hN (s, 0) hs))
  subst hγ0
  exact ⟨hvu, fun t ↦ by
    simpa only [realChart_positive_cylindricalEndLift_eq p] using hxp (p.endSign * t)⟩

/-- **PSS planes in a closed manifold converge to a broken configuration.** Let `ω` be a
nondegenerate two-form on a closed manifold `M`, let `p` be a PSS plane with end sign `ε`, `H` a
period-one Hamiltonian which is `C⁴` on `ℝ × M` with `|H| ≤ B`, with every one-periodic orbit of
`H` and of the end Hamiltonian `ε H(ε t)` nondegenerate, and let `J(z, x)` be structures on the
tangent spaces of `M`, tamed by `ω` and `C³` read in the chart at every point of `M`, which are
cylindrical far out on the end, `J(ℓ(s, t), x) = J_∞(t, x)` for `s ≥ T₀`, where `ℓ` is the end lift
of the positive plane in real coordinates. Let `e : M → F` be an injective `C¹` map with injective
differential into a finite-dimensional normed space, such as the Whitney embedding. Then there are
a bubbling threshold `δ > 0` and constants `δ' > 0`, `L > 0` and `κ > 0` of the end data with the
following property.

Let `uₖ` be smooth solutions on the plane of the Floer equation for `J(z, u)` and the perturbation
of `p` given by `H`, whose end loops, each capped by the disc of the plane that it bounds, have
capped actions converging to `aₖ` with `-ε aₖ ≤ A`, and whose readings `uₖ(ℓ(s, 0))` converge,
measured through `e`, to a one-periodic orbit `x₁` of `ε H(ε t)` as `s → ∞`. Then along one
subsequence `φ`:

* **the limit plane:** the solutions converge off a finite set `Z` of bubbling points to a solution
  `v` with masses `μ`, with all the conclusions of
  `exists_pos_forall_exists_mem_periodicSolutions_atTop_subseq_off_finset_pssPlanePerturbation`:
  every disc about a point of `Z` eventually carries energy at least `δ`; `v` is `C¹` off `Z`, and
  the solutions converge to it there locally uniformly after applying `e`, pointwise, and in `C¹`
  in every chart of `M`; `v` solves the Floer equation off `Z` with integrable energy density;
  every point of `Z` carries a mass `μ z ≥ δ`, the limit of the energies over small discs about `z`
  minus the energy of `v` over the punctured disc; and the energy of `v` off `Z` and the masses
  together are at most `A + B`;
* **the levels:** there are heights `σ i n`, `i < m`, above `max T₀ 2 + 1`, escaping along the end
  and drifting apart, at which the energy of `u_(φ n) ∘ ℓ` concentrates, with the window conditions
  of `exists_pos_forall_exists_strictMono_levels_comp_realChart_positive` for `δ'` and `L`, and
  levels `w i`, Floer cylinders of `ε H(ε t) dt` and `J_∞(t)` off finite sets `Zₗ i` with
  `#(Zₗ i) * κ ≤ A + B` and of energy at most `A + B`, to which the readings translated by the
  heights converge;
* **the matching:** the levels run between orbits `γ 0, …, γ m = x₁` of `ε H(ε t)`, and the chain
  starts at the end orbit of the limit plane: the loops `t ↦ v(ℓ(s, t))` converge to `γ 0` as
  `s → ∞`, pointwise in `M` and uniformly after applying `e`.

With no heights, `γ 0 = x₁`: the limit plane converges along its end to the orbit `x₁` of the
solutions. -/
theorem exists_pos_forall_exists_strictMono_levels_and_tendsto_comp_realChart_positive
    (hω : ω.IsNondegenerate) (p : PSSPlane) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry H)) {B : ℝ}
    (hB : ∀ t x, |H t x| ≤ B)
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H t)) 0 1)
        (x 0))
    (hnd' : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ p.endSign * H (p.endSign * t) y)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ p.endSign * H (p.endSign * t) y)) 0 1) (x 0))
    (hJ : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α J) (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x)) {T₀ : ℝ}
    {Jend : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (realChart positive.cylindricalEndLift (s, t)) x = Jend t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ q, Injective (mvfderiv I e q)) :
    ∃ δ > 0, ∃ δ' > 0, ∃ L > 0, ∃ κ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃a : ℕ → ℝ⦄ ⦃A : ℝ⦄,
      (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
        (ω.perturbedMFDeriv (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) (u k)
          z).toLinearMap) →
      (∀ k, Tendsto (fun R ↦ cappedLoopAction ω.val H (fun t ↦ u k (equivRealProdCLM
        (p.cylindricalEndLift (↑(p.endSign * R) + ↑t * Complex.I)))) (u k ∘ p.endDisc R)) atTop
          (𝓝 (a k))) →
      (∀ k, -(p.endSign * a k) ≤ A) →
      ∀ ⦃x₁ : ℝ → M⦄, x₁ ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ p.endSign * H (p.endSign * t) y)) 1 →
      (∀ k, Tendsto (fun s ↦ e (u k (realChart positive.cylindricalEndLift (s, 0)))) atTop
        (𝓝 (e (x₁ 0)))) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (μ : ℝ × ℝ → ℝ),
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε, ω.floerEnergyDensity
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (↑Z)ᶜ ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop (↑Z)ᶜ ∧
        (∀ z ∈ (↑Z : Set (ℝ × ℝ))ᶜ, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop ((↑Z)ᶜ ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ (↑Z : Set (ℝ × ℝ))ᶜ,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
            (ω.perturbedMFDeriv (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) v
              y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) v) (↑Z)ᶜ ∧
        (∀ z ∈ Z, δ ≤ μ z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
            (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) atTop
          (𝓝 (μ z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
            (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) v y))) ∧
        (∫ y in (↑Z)ᶜ, ω.floerEnergyDensity
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) v y) +
            ∑ z ∈ Z, μ z ≤ A + B ∧
        ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
        (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
        (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, max T₀ 2 + 1 < σ i n) ∧
        (∀ i n, ENNReal.ofReal δ' ≤ ∫⁻ z in Ioo (σ i n) (σ i n + L) ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
            (fun w x ↦ p.endSign * H (p.endSign * w.2) x)
            (fun z ↦ u (φ n) (realChart positive.cylindricalEndLift z)) z)) ∧
        (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
          ∫⁻ z in Ioo s (s + L) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w x ↦ p.endSign * H (p.endSign * w.2) x)
              (fun z ↦ u (φ n) (realChart positive.cylindricalEndLift z)) z) <
              ENNReal.ofReal δ') ∧
        ∃ (γ : Fin (m + 1) → ℝ → M) (Zₗ : Fin m → Finset (ℝ × ℝ)) (w : Fin m → ℝ × ℝ → M),
          γ (Fin.last m) = x₁ ∧
          (∀ j, γ j ∈ periodicSolutions
            (fun t ↦ ω.hamiltonianVectorField (fun y ↦ p.endSign * H (p.endSign * t) y)) 1) ∧
          (∀ i, (Zₗ i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Zₗ i).card * κ ≤ A + B ∧
            ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (w i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zₗ i} ∧
            (∀ s t, w i (s, t + 1) = w i (s, t)) ∧
            TendstoLocallyUniformlyOn (fun n ↦ e ∘ fun z ↦
                u (φ n) (realChart positive.cylindricalEndLift (z + (σ i n, 0))))
              (e ∘ w i) atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zₗ i} ∧
            (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zₗ i},
              IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jend y.2 (w i y))
                (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ p.endSign * H (p.endSign * w.2) x)
                  (w i) y).toLinearMap) ∧
            IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w x ↦ p.endSign * H (p.endSign * w.2) x) (w i)) (univ ×ˢ Ico 0 1) ∧
            ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w x ↦ p.endSign * H (p.endSign * w.2) x) (w i) y ≤ A + B ∧
            TendstoUniformly (fun s t ↦ e (w i (s, t))) (e ∘ γ i.castSucc) atBot ∧
            (∀ t, Tendsto (fun s ↦ w i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
            TendstoUniformly (fun s t ↦ e (w i (s, t))) (e ∘ γ i.succ) atTop ∧
            ∀ t, Tendsto (fun s ↦ w i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
          TendstoUniformly (fun s t ↦ e (v (realChart positive.cylindricalEndLift (s, t))))
            (e ∘ γ 0) atTop ∧
          ∀ t, Tendsto (fun s ↦ v (realChart positive.cylindricalEndLift (s, t))) atTop
            (𝓝 (γ 0 t)) := by
  -- The limit on the plane, with the end orbit of the limit.
  obtain ⟨δ, hδ, hlim⟩ :=
    hω.exists_pos_forall_exists_mem_periodicSolutions_atTop_subseq_off_finset_pssPlanePerturbation
      p hH hHs hB hnd hJ hJt hJe he he_inj hde
  -- The chain of levels along the end, for the end structures `J_∞`, which are those of `J` along
  -- the circle of height `T₀`.
  obtain ⟨δ', hδ', L, hL, κ, hκ, hlev⟩ :=
    hω.exists_pos_forall_exists_strictMono_levels_comp_realChart_positive p hH hHs hJe
      (fun α ↦ contDiffOn_almostComplexInChartAt_end (hJ α) hJe)
      (fun t x ↦ hJe T₀ t x le_rfl ▸ hJt _ x) he he_inj hde hnd'
  refine ⟨δ, hδ, δ', hδ', L, hL, κ, hκ, fun u a A hu hfl ha hA x₁ hx₁ hux₁ ↦ ?_⟩
  -- The energy of every solution is at most `A + B`, which is nonnegative.
  have hE (k : ℕ) := hω.nonneg_and_lintegral_floerEnergyDensity_pssPlanePerturbation_le (p := p)
    hH (hHs.of_le (by norm_num)) hB hJt ((hu k).of_le (WithTop.coe_le_coe.2 le_top)) (hfl k)
    (ha k) (hA k)
  obtain ⟨φ, hφ, m, σ, hσ, htop, hb, hheavy, hlight, γ, Zₗ, w, hγm, hγ, hw, hstart⟩ :=
    hlev hu hfl (hE 0).1 (fun k ↦ (hE k).2) hx₁ hux₁
  -- Along `φ`, a further subsequence `ψ` converges on the plane off the bubbling points.
  obtain ⟨ψ, Z, v, μ, hψ, hconc, hv, hconv, hpt, hdconv, hvfl, hint, hδμ, hμ, hμE, x, hx, hxu,
    hxp⟩ := hlim (u := fun k ↦ u (φ k)) (fun k ↦ hu _) (fun k ↦ hfl _) (fun k ↦ ha _) fun k ↦ hA _
  -- The chain starts at the end orbit of `v`, read on the positive plane.
  have hγ0 := tendsto_comp_realChart_positive_of_forall_strictMono p he.continuous
    (u := fun k ↦ u (φ k)) hstart hψ hpt hx hxu hxp
  refine ⟨φ ∘ ψ, hφ.comp hψ, Z, v, μ, hconc, hv, hconv, hpt, hdconv, hvfl, hint, hδμ, hμ, hμE, m,
    fun i n ↦ σ i (ψ n), fun i j hij ↦ (hσ i j hij).comp hψ.tendsto_atTop,
    fun i ↦ (htop i).comp hψ.tendsto_atTop, fun i n ↦ hb i (ψ n), fun i n ↦ hheavy i (ψ n),
    hlight.imp fun D hD n s ↦ hD (ψ n) s, γ, Zₗ, w, hγm, hγ, fun i ↦ ?_, hγ0⟩
  -- The levels keep their properties along the further subsequence, at the heights `σ i (ψ n)`.
  obtain ⟨hZ, hcard, hwC, hper, hwconv, hfloer, hwint, hlE, hbot, hbot', htop, htop'⟩ := hw i
  exact ⟨hZ, hcard, hwC, hper, TendstoLocallyUniformlyOn.comp_tendsto hwconv hψ.tendsto_atTop,
    hfloer, hwint, hlE, hbot, hbot', htop, htop'⟩

/-- **PSS planes in a closed manifold converge to a broken configuration with a bubble tree at
every bubbling point.** Let `ω` be a nondegenerate two-form on a closed manifold `M`,
let `p` be a PSS plane with end sign `ε`, `H` a period-one Hamiltonian which is `C⁴` on `ℝ × M`
with `|H| ≤ B`, with every one-periodic orbit of `H` and of the end Hamiltonian `ε H(ε t)`
nondegenerate, and let `J(z, x)` be structures on the tangent spaces of `M`, tamed by `ω` and `C³`
read in the chart at every point of `M`, which are cylindrical far out on the end,
`J(ℓ(s, t), x) = J_∞(t, x)` for `s ≥ T₀`, where `ℓ` is the end lift of the positive plane in real
coordinates, and such that every frozen structure `J(z, ·)` is a smooth almost complex structure.
Let `e : M → F` be an injective `C¹` map with injective differential into a finite-dimensional
normed space, such as the Whitney embedding. Then there are a bubbling threshold `δ > 0` and
constants `δ' > 0`, `L > 0` and `κ > 0` of the end data with the following property.

Let `uₖ` be smooth solutions on the plane of the Floer equation for `J(z, u)` and the perturbation
of `p` given by `H`, whose end loops, each capped by the disc of the plane that it bounds, have
capped actions converging to `aₖ` with `-ε aₖ ≤ A`, and whose readings `uₖ(ℓ(s, 0))` converge,
measured through `e`, to a one-periodic orbit `x₁` of `ε H(ε t)` as `s → ∞`. Then along one
subsequence `φ`:

* **the limit plane:** the solutions converge off a finite set `Z` of bubbling points to a solution
  `v` with masses `μ`, with all the conclusions of
  `exists_pos_forall_exists_strictMono_levels_and_tendsto_comp_realChart_positive`: every disc
  about a point of `Z` eventually carries energy at least `δ`; `v` is `C¹` off `Z`, and the
  solutions converge to it there locally uniformly after applying `e`, pointwise, and in `C¹` in
  every chart of `M`; `v` solves the Floer equation off `Z` with integrable energy density; every
  point of `Z` carries a mass `μ z ≥ δ`, the limit of the energies over small discs about `z` minus
  the energy of `v` over the punctured disc; and the energy of `v` off `Z` and the masses together
  are at most `A + B`;
* **the bubble trees:** every point `z ∈ Z` carries a bubble tree of mass `μ z` along `u ∘ φ`, for
  the smooth structure `J₀ = J(z, ·)` frozen at `z`, with a mass gap `η > 0`
  (`TauCeti.SmoothTwoForm.IsBubbleTree`, for the trivial rescaling `w ↦ u_{φ n}(0 + 1 • w)`);
* **the levels:** there are heights `σ i n`, `i < m`, above `max T₀ 2 + 1`, escaping along the end
  and drifting apart, at which the energy of `u_(φ n) ∘ ℓ` concentrates, with the window conditions
  of `exists_pos_forall_exists_strictMono_levels_comp_realChart_positive` for `δ'` and `L`, and
  levels `w i`, Floer cylinders of `ε H(ε t) dt` and `J_∞(t)` off finite sets `Zₗ i` with
  `#(Zₗ i) * κ ≤ A + B`, to which the readings translated by the heights converge;
* **the trees of the levels:** every bubbling point `z ∈ Zₗ i` of a level carries a mass
  `μₗ i z ≥ κ`, the limit of the energies of the translated readings over small discs about `z`
  minus that of `w i`, with `∫_{ℝ × [0, 1)} ρ(w i) + ∑ μₗ i z ≤ A + B`, and a bubble tree of mass
  `μₗ i z` along the translated readings, for the smooth structure `J_∞(t)` frozen at
  `z = (s, t)`, with a mass gap `η > 0`;
* **the matching:** the levels run between orbits `γ 0, …, γ m = x₁` of `ε H(ε t)`, and the chain
  starts at the end orbit of the limit plane: the loops `t ↦ v(ℓ(s, t))` converge to `γ 0` as
  `s → ∞`, pointwise in `M` and uniformly after applying `e`. -/
theorem exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_pssPlanePerturbation
    (hω : ω.IsNondegenerate) (p : PSSPlane) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry H)) {B : ℝ}
    (hB : ∀ t x, |H t x| ≤ B)
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H t)) 0 1)
        (x 0))
    (hnd' : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ p.endSign * H (p.endSign * t) y)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ p.endSign * H (p.endSign * t) y)) 0 1) (x 0))
    (hJ : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α J) (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x)) {T₀ : ℝ}
    {Jend : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (realChart positive.cylindricalEndLift (s, t)) x = Jend t x)
    (hJ₀ : ∀ z, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J z x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ q, Injective (mvfderiv I e q)) :
    ∃ δ > 0, ∃ δ' > 0, ∃ L > 0, ∃ κ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃a : ℕ → ℝ⦄ ⦃A : ℝ⦄,
      (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
        (ω.perturbedMFDeriv (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) (u k)
          z).toLinearMap) →
      (∀ k, Tendsto (fun R ↦ cappedLoopAction ω.val H (fun t ↦ u k (equivRealProdCLM
        (p.cylindricalEndLift (↑(p.endSign * R) + ↑t * Complex.I)))) (u k ∘ p.endDisc R)) atTop
          (𝓝 (a k))) →
      (∀ k, -(p.endSign * a k) ≤ A) →
      ∀ ⦃x₁ : ℝ → M⦄, x₁ ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ p.endSign * H (p.endSign * t) y)) 1 →
      (∀ k, Tendsto (fun s ↦ e (u k (realChart positive.cylindricalEndLift (s, 0)))) atTop
        (𝓝 (e (x₁ 0)))) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (μ : ℝ × ℝ → ℝ),
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε, ω.floerEnergyDensity
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (↑Z)ᶜ ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop (↑Z)ᶜ ∧
        (∀ z ∈ (↑Z : Set (ℝ × ℝ))ᶜ, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop ((↑Z)ᶜ ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ (↑Z : Set (ℝ × ℝ))ᶜ,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
            (ω.perturbedMFDeriv (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) v
              y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) v) (↑Z)ᶜ ∧
        (∀ z ∈ Z, δ ≤ μ z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
            (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) atTop
          (𝓝 (μ z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
            (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) v y))) ∧
        (∫ y in (↑Z)ᶜ, ω.floerEnergyDensity
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) v y) +
            ∑ z ∈ Z, μ z ≤ A + B ∧
        (∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M, (∀ x v, J z x v = J₀ x v) ∧
          ∃ η > 0, IsBubbleTree ω (fun _ z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
            (fun _ z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) J₀ e η (u ∘ φ)
            (fun _ ↦ 0) (fun _ ↦ 1) z (μ z)) ∧
        ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
        (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
        (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, max T₀ 2 + 1 < σ i n) ∧
        (∀ i n, ENNReal.ofReal δ' ≤ ∫⁻ z in Ioo (σ i n) (σ i n + L) ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
            (fun w x ↦ p.endSign * H (p.endSign * w.2) x)
            (fun z ↦ u (φ n) (realChart positive.cylindricalEndLift z)) z)) ∧
        (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
          ∫⁻ z in Ioo s (s + L) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w x ↦ p.endSign * H (p.endSign * w.2) x)
              (fun z ↦ u (φ n) (realChart positive.cylindricalEndLift z)) z) <
              ENNReal.ofReal δ') ∧
        ∃ (γ : Fin (m + 1) → ℝ → M) (Zₗ : Fin m → Finset (ℝ × ℝ)) (w : Fin m → ℝ × ℝ → M)
          (μₗ : Fin m → ℝ × ℝ → ℝ),
          γ (Fin.last m) = x₁ ∧
          (∀ j, γ j ∈ periodicSolutions
            (fun t ↦ ω.hamiltonianVectorField (fun y ↦ p.endSign * H (p.endSign * t) y)) 1) ∧
          (∀ i, (Zₗ i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Zₗ i).card * κ ≤ A + B ∧
            ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (w i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zₗ i} ∧
            (∀ s t, w i (s, t + 1) = w i (s, t)) ∧
            TendstoLocallyUniformlyOn (fun n ↦ e ∘ fun z ↦
                u (φ n) (realChart positive.cylindricalEndLift (z + (σ i n, 0))))
              (e ∘ w i) atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zₗ i} ∧
            (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zₗ i},
              IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jend y.2 (w i y))
                (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ p.endSign * H (p.endSign * w.2) x)
                  (w i) y).toLinearMap) ∧
            IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w x ↦ p.endSign * H (p.endSign * w.2) x) (w i)) (univ ×ˢ Ico 0 1) ∧
            (∀ z ∈ Zₗ i, κ ≤ μₗ i z) ∧
            (∀ z ∈ Zₗ i, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
                ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ p.endSign * H (p.endSign * w.2) x)
                  (fun w ↦ u (φ n) (realChart positive.cylindricalEndLift (w + (σ i n, 0)))) y)
              atTop (𝓝 (μₗ i z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity (fun _ _ ↦ 0)
                (fun w x ↦ p.endSign * H (p.endSign * w.2) x) (w i) y))) ∧
            (∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w x ↦ p.endSign * H (p.endSign * w.2) x) (w i) y) + ∑ z ∈ Zₗ i, μₗ i z ≤
                A + B ∧
            (∀ z ∈ Zₗ i, ∃ J₀ : SmoothAlmostComplexStructure I M,
              (∀ x v, Jend z.2 x v = J₀ x v) ∧
              ∃ η > 0, IsBubbleTree ω (fun _ _ _ ↦ 0)
                (fun _ w x ↦ p.endSign * H (p.endSign * w.2) x) J₀ e η
                (fun n w ↦ u (φ n) (realChart positive.cylindricalEndLift (w + (σ i n, 0))))
                (fun _ ↦ 0) (fun _ ↦ 1) z (μₗ i z)) ∧
            TendstoUniformly (fun s t ↦ e (w i (s, t))) (e ∘ γ i.castSucc) atBot ∧
            (∀ t, Tendsto (fun s ↦ w i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
            TendstoUniformly (fun s t ↦ e (w i (s, t))) (e ∘ γ i.succ) atTop ∧
            ∀ t, Tendsto (fun s ↦ w i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
          TendstoUniformly (fun s t ↦ e (v (realChart positive.cylindricalEndLift (s, t))))
            (e ∘ γ 0) atTop ∧
          ∀ t, Tendsto (fun s ↦ v (realChart positive.cylindricalEndLift (s, t))) atTop
            (𝓝 (γ 0 t)) := by
  -- The limit on the plane, with the end orbit of the limit.
  obtain ⟨δ, hδ, hlim⟩ :=
    hω.exists_pos_forall_exists_mem_periodicSolutions_atTop_subseq_off_finset_pssPlanePerturbation
      p hH hHs hB hnd hJ hJt hJe he he_inj hde
  -- The chain of levels along the end with the trees of the levels, for the end structures `J_∞`,
  -- which are the smooth structures of `J` along the circle of height `T₀`.
  obtain ⟨δ', hδ', L, hL, κ, hκ, hlev⟩ :=
    hω.exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_comp_realChart_positive p hH
      hHs hJe (fun α ↦ contDiffOn_almostComplexInChartAt_end (hJ α) hJe)
      (fun t x ↦ hJe T₀ t x le_rfl ▸ hJt _ x)
      (fun t ↦ (hJ₀ _).imp fun _ h x v ↦ hJe T₀ t x le_rfl ▸ h x v) he he_inj hde hnd'
  refine ⟨δ, hδ, δ', hδ', L, hL, κ, hκ, fun u a A hu hfl ha hA x₁ hx₁ hux₁ ↦ ?_⟩
  -- The energy of every solution is at most `A + B`, which is nonnegative.
  have hE (k : ℕ) := hω.nonneg_and_lintegral_floerEnergyDensity_pssPlanePerturbation_le (p := p)
    hH (hHs.of_le (by norm_num)) hB hJt ((hu k).of_le (WithTop.coe_le_coe.2 le_top)) (hfl k)
    (ha k) (hA k)
  obtain ⟨φ, hφ, m, σ, hσ, htop, hb, hheavy, hlight, γ, Zₗ, w, μₗ, hγm, hγ, hw, hstart⟩ :=
    hlev hu hfl (hE 0).1 (fun k ↦ (hE k).2) hx₁ hux₁
  -- Along `φ`, a further subsequence `ψ` converges on the plane off the bubbling points, and the
  -- chain starts at the end orbit of the limit, read on the positive plane.
  obtain ⟨ψ, Z, v, μ, hψ, hconc, hv, hconv, hpt, hdconv, hvfl, hint, hδμ, hμ, hμE, x, hx, hxu,
    hxp⟩ := hlim (u := fun k ↦ u (φ k)) (fun k ↦ hu _) (fun k ↦ hfl _) (fun k ↦ ha _) fun k ↦ hA _
  have hγ0 := tendsto_comp_realChart_positive_of_forall_strictMono p he.continuous
    (u := fun k ↦ u (φ k)) hstart hψ hpt hx hxu hxp
  -- A further subsequence `χ` carries a bubble tree at every bubbling point of `v`.
  obtain ⟨χ, hχ, htree⟩ := exists_strictMono_forall_mem_exists_isBubbleTree_pssPlanePerturbation
    hω p hH (hHs.of_le (by norm_num)) hB (fun α ↦ (hJ α).of_le (by norm_num)) hJt
    (fun z _ ↦ hJ₀ z) he he_inj (u := u ∘ φ ∘ ψ) (fun k ↦ hu _) (fun k ↦ hfl _) (fun k ↦ ha _)
    (fun k ↦ hA _) hint hμ fun z hz ↦ hδ.trans_le (hδμ z hz)
  -- Everything passes to `φ ∘ ψ ∘ χ`, the levels and their trees at the heights `σ i (ψ (χ n))`.
  have hχt := hχ.tendsto_atTop
  have hψχ := hψ.comp hχ
  refine ⟨φ ∘ ψ ∘ χ, hφ.comp hψχ, Z, v, μ, fun z hz ε hε ↦ hχt.eventually (hconc z hz ε hε), hv,
    hconv.comp_tendsto hχt, fun y hy ↦ (hpt y hy).comp hχt, fun α ↦ (hdconv α).comp_tendsto hχt,
    hvfl, hint, hδμ, fun z hz ↦ (hμ z hz).mono fun _ h ↦ h.comp hχt, hμE, htree, m,
    fun i n ↦ σ i (ψ (χ n)), fun i j hij ↦ (hσ i j hij).comp hψχ.tendsto_atTop,
    fun i ↦ (htop i).comp hψχ.tendsto_atTop, fun i n ↦ hb i _, fun i n ↦ hheavy i _,
    hlight.imp fun D hD n s ↦ hD _ s, γ, Zₗ, w, μₗ, hγm, hγ, fun i ↦ ?_, hγ0⟩
  obtain ⟨hZ, hcard, hwC, hper, hwconv, hfloer, hwint, hκμ, hμl, hμlE, hwtree, hbot, hbot',
    htop', htop''⟩ := hw i
  exact ⟨hZ, hcard, hwC, hper, hwconv.comp_tendsto hψχ.tendsto_atTop, hfloer, hwint, hκμ,
    fun z hz ↦ (hμl z hz).mono fun _ h ↦ h.comp hψχ.tendsto_atTop, hμlE,
    fun z hz ↦ (hwtree z hz).imp fun _ ⟨hJz, η, hη, hT⟩ ↦ ⟨hJz, η, hη, hT.comp_strictMono hψχ⟩,
    hbot, hbot', htop', htop''⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
