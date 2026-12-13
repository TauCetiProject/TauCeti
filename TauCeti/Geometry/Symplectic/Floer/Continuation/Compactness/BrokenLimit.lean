/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.Breaking
public import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.Regularity
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.BrokenLimit
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Geometry.Symplectic.Floer.Manifold.Reflection
import TauCeti.Geometry.Symplectic.Floer.Tameness
import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit
import TauCeti.MeasureTheory.Measure.BubblingSet
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Breaking continuation cylinders in a closed manifold converge to chains of levels at both ends

Let `ω` be a nondegenerate two-form on a closed manifold `M`, such as a closed symplectic manifold,
and let `H₀`, `H₁` be Hamiltonians of period one in time. A continuation cylinder from `H₀` to `H₁`
is a map `u : ℝ × ℝ → M` of period one in `t` solving the Floer equation
`∂ₛu + J_z(u) (∂ₜu - X_{H_z}(u)) = 0` for the continuation homotopy
`H_{(s, t)} = H₀(t) + β(s) (H₁(t) - H₀(t))` (`TauCeti.Floer.continuationHomotopy`), with structures
`J_z` equal to `J(0, t)` for `s ≤ 0` and to `J(1, t)` for `s ≥ 1`. Continuation cylinders define
the continuation maps between Floer complexes, and the broken configurations described here are
the limits that compactify their moduli spaces.

Let `uₖ` be continuation cylinders of energy at most `E₀`, running from an orbit `x₀` of `H₀` at
`s → -∞` to an orbit `x₁` of `H₁` at `s → ∞`. This file proves that along a subsequence they
converge to a broken continuation cylinder, up to the sphere bubbles:

* **The positive end.** On `s ≥ 1` the `uₖ` are Floer half-cylinders of `H₁(t) dt` and `J(1, t)`.
  Along a subsequence there are finitely many heights escaping along the end and drifting apart,
  where the energy concentrates, and the translates of the `uₖ` at these heights converge, off
  finitely many bubbling points, to Floer cylinders of `H₁` forming a chain of levels between
  orbits `γ 0, …, γ m = x₁` of `H₁`; the chain starts at the end orbit of any limit of the `uₖ`
  far out along the end (`exists_pos_forall_exists_strictMono_levels_continuationHomotopy`).
* **The negative end.** The point reflection `(s, t) ↦ (-s, -t)` turns the negative end into a
  positive one: the reflected cylinders `w ↦ uₖ(-w)` are, on `s ≥ 0`, Floer half-cylinders of the
  reflected Hamiltonian `-H₀(-t)` and the structures `J(0, -t)`
  (`TauCeti.Geometry.Symplectic.Floer.Manifold.Reflection`). Read in these coordinates, the
  negative end breaks into a chain of levels of `-H₀(-t)` ending at the reversed orbit
  `t ↦ x₀(-t)` (`exists_pos_forall_exists_strictMono_levels_neg_continuationHomotopy`). Reflected
  back, each level `v` gives the Floer cylinder `w ↦ v(-w)` of `H₀` and `J(0, t)`, and the chain
  runs, in the original coordinates, from `x₀` up to the limit.
* **The broken limit.** Along one subsequence the `uₖ` converge off finitely many bubbling points
  to a continuation cylinder `v` of finite energy, which runs from an orbit `y₀` of `H₀` to an orbit
  `y₁` of `H₁`, the chain along the positive end runs from `y₁` to `x₁`, and the chain along the
  negative end runs, in the reflected coordinates, from the reversed orbit `t ↦ y₀(-t)` to
  `t ↦ x₀(-t)`; that is, from `x₀` to `y₀`
  (`exists_pos_forall_exists_strictMono_levels_and_levels_neg_continuationHomotopy`).

The ends are instances of the breaking of Floer half-cylinders into chains of levels,
`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_strictMono_levels_of_floer_Ioi`,
applied through `floer_and_integrableOn_and_setIntegral_le_continuationHomotopy_Ici_one` and
`floer_and_integrableOn_and_setIntegral_le_continuationHomotopy_comp_neg_Ici_zero`. The limit and
its end orbits are those of `TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.Regularity`
and `TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.LimitOrbit`. The end orbits of the
limit and the starts of the chains agree because the limit is approximated far out along each end,
away from its finitely many bubbling points.

As in `TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.Breaking`, the orbits along the
negative end are assumed nondegenerate in the reflected form: every one-periodic orbit of
`-H₀(-t)` is nondegenerate. Only the end Hamiltonians and the end structures need to be regular;
nothing is assumed of `J` between the ends beyond tameness and smoothness. Sphere bubbles are
allowed at the bubbling points, and their trees are not treated here. All results are in the
namespace `TauCeti.SmoothTwoForm.IsNondegenerate`.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611, on the compactness of spaces of connecting trajectories up to breaking and bubbling.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lectures 2 and 3, on continuation cylinders and compactness up to breaking.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ω : SmoothTwoForm I M} {e : M → F}
  {H₀ H₁ : ℝ → M → ℝ} {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- **Breaking continuation cylinders in a closed manifold converge to a chain of levels along
their positive end.** Let `ω` be a nondegenerate two-form on a compact boundaryless manifold `M`,
let `H₀` and `H₁` be Hamiltonians, `H₁` of period one in time and `C⁴`, all of whose one-periodic
orbits are nondegenerate, and let `J(z, x)` be almost complex structures on the tangent spaces of
`M`, tamed by `ω` and equal to `J(1, t)` for `s ≥ 1`, where the end structures `J(1, t)` are of
period one in `t` and `C³` in the charts of `M`. Let `e : M → F` be a `C¹` injective map with
injective differential into a finite-dimensional normed space, such as a Whitney embedding. There
are `δ > 0`, `ℓ > 0` and `κ > 0` with the following property.

Let `uₖ` be smooth continuation cylinders from `H₀` to `H₁`, of period one in `t`, with integrable
energy density over the strip `ℝ × [0, 1)` and energy at most `E₀` there, converging at `t = 0` to
a one-periodic orbit `x₁` of `H₁` as `s → ∞`, measured through `e`. Then along a subsequence `φ`
there are heights `σ i n`, `i < m`, all above `1`, escaping along the end and drifting apart, such
that every window `(σ i n, σ i n + ℓ)` carries energy at least `δ` for `H₁(t) dt`, and every window
`(s, s + ℓ)` far from the base `s = 1` and from all heights carries energy less than `δ`. There are
one-periodic orbits `γ 0, …, γ m = x₁` of `H₁`, finite sets `Z i` of the strip with
`#(Z i) * κ ≤ E₀`, and levels `v i`, Floer cylinders of `H₁(t) dt` and `J(1, t)` off the
translates of `Z i`, of energy at most `E₀`, to which the translates `z ↦ u_(φ n)(z + (σ i n, 0))`
converge off the translates of `Z i`, locally uniformly after `e`, and which run from `γ i` to
`γ (i + 1)`. The chain starts at the end orbit of the limit: along every further subsequence `χ`,
if the `u_(φ (χ n))` converge at `t = 0`, far out along the end, to a map `g` whose loops at `t = 0`
converge to a one-periodic orbit `x` of `H₁` as `s → ∞`, then `γ 0 = x`. -/
theorem exists_pos_forall_exists_strictMono_levels_continuationHomotopy (hω : ω.IsNondegenerate)
    (hH₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry H₁)) (hH₁per : Periodic H₁ 1)
    (hJ₁s : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J (1, z.2))
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
    (hJ₁per : Periodic (fun t ↦ J (1, t)) 1) (hJ₁ : ∀ s t, 1 ≤ s → J (s, t) = J (1, t))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 0 1)
        (x 0)) :
    ∃ δ > 0, ∃ ℓ > 0, ∃ κ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄,
      (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k s t, u k (s, t + 1) = u k (s, t)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u k) z).toLinearMap) →
      (∀ k, IntegrableOn
        (ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u k))
        (univ ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in univ ×ˢ Ico 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u k) z ≤ E₀) →
      ∀ ⦃x₁ : ℝ → M⦄, x₁ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 1 →
      (∀ k, Tendsto (fun s ↦ e (u k (s, 0))) atTop (𝓝 (e (x₁ 0)))) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
        (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
        (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, 1 < σ i n) ∧
        (∀ i n, ENNReal.ofReal δ ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ) ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H₁ w.2) (u (φ n)) z)) ∧
        (∃ D : ℝ, ∀ n s, 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
          ∫⁻ z in Ioo s (s + ℓ) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H₁ w.2) (u (φ n)) z) <
              ENNReal.ofReal δ) ∧
        ∃ (γ : Fin (m + 1) → ℝ → M) (Z : Fin m → Finset (ℝ × ℝ)) (v : Fin m → ℝ × ℝ → M),
          γ (Fin.last m) = x₁ ∧
          (∀ j, γ j ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 1) ∧
          (∀ i, (Z i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Z i).card * κ ≤ E₀ ∧
            ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (v i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ s t, v i (s, t + 1) = v i (s, t)) ∧
            TendstoLocallyUniformlyOn (fun n ↦ e ∘ fun z ↦ u (φ n) (z + (σ i n, 0))) (e ∘ v i)
              atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i},
              IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (1, y.2) (v i y))
                (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H₁ w.2) (v i) y).toLinearMap) ∧
            IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H₁ w.2) (v i))
              (univ ×ˢ Ico 0 1) ∧
            ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H₁ w.2) (v i) y ≤
              E₀ ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.castSucc) atBot ∧
            (∀ t, Tendsto (fun s ↦ v i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.succ) atTop ∧
            ∀ t, Tendsto (fun s ↦ v i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
          ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃g : ℝ × ℝ → M⦄,
            (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u (φ (χ n)) (s, 0))) atTop (𝓝 (e (g (s, 0))))) →
            ∀ ⦃x : ℝ → M⦄, x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 1 →
            Tendsto (fun s ↦ e (g (s, 0))) atTop (𝓝 (e (x 0))) → γ 0 = x := by
  obtain ⟨δ, hδ, ℓ, hℓ, κ, hκ, h⟩ :=
    hω.exists_pos_forall_exists_strictMono_levels_of_floer_Ioi hH₁ hH₁per
      (J := fun t ↦ J (1, t)) (fun α ↦ contDiffOn_almostComplexInChartAt_comp
        (J := fun z : ℝ × ℝ ↦ J (1, z.2)) (f := fun t ↦ ((0 : ℝ), t)) (hJ₁s α)
        (contDiff_const.prodMk contDiff_id) fun _ hp ↦ ⟨mem_univ _, hp.2⟩)
      hJ₁per he he_inj hde (fun t x ↦ hJt _ x) hnd
  refine ⟨δ, hδ, ℓ, hℓ, κ, hκ, fun u E₀ hu hper hfl hint hE x₁ hx₁ hux₁ ↦ ?_⟩
  -- On `s ≥ 1` the cylinders are Floer half-cylinders of `H₁` and `J(1, t)`.
  have hend (k : ℕ) :=
    floer_and_integrableOn_and_setIntegral_le_continuationHomotopy_Ici_one hω hJt hJ₁ (hfl k)
      (hint k) (hE k)
  exact h zero_lt_one (fun k ↦ (hu k).contMDiffOn) hper (fun k ↦ (hend k).1)
    (fun k ↦ (hend k).2.1) (fun k ↦ (hend k).2.2) hx₁ hux₁

/-- **Breaking continuation cylinders in a closed manifold converge to a chain of levels along
their negative end.** Let `ω` be a nondegenerate two-form on a compact boundaryless manifold `M`,
let `H₀` and `H₁` be Hamiltonians of period one in time, `H₀` of class `C⁴`, and let `J(z, x)` be
almost complex structures on the tangent spaces of `M`, tamed by `ω` and equal to `J(0, t)` for
`s ≤ 0`, where the end structures `J(0, t)` are of period one in `t` and `C³` in the charts of `M`.
Let every one-periodic orbit of the reflected Hamiltonian `-H₀(-t)` be nondegenerate. Let
`e : M → F` be a `C¹` injective map with injective differential into a finite-dimensional normed
space, such as a Whitney embedding. There are `δ > 0`, `ℓ > 0` and `κ > 0` with the following
property.

Let `uₖ` be smooth continuation cylinders from `H₀` to `H₁`, of period one in `t`, with integrable
energy density over the strip `ℝ × [0, 1)` and energy at most `E₀` there, converging at `t = 0` to
a one-periodic orbit `x₀` of `H₀` as `s → -∞`, measured through `e`. Read the negative end in the
reflected coordinates `w ↦ -w`, in which it is a positive end. Then the conclusions of
`exists_pos_forall_exists_strictMono_levels_continuationHomotopy` hold for the reflected
cylinders `w ↦ uₖ(-w)`, with base `s = 0`, for the reflected Hamiltonian `-H₀(-t)` and the
structures `J(0, -t)`, and with the chain ending at the reversed orbit `t ↦ x₀(-t)`. Each level
`v i` reflects back to the Floer cylinder `w ↦ v i (-w)` of `H₀` and `J(0, t)`, running from the
reversed orbit of `γ (i + 1)` to that of `γ i`. -/
theorem exists_pos_forall_exists_strictMono_levels_neg_continuationHomotopy
    (hω : ω.IsNondegenerate) (hH₀ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry H₀))
    (hH₀per : Periodic H₀ 1) (hH₁per : Periodic H₁ 1)
    (hJ₀s : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J (0, z.2))
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
    (hJ₀per : Periodic (fun t ↦ J (0, t)) 1) (hJ₀ : ∀ s t, s ≤ 0 → J (s, t) = J (0, t))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H₀ (-t) y)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H₀ (-t) y)) 0 1) (x 0)) :
    ∃ δ > 0, ∃ ℓ > 0, ∃ κ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄,
      (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k s t, u k (s, t + 1) = u k (s, t)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u k) z).toLinearMap) →
      (∀ k, IntegrableOn
        (ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u k))
        (univ ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in univ ×ˢ Ico 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u k) z ≤ E₀) →
      ∀ ⦃x₀ : ℝ → M⦄, x₀ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₀ t)) 1 →
      (∀ k, Tendsto (fun s ↦ e (u k (s, 0))) atBot (𝓝 (e (x₀ 0)))) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
        (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
        (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, 0 < σ i n) ∧
        (∀ i n, ENNReal.ofReal δ ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ) ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H₀ (-w.2) x)
            (fun w ↦ u (φ n) (-w)) z)) ∧
        (∃ D : ℝ, ∀ n s, D ≤ s → (∀ i, D < |s - σ i n|) →
          ∫⁻ z in Ioo s (s + ℓ) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H₀ (-w.2) x)
              (fun w ↦ u (φ n) (-w)) z) < ENNReal.ofReal δ) ∧
        ∃ (γ : Fin (m + 1) → ℝ → M) (Z : Fin m → Finset (ℝ × ℝ)) (v : Fin m → ℝ × ℝ → M),
          γ (Fin.last m) = (fun t ↦ x₀ (-t)) ∧
          (∀ j, γ j ∈ periodicSolutions
            (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H₀ (-t) y)) 1) ∧
          (∀ i, (Z i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Z i).card * κ ≤ E₀ ∧
            ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (v i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ s t, v i (s, t + 1) = v i (s, t)) ∧
            TendstoLocallyUniformlyOn (fun n ↦ e ∘ fun z ↦ u (φ n) (-(z + (σ i n, 0))))
              (e ∘ v i) atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i},
              IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (0, -y.2) (v i y))
                (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ -H₀ (-w.2) x) (v i)
                  y).toLinearMap) ∧
            IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H₀ (-w.2) x) (v i))
              (univ ×ˢ Ico 0 1) ∧
            ∫ y in univ ×ˢ Ico 0 1,
              ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H₀ (-w.2) x) (v i) y ≤ E₀ ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.castSucc) atBot ∧
            (∀ t, Tendsto (fun s ↦ v i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.succ) atTop ∧
            ∀ t, Tendsto (fun s ↦ v i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
          ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃g : ℝ × ℝ → M⦄,
            (∀ᶠ s in atTop,
              Tendsto (fun n ↦ e (u (φ (χ n)) (-(s, 0)))) atTop (𝓝 (e (g (s, 0))))) →
            ∀ ⦃x : ℝ → M⦄,
            x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H₀ (-t) y)) 1 →
            Tendsto (fun s ↦ e (g (s, 0))) atTop (𝓝 (e (x 0))) → γ 0 = x := by
  obtain ⟨δ, hδ, ℓ, hℓ, κ, hκ, h⟩ :=
    hω.exists_pos_forall_exists_strictMono_levels_of_floer_Ioi
      (H := fun t x ↦ -H₀ (-t) x) (J := fun t ↦ J (0, -t))
      (hH₀.comp ((contDiff_neg.contMDiff (n := 4)).prodMap contMDiff_id)).neg
      (hH₀per.comp_neg.comp Neg.neg) (fun α ↦ contDiffOn_almostComplexInChartAt_comp
        (J := fun z : ℝ × ℝ ↦ J (0, z.2)) (f := fun t ↦ ((0 : ℝ), -t)) (hJ₀s α)
        (contDiff_const.prodMk contDiff_neg) fun _ hp ↦ ⟨mem_univ _, hp.2⟩)
      hJ₀per.comp_neg he he_inj hde (fun t x ↦ hJt _ x) hnd
  refine ⟨δ, hδ, ℓ, hℓ, κ, hκ, fun u E₀ hu hper hfl hint hE x₀ hx₀ hux₀ ↦ ?_⟩
  -- The reflected cylinders are Floer half-cylinders of `-H₀(-t)` and `J(0, -t)` on `s ≥ 0`.
  have hend (k : ℕ) :=
    floer_and_integrableOn_and_setIntegral_le_continuationHomotopy_comp_neg_Ici_zero hω hH₀per
      hH₁per hJt hJ₀ (hper k) (hfl k) (hint k) (hE k)
  -- The reversed orbit `t ↦ x₀(-t)` is an orbit of `-H₀(-t)`, the limit of the reflected loops.
  have hx₀' : (fun t ↦ x₀ (-t)) ∈
      periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H₀ (-t) y)) 1 :=
    (comp_neg_mem_periodicSolutions_hamiltonianVectorField_iff ω H₀).1 (by simpa only [neg_neg])
  have hux₀' (k : ℕ) :
      Tendsto (fun s ↦ e (u k (-(s, 0)))) atTop (𝓝 (e ((fun t ↦ x₀ (-t)) 0))) := by
    simpa only [Prod.neg_mk, neg_zero, comp_def] using (hux₀ k).comp tendsto_neg_atTop_atBot
  obtain ⟨φ, hφ, m, σ, hσ, htop, hb, hheavy, ⟨D, hlight⟩, hlev⟩ :=
    h (u := fun k w ↦ u k (-w)) neg_one_lt_zero
      (fun k ↦ ((hu k).comp contDiff_neg.contMDiff).contMDiffOn) (fun k ↦ (hend k).2.2.2)
      (fun k ↦ (hend k).1) (fun k ↦ (hend k).2.1) (fun k ↦ (hend k).2.2.1) hx₀' hux₀'
  exact ⟨φ, hφ, m, σ, hσ, htop, hb, hheavy,
    ⟨D, fun n s hs ↦ hlight n s (by rwa [zero_add])⟩, hlev⟩

/-- **The limit of continuation cylinders converges to an orbit at its negative end, under the
reflected nondegeneracy hypothesis.** The negative-end half of
`exists_mem_periodicSolutions_tendstoUniformly_of_floer_off_translates_continuationHomotopy`,
with the nondegeneracy of the one-periodic orbits of `H₀` replaced by that of the reflected
Hamiltonian `-H₀(-t)`: the reflected limit `w ↦ v(-w)` is, on `s ≥ 0`, a Floer half-cylinder of
`-H₀(-t)` and `J(0, -t)` off the reflected bubbling points, so its loops converge to an orbit of
`-H₀(-t)` as `s → ∞`, and the loops of `v` to the reversed orbit as `s → -∞`. -/
private theorem exists_mem_periodicSolutions_tendstoUniformly_atBot_of_floer_off_translates_neg
    (hω : ω.IsNondegenerate) (hH₀ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry H₀))
    (hH₀per : Periodic H₀ 1) (hH₁per : Periodic H₁ 1)
    (hJ₀s : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J (0, z.2))
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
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
  -- The reflected end structures are uniformly tame, by periodicity in `t`.
  have hJ' (α : M) : ContDiffOn ℝ 3
      (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ (fun t ↦ J (0, -t)) z.2)
      (univ ×ˢ (extChartAt I α).target) :=
    contDiffOn_almostComplexInChartAt_comp (J := fun z : ℝ × ℝ ↦ J (0, z.2))
      (f := fun z : ℝ × ℝ ↦ ((0 : ℝ), -z.2)) (hJ₀s α)
      (contDiff_const.prodMk contDiff_snd.neg) fun _ hp ↦ ⟨mem_univ _, hp.2⟩
  obtain ⟨c, hc, hJc⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_of_periodic one_pos
    (J := fun t ↦ J (0, -t)) hJ₀per.comp_neg isCompact_univ
    (fun α _ ↦ (contDiffOn_almostComplexInChartAt_comp (J := fun z : ℝ × ℝ ↦ J (0, z.2))
      (f := fun t ↦ ((0 : ℝ), -t)) (S := univ ×ˢ (extChartAt I α).target) (hJ₀s α)
      (contDiff_const.prodMk contDiff_neg) fun _ hp ↦ ⟨mem_univ _, hp.2⟩).continuousOn.mono
        (prod_mono (subset_univ _) subset_rfl))
    (fun t _ x _ ↦ hJt _ x) he
  -- The reflected limit, off the reflected bubbling points.
  have hs : ∀ (w : ℝ × ℝ) (x : M), (fun _ _ ↦ (0 : ℝ)) w x = -(fun _ _ ↦ (0 : ℝ)) (-w) x :=
    fun _ _ ↦ neg_zero.symm
  have ht : ∀ (w : ℝ × ℝ) (x : M), (fun w x ↦ -continuationHomotopy H₀ H₁ (-w) x) w x =
      -continuationHomotopy H₀ H₁ (-w) x := fun _ _ ↦ rfl
  obtain ⟨x, hx, hconv, hpt⟩ :=
    hω.exists_mem_periodicSolutions_tendstoUniformly_atTop_of_floer_off_translates_of_ends
      (H := fun t y ↦ -H₀ (-t) y) (J := fun t ↦ J (0, -t))
      (hH₀.comp ((contDiff_neg.contMDiff (n := 4)).prodMap contMDiff_id)).neg
      (hH₀per.comp_neg.comp Neg.neg) hJ' he he_inj hde hc (fun t y w ↦ hJc t y (mem_univ y) w)
      hnd (Ks := fun _ _ ↦ 0) (Kt := fun w y ↦ -continuationHomotopy H₀ H₁ (-w) y)
      (Jz := fun w ↦ J (-w)) (b := 0) (fun _ _ ↦ rfl)
      (fun z hz ↦ funext fun y ↦ by
        rw [continuationHomotopy_of_nonpos (by simpa using hz), Prod.snd_neg])
      (fun z hz ↦ by
        have hJz := hJ₀ (-z).1 (-z).2 (by rw [Prod.fst_neg]; linarith)
        rwa [Prod.mk.eta, Prod.snd_neg] at hJz)
      (Z := Z.image fun z ↦ (-z.1, Int.fract (-z.2))) (v := fun w ↦ v (-w))
      (hv.comp contDiff_neg.contMDiff.contMDiffOn fun _ hy ↦ neg_mem_setOf_fract_snd_notMem hy)
      (fun s t ↦ by rw [Prod.neg_mk, Prod.neg_mk, ← hvper (-s) (-(t + 1)), neg_add,
        neg_add_cancel_right])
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

/-- **The limit of continuation cylinders and its end orbits.** Under the hypotheses of
`exists_pos_forall_exists_strictMono_levels_and_levels_neg_continuationHomotopy`, along a
subsequence the cylinders converge off the translates of finitely many bubbling points to a
continuation cylinder of energy at most `E₀`, whose loops converge to an orbit of `H₀` as `s → -∞`
and to an orbit of `H₁` as `s → ∞`. -/
private theorem exists_pos_forall_exists_strictMono_and_mem_periodicSolutions_continuationHomotopy
    (hω : ω.IsNondegenerate) (hH₀ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry H₀))
    (hH₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry H₁)) (hH₀per : Periodic H₀ 1)
    (hH₁per : Periodic H₁ 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J) (univ ×ˢ (extChartAt I α).target))
    (hJ₀s : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J (0, z.2))
      (univ ×ˢ (extChartAt I α).target))
    (hJ₁s : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J (1, z.2))
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
    (hJper : ∀ s t, J (s, t + 1) = J (s, t)) (hJ₀ : ∀ s t, s ≤ 0 → J (s, t) = J (0, t))
    (hJ₁ : ∀ s t, 1 ≤ s → J (s, t) = J (1, t)) (he : ContMDiff I 𝓘(ℝ, F) 1 e)
    (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd₀ : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H₀ (-t) y)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H₀ (-t) y)) 0 1) (x 0))
    (hnd₁ : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 0 1)
        (x 0)) :
    ∃ κ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄,
      (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k s t, u k (s, t + 1) = u k (s, t)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u k) z).toLinearMap) →
      (∀ k, IntegrableOn
        (ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u k))
        (univ ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in univ ×ˢ Ico 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u k) z ≤ E₀) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (y₀ y₁ : ℝ → M),
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * κ ≤ E₀ ∧
          ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
          (∀ s t, v (s, t + 1) = v (s, t)) ∧
          TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
            {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
          (∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
            Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
          (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
            IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
              (ω.perturbedMFDeriv (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) v y).toLinearMap) ∧
          IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) v)
            (univ ×ˢ Ico 0 1) ∧
          ∫ y in univ ×ˢ Ico 0 1,
            ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) v y ≤ E₀ ∧
          y₀ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₀ t)) 1 ∧
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ y₀) atBot ∧
          (∀ t, Tendsto (fun s ↦ v (s, t)) atBot (𝓝 (y₀ t))) ∧
          y₁ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 1 ∧
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ y₁) atTop ∧
          ∀ t, Tendsto (fun s ↦ v (s, t)) atTop (𝓝 (y₁ t)) := by
  obtain ⟨κ, hκ, hreg⟩ :=
    hω.exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_continuationHomotopy
      (hH₀.of_le (by norm_num)) (hH₁.of_le (by norm_num)) hH₀per hH₁per hJ hJt hJper hJ₀ hJ₁ he
      he_inj
  -- The end structures `J(1, t)` are uniformly tame, by periodicity in `t`.
  obtain ⟨c₁, hc₁, hJc₁⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_of_periodic one_pos
    (J := fun t ↦ J (1, t)) (hJper 1) isCompact_univ
    (fun α _ ↦ (contDiffOn_almostComplexInChartAt_comp (J := fun z : ℝ × ℝ ↦ J (1, z.2))
      (f := fun t ↦ ((0 : ℝ), t)) (S := univ ×ˢ (extChartAt I α).target) (hJ₁s α)
      (contDiff_const.prodMk contDiff_id) fun _ hp ↦ ⟨mem_univ _, hp.2⟩).continuousOn.mono
        (prod_mono (subset_univ _) subset_rfl))
    (fun t _ x _ ↦ hJt _ x) he
  refine ⟨κ, hκ, fun u E₀ hu hper hfl hint hE ↦ ?_⟩
  obtain ⟨φ, Z, v, μ, hφ, hZ, hcard, -, -, hv, hvper, hconv, hpt, -, hvfl, hvint, hμ, -, hsum⟩ :=
    hreg hu hper hfl hint hE
  obtain ⟨y₀, hy₀, hconv₀, hpt₀⟩ :=
    exists_mem_periodicSolutions_tendstoUniformly_atBot_of_floer_off_translates_neg hω hH₀
      hH₀per hH₁per hJ₀s hJt (hJper 0) hJ₀ he he_inj hde hnd₀ hv hvper hvfl hvint
  obtain ⟨y₁, hy₁, hconv₁, hpt₁⟩ :=
    hω.exists_mem_periodicSolutions_tendstoUniformly_atTop_of_floer_off_translates_of_ends
      (J := fun t ↦ J (1, t)) hH₁ hH₁per hJ₁s he he_inj hde hc₁
      (fun t y w ↦ hJc₁ t y (mem_univ y) w) hnd₁ (b := 1) (fun _ _ ↦ rfl)
      (fun z hz ↦ funext (continuationHomotopy_of_one_le hz)) (fun z hz ↦ hJ₁ z.1 z.2 hz) hv hvper
      hvfl hvint
  -- The masses of the bubbling points are positive, so the limit has energy at most `E₀`.
  exact ⟨φ, hφ, Z, v, y₀, y₁, hZ, hcard, hv, hvper, hconv, hpt, hvfl, hvint,
    (le_add_of_nonneg_right (Finset.sum_nonneg fun z hz ↦ hκ.le.trans (hμ z hz))).trans hsum,
    hy₀, hconv₀, hpt₀, hy₁, hconv₁, hpt₁⟩

/-- **Breaking continuation cylinders in a closed manifold converge to a broken continuation
cylinder.** Let `ω` be a nondegenerate two-form on a compact boundaryless manifold `M`, let `H₀`
and `H₁` be `C⁴` Hamiltonians of period one in time, and let `J(z, x)` be almost complex structures
on the tangent spaces of `M`, tamed by `ω`, `C²` in the charts of `M`, of period one in `t`, and
equal to `J(0, t)` for `s ≤ 0` and to `J(1, t)` for `s ≥ 1`, with end structures `C³` in the
charts. Let every one-periodic orbit of `H₁` and of the reflected Hamiltonian `-H₀(-t)` be
nondegenerate, and let `e : M → F` be a `C¹` injective map with injective differential into a
finite-dimensional normed space, such as a Whitney embedding. There is a quantum `κ > 0` with the
following property.

Let `uₖ` be smooth continuation cylinders from `H₀` to `H₁`, of period one in `t`, with integrable
energy density over the strip `ℝ × [0, 1)` and energy at most `E₀` there, converging at `t = 0` to
a one-periodic orbit `x₀` of `H₀` as `s → -∞` and to a one-periodic orbit `x₁` of `H₁` as `s → ∞`,
measured through `e`. Then along a subsequence `φ`:

* **the limit:** the `u_(φ n)` converge, off the translates `Z + (0, n)` of a finite set `Z` of the
  strip with `#Z * κ ≤ E₀`, pointwise and locally uniformly after `e`, to a map `v` of period one in
  `t`, `C¹` off these translates and solving the continuation equation there, of energy at most
  `E₀`, whose loops converge to a one-periodic orbit `y₀` of `H₀` as `s → -∞` and to a one-periodic
  orbit `y₁` of `H₁` as `s → ∞`;
* **the positive end:** there are heights `σ i n > 1`, `i < m`, escaping along the end and drifting
  apart, and one-periodic orbits `y₁ = γ 0, …, γ m = x₁` of `H₁`, such that the translates
  `z ↦ u_(φ n)(z + (σ i n, 0))` converge off the translates of finite sets `Z i`, with
  `#(Z i) * κ ≤ E₀`, to Floer cylinders `v i` of `H₁(t) dt` and `J(1, t)` of energy at most `E₀`,
  each running from `γ i` to `γ (i + 1)`;
* **the negative end,** read in the reflected coordinates `w ↦ -w`: there are heights `σ' i n > 0`,
  `i < m'`, escaping and drifting apart, and one-periodic orbits
  `(t ↦ y₀(-t)) = γ' 0, …, γ' m' = (t ↦ x₀(-t))` of `-H₀(-t)`, such that the reflected translates
  `z ↦ u_(φ n)(-(z + (σ' i n, 0)))` converge off the translates of finite sets `Z' i`, with
  `#(Z' i) * κ ≤ E₀`, to Floer cylinders `v' i` of `-H₀(-t) dt` and `J(0, -t)` of energy at most
  `E₀`, each running from `γ' i` to `γ' (i + 1)`. Reflected back, `w ↦ v' i (-w)` is a Floer
  cylinder of `H₀` and `J(0, t)`, and these levels run from `x₀` to `y₀`.

So the limit configuration is a chain of Floer cylinders of `H₀` from `x₀` to `y₀`, the
continuation cylinder `v` from `y₀` to `y₁`, and a chain of Floer cylinders of `H₁` from `y₁` to
`x₁`, up to the sphere bubbles at the bubbling points. -/
theorem exists_pos_forall_exists_strictMono_levels_and_levels_neg_continuationHomotopy
    (hω : ω.IsNondegenerate) (hH₀ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry H₀))
    (hH₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry H₁)) (hH₀per : Periodic H₀ 1)
    (hH₁per : Periodic H₁ 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J) (univ ×ˢ (extChartAt I α).target))
    (hJ₀s : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J (0, z.2))
      (univ ×ˢ (extChartAt I α).target))
    (hJ₁s : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J (1, z.2))
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
    (hJper : ∀ s t, J (s, t + 1) = J (s, t)) (hJ₀ : ∀ s t, s ≤ 0 → J (s, t) = J (0, t))
    (hJ₁ : ∀ s t, 1 ≤ s → J (s, t) = J (1, t)) (he : ContMDiff I 𝓘(ℝ, F) 1 e)
    (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd₀ : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H₀ (-t) y)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H₀ (-t) y)) 0 1) (x 0))
    (hnd₁ : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 0 1)
        (x 0)) :
    ∃ κ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄,
      (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k s t, u k (s, t + 1) = u k (s, t)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u k) z).toLinearMap) →
      (∀ k, IntegrableOn
        (ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u k))
        (univ ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in univ ×ˢ Ico 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u k) z ≤ E₀) →
      ∀ ⦃x₀ : ℝ → M⦄, x₀ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₀ t)) 1 →
      (∀ k, Tendsto (fun s ↦ e (u k (s, 0))) atBot (𝓝 (e (x₀ 0)))) →
      ∀ ⦃x₁ : ℝ → M⦄, x₁ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 1 →
      (∀ k, Tendsto (fun s ↦ e (u k (s, 0))) atTop (𝓝 (e (x₁ 0)))) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (y₀ y₁ : ℝ → M),
        -- The limit.
        ((Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * κ ≤ E₀ ∧
          ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
          (∀ s t, v (s, t + 1) = v (s, t)) ∧
          TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
            {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
          (∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
            Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
          (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
            IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
              (ω.perturbedMFDeriv (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) v y).toLinearMap) ∧
          IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) v)
            (univ ×ˢ Ico 0 1) ∧
          ∫ y in univ ×ˢ Ico 0 1,
            ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) v y ≤ E₀ ∧
          y₀ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₀ t)) 1 ∧
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ y₀) atBot ∧
          (∀ t, Tendsto (fun s ↦ v (s, t)) atBot (𝓝 (y₀ t))) ∧
          y₁ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 1 ∧
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ y₁) atTop ∧
          ∀ t, Tendsto (fun s ↦ v (s, t)) atTop (𝓝 (y₁ t))) ∧
        -- The chain of levels of `H₁` along the positive end, from `y₁` to `x₁`.
        (∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
          (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
          (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, 1 < σ i n) ∧
          ∃ (γ : Fin (m + 1) → ℝ → M) (Z : Fin m → Finset (ℝ × ℝ)) (v : Fin m → ℝ × ℝ → M),
            γ 0 = y₁ ∧ γ (Fin.last m) = x₁ ∧
            (∀ j, γ j ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 1) ∧
            ∀ i, (Z i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Z i).card * κ ≤ E₀ ∧
              ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (v i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
              (∀ s t, v i (s, t + 1) = v i (s, t)) ∧
              TendstoLocallyUniformlyOn (fun n ↦ e ∘ fun z ↦ u (φ n) (z + (σ i n, 0)))
                (e ∘ v i) atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
              (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i},
                IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (1, y.2) (v i y))
                  (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H₁ w.2) (v i) y).toLinearMap) ∧
              IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H₁ w.2) (v i))
                (univ ×ˢ Ico 0 1) ∧
              ∫ y in univ ×ˢ Ico 0 1,
                ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H₁ w.2) (v i) y ≤ E₀ ∧
              TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.castSucc) atBot ∧
              (∀ t, Tendsto (fun s ↦ v i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
              TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.succ) atTop ∧
              ∀ t, Tendsto (fun s ↦ v i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
        -- The chain of levels of `-H₀(-t)` along the reflected negative end, from the reversed
        -- orbit of `y₀` to that of `x₀`.
        ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
          (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
          (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, 0 < σ i n) ∧
          ∃ (γ : Fin (m + 1) → ℝ → M) (Z : Fin m → Finset (ℝ × ℝ)) (v : Fin m → ℝ × ℝ → M),
            γ 0 = (fun t ↦ y₀ (-t)) ∧ γ (Fin.last m) = (fun t ↦ x₀ (-t)) ∧
            (∀ j, γ j ∈ periodicSolutions
              (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H₀ (-t) y)) 1) ∧
            ∀ i, (Z i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Z i).card * κ ≤ E₀ ∧
              ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (v i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
              (∀ s t, v i (s, t + 1) = v i (s, t)) ∧
              TendstoLocallyUniformlyOn (fun n ↦ e ∘ fun z ↦ u (φ n) (-(z + (σ i n, 0))))
                (e ∘ v i) atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
              (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i},
                IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (0, -y.2) (v i y))
                  (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ -H₀ (-w.2) x) (v i)
                    y).toLinearMap) ∧
              IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H₀ (-w.2) x) (v i))
                (univ ×ˢ Ico 0 1) ∧
              ∫ y in univ ×ˢ Ico 0 1,
                ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H₀ (-w.2) x) (v i) y ≤ E₀ ∧
              TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.castSucc) atBot ∧
              (∀ t, Tendsto (fun s ↦ v i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
              TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.succ) atTop ∧
              ∀ t, Tendsto (fun s ↦ v i (s, t)) atTop (𝓝 (γ i.succ t)) := by
  -- The limit, and the two ends, each with its own quantum; `κ` is the smallest.
  obtain ⟨κ₀, hκ₀, hlim⟩ :=
    exists_pos_forall_exists_strictMono_and_mem_periodicSolutions_continuationHomotopy hω hH₀
      hH₁ hH₀per hH₁per hJ hJ₀s hJ₁s hJt hJper hJ₀ hJ₁ he he_inj hde hnd₀ hnd₁
  obtain ⟨_, -, _, -, κ₁, hκ₁, hpos⟩ :=
    exists_pos_forall_exists_strictMono_levels_continuationHomotopy (H₀ := H₀) hω hH₁ hH₁per
      hJ₁s hJt (hJper 1) hJ₁ he he_inj hde hnd₁
  obtain ⟨_, -, _, -, κ₂, hκ₂, hneg⟩ :=
    exists_pos_forall_exists_strictMono_levels_neg_continuationHomotopy (H₁ := H₁) hω hH₀ hH₀per
      hH₁per hJ₀s hJt (hJper 0) hJ₀ he he_inj hde hnd₀
  refine ⟨min κ₀ (min κ₁ κ₂), lt_min hκ₀ (lt_min hκ₁ hκ₂),
    fun u E₀ hu hper hfl hint hE x₀ hx₀ hux₀ x₁ hx₁ hux₁ ↦ ?_⟩
  have hκ {N : ℕ} {κ' : ℝ} (hκ' : min κ₀ (min κ₁ κ₂) ≤ κ') (h : N * κ' ≤ E₀) :
      N * min κ₀ (min κ₁ κ₂) ≤ E₀ := (mul_le_mul_of_nonneg_left hκ' (Nat.cast_nonneg N)).trans h
  -- The limit along `φ₁`, the positive end along `φ₂` and the negative end along `φ₃`.
  obtain ⟨φ₁, hφ₁, Z, v, y₀, y₁, hZ, hcard, hv, hvper, hconv, hpt, hvfl, hvint, hvE, hy₀, hconv₀,
    hpt₀, hy₁, hconv₁, hpt₁⟩ := hlim hu hper hfl hint hE
  obtain ⟨φ₂, hφ₂, m₁, σ₁, hσ₁, htop₁, hb₁, -, -, γ₁, Z₁, v₁, hγ₁, hγ₁per, hlev₁, hbase₁⟩ :=
    hpos (u := fun k ↦ u (φ₁ k)) (fun _ ↦ hu _) (fun _ ↦ hper _) (fun _ ↦ hfl _)
      (fun _ ↦ hint _) (fun _ ↦ hE _) hx₁ fun _ ↦ hux₁ _
  obtain ⟨φ₃, hφ₃, m₂, σ₂, hσ₂, htop₂, hb₂, -, -, γ₂, Z₂, v₂, hγ₂, hγ₂per, hlev₂, hbase₂⟩ :=
    hneg (u := fun k ↦ u (φ₁ (φ₂ k))) (fun _ ↦ hu _) (fun _ ↦ hper _) (fun _ ↦ hfl _)
      (fun _ ↦ hint _) (fun _ ↦ hE _) hx₀ fun _ ↦ hux₀ _
  -- The chains start at the end orbits of the limit, which approximates the ends far out.
  have hw (c : ℝ) (hc : c ≠ 0) := (eventually_tendsto_of_forall_fract_snd_notMem
    (w := fun n ↦ u (φ₁ (φ₂ (φ₃ n))))
    (fun z hz ↦ (hpt z hz).comp (hφ₂.comp hφ₃).tendsto_atTop) hc).mono fun _ hs ↦
      (he.continuous.tendsto _).comp hs
  have hγ₁0 : γ₁ 0 = y₁ := hbase₁ hφ₃ (g := v)
    ((hw 1 one_ne_zero).mono fun s hs ↦ by simpa only [one_mul, comp_def] using hs) hy₁
    ((he.continuous.tendsto _).comp (hpt₁ 0))
  have hγ₂0 : γ₂ 0 = fun t ↦ y₀ (-t) := hbase₂ strictMono_id (g := fun w ↦ v (-w))
    ((hw (-1) (by norm_num)).mono fun s hs ↦ by
      simpa only [Prod.neg_mk, neg_zero, neg_one_mul, id, comp_def] using hs)
    ((comp_neg_mem_periodicSolutions_hamiltonianVectorField_iff ω H₀).1 (by simpa using hy₀))
    (by simpa only [Prod.neg_mk, neg_zero, comp_def] using
      (he.continuous.tendsto _).comp ((hpt₀ 0).comp tendsto_neg_atTop_atBot))
  refine ⟨φ₁ ∘ φ₂ ∘ φ₃, hφ₁.comp (hφ₂.comp hφ₃), Z, v, y₀, y₁,
    ⟨hZ, hκ (min_le_left _ _) hcard, hv, hvper, hconv.comp_tendsto (hφ₂.comp hφ₃).tendsto_atTop,
      fun z hz ↦ (hpt z hz).comp (hφ₂.comp hφ₃).tendsto_atTop, hvfl, hvint, hvE, hy₀, hconv₀,
      hpt₀, hy₁, hconv₁, hpt₁⟩,
    ⟨m₁, fun i n ↦ σ₁ i (φ₃ n), fun i j hij ↦ (hσ₁ i j hij).comp hφ₃.tendsto_atTop,
      fun i ↦ (htop₁ i).comp hφ₃.tendsto_atTop, fun i n ↦ hb₁ i (φ₃ n), γ₁, Z₁, v₁, hγ₁0, hγ₁,
      hγ₁per, fun i ↦ ?_⟩,
    m₂, σ₂, hσ₂, htop₂, hb₂, γ₂, Z₂, v₂, hγ₂0, hγ₂, hγ₂per, fun i ↦ ?_⟩
  · obtain ⟨hZi, hcardi, hvi, hvperi, hconvi, hrest⟩ := hlev₁ i
    exact ⟨hZi, hκ ((min_le_right _ _).trans (min_le_left _ _)) hcardi, hvi, hvperi,
      hconvi.comp_tendsto hφ₃.tendsto_atTop, hrest⟩
  · obtain ⟨hZi, hcardi, hrest⟩ := hlev₂ i
    exact ⟨hZi, hκ ((min_le_right _ _).trans (min_le_right _ _)) hcardi, hrest⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
