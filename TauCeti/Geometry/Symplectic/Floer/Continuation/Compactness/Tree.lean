/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.BrokenLimit
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Tree
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.LimitOrbit
import TauCeti.Geometry.Symplectic.Floer.Manifold.Reflection
import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit
import TauCeti.MeasureTheory.Measure.BubblingSet
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Breaking continuation cylinders converge to a broken continuation cylinder with bubble trees

Let `ω` be a nondegenerate two-form on a closed manifold `M`, such as a closed symplectic manifold,
let `H₀`, `H₁` be Hamiltonians of period one in time, and let `uₖ` be continuation cylinders from
`H₀` to `H₁` (`TauCeti.Floer.continuationHomotopy`) of energy at most `E₀`, running from an orbit
`x₀` of `H₀` to an orbit `x₁` of `H₁`, for almost complex structures `J(z, ·)` equal to `J(0, t)`
for `s ≤ 0` and to `J(1, t)` for `s ≥ 1`. Along a subsequence they converge to a broken
continuation cylinder: a chain of Floer cylinders of `H₀` from `x₀` to an orbit `y₀`, a
continuation cylinder `v` from `y₀` to an orbit `y₁` of `H₁`, and a chain of Floer cylinders of
`H₁` from `y₁` to `x₁`, each of them the limit off finitely many bubbling points
(`exists_pos_forall_exists_strictMono_levels_and_levels_neg_continuationHomotopy`, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`).

This file attaches the sphere bubbles. When every frozen structure `J(z, ·)` is a smooth almost
complex structure, as for the moduli spaces defining continuation maps, one subsequence carries
the whole configuration at once: every bubbling point of the continuation cylinder `v` and of every
level of both chains carries a mass `m ≥ κ`, the energy lost there, and a bubble tree of that mass
(`TauCeti.SmoothTwoForm.IsBubbleTree`) for the structure frozen at that point, built from the
cylinders themselves at the bubbling points of `v`, and from the cylinders read at the heights of
the level at the bubbling points of a level. The energy of every component and the masses of its
bubbling points together are at most `E₀`. All names are in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`.

* `exists_pos_forall_exists_strictMono_levels_isBubbleTree_continuationHomotopy`: the chain of
  levels along the positive end, with a bubble tree at every bubbling point of every level.
* `exists_pos_forall_exists_strictMono_levels_isBubbleTree_neg_continuationHomotopy`: the same
  along the negative end, read in the reflected coordinates `w ↦ -w`.
* `exists_pos_forall_exists_strictMono_levels_and_levels_neg_and_isBubbleTree_continuationHomotopy`:
  the broken continuation cylinder with all its bubble trees, along one subsequence.

The chains of levels come from
`exists_pos_forall_exists_strictMono_levels_continuationHomotopy` and its negative counterpart,
whose levels are limits off finite sets with no record of the energy lost there. Each level is
extracted again, with its masses and bubble trees, from the cylinders read at its heights, which
solve the Floer equation of the end data on half-cylinders whose boundaries recede to `s = -∞`
(`exists_pos_forall_exists_strictMono_forall_isBubbleTree_comp_add_cylindrical`, in
`TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Tree`); the new limit runs between the
same orbits, and one extraction serves all the levels. The trees at the bubbling points of `v` are
those of `exists_pos_forall_exists_isBubbleTree_subseq_off_finset_translates_of_ends`, and its end
orbits are those of
`exists_mem_periodicSolutions_tendstoUniformly_of_floer_off_translates_neg_continuationHomotopy`.
The chains start at the end orbits of the limit as in
`TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.BrokenLimit`.

As recorded in `TauCeti.Geometry.Symplectic.Floer.Rescaling.Tree`, a bubble tree does not record
that no energy is lost on the necks between its levels, and the energy carried by the necks
between the continuation cylinder and its levels is not accounted for here either.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611, on the compactness of spaces of connecting trajectories up to breaking and bubbling.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lectures 2 and 3, on continuation cylinders and compactness up to breaking.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 4.6 and the proof of Theorem 5.3.1, on the bubble
  tree at a point where energy concentrates.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {e : M → F}

variable [FiniteDimensional ℝ F] {H₀ H₁ : ℝ → M → ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- **Breaking continuation cylinders converge to a chain of levels along their positive end, with
a bubble tree at every bubbling point of every level.** Let `ω`, `H₀`, `H₁`, `J` and `e` be as in
`exists_pos_forall_exists_strictMono_levels_continuationHomotopy`, and let every frozen end
structure `J(1, t)` be a smooth almost complex structure. There are `δ > 0`, `ℓ > 0` and `κ > 0`
with the following property. Let `uₖ` be smooth continuation cylinders from `H₀` to `H₁`, of
period one in `t`, with energy at most `E₀` over the strip, converging at `t = 0` to a one-periodic
orbit `x₁` of `H₁` as `s → ∞`. Then along a subsequence `φ` there are heights `σ i n > 1` with the
window conditions of that theorem, orbits `γ 0, …, γ m = x₁` of `H₁`, and levels `v i`, Floer
cylinders of `H₁(t) dt` and `J(1, t)` from `γ i` to `γ (i + 1)`, to which the cylinders read at the
heights, `z ↦ u_(φ n)(z + (σ i n, 0))`, converge off the translates of finite sets `Z i` of the
strip. Every `z ∈ Z i` carries a mass `μ i z ≥ κ`, the limit of the energies over small discs about
`z` minus that of `v i`, with `∫_{ℝ × [0, 1)} ρ(v i) + ∑ μ i z ≤ E₀`, and a bubble tree of mass
`μ i z` along the cylinders read at the heights, for the smooth structure `J(1, t)` frozen at
`z = (s, t)`. The chain starts at the end orbit of the limit, as in that theorem. -/
theorem exists_pos_forall_exists_strictMono_levels_isBubbleTree_continuationHomotopy
    (hω : ω.IsNondegenerate) (hH₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry H₁))
    (hH₁per : Periodic H₁ 1)
    (hJ₁s : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J (1, z.2))
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
    (hJ₁per : Periodic (fun t ↦ J (1, t)) 1) (hJ₁ : ∀ s t, 1 ≤ s → J (s, t) = J (1, t))
    (hJ₁sm : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J (1, t) x v = J₀ x v)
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
        ∃ (γ : Fin (m + 1) → ℝ → M) (Z : Fin m → Finset (ℝ × ℝ)) (v : Fin m → ℝ × ℝ → M)
          (μ : Fin m → ℝ × ℝ → ℝ),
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
            (∀ z ∈ Z i, κ ≤ μ i z) ∧
            (∀ z ∈ Z i, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
                ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H₁ w.2)
                  (fun w ↦ u (φ n) (w + (σ i n, 0))) y) atTop
              (𝓝 (μ i z + ∫ y in ball z ε \ {z},
                ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H₁ w.2) (v i) y))) ∧
            (∫ y in univ ×ˢ Ico 0 1,
                ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H₁ w.2) (v i) y) +
              ∑ z ∈ Z i, μ i z ≤ E₀ ∧
            (∀ z ∈ Z i, ∃ J₀ : SmoothAlmostComplexStructure I M,
              (∀ x v, J (1, z.2) x v = J₀ x v) ∧ ∃ η > 0, IsBubbleTree ω (fun _ _ _ ↦ 0)
                (fun _ w ↦ H₁ w.2) J₀ e η (fun n w ↦ u (φ n) (w + (σ i n, 0))) (fun _ ↦ 0)
                (fun _ ↦ 1) z (μ i z)) ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.castSucc) atBot ∧
            (∀ t, Tendsto (fun s ↦ v i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.succ) atTop ∧
            ∀ t, Tendsto (fun s ↦ v i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
          ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃g : ℝ × ℝ → M⦄,
            (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u (φ (χ n)) (s, 0))) atTop (𝓝 (e (g (s, 0))))) →
            ∀ ⦃x : ℝ → M⦄, x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 1 →
            Tendsto (fun s ↦ e (g (s, 0))) atTop (𝓝 (e (x 0))) → γ 0 = x := by
  obtain ⟨δ, hδ, ℓ, hℓ, _, _, hpos⟩ :=
    exists_pos_forall_exists_strictMono_levels_continuationHomotopy (H₀ := H₀) hω hH₁ hH₁per
      hJ₁s hJt hJ₁per hJ₁ he he_inj hde hnd
  obtain ⟨κ, hκ, htree⟩ :=
    exists_pos_forall_exists_strictMono_forall_isBubbleTree_comp_add_cylindrical hω
      (hH₁.of_le (by norm_num)) hH₁per
      (fun α ↦ (contDiffOn_almostComplexInChartAt_of_snd hJ₁s α).of_le (by norm_num)) hJ₁per
      (fun t x ↦ hJt _ x) hJ₁sm he he_inj
  refine ⟨δ, hδ, ℓ, hℓ, κ, hκ, fun u E₀ hu hper hfl hint hE x₁ hx₁ hux₁ ↦ ?_⟩
  obtain ⟨φ, hφ, m, σ, hσ, htop, hb, hheavy, hlight, γ, Z, v, hγm, hγ, hlev, hbase⟩ :=
    hpos hu hper hfl hint hE hx₁ hux₁
  -- On `s ≥ 1` the cylinders are Floer half-cylinders of `H₁` and `J(1, t)`; every level is
  -- extracted again from the cylinders read at its heights, with its bubble trees.
  have hend (k : ℕ) :=
    floer_and_integrableOn_and_setIntegral_le_continuationHomotopy_Ici_one hω hJt hJ₁ (hfl k)
      (hint k) (hE k)
  obtain ⟨ψ, hψ, hlev'⟩ := htree (a := 1) (u := fun k ↦ u (φ k)) (fun _ ↦ hu _)
    (fun _ ↦ hper _) (fun k ↦ (hend (φ k)).1) (fun k ↦ (hend (φ k)).2.1)
    (fun k ↦ (hend (φ k)).2.2) htop (fun i ↦ let ⟨_, _, _, _, hconv, _⟩ := hlev i; hconv)
    fun i ↦ let ⟨_, _, _, _, _, _, _, _, hends⟩ := hlev i; hends
  choose Z' v' μ hZ' using hlev'
  exact ⟨φ ∘ ψ, hφ.comp hψ, m, fun i n ↦ σ i (ψ n),
    fun i j hij ↦ (hσ i j hij).comp hψ.tendsto_atTop, fun i ↦ (htop i).comp hψ.tendsto_atTop,
    fun i n ↦ hb i (ψ n), fun i n ↦ hheavy i (ψ n), hlight.imp fun _ h n ↦ h (ψ n), γ, Z', v', μ,
    hγm, hγ, hZ', fun χ hχ ↦ hbase (hψ.comp hχ)⟩

/-- **Breaking continuation cylinders converge to a chain of levels along their negative end, with
a bubble tree at every bubbling point of every level.** Let `ω`, `H₀`, `H₁`, `J` and `e` be as in
`exists_pos_forall_exists_strictMono_levels_neg_continuationHomotopy`, and let every frozen end
structure `J(0, t)` be a smooth almost complex structure. There are `δ > 0`, `ℓ > 0` and `κ > 0`
with the following property. Let `uₖ` be smooth continuation cylinders from `H₀` to `H₁`, of
period one in `t`, with energy at most `E₀` over the strip, converging at `t = 0` to a one-periodic
orbit `x₀` of `H₀` as `s → -∞`. Read the negative end in the reflected coordinates `w ↦ -w`. Then
the conclusions of that theorem hold, with levels `v i`, Floer cylinders of `-H₀(-t) dt` and
`J(0, -t)` from `γ i` to `γ (i + 1)`, limits of the reflected cylinders read at the heights,
`z ↦ u_(φ n)(-(z + (σ i n, 0)))`, off the translates of finite sets `Z i`. Every `z ∈ Z i` carries a
mass `μ i z ≥ κ`, with `∫_{ℝ × [0, 1)} ρ(v i) + ∑ μ i z ≤ E₀`, and a bubble tree of mass `μ i z`
along the reflected cylinders read at the heights, for the smooth structure `J(0, -t)` frozen at
`z = (s, t)`. -/
theorem exists_pos_forall_exists_strictMono_levels_isBubbleTree_neg_continuationHomotopy
    (hω : ω.IsNondegenerate) (hH₀ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry H₀))
    (hH₀per : Periodic H₀ 1) (hH₁per : Periodic H₁ 1)
    (hJ₀s : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J (0, z.2))
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
    (hJ₀per : Periodic (fun t ↦ J (0, t)) 1) (hJ₀ : ∀ s t, s ≤ 0 → J (s, t) = J (0, t))
    (hJ₀sm : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J (0, t) x v = J₀ x v)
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
        ∃ (γ : Fin (m + 1) → ℝ → M) (Z : Fin m → Finset (ℝ × ℝ)) (v : Fin m → ℝ × ℝ → M)
          (μ : Fin m → ℝ × ℝ → ℝ),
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
            (∀ z ∈ Z i, κ ≤ μ i z) ∧
            (∀ z ∈ Z i, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
                ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H₀ (-w.2) x)
                  (fun w ↦ u (φ n) (-(w + (σ i n, 0)))) y) atTop
              (𝓝 (μ i z + ∫ y in ball z ε \ {z},
                ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H₀ (-w.2) x) (v i) y))) ∧
            (∫ y in univ ×ˢ Ico 0 1,
                ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H₀ (-w.2) x) (v i) y) +
              ∑ z ∈ Z i, μ i z ≤ E₀ ∧
            (∀ z ∈ Z i, ∃ J₀ : SmoothAlmostComplexStructure I M,
              (∀ x v, J (0, -z.2) x v = J₀ x v) ∧ ∃ η > 0, IsBubbleTree ω (fun _ _ _ ↦ 0)
                (fun _ w x ↦ -H₀ (-w.2) x) J₀ e η (fun n w ↦ u (φ n) (-(w + (σ i n, 0))))
                (fun _ ↦ 0) (fun _ ↦ 1) z (μ i z)) ∧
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
  obtain ⟨δ, hδ, ℓ, hℓ, _, _, hneg⟩ :=
    exists_pos_forall_exists_strictMono_levels_neg_continuationHomotopy (H₁ := H₁) hω hH₀ hH₀per
      hH₁per hJ₀s hJt hJ₀per hJ₀ he he_inj hde hnd
  obtain ⟨hH₀', hH₀per', hJ₀s'⟩ :=
    contMDiff_and_periodic_and_contDiffOn_almostComplexInChartAt_neg hH₀ hH₀per hJ₀s
  obtain ⟨κ, hκ, htree⟩ :=
    exists_pos_forall_exists_strictMono_forall_isBubbleTree_comp_add_cylindrical hω
      (hH₀'.of_le (by norm_num)) hH₀per' (fun α ↦ (hJ₀s' α).of_le (by norm_num)) hJ₀per.comp_neg
      (fun t x ↦ hJt _ x) (fun t ↦ hJ₀sm (-t)) he he_inj
  refine ⟨δ, hδ, ℓ, hℓ, κ, hκ, fun u E₀ hu hper hfl hint hE x₀ hx₀ hux₀ ↦ ?_⟩
  obtain ⟨φ, hφ, m, σ, hσ, htop, hb, hheavy, hlight, γ, Z, v, hγm, hγ, hlev, hbase⟩ :=
    hneg hu hper hfl hint hE hx₀ hux₀
  -- The reflected cylinders are Floer half-cylinders of `-H₀(-t)` and `J(0, -t)` on `s ≥ 0`;
  -- every level is extracted again from them, read at its heights, with its bubble trees.
  have hend (k : ℕ) :=
    floer_and_integrableOn_and_setIntegral_le_continuationHomotopy_comp_neg_Ici_zero hω hH₀per
      hH₁per hJt hJ₀ (hper k) (hfl k) (hint k) (hE k)
  obtain ⟨ψ, hψ, hlev'⟩ := htree (a := 0) (u := fun k w ↦ u (φ k) (-w))
    (fun _ ↦ (hu _).comp contDiff_neg.contMDiff) (fun k ↦ (hend (φ k)).2.2.2)
    (fun k ↦ (hend (φ k)).1) (fun k ↦ (hend (φ k)).2.1) (fun k ↦ (hend (φ k)).2.2.1) htop
    (fun i ↦ let ⟨_, _, _, _, hconv, _⟩ := hlev i; hconv)
    fun i ↦ let ⟨_, _, _, _, _, _, _, _, hends⟩ := hlev i; hends
  choose Z' v' μ hZ' using hlev'
  exact ⟨φ ∘ ψ, hφ.comp hψ, m, fun i n ↦ σ i (ψ n),
    fun i j hij ↦ (hσ i j hij).comp hψ.tendsto_atTop, fun i ↦ (htop i).comp hψ.tendsto_atTop,
    fun i n ↦ hb i (ψ n), fun i n ↦ hheavy i (ψ n), hlight.imp fun _ h n ↦ h (ψ n), γ, Z', v', μ,
    hγm, hγ, hZ', fun χ hχ ↦ hbase (hψ.comp hχ)⟩

/-- **The limit of continuation cylinders, with its end orbits and a bubble tree at every bubbling
point.** Under the hypotheses of
`exists_pos_forall_exists_strictMono_levels_and_levels_neg_and_isBubbleTree_continuationHomotopy`,
along a subsequence the cylinders converge off the translates of finitely many bubbling points to a
continuation cylinder whose loops converge to an orbit of `H₀` as `s → -∞` and to an orbit of `H₁`
as `s → ∞`; every bubbling point carries a mass and a bubble tree of that mass. -/
private theorem exists_pos_forall_exists_strictMono_isBubbleTree_continuationHomotopy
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
    (hJ₁ : ∀ s t, 1 ≤ s → J (s, t) = J (1, t))
    (hJsm : ∀ z, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J z x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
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
      ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (μ : ℝ × ℝ → ℝ) (y₀ y₁ : ℝ → M),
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
        (∀ z ∈ Z, κ ≤ μ z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
            ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u (φ n)) y) atTop
          (𝓝 (μ z + ∫ y in ball z ε \ {z},
            ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) v y))) ∧
        (∫ y in univ ×ˢ Ico 0 1,
            ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) v y) +
          ∑ z ∈ Z, μ z ≤ E₀ ∧
        (∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M, (∀ x v, J z x v = J₀ x v) ∧
          ∃ η > 0, IsBubbleTree ω (fun _ _ _ ↦ 0) (fun _ ↦ continuationHomotopy H₀ H₁) J₀ e η
            (u ∘ φ) (fun _ ↦ 0) (fun _ ↦ 1) z (μ z)) ∧
        y₀ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₀ t)) 1 ∧
        TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ y₀) atBot ∧
        (∀ t, Tendsto (fun s ↦ v (s, t)) atBot (𝓝 (y₀ t))) ∧
        y₁ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 1 ∧
        TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ y₁) atTop ∧
        ∀ t, Tendsto (fun s ↦ v (s, t)) atTop (𝓝 (y₁ t)) := by
  obtain ⟨κ, hκ, htree⟩ :=
    hω.exists_pos_forall_exists_isBubbleTree_subseq_off_finset_translates_of_ends
      (Ks := fun _ _ ↦ 0) (Kt := continuationHomotopy H₀ H₁) contMDiff_const
      ((contMDiff_uncurry_continuationHomotopy hH₀ hH₁).of_le (by norm_num)) hJ hJt hJsm
      (fun _ _ ↦ rfl) (continuationHomotopy_add_one hH₀per hH₁per) hJper (a := 0) (b := 1)
      (fun _ _ _ ↦ rfl) (fun _ t hs ↦ continuationHomotopy_eq_of_nonpos hs t) hJ₀
      (fun _ _ _ ↦ rfl) (fun _ t hs ↦ continuationHomotopy_eq_of_one_le hs t) hJ₁ he he_inj
  refine ⟨κ, hκ, fun u E₀ hu hper hfl hint hE ↦ ?_⟩
  obtain ⟨φ, Z, v, μ, hφ, hZ, hcard, hv, hvper, hconv, hvfl, hvint, hμ, hball, hsum, htr⟩ :=
    htree hu hper hfl hint hE
  obtain ⟨⟨y₀, hy₀, hconv₀, hpt₀⟩, y₁, hy₁, hconv₁, hpt₁⟩ :=
    exists_mem_periodicSolutions_tendstoUniformly_of_floer_off_translates_neg_continuationHomotopy
      hω hH₀ hH₁ hH₀per hH₁per hJ₀s hJ₁s (fun t x ↦ hJt _ x) (fun t x ↦ hJt _ x) (hJper 0)
      (hJper 1) hJ₀ hJ₁ he he_inj hde hnd₀ hnd₁ hv hvper hvfl hvint
  -- `e` is a closed embedding of the compact `M`, so convergence after `e` is convergence in `M`.
  have hemb := he.continuous.isClosedEmbedding he_inj
  exact ⟨φ, hφ, Z, v, μ, y₀, y₁, hZ, hcard, hv, hvper, hconv,
    fun z hz ↦ hemb.isInducing.tendsto_nhds_iff.2 (hconv.tendsto_at hz), hvfl, hvint, hμ, hball,
    hsum, htr, hy₀, hconv₀, hpt₀, hy₁, hconv₁, hpt₁⟩

/-- **Breaking continuation cylinders in a closed manifold converge to a broken continuation
cylinder with a bubble tree at every bubbling point.** Let `ω`, `H₀`, `H₁`, `J` and `e` be as in
`exists_pos_forall_exists_strictMono_levels_and_levels_neg_continuationHomotopy`, and let every
frozen structure `J(z, ·)` be a smooth almost complex structure. There are `δ > 0` and `ℓ > 0` for
the positive end, `δ' > 0` and `ℓ' > 0` for the negative end, and a quantum `κ > 0` with the
following property.

Let `uₖ` be smooth continuation cylinders from `H₀` to `H₁`, of period one in `t`, with integrable
energy density over the strip `ℝ × [0, 1)` and energy at most `E₀` there, converging at `t = 0` to
a one-periodic orbit `x₀` of `H₀` as `s → -∞` and to a one-periodic orbit `x₁` of `H₁` as `s → ∞`,
measured through `e`. Then along one subsequence `φ`:

* **the limit:** the conclusions of that theorem on the continuation cylinder `v`, from an orbit
  `y₀` of `H₀` to an orbit `y₁` of `H₁`, the limit off the translates of a finite set `Z`, and
  every `z ∈ Z` carries a mass `μ z ≥ κ`, the limit of the energies of `u_(φ n)` over small discs
  about `z` minus that of `v` over the punctured disc, with `∫_{ℝ × [0, 1)} ρ(v) + ∑ μ z ≤ E₀`, and
  a bubble tree of mass `μ z` along `u ∘ φ`, for the smooth structure `J(z, ·)` frozen at `z`;
* **the positive end:** a chain of Floer cylinders of `H₁` from `y₁` to `x₁`, running between the
  same orbits as in that theorem, but with its levels extracted again, with their masses and trees,
  from the cylinders read at the heights: the levels are the limits of
  `z ↦ u_(φ n)(z + (σ i n, 0))` off the translates of finite sets `Z i`, and every point of `Z i`
  carries a mass at least `κ` and a bubble tree of that mass along the cylinders read at the
  heights, with the energy of the level and its masses together at most `E₀`;
* **the negative end,** read in the reflected coordinates `w ↦ -w`: the same for the chain of
  Floer cylinders of `-H₀(-t)` from the reversed orbit `t ↦ y₀(-t)` to `t ↦ x₀(-t)`, read at the
  heights through `z ↦ u_(φ n)(-(z + (σ' i n, 0)))`.

So the limit configuration is a chain of Floer cylinders of `H₀` from `x₀` to `y₀`, the
continuation cylinder `v` from `y₀` to `y₁`, and a chain of Floer cylinders of `H₁` from `y₁` to
`x₁`, with a bubble tree at every bubbling point of each of them. -/
theorem
    exists_pos_forall_exists_strictMono_levels_and_levels_neg_and_isBubbleTree_continuationHomotopy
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
    (hJ₁ : ∀ s t, 1 ≤ s → J (s, t) = J (1, t))
    (hJsm : ∀ z, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J z x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd₀ : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H₀ (-t) y)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H₀ (-t) y)) 0 1) (x 0))
    (hnd₁ : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 0 1)
        (x 0)) :
    ∃ δ > 0, ∃ ℓ > 0, ∃ δ' > 0, ∃ ℓ' > 0, ∃ κ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄,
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
      ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (μ : ℝ × ℝ → ℝ) (y₀ y₁ : ℝ → M),
        -- The limit, with a bubble tree at every bubbling point.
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
          (∀ z ∈ Z, κ ≤ μ z) ∧
          (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
              ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u (φ n)) y) atTop
            (𝓝 (μ z + ∫ y in ball z ε \ {z},
              ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) v y))) ∧
          (∫ y in univ ×ˢ Ico 0 1,
              ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) v y) +
            ∑ z ∈ Z, μ z ≤ E₀ ∧
          (∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M, (∀ x v, J z x v = J₀ x v) ∧
            ∃ η > 0, IsBubbleTree ω (fun _ _ _ ↦ 0) (fun _ ↦ continuationHomotopy H₀ H₁) J₀ e η
              (u ∘ φ) (fun _ ↦ 0) (fun _ ↦ 1) z (μ z)) ∧
          y₀ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₀ t)) 1 ∧
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ y₀) atBot ∧
          (∀ t, Tendsto (fun s ↦ v (s, t)) atBot (𝓝 (y₀ t))) ∧
          y₁ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 1 ∧
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ y₁) atTop ∧
          ∀ t, Tendsto (fun s ↦ v (s, t)) atTop (𝓝 (y₁ t))) ∧
        -- The chain of levels of `H₁` along the positive end, from `y₁` to `x₁`, with their trees.
        (∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
          (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
          (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, 1 < σ i n) ∧
          (∀ i n, ENNReal.ofReal δ ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H₁ w.2) (u (φ n)) z)) ∧
          (∃ D : ℝ, ∀ n s, 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
            ∫⁻ z in Ioo s (s + ℓ) ×ˢ Icc 0 1,
              ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H₁ w.2) (u (φ n)) z) <
                ENNReal.ofReal δ) ∧
          ∃ (γ : Fin (m + 1) → ℝ → M) (Z : Fin m → Finset (ℝ × ℝ)) (v : Fin m → ℝ × ℝ → M)
            (μ : Fin m → ℝ × ℝ → ℝ),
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
              (∀ z ∈ Z i, κ ≤ μ i z) ∧
              (∀ z ∈ Z i, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
                  ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H₁ w.2)
                    (fun w ↦ u (φ n) (w + (σ i n, 0))) y) atTop
                (𝓝 (μ i z + ∫ y in ball z ε \ {z},
                  ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H₁ w.2) (v i) y))) ∧
              (∫ y in univ ×ˢ Ico 0 1,
                  ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H₁ w.2) (v i) y) +
                ∑ z ∈ Z i, μ i z ≤ E₀ ∧
              (∀ z ∈ Z i, ∃ J₀ : SmoothAlmostComplexStructure I M,
                (∀ x v, J (1, z.2) x v = J₀ x v) ∧ ∃ η > 0, IsBubbleTree ω (fun _ _ _ ↦ 0)
                  (fun _ w ↦ H₁ w.2) J₀ e η (fun n w ↦ u (φ n) (w + (σ i n, 0))) (fun _ ↦ 0)
                  (fun _ ↦ 1) z (μ i z)) ∧
              TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.castSucc) atBot ∧
              (∀ t, Tendsto (fun s ↦ v i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
              TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.succ) atTop ∧
              ∀ t, Tendsto (fun s ↦ v i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
        -- The chain of levels of `-H₀(-t)` along the reflected negative end, from the reversed
        -- orbit of `y₀` to that of `x₀`, with their trees.
        ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
          (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
          (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, 0 < σ i n) ∧
          (∀ i n, ENNReal.ofReal δ' ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ') ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H₀ (-w.2) x)
              (fun w ↦ u (φ n) (-w)) z)) ∧
          (∃ D : ℝ, ∀ n s, D ≤ s → (∀ i, D < |s - σ i n|) →
            ∫⁻ z in Ioo s (s + ℓ') ×ˢ Icc 0 1,
              ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H₀ (-w.2) x)
                (fun w ↦ u (φ n) (-w)) z) < ENNReal.ofReal δ') ∧
          ∃ (γ : Fin (m + 1) → ℝ → M) (Z : Fin m → Finset (ℝ × ℝ)) (v : Fin m → ℝ × ℝ → M)
            (μ : Fin m → ℝ × ℝ → ℝ),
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
              (∀ z ∈ Z i, κ ≤ μ i z) ∧
              (∀ z ∈ Z i, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
                  ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H₀ (-w.2) x)
                    (fun w ↦ u (φ n) (-(w + (σ i n, 0)))) y) atTop
                (𝓝 (μ i z + ∫ y in ball z ε \ {z},
                  ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H₀ (-w.2) x) (v i) y))) ∧
              (∫ y in univ ×ˢ Ico 0 1,
                  ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H₀ (-w.2) x) (v i) y) +
                ∑ z ∈ Z i, μ i z ≤ E₀ ∧
              (∀ z ∈ Z i, ∃ J₀ : SmoothAlmostComplexStructure I M,
                (∀ x v, J (0, -z.2) x v = J₀ x v) ∧ ∃ η > 0, IsBubbleTree ω (fun _ _ _ ↦ 0)
                  (fun _ w x ↦ -H₀ (-w.2) x) J₀ e η (fun n w ↦ u (φ n) (-(w + (σ i n, 0))))
                  (fun _ ↦ 0) (fun _ ↦ 1) z (μ i z)) ∧
              TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.castSucc) atBot ∧
              (∀ t, Tendsto (fun s ↦ v i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
              TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.succ) atTop ∧
              ∀ t, Tendsto (fun s ↦ v i (s, t)) atTop (𝓝 (γ i.succ t)) := by
  -- The limit, and the two ends, each with its own quantum; `κ` is the smallest.
  obtain ⟨κ₀, hκ₀, hlim⟩ := exists_pos_forall_exists_strictMono_isBubbleTree_continuationHomotopy
    hω hH₀ hH₁ hH₀per hH₁per hJ hJ₀s hJ₁s hJt hJper hJ₀ hJ₁ hJsm he he_inj hde hnd₀ hnd₁
  obtain ⟨δ, hδ, ℓ, hℓ, κ₁, hκ₁, hpos⟩ :=
    exists_pos_forall_exists_strictMono_levels_isBubbleTree_continuationHomotopy (H₀ := H₀) hω
      hH₁ hH₁per hJ₁s hJt (hJper 1) hJ₁ (fun t ↦ hJsm (1, t)) he he_inj hde hnd₁
  obtain ⟨δ', hδ', ℓ', hℓ', κ₂, hκ₂, hneg⟩ :=
    exists_pos_forall_exists_strictMono_levels_isBubbleTree_neg_continuationHomotopy (H₁ := H₁)
      hω hH₀ hH₀per hH₁per hJ₀s hJt (hJper 0) hJ₀ (fun t ↦ hJsm (0, t)) he he_inj hde hnd₀
  refine ⟨δ, hδ, ℓ, hℓ, δ', hδ', ℓ', hℓ', min κ₀ (min κ₁ κ₂), lt_min hκ₀ (lt_min hκ₁ hκ₂),
    fun u E₀ hu hper hfl hint hE x₀ hx₀ hux₀ x₁ hx₁ hux₁ ↦ ?_⟩
  -- Lowering the quantum keeps the bounds on the numbers of bubbling points and on the masses.
  have hκ {N : ℕ} {κ' : ℝ} (hκ' : min κ₀ (min κ₁ κ₂) ≤ κ') (h : N * κ' ≤ E₀) :
      N * min κ₀ (min κ₁ κ₂) ≤ E₀ := (mul_le_mul_of_nonneg_left hκ' (Nat.cast_nonneg N)).trans h
  obtain ⟨hκ₁', hκ₂'⟩ : min κ₀ (min κ₁ κ₂) ≤ κ₁ ∧ min κ₀ (min κ₁ κ₂) ≤ κ₂ := by simp
  -- The limit along `φ₁`, the positive end along `φ₂` and the negative end along `φ₃`.
  obtain ⟨φ₁, hφ₁, Z, v, μ, y₀, y₁, hZ, hcard, hv, hvper, hconv, hpt, hvfl, hvint, hμ, hball, hsum,
    htree, hy₀, hconv₀, hpt₀, hy₁, hconv₁, hpt₁⟩ := hlim hu hper hfl hint hE
  obtain ⟨φ₂, hφ₂, m₁, σ₁, hσ₁, htop₁, hb₁, hδ₁, hℓ₁, γ₁, Z₁, v₁, μ₁, hγ₁, hγ₁per, hlev₁,
    hbase₁⟩ := hpos (u := fun k ↦ u (φ₁ k)) (fun _ ↦ hu _) (fun _ ↦ hper _) (fun _ ↦ hfl _)
      (fun _ ↦ hint _) (fun _ ↦ hE _) hx₁ fun _ ↦ hux₁ _
  obtain ⟨φ₃, hφ₃, m₂, σ₂, hσ₂, htop₂, hb₂, hδ₂, hℓ₂, γ₂, Z₂, v₂, μ₂, hγ₂, hγ₂per, hlev₂,
    hbase₂⟩ := hneg (u := fun k ↦ u (φ₁ (φ₂ k))) (fun _ ↦ hu _) (fun _ ↦ hper _)
      (fun _ ↦ hfl _) (fun _ ↦ hint _) (fun _ ↦ hE _) hx₀ fun _ ↦ hux₀ _
  have hχ := hφ₂.comp hφ₃
  -- The chains start at the end orbits of the limit, which approximates the ends far out.
  have hw (z : ℝ × ℝ) (hz : z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z}) :
      Tendsto (fun n ↦ u (φ₁ (φ₂ (φ₃ n))) z) atTop (𝓝 (v z)) :=
    (hpt z hz).comp hχ.tendsto_atTop
  have hγ₁0 : γ₁ 0 = y₁ :=
    eq_of_forall_fract_snd_notMem_tendsto he.continuous (hbase₁ hφ₃) hw hy₁ (hpt₁ 0)
  have hγ₂0 : γ₂ 0 = fun t ↦ y₀ (-t) :=
    eq_comp_neg_of_forall_fract_snd_notMem_tendsto he.continuous (hbase₂ strictMono_id) hw
      ((comp_neg_mem_periodicSolutions_hamiltonianVectorField_iff ω H₀).1 (by simpa using hy₀))
      (hpt₀ 0)
  -- The limit and its trees pass to the subsequence `φ₂ ∘ φ₃`.
  obtain ⟨hconv', hball', htree'⟩ :=
    tendstoLocallyUniformlyOn_and_forall_tendsto_and_forall_isBubbleTree_comp hconv hball htree hχ
  refine ⟨φ₁ ∘ φ₂ ∘ φ₃, hφ₁.comp hχ, Z, v, μ, y₀, y₁,
    ⟨hZ, hκ (min_le_left _ _) hcard, hv, hvper, hconv', hw, hvfl, hvint,
      fun z hz ↦ min_le_of_left_le (hμ z hz), hball', hsum, htree', hy₀, hconv₀, hpt₀, hy₁,
      hconv₁, hpt₁⟩,
    ⟨m₁, fun i n ↦ σ₁ i (φ₃ n), fun i j hij ↦ (hσ₁ i j hij).comp hφ₃.tendsto_atTop,
      fun i ↦ (htop₁ i).comp hφ₃.tendsto_atTop, fun i n ↦ hb₁ i (φ₃ n), fun i n ↦ hδ₁ i (φ₃ n),
      hℓ₁.imp fun _ h n ↦ h (φ₃ n), γ₁, Z₁, v₁, μ₁, hγ₁0, hγ₁, hγ₁per, fun i ↦ ?_⟩,
    m₂, σ₂, hσ₂, htop₂, hb₂, hδ₂, hℓ₂, γ₂, Z₂, v₂, μ₂, hγ₂0, hγ₂, hγ₂per, fun i ↦
      let ⟨hZ, hc, hv, hp, hconv, hfl, hint, hμ, hrest⟩ := hlev₂ i
      ⟨hZ, hκ hκ₂' hc, hv, hp, hconv, hfl, hint, fun z hz ↦ hκ₂'.trans (hμ z hz), hrest⟩⟩
  -- The levels of the positive end pass to the subsequence `φ₃` of the negative end.
  obtain ⟨hZ, hc, hv, hp, hconv, hfl, hint, hμ, hball, hsum, htree, hends⟩ := hlev₁ i
  obtain ⟨hconv', hball', htree'⟩ :=
    tendstoLocallyUniformlyOn_and_forall_tendsto_and_forall_isBubbleTree_comp hconv hball htree hφ₃
  exact ⟨hZ, hκ hκ₁' hc, hv, hp, hconv', hfl, hint, fun z hz ↦ hκ₁'.trans (hμ z hz), hball', hsum,
    htree', hends⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
