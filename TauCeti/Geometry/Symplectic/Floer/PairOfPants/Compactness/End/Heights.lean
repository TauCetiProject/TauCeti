/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End.Breaking
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Heights
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pullback
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Breaking
import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit

/-!
# The heights of the levels along an end of the pair of pants

Let `uₖ` be Floer solutions on the pair of pants `S = ℂ ∖ {0, 1}` in a closed manifold `M`, whose
perturbations and almost complex structures are the cylindrical data `H_q(t) dt` and `J_q(t)`
beyond a common height `T₀` of an end `q`, and which all converge along that end to the same
orbit `x₁`. Read in the positive end chart `φ'_q` (`TauCeti.Floer.positiveEndChart`), in which
`s → ∞` along the end, the ends `uₖ ∘ φ'_q` are Floer half-cylinders of the end Hamiltonian
`H'_q` (`TauCeti.Floer.positiveEndHamiltonian`) beyond the height `T₁ = max T₀ 2`. When the
`uₖ` break along the end, the levels of the limit are read at heights of the end tending to
infinity. This file chooses those heights, so that along a subsequence:

* every window of length `ℓ` at a height carries energy at least `δ`, and every window far out
  along the end and away from all heights carries energy less than `δ`;
* along every further subsequence, the limit `v` of the `uₖ` on `S` and the levels at the heights
  fit together: if the loops of `v` along the end tend to an orbit `x₀`, then `x₀ = x₁` when there
  is no height, and otherwise the lowest level starts at `x₀`, consecutive levels meet, and the
  highest level ends at `x₁`

(`exists_pos_forall_exists_strictMono_heights_positiveEndChart`, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`). The constants `δ` and `ℓ` depend only on the end data,
not on the height `T₀` or on the solutions.

Unlike the matching theorems of
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End.Matching`, which assume that no
energy at all is lost along the necks between the limit and the levels, nothing is assumed about
the necks: the heights are chosen where the energy concentrates. This is the choice of heights of
`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_strictMono_heights_of_floer_Ioi`
applied to the readings `uₖ ∘ φ'_q` on `(T₁, ∞) × ℝ`, where they solve the Floer equation of the
end (`TauCeti.SmoothTwoForm.contMDiffOn_and_periodic_and_isComplexLinearMap_comp_positiveEndChart`).
Convergence is only used at `t = 0`.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611, on the compactness of spaces of connecting trajectories up to breaking.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the compactness of the moduli spaces of pairs of pants up to breaking at
  the ends.
-/

public section

open Complex Filter Function MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
open scoped ENNReal Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer TauCeti.ThricePuncturedSphere.Puncture

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ}
  {e : M → F} {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {q : Puncture}

/-- **The heights of the levels along an end of the pair of pants.** Let `ω` be a nondegenerate
two-form on a closed manifold `M`, let `H_q` be `C³` and of period one for the end `q` of
`S = ℂ ∖ {0, 1}`, with every one-periodic orbit of the end Hamiltonian `H'_q` of the positive end
chart `φ'_q` nondegenerate, and let `J_q(t)` be structures on the tangent spaces of `M`, of period
one, tamed by `ω` and `C²` in the charts of `M`. Let `e : M → F` be an injective `C¹` map with
injective differential into a finite-dimensional normed space. Then there are `δ > 0` and `ℓ > 0`
with the following property.

Let `uₖ` be `C³` solutions on `S` of the Floer equation of perturbations `Kₖ` for structures `Jₖ`,
which beyond the height `T₀` of the end `q` are `H_q(t) dt` and `J_q(t)` in `φ'_q`. Let the
energies of `uₖ ∘ φ'_q` for the datum `H'_q(t) dt` over `(T₁, ∞) × [0, 1]`, `T₁ = max T₀ 2`, be at
most `B < ∞`, and let every `e(uₖ(φ'_q(s, 0)))` converge to `e(x₁(0))` as `s → ∞`, for a
one-periodic orbit `x₁` of `H'_q`. Then along a subsequence `φ` there are finitely many heights
`σ i n`, `i < m`, in `(T₁, ∞)`, tending to infinity and drifting apart, such that every window
`(σ i n, σ i n + ℓ)` of `u_(φ n) ∘ φ'_q` carries energy at least `δ`, and for some `D` every window
`(s, s + ℓ)` with `s ≥ T₁ + D` and `s` more than `D` from every height carries energy less than
`δ`. Moreover, along every further subsequence `χ`, let `e(u_(φ (χ n))(φ'_q(s, 0)))` converge to
`e(v(φ'_q(s, 0)))` for all large `s`, and let `e(v(φ'_q(s, 0)))` converge to `e(x₀(0))` as
`s → ∞`, for an orbit `x₀` of `H'_q`. If there is no height, then `x₀ = x₁`. Otherwise the level
at the lowest height starts at `x₀`, the levels at consecutive heights meet, and the level at the
highest height ends at `x₁`, in the sense of
`exists_pos_forall_exists_strictMono_heights_of_floer_Ioi`. -/
theorem exists_pos_forall_exists_strictMono_heights_positiveEndChart (hω : ω.IsNondegenerate)
    (hH : Periodic (H q) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 1) (x 0)) :
    ∃ δ > 0, ∃ ℓ > 0, ∀ ⦃T₀ : ℝ⦄ ⦃K : ℕ → ℂ → M → ℂ →L[ℝ] ℝ⦄
      ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄
      ⦃u : ℕ → ℝ × ℝ → M⦄,
      (∀ k w x, T₀ ≤ q.endSign * (q.endCoord w).re →
        K k w x = H q (q.endCoord w).im x • q.endAngularForm w) →
      (∀ k s t x, T₀ ≤ s → J k (positiveEndChart q (s, t)) x = Jq t x) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
          (ω.perturbedMFDeriv (fun z x ↦ K k (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K k (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap) →
      ∀ ⦃B : ℝ≥0∞⦄, B ≠ ∞ →
      (∀ k, ∫⁻ z in Ioi (max T₀ 2) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w ↦ positiveEndHamiltonian H q w.2) (u k ∘ positiveEndChart q) z) ≤ B) →
      ∀ ⦃x₁ : ℝ → M⦄,
      x₁ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1 →
      (∀ k, Tendsto (fun s ↦ e (u k (positiveEndChart q (s, 0)))) atTop (𝓝 (e (x₁ 0)))) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ m : ℕ, ∃ σ : ℕ → ℕ → ℝ,
        (∀ i < m, ∀ n, max T₀ 2 < σ i n) ∧ (∀ i < m, Tendsto (σ i) atTop atTop) ∧
        (∀ i j, i < j → j < m → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
        (∀ i < m, ∀ n, ENNReal.ofReal δ ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ) ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
            (fun w ↦ positiveEndHamiltonian H q w.2) (u (φ n) ∘ positiveEndChart q) z)) ∧
        (∃ D : ℝ, ∀ n s, max T₀ 2 + D ≤ s → (∀ i < m, D < |s - σ i n|) →
          ∫⁻ z in Ioo s (s + ℓ) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian H q w.2) (u (φ n) ∘ positiveEndChart q) z) <
            ENNReal.ofReal δ) ∧
        ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃v : ℝ × ℝ → M⦄,
          (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u (φ (χ n)) (positiveEndChart q (s, 0)))) atTop
            (𝓝 (e (v (positiveEndChart q (s, 0)))))) →
          ∀ ⦃x₀ : ℝ → M⦄,
          x₀ ∈ periodicSolutions
            (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1 →
          Tendsto (fun s ↦ e (v (positiveEndChart q (s, 0)))) atTop (𝓝 (e (x₀ 0))) →
          (m = 0 → x₀ = x₁) ∧
          (0 < m → ∀ ⦃g : ℝ × ℝ → M⦄,
            (∀ᶠ s in atBot, Tendsto
              (fun n ↦ e (u (φ (χ n)) (positiveEndChart q (s + σ 0 (χ n), 0)))) atTop
              (𝓝 (e (g (s, 0))))) →
            ∀ ⦃x : ℝ → M⦄, x ∈ periodicSolutions
              (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1 →
            Tendsto (fun s ↦ e (g (s, 0))) atBot (𝓝 (e (x 0))) → x = x₀) ∧
          (∀ i, i + 1 < m → ∀ ⦃g g' : ℝ × ℝ → M⦄,
            (∀ᶠ s in atTop, Tendsto
              (fun n ↦ e (u (φ (χ n)) (positiveEndChart q (s + σ i (χ n), 0)))) atTop
              (𝓝 (e (g (s, 0))))) →
            (∀ᶠ s in atBot, Tendsto
              (fun n ↦ e (u (φ (χ n)) (positiveEndChart q (s + σ (i + 1) (χ n), 0)))) atTop
              (𝓝 (e (g' (s, 0))))) →
            ∀ ⦃x x' : ℝ → M⦄, x ∈ periodicSolutions
              (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1 →
            x' ∈ periodicSolutions
              (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1 →
            Tendsto (fun s ↦ e (g (s, 0))) atTop (𝓝 (e (x 0))) →
            Tendsto (fun s ↦ e (g' (s, 0))) atBot (𝓝 (e (x' 0))) → x = x') ∧
          (0 < m → ∀ ⦃g' : ℝ × ℝ → M⦄,
            (∀ᶠ s in atTop, Tendsto
              (fun n ↦ e (u (φ (χ n)) (positiveEndChart q (s + σ (m - 1) (χ n), 0)))) atTop
              (𝓝 (e (g' (s, 0))))) →
            ∀ ⦃x : ℝ → M⦄, x ∈ periodicSolutions
              (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1 →
            Tendsto (fun s ↦ e (g' (s, 0))) atTop (𝓝 (e (x 0))) → x = x₁) := by
  have hH₃ := contMDiff_uncurry_positiveEndHamiltonian hHs
  have hH₂ := hH₃.of_le (m := 2) (by norm_num)
  obtain ⟨hJ, hX, ⟨c, hc, hJc⟩, hiso⟩ :=
    hω.contDiffOn_and_exists_pos_and_eventually_eq_of_isNondegenerateFixedPt hH₃ hJq hJqt hJqp he
      he_inj hnd
  -- `M` is Hausdorff, since `e` embeds it continuously and injectively in `F`.
  have : T2Space M := .of_injective_continuous he_inj he.continuous
  obtain ⟨δ, hδ, ℓ, hℓ, hheights⟩ := hω.exists_pos_forall_exists_strictMono_heights_of_floer_Ioi
    hH₂ (periodic_positiveEndHamiltonian hH) hJ hX he he_inj hde hc hJc hiso
    (hω.finite_periodicSolutions_hamiltonianVectorField hH₂ hnd)
  replace hheights := hheights hδ le_rfl le_rfl
  refine ⟨δ, hδ, ℓ, hℓ, fun T₀ K J u hKH hJe hu hfl B hB hBk x₁ hx₁ hux₁ ↦ ?_⟩
  -- Beyond the height `T₁ = max T₀ 2` the readings are Floer half-cylinders of the end data.
  have hr (k : ℕ) := contMDiffOn_and_periodic_and_isComplexLinearMap_comp_positiveEndChart (hKH k)
    hH (hHs.of_le (by norm_num)) (hJe k) (by norm_num) (hu k) (hfl k)
  have hT₁0 : (0 : ℝ) ≤ max T₀ 2 := zero_le_two.trans (le_max_right _ _)
  obtain ⟨φ, hφ, m, σ, hσ, htop, haσ, hheavy, hlight, hmatch⟩ :=
    hheights (a := max T₀ 2) (u := fun k ↦ u k ∘ positiveEndChart q) hB
      (fun k ↦ (hr k).1.mono (prod_mono (fun _ hs ↦ hT₁0.trans_lt hs) subset_rfl))
      (fun k s _ ↦ (hr k).2.1 s) (fun k z hz ↦ (hr k).2.2 z hz.1.le) hBk hx₁ hux₁
  refine ⟨φ, hφ, m, σ, haσ, htop, hσ, hheavy, hlight, fun χ hχ v hv x₀ hx₀ hvx ↦ ?_⟩
  -- The limit `v` read in the end chart is the limit on the half-cylinder.
  obtain ⟨hcons, hbase, htopm⟩ := hmatch hχ
  obtain ⟨h0, hlow⟩ := hbase (g := v ∘ positiveEndChart q) hv hx₀ hvx
  exact ⟨h0, hlow, hcons, htopm⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
