/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Bubbling
public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Limit
import TauCeti.Topology.MetricSpace.SeparatedBalls

/-!
# Bubbles at the points where the energy of Floer solutions concentrates

Gromov–Floer compactness for Floer solutions `uₙ` in a manifold `M`, with bounded energy, gives a
subsequence converging off a finite set `Z` of bubbling points, at each of which energy at least a
fixed `δ > 0` concentrates; along a further subsequence each `z ∈ Z` carries a mass `m z ≥ δ`, the
energy lost there in the limit
(in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset_of_mapsTo`).
Separately, where the energy densities of a sequence of solutions blow up along points converging
to `z₀`, rescaling produces a bubble at `z₀`: a smooth, nonconstant plane, holomorphic for the
structure `J(z₀, ·)` frozen at `z₀`, whose area is at least a quantum `κ > 0` and at most the energy
concentrating at `z₀`
(`IsNondegenerate.exists_pos_forall_exists_rescale_ofReal_le_lintegral_eval₂`). This file joins
the two: every bubbling point carries a bubble, whose area is at most the mass lost there.

* **A bubble at every energy concentration point** (in the namespace
  `TauCeti.SmoothTwoForm.IsNondegenerate`,
  `exists_forall_pos_forall_exists_rescale_ofReal_le_lintegral_eval₂_of_concentration`).
  Energy concentration at `z₀` forces the energy densities to blow up along a subsequence at points
  converging to `z₀`, with no equation involved
  (`TauCeti.exists_strictMono_tendsto_atTop_of_forall_eventually_le_setIntegral_ball`), and the
  rescaling theorem applies there. The quantum `κ z₀` is chosen before the sequence and the open
  set on which it is defined, from energy quantization for the frozen structure `J(z₀, ·)` on the
  compact set `K` containing the solutions
  (`TauCeti.SmoothTwoForm.Tames.exists_pos_forall_ofReal_le_lintegral_eval₂_of_ne`).
* **Quanta and bubbles on closed discs of an open domain** (in the namespace
  `TauCeti.SmoothTwoForm.IsNondegenerate`,
  `exists_forall_closedBall_subset_forall_exists_rescale_of_concentration`).
  In a closed manifold, with the structures uniformly tame and the Hamiltonian vector fields
  bounded only over compact subsets of an open domain `U`, every `z ∈ U` is the centre of a
  closed disc in `U` on which the previous result applies, giving a quantum `κ z` and bubbles for
  energy concentrating at `z`.
* **Bubbles of families** (in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
  `exists_forall_pos_forall_exists_rescale_ofReal_le_lintegral_eval₂_of_concentration_parametric`).
  For data `K_p`, `J_p` depending on a parameter `p` of a finite-dimensional space, given on an
  open set `W` of parameters and domain points, and solutions for parameters `pₙ → p₀`, energy
  concentrating at `z₀` produces a bubble holomorphic for the structure `J_{p₀}(z₀, ·)` frozen at
  the limit parameter, with area at least a quantum `κ p₀ z₀` fixed with the data. The rescaling
  theorem over converging parameters
  (`IsNondegenerate.exists_pos_forall_exists_rescale_ofReal_le_lintegral_eval₂_parametric`) is
  applied on a ball about `(p₀, z₀)` with compact closure in `W`, where the structures are
  uniformly tame and the vector fields bounded, once the parameters have entered it. So the
  structures need only be uniformly tame, and the vector fields bounded, over compact subsets of
  `W`, as on domains such as the pair of pants that are open but not compact; data that do not
  depend on the parameter are the case of a constant family.
* **Compactness with bubbles** (in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
  `exists_pos_forall_exists_rescale_lintegral_eval₂_le_subseq_off_finset_of_mapsTo`).
  In the compactness theorem with masses, every bubbling point `z ∈ Z` carries a bubble, along a
  further subsequence, of area at least `κ z` and at most `m z`. The upper bound passes to the
  limit in the area bound of the bubble by the energies of the discs `B_r(z)`: these energies
  converge to `m z` plus the energy of the limit on the punctured disc, which tends to zero with
  `r` (`TauCeti.tendsto_setIntegral_ball_sdiff_singleton_nhdsGT_zero`).

The bubbles are planes. Extending them to spheres of `M` needs the removal of their singularity at
infinity for manifold targets, which is not proved here.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off at the points where energy concentrates) and Section 8.1 (bubbles of inhomogeneous
  equations for the frozen structure).
-/

public section

open Filter Function Metric MeasureTheory Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] [I.Boundaryless] [T2Space M] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ω : SmoothTwoForm I M} {Ks Kt : ℝ × ℝ → M → ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {e : M → F}
  {U D : Set (ℝ × ℝ)} {K : Set M}

namespace IsNondegenerate

/-- The quanta of the frozen structures: for every `z ∈ U` at which `J(z, ·)` is a smooth almost
complex structure tamed by `ω`, energy quantization bounds the area of nonconstant
`J(z, ·)`-holomorphic planes with values in the compact set `K` below by `κ z > 0`. The index `z`
ranges over any type, such as the domain or the pairs of a parameter and a domain point. -/
private theorem exists_forall_pos_forall_ofReal_le_lintegral_eval₂_of_ne {Q : Type*}
    {J : Q → (x : M) → AlmostComplexStructure (TangentSpace I x)} {U : Set Q}
    (hω : ω.IsNondegenerate) (hK : IsCompact K)
    (hJt : ∀ z ∈ U, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (hJ₀ : ∀ z ∈ U, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J z x v = J₀ x v) :
    ∃ κ : Q → ℝ, (∀ z, 0 < κ z) ∧ ∀ z ∈ U, ∀ ⦃v : ℝ × ℝ → M⦄,
      ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 v → (∀ w, v w ∈ K) →
      (∀ w, mfderiv 𝓘(ℝ, ℝ × ℝ) I v w stdComplexLineImag =
        J z (v w) (mfderiv 𝓘(ℝ, ℝ × ℝ) I v w stdComplexLineReal)) → (∃ w w', v w ≠ v w') →
      ENNReal.ofReal (κ z) ≤ ∫⁻ w, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (v w)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I v w stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I v w stdComplexLineImag)) := by
  have hquant (z : Q) : ∃ κ > 0, z ∈ U → ∀ ⦃v : ℝ × ℝ → M⦄, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 v →
      (∀ w, v w ∈ K) → (∀ w, mfderiv 𝓘(ℝ, ℝ × ℝ) I v w stdComplexLineImag =
        J z (v w) (mfderiv 𝓘(ℝ, ℝ × ℝ) I v w stdComplexLineReal)) → (∃ w w', v w ≠ v w') →
      ENNReal.ofReal κ ≤ ∫⁻ w, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (v w)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I v w stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I v w stdComplexLineImag)) := by
    by_cases hz : z ∈ U
    · obtain ⟨J₀, hJ₀z⟩ := hJ₀ z hz
      have hJ₀t : ω.Tames J₀ := hω.tames_iff.2 fun x v hv ↦ by
        simpa [hJ₀z] using hJt z hz x v hv
      obtain ⟨κ, hκ, h⟩ := hJ₀t.exists_pos_forall_ofReal_le_lintegral_eval₂_of_ne hK
      exact ⟨κ, hκ, fun _ v hv hvK hhol ↦ h hv hvK fun w ↦ (hhol w).trans (hJ₀z _ _)⟩
    · exact ⟨1, one_pos, fun h ↦ absurd h hz⟩
  choose κ hκ hκq using hquant
  exact ⟨κ, hκ, fun z hz ↦ hκq z hz⟩

/-- **A bubble at every energy concentration point.** Let the structures `J(z, x)` and the
Hamiltonian vector fields of `K_s` and `K_t`, read in the charts at the points of a compact set
`K ⊆ M`, be `C¹` on `U × (extChartAt I x).target` for a set `U` of the domain, with each
frozen structure `J(z, ·)`, `z ∈ U`, a smooth almost complex structure tamed by `ω`. Let
`e : M → F` be differentiable at the points of `K` and injective on `K`, with the structures
uniformly tame with respect to `e`, `c ‖d e v‖² ≤ ω(v, J(z, x) v)` with `c > 0`, and the
pushforwards `d e (X_{K_s})`, `d e (X_{K_t})` at most `B`, on `U × K`. There are quanta
`κ z > 0` with the following property. Let `uₙ` be smooth solutions of the Floer equation on an
open set `Ω ⊆ U`, with values in `K` and continuous energy densities, and suppose that energy at
least `δ > 0` concentrates at `z₀ ∈ Ω`: every disc about `z₀` eventually carries energy at least
`δ`. Then there are a subsequence `φ`, centres `cₙ → z₀`, scales `εₙ > 0` with `εₙ → 0`, and a
smooth plane `v : ℝ × ℝ → K`, holomorphic for `J(z₀, ·)`, such that the rescaled maps
`w ↦ u_{φ n}(cₙ + εₙ w)` converge to `v` locally uniformly through `e`, and the area
`∫ ω(∂ₛv, ∂ₜv)` of `v` is at least `κ z₀` and, for every `r > 0`, at most the lower limit of the
Floer energies of the `u_{φ n}` over the disc of radius `r` about `z₀`. -/
theorem exists_forall_pos_forall_exists_rescale_ofReal_le_lintegral_eval₂_of_concentration
    (hω : ω.IsNondegenerate) (hK : IsCompact K)
    (he : ∀ x ∈ K, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : InjOn e K)
    (hJ : ∀ x ∈ K,
      ContDiffOn ℝ 1 (Floer.almostComplexInChartAt I x J) (U ×ˢ (extChartAt I x).target))
    (hXs : ∀ x ∈ K,
      ContDiffOn ℝ 1 (ω.hamiltonianVectorFieldInChartAt x Ks) (U ×ˢ (extChartAt I x).target))
    (hXt : ∀ x ∈ K,
      ContDiffOn ℝ 1 (ω.hamiltonianVectorFieldInChartAt x Kt) (U ×ˢ (extChartAt I x).target))
    (hJt : ∀ z ∈ U, ∀ x, (hω.symplecticFormAt x).Tames (J z x)) {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ U, ∀ x ∈ K, ∀ v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hBs : ∀ z ∈ U, ∀ x ∈ K, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks z) x)‖ ≤ B)
    (hBt : ∀ z ∈ U, ∀ x ∈ K, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B)
    (hJ₀ : ∀ z ∈ U, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J z x v = J₀ x v) :
    ∃ κ : ℝ × ℝ → ℝ, (∀ z, 0 < κ z) ∧
      ∀ ⦃z₀ : ℝ × ℝ⦄ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃δ : ℝ⦄, IsOpen Ω → Ω ⊆ U →
      z₀ ∈ Ω → 0 < δ → (∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n) Ω) →
      (∀ n, MapsTo (u n) Ω K) → (∀ n, ContinuousOn (ω.floerEnergyDensity Ks Kt (u n)) Ω) →
      (∀ n, ∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (u n y))
        (ω.perturbedMFDeriv Ks Kt (u n) y).toLinearMap) →
      (∀ r > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z₀ r ∩ Ω, ω.floerEnergyDensity Ks Kt (u n) y) →
      ∃ (φ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (v : ℝ × ℝ → M), StrictMono φ ∧
        (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z₀) ∧ Tendsto ε atTop (𝓝 0) ∧
        TendstoLocallyUniformly (fun n w ↦ e (u (φ n) (c' n + ε n • w))) (e ∘ v) atTop ∧
        ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) v ∧ (∀ w, v w ∈ K) ∧
        (∀ w, mfderiv 𝓘(ℝ, ℝ × ℝ) I v w stdComplexLineImag =
          J z₀ (v w) (mfderiv 𝓘(ℝ, ℝ × ℝ) I v w stdComplexLineReal)) ∧
        ENNReal.ofReal (κ z₀) ≤ ∫⁻ w, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (v w)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I v w stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I v w stdComplexLineImag)) ∧
        ∀ r > 0, ∫⁻ w, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (v w)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I v w stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I v w stdComplexLineImag)) ≤
          liminf (fun n ↦ ∫⁻ y in ball z₀ r,
            ENNReal.ofReal (ω.floerEnergyDensity Ks Kt (u (φ n)) y)) atTop := by
  obtain ⟨κ, hκ, hκq⟩ := exists_forall_pos_forall_ofReal_le_lintegral_eval₂_of_ne hω hK hJt hJ₀
  refine ⟨κ, hκ, fun z₀ Ω u δ hΩ hΩU hz₀ hδ hu huK hρ hsol hconc ↦ ?_⟩
  -- Energy concentration forces the energy densities to blow up at points converging to `z₀`;
  -- the Haar instance on `ℝ × ℝ` makes `z₀` a null point.
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  obtain ⟨φ₁, hφ₁, y, -, hy, hblow⟩ :=
    exists_strictMono_tendsto_atTop_of_forall_eventually_le_setIntegral_ball
      (g := fun n ↦ ω.floerEnergyDensity Ks Kt (u n))
      (e := fun n ↦ ω.floerEnergyDensity Ks Kt (u n)) hδ (measure_singleton z₀)
      ⟨1, one_pos, measure_ball_lt_top.ne⟩ (fun A ↦ ⟨A, fun _ _ _ h ↦ h⟩) hconc
  -- Rescaling there gives the bubble.
  obtain ⟨J₀, hJ₀z⟩ := hJ₀ z₀ (hΩU hz₀)
  have hΩ' (x : M) : Ω ×ˢ (extChartAt I x).target ⊆ U ×ˢ (extChartAt I x).target :=
    prod_mono hΩU subset_rfl
  obtain ⟨_, -, hbub⟩ := hω.exists_pos_forall_exists_rescale_ofReal_le_lintegral_eval₂ hK he
    he_inj hΩ hz₀ (fun x hx ↦ (hJ x hx).mono (hΩ' x)) (fun x hx ↦ (hXs x hx).mono (hΩ' x))
    (fun x hx ↦ (hXt x hx).mono (hΩ' x)) (fun z hz ↦ hJt z (hΩU hz)) hc
    (fun z hz ↦ hJc z (hΩU hz)) (fun z hz ↦ hBs z (hΩU hz)) (fun z hz ↦ hBt z (hΩU hz)) hJ₀z
  obtain ⟨φ₂, c', ε, v, hφ₂, hε, hc', hε0, hconv, hv, hvK, hhol, hne, -, harea⟩ :=
    hbub (u := fun n ↦ u (φ₁ n)) (fun n ↦ hu _) (fun n ↦ huK _) (fun n ↦ hρ _)
      (fun n ↦ hsol _) hy hblow
  have hhol' (w : ℝ × ℝ) : mfderiv 𝓘(ℝ, ℝ × ℝ) I v w stdComplexLineImag =
      J z₀ (v w) (mfderiv 𝓘(ℝ, ℝ × ℝ) I v w stdComplexLineReal) :=
    (hhol w).trans (hJ₀z _ _).symm
  exact ⟨φ₁ ∘ φ₂, c', ε, v, hφ₁.comp hφ₂, hε, hc', hε0, hconv, hv, hvK, hhol',
    hκq z₀ (hΩU hz₀) (hv.of_le (by simp)) hvK hhol' hne, harea⟩

/-- **Quanta and bubbles on closed discs of an open domain, in a closed manifold.** Let `U` be an
open subset of the domain, and let the structures `J(z, x)` and the Hamiltonian vector fields of
`K_s` and `K_t`, read in the chart at every point of the compact manifold `M`, be `C¹` on
`U × (extChartAt I x).target`, with each frozen structure `J(z, ·)`, `z ∈ U`, a smooth almost
complex structure tamed by `ω`. Let `e : M → F` be an injective `C¹` map for which the structures
are uniformly tame and the pushforwards of the Hamiltonian vector fields bounded over every compact
subset of `U`. Then every point `z ∈ U` is the centre of a closed disc of radius `r z > 0` in `U`,
and there is a quantum `κ z > 0` such that energy at least `δ > 0` concentrating at `z` along
smooth Floer solutions on the open disc of radius `r z` produces a bubble at `z`: a smooth plane,
holomorphic for the frozen structure `J(z, ·)`, whose area is at least `κ z` and at most the lower
limit of the energies of the discs about `z`. This is the bubble at an energy concentration point
(`exists_forall_pos_forall_exists_rescale_ofReal_le_lintegral_eval₂_of_concentration`), applied on
the compact disc about `z`, where the structures are uniformly tame and the vector fields bounded;
it serves domains, such as the pair of pants, that are open but not compact. -/
theorem exists_forall_closedBall_subset_forall_exists_rescale_of_concentration [CompactSpace M]
    (hω : ω.IsNondegenerate) (hU : IsOpen U)
    (hJ : ∀ x, ContDiffOn ℝ 1 (Floer.almostComplexInChartAt I x J) (U ×ˢ (extChartAt I x).target))
    (hXs : ∀ x,
      ContDiffOn ℝ 1 (ω.hamiltonianVectorFieldInChartAt x Ks) (U ×ˢ (extChartAt I x).target))
    (hXt : ∀ x,
      ContDiffOn ℝ 1 (ω.hamiltonianVectorFieldInChartAt x Kt) (U ×ˢ (extChartAt I x).target))
    (hJt : ∀ z ∈ U, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (hJ₀ : ∀ z ∈ U, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J z x v = J₀ x v)
    (hJc : ∀ D, IsCompact D → D ⊆ U → ∃ c > 0, ∀ z ∈ D, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hB : ∀ D, IsCompact D → D ⊆ U → ∃ B, ∀ z ∈ D, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks z) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ r κ : ℝ × ℝ → ℝ, ∀ z ∈ U, 0 < r z ∧ closedBall z (r z) ⊆ U ∧ 0 < κ z ∧
      ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃δ : ℝ⦄, 0 < δ →
      (∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n) (ball z (r z))) →
      (∀ n, ∀ y ∈ ball z (r z), IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J y (u n y)) (ω.perturbedMFDeriv Ks Kt (u n) y).toLinearMap) →
      (∀ ρ > 0, ∀ᶠ n in atTop,
        δ ≤ ∫ y in ball z ρ ∩ ball z (r z), ω.floerEnergyDensity Ks Kt (u n) y) →
      ∃ (φ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w : ℝ × ℝ → M), StrictMono φ ∧
        (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z) ∧ Tendsto ε atTop (𝓝 0) ∧
        TendstoLocallyUniformly (fun n y ↦ e (u (φ n) (c' n + ε n • y))) (e ∘ w) atTop ∧
        ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) w ∧
        (∀ y, mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag =
          J z (w y) (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)) ∧
        ENNReal.ofReal (κ z) ≤ ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ∧
        ∀ ρ > 0, ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ≤
          liminf (fun n ↦ ∫⁻ y in ball z ρ,
            ENNReal.ofReal (ω.floerEnergyDensity Ks Kt (u (φ n)) y)) atTop := by
  have hr : ∀ z ∈ U, ∃ r > 0, closedBall z r ⊆ U := fun z hz ↦
    nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hz)
  choose! r hr0 hrU using hr
  -- On the compact disc about `z`, the structures are uniformly tame and the Hamiltonian vector
  -- fields bounded, so the bubble theorem at an energy concentration point applies there.
  have hbub (z : ℝ × ℝ) (hz : z ∈ U) :=
    have hc := hJc _ (isCompact_closedBall z (r z)) (hrU z hz)
    have hBz := hB _ (isCompact_closedBall z (r z)) (hrU z hz)
    have hsub (x : M) : closedBall z (r z) ×ˢ (extChartAt I x).target ⊆
        U ×ˢ (extChartAt I x).target :=
      prod_mono (hrU z hz) subset_rfl
    hω.exists_forall_pos_forall_exists_rescale_ofReal_le_lintegral_eval₂_of_concentration
      (U := closedBall z (r z)) isCompact_univ (fun x _ ↦ he.mdifferentiable one_ne_zero x)
      he_inj.injOn (fun x _ ↦ (hJ x).mono (hsub x)) (fun x _ ↦ (hXs x).mono (hsub x))
      (fun x _ ↦ (hXt x).mono (hsub x)) (fun y hy ↦ hJt y (hrU z hz hy))
      hc.choose_spec.1 (fun y hy x _ v ↦ hc.choose_spec.2 y hy x v)
      (fun y hy x _ ↦ (hBz.choose_spec y hy x).1) (fun y hy x _ ↦ (hBz.choose_spec y hy x).2)
      (fun y hy ↦ hJ₀ y (hrU z hz hy))
  choose! κ hκ hκbub using hbub
  refine ⟨r, fun z ↦ κ z z, fun z hz ↦ ⟨hr0 z hz, hrU z hz, hκ z hz z,
    fun u δ hδ hu hfl hconc ↦ ?_⟩⟩
  have hballU : ball z (r z) ⊆ U := ball_subset_closedBall.trans (hrU z hz)
  obtain ⟨φ, c', ε, w, hφ, hε, hc', hε0, hconv, hw, -, hhol, hκw, hle⟩ :=
    hκbub z hz isOpen_ball ball_subset_closedBall (mem_ball_self (hr0 z hz)) hδ hu
      (fun _ ↦ mapsTo_univ _ _)
      (fun n ↦ ω.continuousOn_floerEnergyDensity_of_continuousOn_inChartAt isOpen_ball
        ((hu n).of_le (by simp))
        (fun α ↦ (hXs α).continuousOn.mono (prod_mono hballU subset_rfl))
        (fun α ↦ (hXt α).continuousOn.mono (prod_mono hballU subset_rfl))) hfl hconc
  exact ⟨φ, c', ε, w, hφ, hε, hc', hε0, hconv, hw, hhol, hκw, hle⟩

omit [T2Space M] in
/-- The rescaling theorem over converging parameters, in a closed manifold, for data given on an
open set `W` of parameters and domain points, with the structures tamed by `ω` on `W` but uniformly
tame, and the Hamiltonian vector fields bounded, only over compact subsets of `W`. If the energy
densities of smooth solutions `uₙ` on `Ω` for parameters `pₙ → p₀` blow up at points `yₙ → z₀`,
where `(p₀, z₀) ∈ W` and `J_{p₀}(z₀, ·)` is a smooth structure `J₀`, then a subsequence rescaled at
centres `cₙ → z₀` by scales `εₙ → 0` converges to a smooth, nonconstant `J₀`-holomorphic plane,
whose area is at most the lower limit of the energies of the discs about `z₀`. The rescaling
theorem applies on a ball about `(p₀, z₀)` whose closure is a compact subset of `W`, to the
solutions whose parameters have entered it. -/
private theorem exists_rescale_tendstoLocallyUniformly_comp_of_isOpen_parametric [CompactSpace M]
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Ks Kt : P → ℝ × ℝ → M → ℝ} {W : Set (P × (ℝ × ℝ))} (hω : ω.IsNondegenerate) (hW : IsOpen W)
    (hJ : ∀ x, ContDiffOn ℝ 1 (Floer.almostComplexInChartAt I x (uncurry J))
      (W ×ˢ (extChartAt I x).target))
    (hXs : ∀ x, ContDiffOn ℝ 1 (ω.hamiltonianVectorFieldInChartAt x (uncurry Ks))
      (W ×ˢ (extChartAt I x).target))
    (hXt : ∀ x, ContDiffOn ℝ 1 (ω.hamiltonianVectorFieldInChartAt x (uncurry Kt))
      (W ×ˢ (extChartAt I x).target))
    (hJt : ∀ q ∈ W, ∀ x, (hω.symplecticFormAt x).Tames (J q.1 q.2 x))
    (hJc : ∀ L, IsCompact L → L ⊆ W → ∃ c > 0, ∀ q ∈ L, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J q.1 q.2 x v))
    (hB : ∀ L, IsCompact L → L ⊆ W → ∃ B, ∀ q ∈ L, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks q.1 q.2) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt q.1 q.2) x)‖ ≤ B)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) {p₀ : P} {z₀ : ℝ × ℝ}
    {Ω : Set (ℝ × ℝ)} {p : ℕ → P} {u : ℕ → ℝ × ℝ → M} {y : ℕ → ℝ × ℝ}
    {J₀ : SmoothAlmostComplexStructure I M} (hW₀ : (p₀, z₀) ∈ W)
    (hJ₀ : ∀ x v, J p₀ z₀ x v = J₀ x v) (hΩ : IsOpen Ω) (hz₀ : z₀ ∈ Ω)
    (hp : Tendsto p atTop (𝓝 p₀)) (hu : ∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n) Ω)
    (hsol : ∀ n, ∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (p n) y (u n y)) (ω.perturbedMFDeriv (Ks (p n)) (Kt (p n)) (u n) y).toLinearMap)
    (hy : Tendsto y atTop (𝓝 z₀))
    (hblow : Tendsto (fun n ↦ ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) (y n)) atTop
      atTop) :
    ∃ (φ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w : ℝ × ℝ → M), StrictMono φ ∧
      (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z₀) ∧ Tendsto ε atTop (𝓝 0) ∧
      TendstoLocallyUniformly (fun n y ↦ e (u (φ n) (c' n + ε n • y))) (e ∘ w) atTop ∧
      ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) w ∧
      (∀ y, mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag =
        J₀ (w y) (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)) ∧ (∃ y y', w y ≠ w y') ∧
      ∀ r > 0, ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ≤
        liminf (fun n ↦ ∫⁻ y in ball z₀ r,
          ENNReal.ofReal (ω.floerEnergyDensity (Ks (p (φ n))) (Kt (p (φ n))) (u (φ n)) y))
          atTop := by
  have : T2Space M := .of_injective_continuous he_inj he.continuous
  -- A ball `V` about `(p₀, z₀)` whose closure is a compact subset of `W`, on which the structures
  -- are uniformly tame and the vector fields bounded, and whose domain factor lies in `Ω`.
  obtain ⟨r, hr, hrW⟩ := nhds_basis_closedBall.mem_iff.1 (hW.mem_nhds hW₀)
  obtain ⟨r', hr', hr'Ω⟩ := Metric.isOpen_iff.1 hΩ z₀ hz₀
  set ρ := min r r'
  have hρ : 0 < ρ := lt_min hr hr'
  have hVr : ball (p₀, z₀) ρ ⊆ closedBall (p₀, z₀) r :=
    (ball_subset_ball (min_le_left r r')).trans ball_subset_closedBall
  have hVW : ball (p₀, z₀) ρ ⊆ W := hVr.trans hrW
  have hUΩ : ball z₀ ρ ⊆ Ω := (ball_subset_ball (min_le_right r r')).trans hr'Ω
  obtain ⟨c, hc, hJc'⟩ := hJc _ (isCompact_closedBall (p₀, z₀) r) hrW
  obtain ⟨B, hB'⟩ := hB _ (isCompact_closedBall (p₀, z₀) r) hrW
  -- From some index `N` on, the parameters lie within `ρ` of `p₀`.
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hp.eventually (ball_mem_nhds p₀ hρ))
  have hmem (n : ℕ) (z : ℝ × ℝ) (hz : z ∈ ball z₀ ρ) : (p (n + N), z) ∈ ball (p₀, z₀) ρ := by
    rw [← ball_prod_same]
    exact ⟨hN _ (Nat.le_add_left N n), hz⟩
  have hsub (x : M) : ball (p₀, z₀) ρ ×ˢ (extChartAt I x).target ⊆ W ×ˢ (extChartAt I x).target :=
    prod_mono hVW subset_rfl
  obtain ⟨_, -, hbub⟩ := hω.exists_pos_forall_exists_rescale_ofReal_le_lintegral_eval₂_parametric
    isCompact_univ (fun x _ ↦ he.mdifferentiable one_ne_zero x) he_inj.injOn isOpen_ball
    isOpen_ball (mem_ball_self hρ) (mem_ball_self hρ) (fun x _ ↦ (hJ x).mono (hsub x))
    (fun x _ ↦ (hXs x).mono (hsub x)) (fun x _ ↦ (hXt x).mono (hsub x))
    (fun q hq ↦ hJt q (hVW hq)) hc (fun q hq x _ ↦ hJc' q (hVr hq) x)
    (fun q hq x _ ↦ (hB' q (hVr hq) x).1) (fun q hq x _ ↦ (hB' q (hVr hq) x).2) hJ₀
  -- Rescaling the solutions from the index `N` on, on the ball about `z₀`.
  have hNt := tendsto_add_atTop_nat N
  obtain ⟨φ, c', ε, w, hφ, hε, hc', hε0, hconv, hw, -, hhol, hne, -, harea⟩ :=
    hbub (p := fun n ↦ p (n + N)) (u := fun n ↦ u (n + N)) (hp.comp hNt) hmem
      (fun n ↦ (hu _).mono hUΩ) (fun _ ↦ mapsTo_univ _ _)
      (fun n ↦ ω.continuousOn_floerEnergyDensity_of_continuousOn_inChartAt isOpen_ball
        (((hu _).mono hUΩ).of_le (by simp))
        (fun α ↦ continuousOn_hamiltonianVectorFieldInChartAt_of_uncurry (hXs α).continuousOn
          fun q hq ↦ ⟨hVW (hmem n q.1 hq.1), hq.2⟩)
        (fun α ↦ continuousOn_hamiltonianVectorFieldInChartAt_of_uncurry (hXt α).continuousOn
          fun q hq ↦ ⟨hVW (hmem n q.1 hq.1), hq.2⟩))
      (fun n z hz ↦ hsol _ z (hUΩ hz)) (hy.comp hNt) (hblow.comp hNt)
  exact ⟨fun n ↦ φ n + N, c', ε, w, (strictMono_id.add_const N).comp hφ, hε, hc', hε0, hconv, hw,
    hhol, hne, harea⟩

omit [T2Space M] in
/-- **A bubble at every energy concentration point of a family, in a closed manifold.** Let the
structures `J_p(z, x)` and the Hamiltonian vector fields of `K_{s,p}` and `K_{t,p}` depend on a
parameter `p` of a finite-dimensional normed space `P` and, read in the chart at every point of the
compact manifold `M`, be `C¹` jointly in `(p, z)` and the chart coordinate on `W × (chart target)`
for an open set `W ⊆ P × (ℝ × ℝ)`, with `J_p(z, x)` tamed by `ω` for `(p, z) ∈ W`. Let `e : M → F`
be an injective `C¹` map for which the structures are uniformly tame and the pushforwards of the
Hamiltonian vector fields bounded over every compact subset of `W`. There are quanta
`κ p z > 0` with the following property. Let `uₙ` be smooth solutions of the Floer equation for
the data `K_{pₙ}`, `J_{pₙ}` on an open set `Ω`, with parameters `pₙ → p₀`, and suppose that energy
at least `δ > 0` concentrates at `z₀ ∈ Ω`, where `(p₀, z₀) ∈ W` and the frozen structure
`J_{p₀}(z₀, ·)` is a smooth almost complex structure. Then there are a subsequence `φ`, centres
`cₙ → z₀`, scales `εₙ > 0` with `εₙ → 0`, and a smooth plane `w : ℝ × ℝ → M`, holomorphic for
`J_{p₀}(z₀, ·)`, such that the rescaled maps `y ↦ u_{φ n}(cₙ + εₙ y)` converge to `w` locally
uniformly through `e`, and the area `∫ ω(∂ₛw, ∂ₜw)` of `w` is at least `κ p₀ z₀` and, for every
`r > 0`, at most the lower limit of the Floer energies of the `u_{φ n}` over the disc of radius
`r` about `z₀`.

The quantum `κ p₀ z₀` depends only on `ω` and the frozen structure `J_{p₀}(z₀, ·)`, so it is fixed
with the data, before the sequence and its limit parameter. This is the bubble that the
compactness theorems for families of Floer data, such as the continuation and exchange families of
the pair-of-pants product, need at their bubbling points. -/
theorem
    exists_forall_pos_forall_exists_rescale_ofReal_le_lintegral_eval₂_of_concentration_parametric
    [CompactSpace M] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Ks Kt : P → ℝ × ℝ → M → ℝ} {W : Set (P × (ℝ × ℝ))} (hω : ω.IsNondegenerate) (hW : IsOpen W)
    (hJ : ∀ x, ContDiffOn ℝ 1 (Floer.almostComplexInChartAt I x (uncurry J))
      (W ×ˢ (extChartAt I x).target))
    (hXs : ∀ x, ContDiffOn ℝ 1 (ω.hamiltonianVectorFieldInChartAt x (uncurry Ks))
      (W ×ˢ (extChartAt I x).target))
    (hXt : ∀ x, ContDiffOn ℝ 1 (ω.hamiltonianVectorFieldInChartAt x (uncurry Kt))
      (W ×ˢ (extChartAt I x).target))
    (hJt : ∀ q ∈ W, ∀ x, (hω.symplecticFormAt x).Tames (J q.1 q.2 x))
    (hJc : ∀ L, IsCompact L → L ⊆ W → ∃ c > 0, ∀ q ∈ L, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J q.1 q.2 x v))
    (hB : ∀ L, IsCompact L → L ⊆ W → ∃ B, ∀ q ∈ L, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks q.1 q.2) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt q.1 q.2) x)‖ ≤ B)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ κ : P → ℝ × ℝ → ℝ, (∀ p z, 0 < κ p z) ∧
      ∀ ⦃p₀ : P⦄ ⦃z₀ : ℝ × ℝ⦄ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃δ : ℝ⦄,
      (p₀, z₀) ∈ W → (∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J p₀ z₀ x v = J₀ x v) →
      IsOpen Ω → z₀ ∈ Ω → 0 < δ → Tendsto p atTop (𝓝 p₀) →
      (∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n) Ω) →
      (∀ n, ∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p n) y (u n y))
        (ω.perturbedMFDeriv (Ks (p n)) (Kt (p n)) (u n) y).toLinearMap) →
      (∀ r > 0, ∀ᶠ n in atTop,
        δ ≤ ∫ y in ball z₀ r ∩ Ω, ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y) →
      ∃ (φ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w : ℝ × ℝ → M), StrictMono φ ∧
        (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z₀) ∧ Tendsto ε atTop (𝓝 0) ∧
        TendstoLocallyUniformly (fun n y ↦ e (u (φ n) (c' n + ε n • y))) (e ∘ w) atTop ∧
        ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) w ∧
        (∀ y, mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag =
          J p₀ z₀ (w y) (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)) ∧
        ENNReal.ofReal (κ p₀ z₀) ≤ ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ∧
        ∀ r > 0, ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ≤
          liminf (fun n ↦ ∫⁻ y in ball z₀ r,
            ENNReal.ofReal (ω.floerEnergyDensity (Ks (p (φ n))) (Kt (p (φ n))) (u (φ n)) y))
            atTop := by
  have : T2Space M := .of_injective_continuous he_inj he.continuous
  -- The quanta of the frozen structures that are smooth, at the points of `W`.
  obtain ⟨κ, hκ, hκq⟩ := exists_forall_pos_forall_ofReal_le_lintegral_eval₂_of_ne
    (J := fun q : P × (ℝ × ℝ) ↦ J q.1 q.2)
    (U := {q | q ∈ W ∧ ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J q.1 q.2 x v = J₀ x v})
    hω isCompact_univ (fun q hq ↦ hJt q hq.1) fun q hq ↦ hq.2
  refine ⟨fun p z ↦ κ (p, z), fun p z ↦ hκ _,
    fun p₀ z₀ Ω p u δ hW₀ hJ₀ hΩ hz₀ hδ hp hu hsol hconc ↦ ?_⟩
  -- Energy concentration forces the energy densities to blow up along a subsequence at points
  -- converging to `z₀`; the Haar instance on `ℝ × ℝ` makes `z₀` a null point.
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  obtain ⟨φ₁, hφ₁, y, -, hy, hblow⟩ :=
    exists_strictMono_tendsto_atTop_of_forall_eventually_le_setIntegral_ball
      (g := fun n ↦ ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n))
      (e := fun n ↦ ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n)) hδ (measure_singleton z₀)
      ⟨1, one_pos, measure_ball_lt_top.ne⟩ (fun A ↦ ⟨A, fun _ _ _ h ↦ h⟩) hconc
  -- Rescaling there gives the bubble.
  obtain ⟨J₀, hJ₀z⟩ := hJ₀
  obtain ⟨φ₂, c', ε, w, hφ₂, hε, hc', hε0, hconv, hw, hhol, hne, harea⟩ :=
    exists_rescale_tendstoLocallyUniformly_comp_of_isOpen_parametric hω hW hJ hXs hXt hJt hJc hB
      he he_inj hW₀ hJ₀z hΩ hz₀ (hp.comp hφ₁.tendsto_atTop) (fun n ↦ hu _) (fun n ↦ hsol _) hy
      hblow
  have hhol' (z : ℝ × ℝ) : mfderiv 𝓘(ℝ, ℝ × ℝ) I w z stdComplexLineImag =
      J p₀ z₀ (w z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I w z stdComplexLineReal) :=
    (hhol z).trans (hJ₀z _ _).symm
  exact ⟨φ₁ ∘ φ₂, c', ε, w, hφ₁.comp hφ₂, hε, hc', hε0, hconv, hw, hhol',
    hκq (p₀, z₀) ⟨hW₀, J₀, hJ₀z⟩ (hw.of_le (by simp)) (fun _ ↦ mem_univ _) hhol' hne, harea⟩

/-- **Gromov–Floer compactness in a manifold with a bubble at every bubbling point.** In the
setting of the compactness theorem with masses (in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset_of_mapsTo`),
let moreover every frozen structure `J(z, ·)`, `z ∈ D`, be a smooth almost complex structure. There
are `δ > 0` and quanta `κ z > 0` such that, for smooth Floer solutions `uₙ` on an open set
`Ω ⊆ D` with values in `K` and energy at most `A`, the subsequence `φ`, the bubbling points `Z`,
the limit `v` and the masses `m` of that theorem can be chosen so that, besides its conclusions,
every bubbling point `z ∈ Z` carries a bubble: there are a further subsequence `ψ`, centres
`cₙ → z`, scales `εₙ > 0` with `εₙ → 0` and a smooth plane `w : ℝ × ℝ → K`, holomorphic for the
frozen structure `J(z, ·)`, such that the rescaled maps `y ↦ u_{φ (ψ n)}(cₙ + εₙ y)` converge to
`w` locally uniformly through `e`, and the area `∫ ω(∂ₛw, ∂ₜw)` of `w` lies between `κ z` and the
mass `m z` lost at `z`. -/
theorem exists_pos_forall_exists_rescale_lintegral_eval₂_le_subseq_off_finset_of_mapsTo
    (hω : ω.IsNondegenerate) (hU : IsOpen U) (hDU : D ⊆ U) (hD : IsCompact D) (hK : IsCompact K)
    (hJ : ∀ x ∈ K,
      ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I x J) (U ×ˢ (extChartAt I x).target))
    (hXs : ∀ x ∈ K,
      ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt x Ks) (U ×ˢ (extChartAt I x).target))
    (hXt : ∀ x ∈ K,
      ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt x Kt) (U ×ˢ (extChartAt I x).target))
    (hJt : ∀ z ∈ D, ∀ y, (hω.symplecticFormAt y).Tames (J z y))
    (he : ∀ x ∈ K, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : InjOn e K) {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ D, ∀ x ∈ K, ∀ v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hBs : ∀ z ∈ D, ∀ x ∈ K, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks z) x)‖ ≤ B)
    (hBt : ∀ z ∈ D, ∀ x ∈ K, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B)
    (hJ₀ : ∀ z ∈ D, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J z x v = J₀ x v) :
    ∃ δ > 0, ∃ κ : ℝ × ℝ → ℝ, (∀ z, 0 < κ z) ∧
      ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃A : ℝ⦄, IsOpen Ω → Ω ⊆ D →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) Ω) → (∀ k, MapsTo (u k) Ω K) →
      (∀ k, ∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (u k y))
        (ω.perturbedMFDeriv Ks Kt (u k) y).toLinearMap) →
      (∀ k, ContinuousOn (ω.floerEnergyDensity Ks Kt (u k)) Ω) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity Ks Kt (u k)) Ω) →
      (∀ k, ∫ y in Ω, ω.floerEnergyDensity Ks Kt (u k) y ≤ A) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ), StrictMono φ ∧
        ↑Z ⊆ Ω ∧
        (∀ z ∈ Z, ∀ r > 0, ∀ᶠ n in atTop,
          δ ≤ ∫ y in ball z r ∩ Ω, ω.floerEnergyDensity Ks Kt (u (φ n)) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (Ω \ ↑Z) ∧ MapsTo v (Ω \ ↑Z) K ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop (Ω \ ↑Z) ∧
        (∀ y ∈ Ω \ ↑Z, Tendsto (fun n ↦ u (φ n) y) atTop (𝓝 (v y))) ∧
        (∀ α ∈ K, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop ((Ω \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ Ω \ ↑Z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
          (ω.perturbedMFDeriv Ks Kt v y).toLinearMap) ∧
        TendstoLocallyUniformlyOn (fun n ↦ ω.floerEnergyDensity Ks Kt (u (φ n)))
          (ω.floerEnergyDensity Ks Kt v) atTop (Ω \ ↑Z) ∧
        IntegrableOn (ω.floerEnergyDensity Ks Kt v) (Ω \ ↑Z) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0,
          Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity Ks Kt (u (φ n)) y) atTop
            (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity Ks Kt v y))) ∧
        (∫ y in Ω \ ↑Z, ω.floerEnergyDensity Ks Kt v y) + ∑ z ∈ Z, m z ≤ A ∧
        ∀ z ∈ Z, ∃ (ψ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w : ℝ × ℝ → M), StrictMono ψ ∧
          (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z) ∧ Tendsto ε atTop (𝓝 0) ∧
          TendstoLocallyUniformly (fun n y ↦ e (u (φ (ψ n)) (c' n + ε n • y))) (e ∘ w) atTop ∧
          ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) w ∧ (∀ y, w y ∈ K) ∧
          (∀ y, mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag =
            J z (w y) (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)) ∧
          ENNReal.ofReal (κ z) ≤ ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ∧
          ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ≤ ENNReal.ofReal (m z) := by
  obtain ⟨δ, hδ, hacc⟩ :=
    hω.exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset_of_mapsTo
      hU hDU hD hK hJ hXs hXt hJt he he_inj hc hJc hBs hBt
  have hDU' (x : M) : D ×ˢ (extChartAt I x).target ⊆ U ×ˢ (extChartAt I x).target :=
    prod_mono hDU subset_rfl
  obtain ⟨κ, hκ, hbub⟩ :=
    hω.exists_forall_pos_forall_exists_rescale_ofReal_le_lintegral_eval₂_of_concentration hK he
      he_inj (fun x hx ↦ ((hJ x hx).of_le one_le_two).mono (hDU' x))
      (fun x hx ↦ ((hXs x hx).of_le one_le_two).mono (hDU' x))
      (fun x hx ↦ ((hXt x hx).of_le one_le_two).mono (hDU' x)) hJt hc hJc hBs hBt hJ₀
  refine ⟨δ, hδ, κ, hκ, fun Ω u A hΩ hΩD hu huK hfl hcont hint hA ↦ ?_⟩
  obtain ⟨φ, Z, v, m, hφ, hZΩ, hconc, hv, hvK, hconv, hpt, hdconv, hveq, hdens, hint_v, hδm, hm,
    hmA⟩ := hacc hΩ hΩD hu huK hfl hcont hint hA
  refine ⟨φ, Z, v, m, hφ, hZΩ, hconc, hv, hvK, hconv, hpt, hdconv, hveq, hdens, hint_v, hδm, hm,
    hmA, fun z hz ↦ ?_⟩
  obtain ⟨ψ, c', ε, w, hψ, hε, hc', hε0, hwconv, hw, hwK, hhol, hκw, hwle⟩ :=
    hbub hΩ hΩD (hZΩ hz) hδ (fun n ↦ hu (φ n)) (fun n ↦ huK _)
      (fun n ↦ hcont _) (fun n ↦ hfl _) (hconc z hz)
  refine ⟨ψ, c', ε, w, hψ, hε, hc', hε0, hwconv, hw, hwK, hhol, hκw, ?_⟩
  -- On small discs about `z`, the energies along `φ ∘ ψ` converge to `m z` plus the energy of `v`
  -- on the punctured disc, which tends to zero with the radius.
  obtain ⟨r₀, hr₀, -, hr₀S⟩ :=
    exists_pos_ball_subset_and_ball_sdiff_singleton_subset_sdiff hΩ Z.finite_toSet (hZΩ hz)
  exact le_ofReal_of_tendsto_setIntegral_ball hΩ (hZΩ hz) hr₀ (hint_v.mono_set hr₀S)
    (fun n ↦ hint _) (fun n y hy ↦ floerEnergyDensity_nonneg hω (hJt y (hΩD hy) _) (hfl _ y hy))
    ((hm z hz).mono fun r hr ↦ hr.comp hψ.tendsto_atTop) hwle

end IsNondegenerate

end TauCeti.SmoothTwoForm
