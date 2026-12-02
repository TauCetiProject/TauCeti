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
* **The area of a bubble is at most the mass lost** (in the namespace
  `TauCeti.SmoothTwoForm.IsNondegenerate`,
  `le_ofReal_of_tendsto_setIntegral_floerEnergyDensity_ball`, and with the bubble,
  `exists_forall_pos_forall_exists_rescale_ofReal_le_lintegral_eval₂_le_of_concentration`).
  When the energies of small discs about `z₀` converge to a mass `m` plus the energy of a limit `v`
  on the punctured disc, the area of the bubble at `z₀` is at most `m`.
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
`J(z, ·)`-holomorphic planes with values in the compact set `K` below by `κ z > 0`. -/
private theorem exists_forall_pos_forall_ofReal_le_lintegral_eval₂_of_ne
    (hω : ω.IsNondegenerate) (hK : IsCompact K)
    (hJt : ∀ z ∈ U, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (hJ₀ : ∀ z ∈ U, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J z x v = J₀ x v) :
    ∃ κ : ℝ × ℝ → ℝ, (∀ z, 0 < κ z) ∧ ∀ z ∈ U, ∀ ⦃v : ℝ × ℝ → M⦄,
      ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 v → (∀ w, v w ∈ K) →
      (∀ w, mfderiv 𝓘(ℝ, ℝ × ℝ) I v w stdComplexLineImag =
        J z (v w) (mfderiv 𝓘(ℝ, ℝ × ℝ) I v w stdComplexLineReal)) → (∃ w w', v w ≠ v w') →
      ENNReal.ofReal (κ z) ≤ ∫⁻ w, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (v w)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I v w stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I v w stdComplexLineImag)) := by
  have hquant (z : ℝ × ℝ) : ∃ κ > 0, z ∈ U → ∀ ⦃v : ℝ × ℝ → M⦄, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 v →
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

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- **The area found at a bubbling point is at most the mass lost there.** Let `uₙ` be Floer
solutions on an open set `Ω` for structures tamed by `ω`, with integrable energy densities on `Ω`,
let `z ∈ Ω`, and let `v` have integrable energy density on `Ω` off a finite set `Z`. If the
energies of `uₙ` over small discs about `z` converge to `m` plus the energy of `v` over the
punctured disc, then every `a` bounded by the lower limits of the energies of the discs about `z`,
such as the area of a bubble at `z`, is at most `m`. This is
`TauCeti.le_ofReal_of_tendsto_setIntegral_ball` on a small disc about `z` that, punctured at `z`,
avoids `Z`. -/
theorem le_ofReal_of_tendsto_setIntegral_floerEnergyDensity_ball (hω : ω.IsNondegenerate)
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {Z : Finset (ℝ × ℝ)} {z : ℝ × ℝ} (hz : z ∈ Ω)
    {v : ℝ × ℝ → M} (hint : IntegrableOn (ω.floerEnergyDensity Ks Kt v) (Ω \ ↑Z))
    (hJt : ∀ y ∈ Ω, ∀ x, (hω.symplecticFormAt x).Tames (J y x)) {u : ℕ → ℝ × ℝ → M}
    (hintu : ∀ n, IntegrableOn (ω.floerEnergyDensity Ks Kt (u n)) Ω)
    (hfl : ∀ n, ∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (u n y))
      (ω.perturbedMFDeriv Ks Kt (u n) y).toLinearMap) {m : ℝ}
    (hm : ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity Ks Kt (u n) y)
      atTop (𝓝 (m + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity Ks Kt v y))) {a : ENNReal}
    (ha : ∀ ρ > 0, a ≤ liminf (fun n ↦ ∫⁻ y in ball z ρ,
      ENNReal.ofReal (ω.floerEnergyDensity Ks Kt (u n) y)) atTop) :
    a ≤ ENNReal.ofReal m := by
  obtain ⟨r, hr, -, hrZ⟩ :=
    exists_pos_ball_subset_and_ball_sdiff_singleton_subset_sdiff hΩ Z.finite_toSet hz
  exact le_ofReal_of_tendsto_setIntegral_ball hΩ hz hr (hint.mono_set hrZ) hintu
    (fun n y hy ↦ floerEnergyDensity_nonneg hω (hJt y hy _) (hfl n y hy)) hm ha

/-- **A bubble at every energy concentration point, of area at most the mass lost there.** In the
setting of the bubble at an energy concentration point
(`exists_forall_pos_forall_exists_rescale_ofReal_le_lintegral_eval₂_of_concentration`), there are
quanta `κ z > 0` with the following property. Let `uₙ` be smooth solutions of the Floer equation on
an open set `Ω ⊆ U`, with values in `K` and continuous energy densities, at a point `z₀ ∈ Ω` of
which energy at least `δ > 0` concentrates, and suppose that the energies of `uₙ` over small discs
about `z₀` converge to `m` plus the energy over the punctured disc of a map `v` whose energy
density is integrable on `Ω \ Z` for a finite set `Z`. Then there are a subsequence `φ`, centres
`cₙ → z₀`, scales `εₙ > 0` with `εₙ → 0`, and a smooth plane `w : ℝ × ℝ → K`, holomorphic for
`J(z₀, ·)`, such that the rescaled maps `y ↦ u_{φ n}(cₙ + εₙ y)` converge to `w` locally uniformly
through `e`, and the area `∫ ω(∂ₛw, ∂ₜw)` of `w` lies between `κ z₀` and `m`
(`le_ofReal_of_tendsto_setIntegral_floerEnergyDensity_ball`). -/
theorem exists_forall_pos_forall_exists_rescale_ofReal_le_lintegral_eval₂_le_of_concentration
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
      ∀ ⦃z₀ : ℝ × ℝ⦄ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃δ : ℝ⦄ ⦃Z : Finset (ℝ × ℝ)⦄
        ⦃v : ℝ × ℝ → M⦄ ⦃m : ℝ⦄, IsOpen Ω → Ω ⊆ U →
      z₀ ∈ Ω → 0 < δ → (∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n) Ω) →
      (∀ n, MapsTo (u n) Ω K) → (∀ n, ContinuousOn (ω.floerEnergyDensity Ks Kt (u n)) Ω) →
      (∀ n, ∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (u n y))
        (ω.perturbedMFDeriv Ks Kt (u n) y).toLinearMap) →
      (∀ r > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z₀ r ∩ Ω, ω.floerEnergyDensity Ks Kt (u n) y) →
      IntegrableOn (ω.floerEnergyDensity Ks Kt v) (Ω \ ↑Z) →
      (∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z₀ ε, ω.floerEnergyDensity Ks Kt (u n) y)
        atTop (𝓝 (m + ∫ y in ball z₀ ε \ {z₀}, ω.floerEnergyDensity Ks Kt v y))) →
      ∃ (φ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w : ℝ × ℝ → M), StrictMono φ ∧
        (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z₀) ∧ Tendsto ε atTop (𝓝 0) ∧
        TendstoLocallyUniformly (fun n y ↦ e (u (φ n) (c' n + ε n • y))) (e ∘ w) atTop ∧
        ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) w ∧ (∀ y, w y ∈ K) ∧
        (∀ y, mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag =
          J z₀ (w y) (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)) ∧
        ENNReal.ofReal (κ z₀) ≤ ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ∧
        ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ≤ ENNReal.ofReal m := by
  obtain ⟨κ, hκ, hbub⟩ :=
    hω.exists_forall_pos_forall_exists_rescale_ofReal_le_lintegral_eval₂_of_concentration hK he
      he_inj hJ hXs hXt hJt hc hJc hBs hBt hJ₀
  refine ⟨κ, hκ, fun z₀ Ω u δ Z v m hΩ hΩU hz₀ hδ hu huK hρ hsol hconc hint hm ↦ ?_⟩
  obtain ⟨φ, c', ε, w, hφ, hε, hc', hε0, hconv, hw, hwK, hhol, hκw, hwle⟩ :=
    hbub hΩ hΩU hz₀ hδ hu huK hρ hsol hconc
  -- On a closed disc about `z₀` in `Ω` the energy densities are continuous, hence integrable.
  obtain ⟨r, hr, hrΩ⟩ := nhds_basis_closedBall.mem_iff.1 (hΩ.mem_nhds hz₀)
  have hbΩ : ball z₀ r ⊆ Ω := ball_subset_closedBall.trans hrΩ
  exact ⟨φ, c', ε, w, hφ, hε, hc', hε0, hconv, hw, hwK, hhol, hκw,
    le_ofReal_of_tendsto_setIntegral_floerEnergyDensity_ball hω isOpen_ball (mem_ball_self hr)
      (hint.mono_set (sdiff_subset_sdiff_left hbΩ)) (fun y hy ↦ hJt y (hΩU (hbΩ hy)))
      (fun n ↦ (ContinuousOn.integrableOn_compact (isCompact_closedBall _ _)
        ((hρ (φ n)).mono hrΩ)).mono_set ball_subset_closedBall)
      (fun n y hy ↦ hsol (φ n) y (hbΩ hy)) (hm.mono fun ρ h ↦ h.comp hφ.tendsto_atTop) hwle⟩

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
    hω.exists_forall_pos_forall_exists_rescale_ofReal_le_lintegral_eval₂_le_of_concentration hK he
      he_inj (fun x hx ↦ ((hJ x hx).of_le one_le_two).mono (hDU' x))
      (fun x hx ↦ ((hXs x hx).of_le one_le_two).mono (hDU' x))
      (fun x hx ↦ ((hXt x hx).of_le one_le_two).mono (hDU' x)) hJt hc hJc hBs hBt hJ₀
  refine ⟨δ, hδ, κ, hκ, fun Ω u A hΩ hΩD hu huK hfl hcont hint hA ↦ ?_⟩
  obtain ⟨φ, Z, v, m, hφ, hZΩ, hconc, hv, hvK, hconv, hpt, hdconv, hveq, hdens, hint_v, hδm, hm,
    hmA⟩ := hacc hΩ hΩD hu huK hfl hcont hint hA
  exact ⟨φ, Z, v, m, hφ, hZΩ, hconc, hv, hvK, hconv, hpt, hdconv, hveq, hdens, hint_v, hδm, hm,
    hmA, fun z hz ↦ hbub hΩ hΩD (hZΩ hz) hδ (fun n ↦ hu (φ n)) (fun n ↦ huK _) (fun n ↦ hcont _)
      (fun n ↦ hfl _) (hconc z hz) hint_v (hm z hz)⟩

end IsNondegenerate

end TauCeti.SmoothTwoForm
