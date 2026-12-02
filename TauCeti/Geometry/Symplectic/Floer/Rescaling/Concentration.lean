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
  The same holds for families of data `K_p`, `J_p` over a finite-dimensional space of parameters
  `p`, along solutions whose parameters converge to `p₀`: the bubble is holomorphic for the
  structure `J_{p₀}(z₀, ·)` frozen at the limit parameter, and its quantum `κ (p₀, z₀)` is chosen
  before the sequence
  (`exists_forall_pos_forall_exists_rescale_ofReal_le_lintegral_eval₂_of_concentration_parametric`,
  from the rescaling theorem over converging parameters
  `IsNondegenerate.exists_pos_forall_exists_rescale_ofReal_le_lintegral_eval₂_parametric`). The
  statement for fixed data is the case of a one-point parameter space.
* **Quanta and bubbles on closed balls of an open set** (in the namespace
  `TauCeti.SmoothTwoForm.IsNondegenerate`,
  `exists_forall_closedBall_subset_forall_exists_rescale_of_concentration_parametric`).
  In a closed manifold, with the structures uniformly tame and the Hamiltonian vector fields
  bounded only over compact subsets of an open set `W` of parameters and domain points, every
  `(p₀, z) ∈ W` is the centre of a closed ball in `W` on which the previous result applies, giving
  a quantum `κ (p₀, z)` and bubbles for energy concentrating at `z` along parameters converging to
  `p₀`. For fixed data on an open domain `U`, this is
  `exists_forall_closedBall_subset_forall_exists_rescale_of_concentration`, with closed discs in
  `U`. When the energies of small discs about `z` converge to a mass `m` plus the energy of a limit
  on the punctured disc, as in the compactness theorems with masses for families, the area of the
  bubble is at most `m`
  (`exists_forall_pos_forall_exists_rescale_lintegral_eval₂_le_of_tendsto_parametric`).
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

/-- The quanta of the frozen structures: for every index `i ∈ S` at which `Jf i` is a smooth almost
complex structure tamed by `ω`, energy quantization bounds the area of nonconstant
`Jf i`-holomorphic planes with values in the compact set `K` below by `κ i > 0`. -/
private theorem exists_forall_pos_forall_ofReal_le_lintegral_eval₂_of_ne {ι : Type*}
    (hω : ω.IsNondegenerate) (hK : IsCompact K) {S : Set ι}
    {Jf : ι → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJt : ∀ i ∈ S, ∀ x, (hω.symplecticFormAt x).Tames (Jf i x))
    (hJ₀ : ∀ i ∈ S, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, Jf i x v = J₀ x v) :
    ∃ κ : ι → ℝ, (∀ i, 0 < κ i) ∧ ∀ i ∈ S, ∀ ⦃v : ℝ × ℝ → M⦄,
      ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 v → (∀ w, v w ∈ K) →
      (∀ w, mfderiv 𝓘(ℝ, ℝ × ℝ) I v w stdComplexLineImag =
        Jf i (v w) (mfderiv 𝓘(ℝ, ℝ × ℝ) I v w stdComplexLineReal)) → (∃ w w', v w ≠ v w') →
      ENNReal.ofReal (κ i) ≤ ∫⁻ w, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (v w)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I v w stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I v w stdComplexLineImag)) := by
  have hquant (i : ι) : ∃ κ > 0, i ∈ S → ∀ ⦃v : ℝ × ℝ → M⦄, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 v →
      (∀ w, v w ∈ K) → (∀ w, mfderiv 𝓘(ℝ, ℝ × ℝ) I v w stdComplexLineImag =
        Jf i (v w) (mfderiv 𝓘(ℝ, ℝ × ℝ) I v w stdComplexLineReal)) → (∃ w w', v w ≠ v w') →
      ENNReal.ofReal κ ≤ ∫⁻ w, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (v w)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I v w stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I v w stdComplexLineImag)) := by
    by_cases hi : i ∈ S
    · obtain ⟨J₀, hJ₀i⟩ := hJ₀ i hi
      have hJ₀t : ω.Tames J₀ := hω.tames_iff.2 fun x v hv ↦ by
        simpa [hJ₀i] using hJt i hi x v hv
      obtain ⟨κ, hκ, h⟩ := hJ₀t.exists_pos_forall_ofReal_le_lintegral_eval₂_of_ne hK
      exact ⟨κ, hκ, fun _ v hv hvK hhol ↦ h hv hvK fun w ↦ (hhol w).trans (hJ₀i _ _)⟩
    · exact ⟨1, one_pos, fun h ↦ absurd h hi⟩
  choose κ hκ hκq using hquant
  exact ⟨κ, hκ, fun i hi ↦ hκq i hi⟩

/-- **A bubble at every energy concentration point of a family of Floer solutions.** Let the
perturbations `K_p` and the structures `J_p(z, x)` depend on a parameter `p` of a
finite-dimensional space `P`. Read in the charts at the points of a compact set `K ⊆ M`, let the
structures and the Hamiltonian vector fields of `K_{s,p}` and `K_{t,p}` be `C¹` in `((p, z), x)` on
`W × (extChartAt I x).target` for a set `W` of parameters and domain points, with each frozen
structure `J_p(z, ·)`, `(p, z) ∈ W`, a smooth almost complex structure tamed by `ω`. Let
`e : M → F` be differentiable at the points of `K` and injective on `K`, with the structures
uniformly tame with respect to `e`, `c ‖d e v‖² ≤ ω(v, J_p(z, x) v)` with `c > 0`, and the
pushforwards `d e (X_{K_{s,p}})`, `d e (X_{K_{t,p}})` at most `B`, for `(p, z) ∈ W` and `x ∈ K`.
There are quanta `κ (p, z) > 0` with the following property. Let `uₙ` be smooth solutions of the
Floer equation for the data `K_{pₙ}`, `J_{pₙ}` on an open set `Ω` of the domain, with values in
`K` and continuous energy densities, for parameters `pₙ → p₀` with `(pₙ, z)` in the interior of `W`
for `z ∈ Ω`, and suppose that energy at least `δ > 0` concentrates at a point `z₀ ∈ Ω` with
`(p₀, z₀)` in the interior of `W`: every disc about `z₀` eventually carries energy at least `δ`.
Then there are a subsequence `φ`, centres `cₙ → z₀`, scales `εₙ > 0` with `εₙ → 0`, and a smooth
plane `v : ℝ × ℝ → K`, holomorphic for the structure `J_{p₀}(z₀, ·)` frozen at the limit parameter
and the concentration point, such that the rescaled maps `w ↦ u_{φ n}(cₙ + εₙ w)` converge to `v`
locally uniformly through `e`, and the area `∫ ω(∂ₛv, ∂ₜv)` of `v` is at least `κ (p₀, z₀)` and,
for every `r > 0`, at most the lower limit of the Floer energies of the `u_{φ n}` for the data
`K_{p_{φ n}}` over the disc of radius `r` about `z₀`. -/
theorem
    exists_forall_pos_forall_exists_rescale_ofReal_le_lintegral_eval₂_of_concentration_parametric
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (hω : ω.IsNondegenerate) (hK : IsCompact K)
    (he : ∀ x ∈ K, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : InjOn e K)
    {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Ks Kt : P → ℝ × ℝ → M → ℝ} {W : Set (P × (ℝ × ℝ))}
    (hJ : ∀ x ∈ K, ContDiffOn ℝ 1 (Floer.almostComplexInChartAt I x (uncurry J))
      (W ×ˢ (extChartAt I x).target))
    (hXs : ∀ x ∈ K, ContDiffOn ℝ 1 (ω.hamiltonianVectorFieldInChartAt x (uncurry Ks))
      (W ×ˢ (extChartAt I x).target))
    (hXt : ∀ x ∈ K, ContDiffOn ℝ 1 (ω.hamiltonianVectorFieldInChartAt x (uncurry Kt))
      (W ×ˢ (extChartAt I x).target))
    (hJt : ∀ q ∈ W, ∀ x, (hω.symplecticFormAt x).Tames (J q.1 q.2 x)) {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ q ∈ W, ∀ x ∈ K, ∀ v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J q.1 q.2 x v))
    (hBs : ∀ q ∈ W, ∀ x ∈ K, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks q.1 q.2) x)‖ ≤ B)
    (hBt : ∀ q ∈ W, ∀ x ∈ K, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt q.1 q.2) x)‖ ≤ B)
    (hJ₀ : ∀ q ∈ W, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J q.1 q.2 x v = J₀ x v) :
    ∃ κ : P × (ℝ × ℝ) → ℝ, (∀ q, 0 < κ q) ∧
      ∀ ⦃p₀ : P⦄ ⦃z₀ : ℝ × ℝ⦄ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃δ : ℝ⦄,
      (p₀, z₀) ∈ interior W → IsOpen Ω → z₀ ∈ Ω → Tendsto p atTop (𝓝 p₀) →
      (∀ n, ∀ y ∈ Ω, (p n, y) ∈ interior W) → 0 < δ →
      (∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n) Ω) → (∀ n, MapsTo (u n) Ω K) →
      (∀ n, ContinuousOn (ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n)) Ω) →
      (∀ n, ∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p n) y (u n y))
        (ω.perturbedMFDeriv (Ks (p n)) (Kt (p n)) (u n) y).toLinearMap) →
      (∀ r > 0, ∀ᶠ n in atTop,
        δ ≤ ∫ y in ball z₀ r ∩ Ω, ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y) →
      ∃ (φ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (v : ℝ × ℝ → M), StrictMono φ ∧
        (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z₀) ∧ Tendsto ε atTop (𝓝 0) ∧
        TendstoLocallyUniformly (fun n w ↦ e (u (φ n) (c' n + ε n • w))) (e ∘ v) atTop ∧
        ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) v ∧ (∀ w, v w ∈ K) ∧
        (∀ w, mfderiv 𝓘(ℝ, ℝ × ℝ) I v w stdComplexLineImag =
          J p₀ z₀ (v w) (mfderiv 𝓘(ℝ, ℝ × ℝ) I v w stdComplexLineReal)) ∧
        ENNReal.ofReal (κ (p₀, z₀)) ≤ ∫⁻ w, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (v w)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I v w stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I v w stdComplexLineImag)) ∧
        ∀ r > 0, ∫⁻ w, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (v w)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I v w stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I v w stdComplexLineImag)) ≤
          liminf (fun n ↦ ∫⁻ y in ball z₀ r,
            ENNReal.ofReal (ω.floerEnergyDensity (Ks (p (φ n))) (Kt (p (φ n))) (u (φ n)) y))
            atTop := by
  obtain ⟨κ, hκ, hκq⟩ := exists_forall_pos_forall_ofReal_le_lintegral_eval₂_of_ne hω hK
    (S := W) (Jf := fun q ↦ J q.1 q.2) hJt hJ₀
  refine ⟨κ, hκ, fun p₀ z₀ Ω p u δ hpz₀ hΩ hz₀ hp hpW hδ hu huK hρ hsol hconc ↦ ?_⟩
  -- Energy concentration forces the energy densities to blow up at points converging to `z₀`;
  -- the Haar instance on `ℝ × ℝ` makes `z₀` a null point.
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  obtain ⟨φ₁, hφ₁, y, -, hy, hblow⟩ :=
    exists_strictMono_tendsto_atTop_of_forall_eventually_le_setIntegral_ball
      (g := fun n ↦ ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n))
      (e := fun n ↦ ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n)) hδ (measure_singleton z₀)
      ⟨1, one_pos, measure_ball_lt_top.ne⟩ (fun A ↦ ⟨A, fun _ _ _ h ↦ h⟩) hconc
  -- Rescaling there gives the bubble, on the open set `interior W` of parameters and points.
  obtain ⟨J₀, hJ₀z⟩ := hJ₀ _ (interior_subset hpz₀)
  have hWi (x : M) : interior W ×ˢ (extChartAt I x).target ⊆ W ×ˢ (extChartAt I x).target :=
    prod_mono interior_subset subset_rfl
  obtain ⟨_, -, hbub⟩ := hω.exists_pos_forall_exists_rescale_ofReal_le_lintegral_eval₂_parametric
    hK he he_inj isOpen_interior hΩ hz₀ hpz₀ (fun x hx ↦ (hJ x hx).mono (hWi x))
    (fun x hx ↦ (hXs x hx).mono (hWi x)) (fun x hx ↦ (hXt x hx).mono (hWi x))
    (fun q hq ↦ hJt q (interior_subset hq)) hc (fun q hq ↦ hJc q (interior_subset hq))
    (fun q hq ↦ hBs q (interior_subset hq)) (fun q hq ↦ hBt q (interior_subset hq)) hJ₀z
  obtain ⟨φ₂, c', ε, v, hφ₂, hε, hc', hε0, hconv, hv, hvK, hhol, hne, -, harea⟩ :=
    hbub (p := fun n ↦ p (φ₁ n)) (u := fun n ↦ u (φ₁ n)) (hp.comp hφ₁.tendsto_atTop)
      (fun n ↦ hpW _) (fun n ↦ hu _) (fun n ↦ huK _) (fun n ↦ hρ _) (fun n ↦ hsol _) hy hblow
  have hhol' (w : ℝ × ℝ) : mfderiv 𝓘(ℝ, ℝ × ℝ) I v w stdComplexLineImag =
      J p₀ z₀ (v w) (mfderiv 𝓘(ℝ, ℝ × ℝ) I v w stdComplexLineReal) :=
    (hhol w).trans (hJ₀z _ _).symm
  exact ⟨φ₁ ∘ φ₂, c', ε, v, hφ₁.comp hφ₂, hε, hc', hε0, hconv, hv, hvK, hhol',
    hκq (p₀, z₀) (interior_subset hpz₀) (hv.of_le (by simp)) hvK hhol' hne, harea⟩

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
Floer energies of the `u_{φ n}` over the disc of radius `r` about `z₀`. This is the case of a
one-point parameter space of
`exists_forall_pos_forall_exists_rescale_ofReal_le_lintegral_eval₂_of_concentration_parametric`. -/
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
  -- The constant family over the one-point parameter space `Unit`, on `W = univ × U`.
  have hπ (x : M) : MapsTo (fun q : (Unit × (ℝ × ℝ)) × E ↦ (q.1.2, q.2))
      ((univ ×ˢ U) ×ˢ (extChartAt I x).target) (U ×ˢ (extChartAt I x).target) :=
    fun q hq ↦ ⟨hq.1.2, hq.2⟩
  obtain ⟨κ, hκ, h⟩ :=
    hω.exists_forall_pos_forall_exists_rescale_ofReal_le_lintegral_eval₂_of_concentration_parametric
      (J := fun (_ : Unit) ↦ J) (Ks := fun _ ↦ Ks) (Kt := fun _ ↦ Kt) (W := univ ×ˢ U) hK he
      he_inj (fun x hx ↦ Floer.contDiffOn_almostComplexInChartAt_uncurry_const (hJ x hx) (hπ x))
      (fun x hx ↦ contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const (hXs x hx) (hπ x))
      (fun x hx ↦ contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const (hXt x hx) (hπ x))
      (fun q hq ↦ hJt q.2 hq.2) hc (fun q hq ↦ hJc q.2 hq.2) (fun q hq ↦ hBs q.2 hq.2)
      (fun q hq ↦ hBt q.2 hq.2) (fun q hq ↦ hJ₀ q.2 hq.2)
  refine ⟨fun z ↦ κ ((), z), fun z ↦ hκ _, fun z₀ Ω u δ hΩ hΩU hz₀ hδ hu huK hρ hsol hconc ↦ ?_⟩
  have hint : (univ : Set Unit) ×ˢ Ω ⊆ interior (univ ×ˢ U) :=
    interior_maximal (prod_mono subset_rfl hΩU) (isOpen_univ.prod hΩ)
  exact h (p := fun _ ↦ ()) (hint ⟨mem_univ _, hz₀⟩) hΩ hz₀ tendsto_const_nhds
    (fun _ y hy ↦ hint ⟨mem_univ _, hy⟩) hδ hu huK hρ hsol hconc

/-- **Quanta and bubbles on closed balls of an open set of parameters and domain points, in a
closed manifold.** Let `W` be an open set of parameters `p` of a finite-dimensional space `P` and
points `z` of the domain, and let the structures `J_p(z, x)` and the Hamiltonian vector fields of
`K_{s,p}` and `K_{t,p}`, read in the chart at every point of the compact manifold `M`, be `C¹` in
`((p, z), x)` on `W × (extChartAt I x).target`, with each frozen structure `J_p(z, ·)`,
`(p, z) ∈ W`, a smooth almost complex structure tamed by `ω`. Let `e : M → F` be an injective `C¹`
map for which the structures are uniformly tame and the pushforwards of the Hamiltonian vector
fields bounded over every compact subset of `W`. Then every `q = (p₀, z) ∈ W` is the centre of a
closed ball of radius `r q > 0` in `W`, and there is a quantum `κ q > 0` with the following
property. Let `uₙ` be smooth solutions of the Floer equation for the data `K_{pₙ}`, `J_{pₙ}` on the
open disc of radius `r q` about `z`, for parameters `pₙ → p₀`, along which energy at least `δ > 0`
concentrates at `z`. Then there is a bubble at `z`: a smooth plane, holomorphic for the structure
`J_{p₀}(z, ·)` frozen at the limit parameter and at `z`, whose area is at least `κ q` and at most
the lower limit of the energies of the discs about `z`. This is the bubble at an energy
concentration point of a family
(`exists_forall_pos_forall_exists_rescale_ofReal_le_lintegral_eval₂_of_concentration_parametric`),
applied on the compact ball about `q`, where the structures are uniformly tame and the vector
fields bounded; it serves families over open parameter sets and open domains, such as neck lengths
on the capped plane, whose parameter windows and domains are not compact. -/
theorem exists_forall_closedBall_subset_forall_exists_rescale_of_concentration_parametric
    [CompactSpace M] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (hω : ω.IsNondegenerate)
    {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Ks Kt : P → ℝ × ℝ → M → ℝ} {W : Set (P × (ℝ × ℝ))} (hW : IsOpen W)
    (hJ : ∀ x, ContDiffOn ℝ 1 (Floer.almostComplexInChartAt I x (uncurry J))
      (W ×ˢ (extChartAt I x).target))
    (hXs : ∀ x, ContDiffOn ℝ 1 (ω.hamiltonianVectorFieldInChartAt x (uncurry Ks))
      (W ×ˢ (extChartAt I x).target))
    (hXt : ∀ x, ContDiffOn ℝ 1 (ω.hamiltonianVectorFieldInChartAt x (uncurry Kt))
      (W ×ˢ (extChartAt I x).target))
    (hJt : ∀ q ∈ W, ∀ x, (hω.symplecticFormAt x).Tames (J q.1 q.2 x))
    (hJ₀ : ∀ q ∈ W, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J q.1 q.2 x v = J₀ x v)
    (hJc : ∀ D, IsCompact D → D ⊆ W → ∃ c > 0, ∀ q ∈ D, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J q.1 q.2 x v))
    (hB : ∀ D, IsCompact D → D ⊆ W → ∃ B, ∀ q ∈ D, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks q.1 q.2) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt q.1 q.2) x)‖ ≤ B)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ r κ : P × (ℝ × ℝ) → ℝ, ∀ q ∈ W, 0 < r q ∧ closedBall q (r q) ⊆ W ∧ 0 < κ q ∧
      ∀ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃δ : ℝ⦄, Tendsto p atTop (𝓝 q.1) → 0 < δ →
      (∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n) (ball q.2 (r q))) →
      (∀ n, ∀ y ∈ ball q.2 (r q), IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (p n) y (u n y)) (ω.perturbedMFDeriv (Ks (p n)) (Kt (p n)) (u n) y).toLinearMap) →
      (∀ ρ > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball q.2 ρ ∩ ball q.2 (r q),
        ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y) →
      ∃ (φ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w : ℝ × ℝ → M), StrictMono φ ∧
        (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 q.2) ∧ Tendsto ε atTop (𝓝 0) ∧
        TendstoLocallyUniformly (fun n y ↦ e (u (φ n) (c' n + ε n • y))) (e ∘ w) atTop ∧
        ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) w ∧
        (∀ y, mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag =
          J q.1 q.2 (w y) (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)) ∧
        ENNReal.ofReal (κ q) ≤ ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ∧
        ∀ ρ > 0, ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ≤
          liminf (fun n ↦ ∫⁻ y in ball q.2 ρ,
            ENNReal.ofReal (ω.floerEnergyDensity (Ks (p (φ n))) (Kt (p (φ n))) (u (φ n)) y))
            atTop := by
  have hr : ∀ q ∈ W, ∃ r > 0, closedBall q r ⊆ W := fun q hq ↦
    nhds_basis_closedBall.mem_iff.1 (hW.mem_nhds hq)
  choose! r hr0 hrW using hr
  -- On the compact ball about `q`, the structures are uniformly tame and the Hamiltonian vector
  -- fields bounded, so the bubble theorem at an energy concentration point applies there.
  have hbub (q : P × (ℝ × ℝ)) (hq : q ∈ W) :=
    have hc := hJc _ (isCompact_closedBall q (r q)) (hrW q hq)
    have hBq := hB _ (isCompact_closedBall q (r q)) (hrW q hq)
    have hsub (x : M) : closedBall q (r q) ×ˢ (extChartAt I x).target ⊆
        W ×ˢ (extChartAt I x).target :=
      prod_mono (hrW q hq) subset_rfl
    hω.exists_forall_pos_forall_exists_rescale_ofReal_le_lintegral_eval₂_of_concentration_parametric
      (W := closedBall q (r q)) isCompact_univ (fun x _ ↦ he.mdifferentiable one_ne_zero x)
      he_inj.injOn (fun x _ ↦ (hJ x).mono (hsub x)) (fun x _ ↦ (hXs x).mono (hsub x))
      (fun x _ ↦ (hXt x).mono (hsub x)) (fun q' hq' ↦ hJt q' (hrW q hq hq'))
      hc.choose_spec.1 (fun q' hq' x _ v ↦ hc.choose_spec.2 q' hq' x v)
      (fun q' hq' x _ ↦ (hBq.choose_spec q' hq' x).1)
      (fun q' hq' x _ ↦ (hBq.choose_spec q' hq' x).2) (fun q' hq' ↦ hJ₀ q' (hrW q hq hq'))
  choose! κ hκ hκbub using hbub
  refine ⟨r, fun q ↦ κ q q, fun q hq ↦ ⟨hr0 q hq, hrW q hq, hκ q hq q,
    fun p u δ hp hδ hu hfl hconc ↦ ?_⟩⟩
  -- The open ball about `q` lies in the interior of the closed one, and from some index `N` on
  -- the parameters lie in the ball about `q.1`; the bubble theorem runs along the tail from `N`.
  have hball : ball q (r q) ⊆ interior (closedBall q (r q)) := ball_subset_interior_closedBall
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hp.eventually (ball_mem_nhds q.1 (hr0 q hq)))
  have hmem (n : ℕ) {y : ℝ × ℝ} (hy : y ∈ ball q.2 (r q)) :
      (p (n + N), y) ∈ interior (closedBall q (r q)) :=
    hball (by rw [← ball_prod_same]; exact ⟨hN _ (Nat.le_add_left N n), hy⟩)
  obtain ⟨φ, c', ε, w, hφ, hε, hc', hε0, hwconv, hw, -, hhol, hκw, hle⟩ :=
    hκbub q hq (Ω := ball q.2 (r q)) (p := fun n ↦ p (n + N)) (u := fun n ↦ u (n + N))
      (hball (mem_ball_self (hr0 q hq))) isOpen_ball (mem_ball_self (hr0 q hq))
      (hp.comp (tendsto_add_atTop_nat N)) (fun n y hy ↦ hmem n hy) hδ (fun n ↦ hu _)
      (fun _ ↦ mapsTo_univ _ _)
      (fun n ↦ ω.continuousOn_floerEnergyDensity_of_continuousOn_inChartAt isOpen_ball
        ((hu (n + N)).of_le (by simp))
        (fun α ↦ continuousOn_hamiltonianVectorFieldInChartAt_of_uncurry (hXs α).continuousOn
          fun y hy ↦ ⟨hrW q hq (interior_subset (hmem n hy.1)), hy.2⟩)
        (fun α ↦ continuousOn_hamiltonianVectorFieldInChartAt_of_uncurry (hXt α).continuousOn
          fun y hy ↦ ⟨hrW q hq (interior_subset (hmem n hy.1)), hy.2⟩))
      (fun n ↦ hfl _) fun ρ hρ ↦ (tendsto_add_atTop_nat N).eventually (hconc ρ hρ)
  exact ⟨fun n ↦ φ n + N, c', ε, w, fun a b hab ↦ Nat.add_lt_add_right (hφ hab) N, hε, hc', hε0,
    hwconv, hw, hhol, hκw, hle⟩

/-- **A bubble below the mass lost at a bubbling point of a family, in a closed manifold.** In the
setting of `exists_forall_closedBall_subset_forall_exists_rescale_of_concentration_parametric`, let
the open set `W` of parameters and domain points lie over an open set `Ω` of the domain. There are
quanta `κ q > 0` for `q ∈ W` with the following property. Let `uₙ` be smooth solutions of the
Floer equation for the data `K_{pₙ}`, `J_{pₙ}` on `Ω`, for parameters `pₙ → p₀`, with integrable
and nonnegative energy densities `ρₙ` on `Ω`. Let energy at least `δ > 0` concentrate at a point
`z` with `(p₀, z) ∈ W`, and let it be lost there with mass `m`: for every small `ε > 0`, the
energies of the `uₙ` over the disc `B_ε(z)` converge to `m` plus the integral over the punctured
disc of a function `f`, integrable on `Ω` off a finite set, such as the energy density of a limit
of the `uₙ` off the bubbling points. Then there are a subsequence `ψ`, centres `cₙ → z`, scales
`εₙ > 0` with `εₙ → 0` and a smooth plane `w`, holomorphic for the structure `J_{p₀}(z, ·)` frozen
at the limit parameter and at `z`, such that the rescaled maps `y ↦ u_{ψ n}(cₙ + εₙ y)` converge to
`w` locally uniformly through `e`, and the area `∫ ω(∂ₛw, ∂ₜw)` of `w` lies between `κ (p₀, z)`
and `m`. This is the bubble at each bubbling point of the compactness theorems with masses for
families of Floer data. -/
theorem exists_forall_pos_forall_exists_rescale_lintegral_eval₂_le_of_tendsto_parametric
    [CompactSpace M] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (hω : ω.IsNondegenerate)
    {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Ks Kt : P → ℝ × ℝ → M → ℝ} {W : Set (P × (ℝ × ℝ))} (hW : IsOpen W) {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hWΩ : ∀ q ∈ W, q.2 ∈ Ω)
    (hJ : ∀ x, ContDiffOn ℝ 1 (Floer.almostComplexInChartAt I x (uncurry J))
      (W ×ˢ (extChartAt I x).target))
    (hXs : ∀ x, ContDiffOn ℝ 1 (ω.hamiltonianVectorFieldInChartAt x (uncurry Ks))
      (W ×ˢ (extChartAt I x).target))
    (hXt : ∀ x, ContDiffOn ℝ 1 (ω.hamiltonianVectorFieldInChartAt x (uncurry Kt))
      (W ×ˢ (extChartAt I x).target))
    (hJt : ∀ q ∈ W, ∀ x, (hω.symplecticFormAt x).Tames (J q.1 q.2 x))
    (hJ₀ : ∀ q ∈ W, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J q.1 q.2 x v = J₀ x v)
    (hJc : ∀ D, IsCompact D → D ⊆ W → ∃ c > 0, ∀ q ∈ D, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J q.1 q.2 x v))
    (hB : ∀ D, IsCompact D → D ⊆ W → ∃ B, ∀ q ∈ D, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks q.1 q.2) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt q.1 q.2) x)‖ ≤ B)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ κ : P × (ℝ × ℝ) → ℝ, (∀ q ∈ W, 0 < κ q) ∧
      ∀ ⦃p₀ : P⦄ ⦃z : ℝ × ℝ⦄ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃δ m : ℝ⦄ ⦃f : ℝ × ℝ → ℝ⦄
        ⦃Z : Finset (ℝ × ℝ)⦄, (p₀, z) ∈ W → Tendsto p atTop (𝓝 p₀) → 0 < δ →
      (∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n) Ω) →
      (∀ n, ∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p n) y (u n y))
        (ω.perturbedMFDeriv (Ks (p n)) (Kt (p n)) (u n) y).toLinearMap) →
      (∀ n, IntegrableOn (ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n)) Ω) →
      (∀ n, ∀ y ∈ Ω, 0 ≤ ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y) →
      (∀ ρ > 0, ∀ᶠ n in atTop,
        δ ≤ ∫ y in ball z ρ ∩ Ω, ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y) →
      IntegrableOn f (Ω \ ↑Z) →
      (∀ᶠ ρ in 𝓝[>] 0, Tendsto
        (fun n ↦ ∫ y in ball z ρ, ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y) atTop
        (𝓝 (m + ∫ y in ball z ρ \ {z}, f y))) →
      ∃ (ψ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w : ℝ × ℝ → M), StrictMono ψ ∧
        (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z) ∧ Tendsto ε atTop (𝓝 0) ∧
        TendstoLocallyUniformly (fun n y ↦ e (u (ψ n) (c' n + ε n • y))) (e ∘ w) atTop ∧
        ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) w ∧
        (∀ y, mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag =
          J p₀ z (w y) (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)) ∧
        ENNReal.ofReal (κ (p₀, z)) ≤ ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ∧
        ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ≤ ENNReal.ofReal m := by
  obtain ⟨r, κ, hrκ⟩ :=
    hω.exists_forall_closedBall_subset_forall_exists_rescale_of_concentration_parametric hW hJ hXs
      hXt hJt hJ₀ hJc hB he he_inj
  refine ⟨κ, fun q hq ↦ (hrκ q hq).2.2.1,
    fun p₀ z p u δ m f Z hpz hp hδ hu hsol hint hρ0 hconc hf hm ↦ ?_⟩
  obtain ⟨hr0, hrW, -, hbub⟩ := hrκ _ hpz
  have hz : z ∈ Ω := hWΩ _ hpz
  -- The disc of radius `r (p₀, z)` about `z` lies in `Ω`, and energy at least `δ` concentrates at
  -- `z` within it, so `z` carries a bubble.
  have hballΩ : ball z (r (p₀, z)) ⊆ Ω := fun y hy ↦ by
    rw [← closedBall_prod_same] at hrW
    exact hWΩ _ (hrW (mk_mem_prod (mem_closedBall_self hr0.le) (ball_subset_closedBall hy)))
  obtain ⟨ψ, c', ε, w, hψ, hε, hc', hε0, hwconv, hw, hhol, hκw, hwle⟩ :=
    hbub hp hδ (fun n ↦ (hu n).mono hballΩ) (fun n y hy ↦ hsol n y (hballΩ hy))
      (forall_eventually_le_setIntegral_ball_inter_of_subset isOpen_ball (mem_ball_self hr0)
        hballΩ hint hρ0 hconc)
  refine ⟨ψ, c', ε, w, hψ, hε, hc', hε0, hwconv, hw, hhol, hκw, ?_⟩
  -- The area of the bubble is at most the mass lost at `z`.
  obtain ⟨r₀, hr₀, -, hr₀S⟩ :=
    exists_pos_ball_subset_and_ball_sdiff_singleton_subset_sdiff hΩ Z.finite_toSet hz
  exact le_ofReal_of_tendsto_setIntegral_ball hΩ hz hr₀ (hf.mono_set hr₀S) (fun n ↦ hint _)
    (fun n ↦ hρ0 _) (hm.mono fun ρ h ↦ h.comp hψ.tendsto_atTop) hwle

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
limit of the energies of the discs about `z`. It serves domains, such as the pair of pants, that
are open but not compact, and is the case of a one-point parameter space of
`exists_forall_closedBall_subset_forall_exists_rescale_of_concentration_parametric`. -/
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
  -- The constant family over the one-point parameter space `Unit`, on `W = univ × U`.
  have hπ (x : M) : MapsTo (fun q : (Unit × (ℝ × ℝ)) × E ↦ (q.1.2, q.2))
      ((univ ×ˢ U) ×ˢ (extChartAt I x).target) (U ×ˢ (extChartAt I x).target) :=
    fun q hq ↦ ⟨hq.1.2, hq.2⟩
  have hsnd {D : Set (Unit × (ℝ × ℝ))} (hD : IsCompact D) (hDU : D ⊆ univ ×ˢ U) :
      IsCompact (Prod.snd '' D) ∧ Prod.snd '' D ⊆ U :=
    ⟨hD.image continuous_snd, fun _ ⟨q, hq, hqz⟩ ↦ hqz ▸ (hDU hq).2⟩
  obtain ⟨r, κ, h⟩ :=
    hω.exists_forall_closedBall_subset_forall_exists_rescale_of_concentration_parametric
      (J := fun (_ : Unit) ↦ J) (Ks := fun _ ↦ Ks) (Kt := fun _ ↦ Kt) (W := univ ×ˢ U)
      (isOpen_univ.prod hU)
      (fun x ↦ Floer.contDiffOn_almostComplexInChartAt_uncurry_const (hJ x) (hπ x))
      (fun x ↦ contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const (hXs x) (hπ x))
      (fun x ↦ contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const (hXt x) (hπ x))
      (fun q hq ↦ hJt q.2 hq.2) (fun q hq ↦ hJ₀ q.2 hq.2)
      (fun D hD hDU ↦ (hJc _ (hsnd hD hDU).1 (hsnd hD hDU).2).imp fun _ ⟨hc, h⟩ ↦
        ⟨hc, fun q hq ↦ h q.2 ⟨q, hq, rfl⟩⟩)
      (fun D hD hDU ↦ (hB _ (hsnd hD hDU).1 (hsnd hD hDU).2).imp fun _ h q hq ↦
        h q.2 ⟨q, hq, rfl⟩) he he_inj
  refine ⟨fun z ↦ r ((), z), fun z ↦ κ ((), z), fun z hz ↦ ?_⟩
  obtain ⟨hr, hrU, hκ, hbub⟩ := h ((), z) ⟨mem_univ _, hz⟩
  refine ⟨hr, fun y hy ↦ ?_, hκ, fun u δ hδ hu hfl hconc ↦
    hbub (p := fun _ ↦ ()) tendsto_const_nhds hδ hu hfl hconc⟩
  rw [← closedBall_prod_same] at hrU
  exact (hrU (mk_mem_prod (mem_closedBall_self hr.le) hy)).2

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
