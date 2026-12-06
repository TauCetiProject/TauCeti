/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capping.LongNeck
import TauCeti.Geometry.Symplectic.Floer.Rescaling.Concentration
import TauCeti.Geometry.Symplectic.Floer.Compactness.Bubbling
import TauCeti.Geometry.Symplectic.Floer.Manifold.Regularity
import TauCeti.Geometry.Symplectic.Floer.Tameness
import TauCeti.Topology.MetricSpace.SeparatedBalls

/-!
# The pole of the inserted plane at the long-neck end of the capping families

The unit property of the pair-of-pants product is proved with the *capping families*: plumbing the
negative PSS plane with Hamiltonian `H_q` into an input end `q ∈ {0, 1}` of the pair of pants
`S = ℂ ∖ {0, 1}` with Hamiltonians `H_0`, `H_1`, `H_∞`, along a neck of length `L`, gives the datum
`K_L = TauCeti.Floer.plumbedPerturbation (Pi.single ∞ H_q) H q L` on the capped cylinder
`ℂ ∖ {c_q'}`, where `q'` is the other input. The inserted plane is read through the plumbing chart
`ψ_L = TauCeti.ThricePuncturedSphere.Puncture.plumbingMap q L`, which carries the pole `0` of the
plane to the capped puncture `c_q`. As `L → ∞` the image of a fixed disc about the pole shrinks to
`c_q` at the rate `exp (-2πL)`, so the windows of the capped cylinder on which compactness is
proved for each fixed neck length do not see the pole uniformly in `L`.
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capping.LongNeck.Plane` reads the
inserted plane in the end coordinates of its end at `∞`, in which the pole is not a point. This
file treats the pole in the plane coordinate `w` itself, for every sequence of neck lengths
`Lₖ > 4`.

**The data near the pole.** On the pole disc `‖w‖ < 2 exp (2π)` of the plane the negative plane
datum vanishes (`TauCeti.Floer.negativePlanePerturbation_eq_zero_of_norm_le`), and the structures
of the capping families are a fixed `J₀` there: for the capping structures this is
`TauCeti.SmoothTwoForm.Compatible.cappingAlmostComplex_eq_of_norm_sub_endCenter_le`, and for the
negative plane structures
`TauCeti.SmoothTwoForm.Compatible.negativePlaneAlmostComplex_eq_of_norm_le`.
For `L > 4` the closed pole disc lies outside the circle `s_∞ = -L/2` of the end of the plane, so
`ψ_L` carries it into the capped cylinder. Hence the reading `u ∘ ψ_L` of a solution `u` of the
capping family with neck length `L` is smooth and `J₀`-holomorphic on the pole disc, and its area
over any measurable part of the disc is at most the Floer energy of `u`
(in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
`contMDiffOn_and_isComplexLinearMap_and_integrableOn_and_setIntegral_le_capping_pole`).
Nothing here depends on `L` beyond `L > 4`.

**Compactness at the pole.** In a closed manifold, the convergence and mass theorem for Floer
solutions (in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset_of_mapsTo`)
and the bubble at a mass point
(`IsNondegenerate.exists_forall_pos_forall_exists_rescale_lintegral_eval₂_le_ofReal_of_tendsto`)
then apply to the readings `wₖ = uₖ ∘ ψ_{Lₖ}` on any open set `Ω` of the pole disc, with the
unperturbed equation of `J₀`, whose Floer energy density is the area density
(`TauCeti.SmoothTwoForm.floerEnergyDensity_zero`). Along a subsequence the `wₖ` converge in `C¹` on
`Ω` off a finite set `Z` of bubbling points to a `J₀`-holomorphic map of finite area; every point of
`Z` carries a mass at least a threshold `δ` and a bubble, a smooth `J₀`-holomorphic plane whose area
lies between a quantum fixed before the sequence and the mass, and the area of the limit together
with the masses is at most the energy bound
(`exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_capping_pole`, in the same
namespace). The threshold and the quanta depend only on the data, not on the neck lengths. In
particular the pole `0` is either a point of `C¹` convergence or a bubbling point carrying a bubble.

The points `w ≠ 0` of the pole disc are points of the end coordinates of
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capping.LongNeck.Plane`, where the same
readings are treated on the rest of the plane. The sphere trees at the bubbling points and the
Floer cylinders breaking off along the neck are not treated here.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off at the points where energy concentrates).
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
open TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.Complex (realChart)
open scoped Manifold NNReal Real

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I ⊤ M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {q : Puncture} {Hb : Puncture → ℝ → M → ℝ}
  {e : M → F}

omit [CompactSpace M] in
/-- **The inserted plane near its pole.** Let `ω` be a nondegenerate two-form on `M`, let `Hb` be
period-one `C¹` Hamiltonians, and let `K_L` be the capping datum obtained by plumbing the negative
plane with Hamiltonian `Hb q` into the input end `q ∈ {0, 1}` of the pair of pants with
Hamiltonians `Hb`, along a neck of length `L > 4`, with plumbing chart `ψ_L`. Let `u` be a `C¹` map
on the capped cylinder `ℂ ∖ {c_q'}` of the other input `q'` solving the Floer equation of `K_L`
there for structures `Jk`, with Floer energy at most `E₀`, where `Jk ∘ ψ_L` is a smooth almost
complex structure `J₀` of `M` on the pole disc `‖w‖ < 2 exp (2π)` of the plane. Then on that disc
the reading `u ∘ ψ_L` is smooth and `J₀`-holomorphic, and over every measurable part `Ω` of the
disc its symplectic area density is integrable, with area at most `E₀`. -/
theorem contMDiffOn_and_isComplexLinearMap_and_integrableOn_and_setIntegral_le_capping_pole
    (hω : ω.IsNondegenerate) (J₀ : SmoothAlmostComplexStructure I M) (hq : q ≠ inf)
    (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Hb r))) {L : ℝ} (hL : 4 < L)
    {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u {z | equivRealProdCLM.symm z = q.endCenter ∨
      equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1})
    {Jk : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hfl : ∀ z, equivRealProdCLM.symm z = q.endCenter ∨
        equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jk z (u z))
        (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q L
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q L
            (equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    (hJ : ∀ w ∈ equivRealProdCLM.symm ⁻¹' ball 0 (2 * Real.exp (2 * π)),
      Jk (realChart (q.plumbingMap L) w) = J₀.almostComplexStructureAt)
    {E₀ : ℝ≥0} (hE : ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q L
        (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q L
        (equivRealProdCLM.symm z) x Complex.I) u z) ≤ E₀) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u ∘ realChart (q.plumbingMap L))
        (equivRealProdCLM.symm ⁻¹' ball 0 (2 * Real.exp (2 * π))) ∧
      (∀ w ∈ equivRealProdCLM.symm ⁻¹' ball 0 (2 * Real.exp (2 * π)),
        IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          (J₀.almostComplexStructureAt ((u ∘ realChart (q.plumbingMap L)) w))
          (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0)
            (u ∘ realChart (q.plumbingMap L)) w).toLinearMap) ∧
      ∀ Ω ⊆ equivRealProdCLM.symm ⁻¹' ball 0 (2 * Real.exp (2 * π)), MeasurableSet Ω →
        IntegrableOn (fun w ↦ (SmoothBundleForm.eval₂ ω ((u ∘ realChart (q.plumbingMap L)) w)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ realChart (q.plumbingMap L)) w stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ realChart (q.plumbingMap L)) w
            stdComplexLineImag) : ℝ)) Ω ∧
        ∫ w in Ω, (SmoothBundleForm.eval₂ ω ((u ∘ realChart (q.plumbingMap L)) w)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ realChart (q.plumbingMap L)) w stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ realChart (q.plumbingMap L)) w
            stdComplexLineImag) : ℝ) ≤ E₀ := by
  set ψ := realChart (q.plumbingMap L)
  set P : Set (ℝ × ℝ) := equivRealProdCLM.symm ⁻¹' ball 0 (2 * Real.exp (2 * π))
  set D : Set (ℝ × ℝ) := equivRealProdCLM.symm ⁻¹' closedBall 0 (2 * Real.exp (2 * π))
  have hPD : P ⊆ D := preimage_mono ball_subset_closedBall
  have hPo : IsOpen P := isOpen_ball.preimage equivRealProdCLM.symm.continuous
  have hCo := isOpen_setOf_eq_endCenter_or_ne_zero_and_ne_one q
  -- The closed pole disc lies outside the circle `s_∞ = -L/2`, so `ψ_L` maps it into the capped
  -- cylinder.
  have hwL (w : ℝ × ℝ) (hw : w ∈ D) :
      inf.endSign * (inf.endCoord (equivRealProdCLM.symm w)).re ≤ L / 2 :=
    endSign_mul_re_endCoord_inf_le (ρ := 1) (by linarith) (by linarith)
      (by simpa using mem_closedBall_zero_iff.1 hw)
  have hψP {w : ℝ × ℝ} (hw : w ∈ D) :=
    equivRealProdCLM_symm_realChart_plumbingMap_eq_endCenter_or hq (by linarith) (hwL w hw)
  -- On the closed pole disc the negative plane datum vanishes.
  have hzero {w : ℝ × ℝ} (hw : w ∈ D) (v : ℂ) :
      (fun x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm w) x v) = fun _ ↦ 0 :=
    funext fun x ↦ by
      simp [negativePlanePerturbation_eq_zero_of_norm_le (mem_closedBall_zero_iff.1 hw) x]
  have hC1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (u ∘ ψ) P :=
    hu.comp (contDiff_realChart_plumbingMap q L).contMDiff.contMDiffOn fun _ hw ↦ hψP (hPD hw)
  -- `u ∘ ψ_L` solves the plane equation, which on the pole disc is the equation of `J₀`.
  have hhol (w : ℝ × ℝ) (hw : w ∈ P) : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J₀.almostComplexStructureAt ((u ∘ ψ) w))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) (u ∘ ψ) w).toLinearMap := by
    have h := hfl _ (hψP (hPD hw))
    rw [hJ w hw] at h
    have h' := ω.isComplexLinearMap_perturbedMFDeriv_comp_realChart_plumbingMap_single_inf hq hHb
      hHbs hL (hwL w (hPD hw))
      ((hu.contMDiffAt (hCo.mem_nhds (hψP (hPD hw)))).mdifferentiableAt one_ne_zero) h
    rwa [ω.perturbedMFDeriv_congr_perturbation (Ks' := fun _ _ ↦ 0) (Kt' := fun _ _ ↦ 0) _
      (hzero (hPD hw) 1) (hzero (hPD hw) Complex.I)] at h'
  refine ⟨ω.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv_zero J₀ hPo hC1 hhol, hhol,
    fun Ω hΩP hΩ ↦ ?_⟩
  -- On `Ω` the area density is the Floer energy density of the plane datum, whose integral is at
  -- most the energy of `u`.
  have hdens : EqOn (ω.floerEnergyDensity
      (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x Complex.I)
      (u ∘ ψ)) (fun w ↦ (SmoothBundleForm.eval₂ ω ((u ∘ ψ) w)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ ψ) w stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ ψ) w stdComplexLineImag) : ℝ)) Ω := fun w hw ↦
    ω.floerEnergyDensity_of_eq_zero _ (hzero (hPD (hΩP hw)) 1) (hzero (hPD (hΩP hw)) Complex.I)
  obtain ⟨hint, hle⟩ :=
    hω.integrableOn_and_setIntegral_floerEnergyDensity_comp_realChart_plumbingMap_le hq hHb hHbs
      hL (equivRealProdCLM.symm.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall _ _)) hΩ
      (hΩP.trans hPD) hwL hu hE
  exact ⟨hint.congr_fun hdens hΩ, (setIntegral_congr_fun hΩ hdens).symm.trans_le hle⟩

/-- **Convergence in `C¹` and masses at the pole of the inserted plane of the capping families, in
a closed manifold.** Let `ω` be a nondegenerate two-form on a closed manifold `M` taming a smooth
almost complex structure `J₀`, let `e : M → F` be an injective `C¹` map, such as the Whitney
embedding of `M`, let `Hb` be period-one `C¹` Hamiltonians, and let `K_L` be the capping datum
obtained by plumbing the negative plane with Hamiltonian `Hb q` into the input end `q ∈ {0, 1}` of
the pair of pants with Hamiltonians `Hb`, along a neck of length `L`, with plumbing chart `ψ_L`.
There is a threshold `δ > 0` with the following property. Let `uₖ` be `C¹` maps on the capped
cylinder `ℂ ∖ {c_q'}` of the other input `q'` solving the Floer equation of `K_{Lₖ}` there for
structures `Jₖ`, with `Lₖ > 4` (for instance along the long-neck end `Lₖ → ∞`) and Floer energy at
most `E₀`, where `Jₖ ∘ ψ_{Lₖ}` is `J₀` on the pole disc `‖w‖ < 2 exp (2π)` of the plane. Read the
inserted plane near its pole, `wₖ = uₖ ∘ ψ_{Lₖ}`. Then for every open set `Ω` of the pole disc
there are a subsequence `φ`, a finite set `Z ⊆ Ω`, a map `v` and masses `m` such that, along `φ`,

* every disc about a point of `Z` eventually carries area of `wₖ` at least `δ`;
* `v` is `C¹` and `J₀`-holomorphic on `Ω \ Z`, with integrable area density there, and the `wₖ`
  converge to `v` on `Ω \ Z`, locally uniformly after applying `e`, pointwise in `M`, and in `C¹`
  in every chart of `M`;
* every point `z ∈ Z` carries a mass `m z ≥ δ`: for every small `ε > 0` the area of `w_{φ n}` over
  the disc `B_ε(z)` converges to `m z` plus the area of `v` over the punctured disc;
* the area of `v` over `Ω \ Z` and the masses together are at most `E₀`.

The pole is the point `0`, treated like any other point of `Ω`. The threshold does not depend on
the neck lengths. -/
theorem exists_pos_forall_tendsto_setIntegral_eval₂_ball_subseq_off_finset_capping_pole
    (hω : ω.IsNondegenerate) (J₀ : SmoothAlmostComplexStructure I M)
    (hJ₀ : ∀ x, (hω.symplecticFormAt x).Tames (J₀.almostComplexStructureAt x))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hq : q ≠ inf)
    (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Hb r))) :
    ∃ δ > 0,
      ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
        ⦃Jk : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃E₀ : ℝ≥0⦄,
      IsOpen Ω → Ω ⊆ equivRealProdCLM.symm ⁻¹' ball 0 (2 * Real.exp (2 * π)) →
      (∀ k, 4 < L k) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (u k) {z | equivRealProdCLM.symm z = q.endCenter ∨
        equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1}) →
      (∀ k z, equivRealProdCLM.symm z = q.endCenter ∨
          equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jk k z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
              (equivRealProdCLM.symm z) x Complex.I)
            (u k) z).toLinearMap) →
      (∀ k, ∀ w ∈ equivRealProdCLM.symm ⁻¹' ball 0 (2 * Real.exp (2 * π)),
        Jk k (realChart (q.plumbingMap (L k)) w) = J₀.almostComplexStructureAt) →
      (∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
          (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
          (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤ E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ), StrictMono φ ∧
        ↑Z ⊆ Ω ∧
        (∀ z ∈ Z, ∀ r > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z r ∩ Ω,
          (SmoothBundleForm.eval₂ ω ((u (φ n) ∘ realChart (q.plumbingMap (L (φ n)))) y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u (φ n) ∘ realChart (q.plumbingMap (L (φ n)))) y
              stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u (φ n) ∘ realChart (q.plumbingMap (L (φ n)))) y
              stdComplexLineImag) : ℝ)) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (Ω \ ↑Z) ∧
        TendstoLocallyUniformlyOn
          (fun n ↦ e ∘ (u (φ n) ∘ realChart (q.plumbingMap (L (φ n))))) (e ∘ v) atTop (Ω \ ↑Z) ∧
        (∀ y ∈ Ω \ ↑Z, Tendsto (fun n ↦ (u (φ n) ∘ realChart (q.plumbingMap (L (φ n)))) y) atTop
          (𝓝 (v y))) ∧
        (∀ α, TendstoLocallyUniformlyOn
          (fun n ↦ fderiv ℝ (extChartAt I α ∘ (u (φ n) ∘ realChart (q.plumbingMap (L (φ n))))))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop ((Ω \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ Ω \ ↑Z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          (J₀.almostComplexStructureAt (v y))
          (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y).toLinearMap) ∧
        IntegrableOn (fun y ↦ (SmoothBundleForm.eval₂ ω (v y)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I v y stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I v y stdComplexLineImag) : ℝ)) (Ω \ ↑Z) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
            (SmoothBundleForm.eval₂ ω ((u (φ n) ∘ realChart (q.plumbingMap (L (φ n)))) y)
              (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u (φ n) ∘ realChart (q.plumbingMap (L (φ n)))) y
                stdComplexLineReal)
              (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u (φ n) ∘ realChart (q.plumbingMap (L (φ n)))) y
                stdComplexLineImag) : ℝ)) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z}, (SmoothBundleForm.eval₂ ω (v y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I v y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I v y stdComplexLineImag) : ℝ)))) ∧
        (∫ y in Ω \ ↑Z, (SmoothBundleForm.eval₂ ω (v y)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I v y stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I v y stdComplexLineImag) : ℝ)) + ∑ z ∈ Z, m z ≤ E₀ := by
  -- `J₀` is uniformly tame with respect to `e` on the compact manifold `M`.
  obtain ⟨c, hc, hJc⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_almostComplexStructureAt J₀
    isCompact_univ (fun x _ ↦ hJ₀ x) he
  have hX (α : M) := contDiffOn_hamiltonianVectorFieldInChartAt_zero (Q := ℝ × ℝ) (n := 2) ω α
    (s := univ ×ˢ (extChartAt I α).target)
  have hB (x : M) := norm_mvfderiv_hamiltonianVectorField_zero_le_zero ω e x
  -- The convergence and mass theorem for the unperturbed equation of `J₀` on the closed pole disc.
  obtain ⟨δ, hδ, hmass⟩ :=
    hω.exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset_of_mapsTo
      (Ks := fun _ _ ↦ 0) (Kt := fun _ _ ↦ 0) (J := fun _ ↦ J₀.almostComplexStructureAt)
      isOpen_univ (subset_univ _)
      (equivRealProdCLM.symm.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall 0 _))
      isCompact_univ (fun α _ ↦ contDiffOn_almostComplexInChartAt_const J₀ α) (fun α _ ↦ hX α)
      (fun α _ ↦ hX α) (fun _ _ x ↦ hJ₀ x) (fun x _ ↦ he.mdifferentiableAt one_ne_zero)
      he_inj.injOn hc (fun _ _ x _ v ↦ hJc x (mem_univ x) v) (fun _ _ x _ ↦ hB x)
      fun _ _ x _ ↦ hB x
  refine ⟨δ, hδ, fun Ω L u Jk E₀ hΩ hΩP hL hu hfl hJ hE ↦ ?_⟩
  -- Near the pole the readings are smooth and `J₀`-holomorphic, with area at most `E₀` over `Ω`.
  have hstd (k : ℕ) :=
    hω.contMDiffOn_and_isComplexLinearMap_and_integrableOn_and_setIntegral_le_capping_pole J₀ hq
      hHb hHbs (hL k) (hu k) (hfl k) (hJ k) (hE k)
  obtain ⟨φ, Z, v, m, hφ, hZΩ, hconc, hv, -, hconv, hpt, hdconv, hvfl, -, hint_v, hδm, hm,
    hmE⟩ := hmass hΩ (hΩP.trans (preimage_mono ball_subset_closedBall))
      (fun k ↦ (hstd k).1.mono hΩP) (fun _ ↦ mapsTo_univ _ _)
      (fun k y hy ↦ (hstd k).2.1 y (hΩP hy))
      (fun k ↦ ω.continuousOn_floerEnergyDensity_of_continuousOn_inChartAt hΩ
        (((hstd k).1.mono hΩP).of_le (by simp))
        (fun α ↦ (hX α).continuousOn.mono (prod_mono (subset_univ _) subset_rfl))
        fun α ↦ (hX α).continuousOn.mono (prod_mono (subset_univ _) subset_rfl))
      (fun k ↦ by
        rw [funext (floerEnergyDensity_zero ω _)]; exact ((hstd k).2.2 Ω hΩP hΩ.measurableSet).1)
      (fun k ↦ by
        simpa only [floerEnergyDensity_zero] using ((hstd k).2.2 Ω hΩP hΩ.measurableSet).2)
  rw [funext (floerEnergyDensity_zero ω v)] at hint_v
  simp only [floerEnergyDensity_zero] at hconc hm hmE
  exact ⟨φ, Z, v, m, hφ, hZΩ, hconc, hv, hconv, hpt, fun α ↦ hdconv α (mem_univ α), hvfl,
    hint_v, hδm, hm, hmE⟩

/-- **Bubbles at the pole of the inserted plane of the capping families, in a closed manifold.**
In the setting of `exists_pos_forall_tendsto_setIntegral_eval₂_ball_subseq_off_finset_capping_pole`,
there are a threshold `δ > 0` and quanta `κ z > 0` such that the conclusions of that theorem hold,
and moreover every bubbling point `z ∈ Z` carries a bubble: there are a further subsequence `ψ`,
centres `cₙ → z`, scales `εₙ > 0` with `εₙ → 0` and a smooth `J₀`-holomorphic plane `b`, such that
the rescaled readings `y ↦ w_{φ (ψ n)}(cₙ + εₙ y)` of the inserted plane converge to `b` locally
uniformly through `e`, and the area `∫ ω(∂ₛb, ∂ₜb)` of `b` lies between `κ z` and the mass `m z`
lost at `z`. In particular a bubble forms at the pole `0` itself when `0 ∈ Z`. The threshold and
the quanta do not depend on the neck lengths. -/
theorem exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_capping_pole
    (hω : ω.IsNondegenerate) (J₀ : SmoothAlmostComplexStructure I M)
    (hJ₀ : ∀ x, (hω.symplecticFormAt x).Tames (J₀.almostComplexStructureAt x))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hq : q ≠ inf)
    (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Hb r))) :
    ∃ δ > 0, ∃ κ : ℝ × ℝ → ℝ, (∀ z, 0 < κ z) ∧
      ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
        ⦃Jk : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃E₀ : ℝ≥0⦄,
      IsOpen Ω → Ω ⊆ equivRealProdCLM.symm ⁻¹' ball 0 (2 * Real.exp (2 * π)) →
      (∀ k, 4 < L k) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (u k) {z | equivRealProdCLM.symm z = q.endCenter ∨
        equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1}) →
      (∀ k z, equivRealProdCLM.symm z = q.endCenter ∨
          equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jk k z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
              (equivRealProdCLM.symm z) x Complex.I)
            (u k) z).toLinearMap) →
      (∀ k, ∀ w ∈ equivRealProdCLM.symm ⁻¹' ball 0 (2 * Real.exp (2 * π)),
        Jk k (realChart (q.plumbingMap (L k)) w) = J₀.almostComplexStructureAt) →
      (∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
          (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
          (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤ E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ), StrictMono φ ∧
        ↑Z ⊆ Ω ∧
        (∀ z ∈ Z, ∀ r > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z r ∩ Ω,
          (SmoothBundleForm.eval₂ ω ((u (φ n) ∘ realChart (q.plumbingMap (L (φ n)))) y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u (φ n) ∘ realChart (q.plumbingMap (L (φ n)))) y
              stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u (φ n) ∘ realChart (q.plumbingMap (L (φ n)))) y
              stdComplexLineImag) : ℝ)) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (Ω \ ↑Z) ∧
        TendstoLocallyUniformlyOn
          (fun n ↦ e ∘ (u (φ n) ∘ realChart (q.plumbingMap (L (φ n))))) (e ∘ v) atTop (Ω \ ↑Z) ∧
        (∀ y ∈ Ω \ ↑Z, Tendsto (fun n ↦ (u (φ n) ∘ realChart (q.plumbingMap (L (φ n)))) y) atTop
          (𝓝 (v y))) ∧
        (∀ α, TendstoLocallyUniformlyOn
          (fun n ↦ fderiv ℝ (extChartAt I α ∘ (u (φ n) ∘ realChart (q.plumbingMap (L (φ n))))))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop ((Ω \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ Ω \ ↑Z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          (J₀.almostComplexStructureAt (v y))
          (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y).toLinearMap) ∧
        IntegrableOn (fun y ↦ (SmoothBundleForm.eval₂ ω (v y)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I v y stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I v y stdComplexLineImag) : ℝ)) (Ω \ ↑Z) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
            (SmoothBundleForm.eval₂ ω ((u (φ n) ∘ realChart (q.plumbingMap (L (φ n)))) y)
              (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u (φ n) ∘ realChart (q.plumbingMap (L (φ n)))) y
                stdComplexLineReal)
              (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u (φ n) ∘ realChart (q.plumbingMap (L (φ n)))) y
                stdComplexLineImag) : ℝ)) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z}, (SmoothBundleForm.eval₂ ω (v y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I v y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I v y stdComplexLineImag) : ℝ)))) ∧
        (∫ y in Ω \ ↑Z, (SmoothBundleForm.eval₂ ω (v y)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I v y stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I v y stdComplexLineImag) : ℝ)) + ∑ z ∈ Z, m z ≤ E₀ ∧
        ∀ z ∈ Z, ∃ (ψ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (b : ℝ × ℝ → M), StrictMono ψ ∧
          (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z) ∧ Tendsto ε atTop (𝓝 0) ∧
          TendstoLocallyUniformly (fun n y ↦ e (u (φ (ψ n))
            (realChart (q.plumbingMap (L (φ (ψ n)))) (c' n + ε n • y)))) (e ∘ b) atTop ∧
          ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) b ∧
          (∀ y, mfderiv 𝓘(ℝ, ℝ × ℝ) I b y stdComplexLineImag =
            J₀.almostComplexStructureAt (b y) (mfderiv 𝓘(ℝ, ℝ × ℝ) I b y stdComplexLineReal)) ∧
          ENNReal.ofReal (κ z) ≤ ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (b y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I b y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I b y stdComplexLineImag)) ∧
          ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (b y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I b y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I b y stdComplexLineImag)) ≤ ENNReal.ofReal (m z) := by
  have : T2Space M := .of_injective_continuous he_inj he.continuous
  obtain ⟨c, hc, hJc⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_almostComplexStructureAt J₀
    isCompact_univ (fun x _ ↦ hJ₀ x) he
  have hX (α : M) := contDiffOn_hamiltonianVectorFieldInChartAt_zero (Q := ℝ × ℝ) (n := 1) ω α
    (s := univ ×ˢ (extChartAt I α).target)
  have hB (x : M) := norm_mvfderiv_hamiltonianVectorField_zero_le_zero ω e x
  obtain ⟨δ, hδ, h1⟩ :=
    hω.exists_pos_forall_tendsto_setIntegral_eval₂_ball_subseq_off_finset_capping_pole J₀ hJ₀ he
      he_inj hq hHb hHbs
  -- The quanta and the bubbles at mass points of the unperturbed equation of `J₀`.
  obtain ⟨κ, hκ, hbub⟩ :=
    hω.exists_forall_pos_forall_exists_rescale_lintegral_eval₂_le_ofReal_of_tendsto (U := univ)
      (Ks := fun _ _ ↦ 0) (Kt := fun _ _ ↦ 0) (J := fun _ ↦ J₀.almostComplexStructureAt)
      isCompact_univ (fun x _ ↦ he.mdifferentiableAt one_ne_zero) he_inj.injOn
      (fun α _ ↦ contDiffOn_almostComplexInChartAt_const J₀ α) (fun α _ ↦ hX α)
      (fun α _ ↦ hX α) (fun _ _ x ↦ hJ₀ x) hc (fun _ _ x hx v ↦ hJc x hx v)
      (fun _ _ x _ ↦ hB x) (fun _ _ x _ ↦ hB x) fun _ _ ↦
        ⟨J₀, fun x v ↦ SmoothAlmostComplexStructure.almostComplexStructureAt_apply _ x v⟩
  refine ⟨δ, hδ, κ, hκ, fun Ω L u Jk E₀ hΩ hΩP hL hu hfl hJ hE ↦ ?_⟩
  obtain ⟨φ, Z, v, m, hφ, hZΩ, hconc, hv, hconv, hpt, hdconv, hvfl, hint_v, hδm, hm, hmE⟩ :=
    h1 hΩ hΩP hL hu hfl hJ hE
  refine ⟨φ, Z, v, m, hφ, hZΩ, hconc, hv, hconv, hpt, hdconv, hvfl, hint_v, hδm, hm, hmE,
    fun z hz ↦ ?_⟩
  -- Energy at least `δ` concentrates at `z`, which carries the mass `m z`, and `v` has finite area
  -- on a punctured disc about `z`, so `z` carries a bubble of area at most `m z`.
  have hstd (k : ℕ) :=
    hω.contMDiffOn_and_isComplexLinearMap_and_integrableOn_and_setIntegral_le_capping_pole J₀ hq
      hHb hHbs (hL k) (hu k) (hfl k) (hJ k) (hE k)
  obtain ⟨r, hr, -, hrZ⟩ :=
    exists_pos_ball_subset_and_ball_sdiff_singleton_subset_sdiff hΩ Z.finite_toSet (hZΩ hz)
  obtain ⟨ψ, c', ε, b, hψ, hε, hc', hε0, hbconv, hb, -, hbhol, hκb, hbm⟩ :=
    hbub hΩ (subset_univ _) (hZΩ hz) hδ hr (fun n ↦ (hstd (φ n)).1.mono hΩP)
      (fun _ ↦ mapsTo_univ _ _)
      (fun n ↦ ω.continuousOn_floerEnergyDensity_of_continuousOn_inChartAt hΩ
        (((hstd (φ n)).1.mono hΩP).of_le (by simp))
        (fun α ↦ (hX α).continuousOn.mono (prod_mono (subset_univ _) subset_rfl))
        fun α ↦ (hX α).continuousOn.mono (prod_mono (subset_univ _) subset_rfl))
      (fun n y hy ↦ (hstd (φ n)).2.1 y (hΩP hy))
      (by simpa only [floerEnergyDensity_zero] using hconc z hz)
      (by rw [funext (floerEnergyDensity_zero ω v)]; exact hint_v.mono_set hrZ)
      (by simpa only [floerEnergyDensity_zero] using hm z hz)
  exact ⟨ψ, c', ε, b, hψ, hε, hc', hε0, hbconv, hb, hbhol, hκb, hbm⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
