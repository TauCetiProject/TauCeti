/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capping.LongNeck.Bubble
import TauCeti.Geometry.Symplectic.Floer.Tameness

/-!
# The pole of the inserted plane at the long-neck end of the capping families

The unit property of the pair-of-pants product is proved with the *capping families*: plumbing the
negative PSS plane with Hamiltonian `H_q` into an input end `q ∈ {0, 1}` of the pair of pants
`S = ℂ ∖ {0, 1}` with Hamiltonians `H_0`, `H_1`, `H_∞`, along a neck of length `L`, gives the datum
`K_L = TauCeti.Floer.plumbedPerturbation (Pi.single ∞ H_q) H q L` on the capped cylinder
`ℂ ∖ {c_q'}`, where `q'` is the other input. The inserted plane is read through the plumbing chart
`ψ_L = TauCeti.ThricePuncturedSphere.Puncture.plumbingMap q L`, which carries the pole `0` of the
plane to the capped puncture `c_q`. As `L → ∞` the image of a fixed disc about the pole shrinks to
`c_q` at the rate `exp (-2πL)`.

**The data near the pole.** On the closed pole disc `‖w‖ ≤ 2 exp (2π)` of the plane the negative
plane datum vanishes (`TauCeti.Floer.negativePlanePerturbation_eq_zero_of_norm_le`), so there its
Floer energy density is the symplectic area density and its Floer equation is the
Cauchy–Riemann equation. The structures of the capping families are a fixed `J₀` there: for the
capping structures this is
`TauCeti.SmoothTwoForm.Compatible.cappingAlmostComplex_eq_of_norm_sub_endCenter_le`, and for the
negative plane structures
`TauCeti.SmoothTwoForm.Compatible.negativePlaneAlmostComplex_eq_of_norm_le`.
So on the pole disc the readings `wₖ = uₖ ∘ ψ_{Lₖ}` of solutions `uₖ` of the capping families are
`J₀`-holomorphic maps of bounded area.

**Compactness at the pole.** In a closed manifold, the energy theorem for a compact window of the
inserted plane (in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_capping_plane`) and the
bubbles on such a window (`exists_pos_forall_exists_rescale_capping_plane`, in the same namespace)
apply to the closed pole disc, with the constant structure `J₀`, for every sequence of neck lengths
`Lₖ > 4`. Read through the area density, they say: along a subsequence the `wₖ` converge in `C¹` on
any open set `Ω` of the pole disc off a finite set `Z` of bubbling points to a `J₀`-holomorphic map
of finite area; every point of `Z` carries a mass at least a threshold `δ` and a bubble, a smooth
`J₀`-holomorphic plane whose area lies between a quantum fixed before the sequence and the mass,
and the area of the limit together with the masses is at most the energy bound
(`exists_pos_forall_tendsto_setIntegral_eval₂_ball_subseq_off_finset_capping_pole` and
`exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_capping_pole`, in the same
namespace). The threshold and the quanta depend only on the data, not on the neck lengths. In
particular the pole `0` is either a point of `C¹` convergence or a bubbling point carrying a bubble.

The sphere trees at the bubbling points and the Floer cylinders breaking off along the neck are not
treated here.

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

omit [TopologicalSpace M] [CompactSpace M] in
/-- On the closed pole disc the negative plane datum vanishes. -/
private theorem negativePlanePerturbation_eq_zero_of_mem_pole (H : ℝ → M → ℝ) {w : ℝ × ℝ}
    (hw : w ∈ equivRealProdCLM.symm ⁻¹' closedBall 0 (2 * Real.exp (2 * π))) (v : ℂ) :
    (fun x ↦ negativePlanePerturbation H (equivRealProdCLM.symm w) x v) = fun _ ↦ 0 :=
  funext fun x ↦ by
    simp [negativePlanePerturbation_eq_zero_of_norm_le (mem_closedBall_zero_iff.1 hw) x]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- On the closed pole disc the Floer energy density of the negative plane datum is the symplectic
area density. -/
private theorem floerEnergyDensity_negativePlanePerturbation_eqOn_pole (ω : SmoothTwoForm I M)
    (H : ℝ → M → ℝ) (f : ℝ × ℝ → M) :
    EqOn (ω.floerEnergyDensity
        (fun z x ↦ negativePlanePerturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ negativePlanePerturbation H (equivRealProdCLM.symm z) x Complex.I) f)
      (fun y ↦ (SmoothBundleForm.eval₂ ω (f y) (mfderiv 𝓘(ℝ, ℝ × ℝ) I f y stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I f y stdComplexLineImag) : ℝ))
      (equivRealProdCLM.symm ⁻¹' closedBall 0 (2 * Real.exp (2 * π))) := fun _ hw ↦
  ω.floerEnergyDensity_of_eq_zero f (negativePlanePerturbation_eq_zero_of_mem_pole H hw 1)
    (negativePlanePerturbation_eq_zero_of_mem_pole H hw Complex.I)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- On the closed pole disc the Hamiltonian vector fields of the negative plane datum vanish. -/
private theorem norm_mvfderiv_hamiltonianVectorField_negativePlanePerturbation_le_zero
    (ω : SmoothTwoForm I M) (e : M → F) (H : ℝ → M → ℝ) (v : ℂ) {w : ℝ × ℝ}
    (hw : w ∈ equivRealProdCLM.symm ⁻¹' closedBall 0 (2 * Real.exp (2 * π))) (x : M) :
    ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ negativePlanePerturbation H (equivRealProdCLM.symm w) y v) x)‖ ≤ 0 := by
  rw [negativePlanePerturbation_eq_zero_of_mem_pole H hw v]
  exact norm_mvfderiv_hamiltonianVectorField_zero_le_zero ω e x

/-- **Convergence in `C¹` and masses at the pole of the inserted plane of the capping families, in
a closed manifold.** Let `ω` be a nondegenerate two-form on a closed manifold `M` taming a smooth
almost complex structure `J₀`, let `e : M → F` be an injective `C¹` map, such as the Whitney
embedding of `M`, let `Hb` be period-one `C³` Hamiltonians, and let `K_L` be the capping datum
obtained by plumbing the negative plane with Hamiltonian `Hb q` into the input end `q ∈ {0, 1}` of
the pair of pants with Hamiltonians `Hb`, along a neck of length `L`, with plumbing chart `ψ_L`.
There is a threshold `δ > 0` with the following property. Let `uₖ` be smooth maps on the capped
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
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb r))) :
    ∃ δ > 0,
      ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
        ⦃Jk : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃E₀ : ℝ≥0⦄,
      IsOpen Ω → Ω ⊆ equivRealProdCLM.symm ⁻¹' ball 0 (2 * Real.exp (2 * π)) →
      (∀ k, 4 < L k) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | equivRealProdCLM.symm z = q.endCenter ∨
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
  set D : Set (ℝ × ℝ) := equivRealProdCLM.symm ⁻¹' closedBall 0 (2 * Real.exp (2 * π))
  -- `J₀` is uniformly tame with respect to `e` on the compact manifold `M`.
  obtain ⟨c, hc, hJc⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_almostComplexStructureAt J₀
    isCompact_univ (fun x _ ↦ hJ₀ x) he
  -- The energy theorem for the closed pole disc as a window of the inserted plane, with `ρ = 1`
  -- and the constant structure `J₀`.
  obtain ⟨δ, hδ, h0⟩ :=
    hω.exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_capping_plane hq
      hHb hHbs (ρ := 1) (J' := fun _ ↦ J₀.almostComplexStructureAt) isOpen_univ
      (equivRealProdCLM.symm.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall 0 _))
      (subset_univ _) (fun w hw ↦ by simpa using mem_closedBall_zero_iff.1 hw)
      (fun α ↦ contDiffOn_almostComplexInChartAt_const J₀ α) (fun _ _ x ↦ hJ₀ x)
      (fun x ↦ he.mdifferentiableAt one_ne_zero) he_inj hc (fun _ _ x v ↦ hJc x (mem_univ x) v)
      (fun _ hw ↦ norm_mvfderiv_hamiltonianVectorField_negativePlanePerturbation_le_zero ω e _ 1 hw)
      fun _ hw ↦
        norm_mvfderiv_hamiltonianVectorField_negativePlanePerturbation_le_zero ω e _ Complex.I hw
  refine ⟨δ, hδ, fun Ω L u Jk E₀ hΩ hΩP hL hu hfl hJ hE ↦ ?_⟩
  have hΩD : Ω ⊆ D := hΩP.trans (preimage_mono ball_subset_closedBall)
  obtain ⟨φ, hφ, Z, v, m, hZΩ, hconc, hv, hconv, hpt, hdconv, hvfl, hint, hδm, hm, hmE⟩ :=
    h0 hΩ hΩD hL (fun k ↦ by linarith [hL k]) hu hfl (fun k w hw ↦ hJ k w (hΩP hw)) hE
  -- On the pole disc the energy densities of the plane datum are the area densities, and its
  -- Floer equation is the equation of `J₀`.
  have hdens := floerEnergyDensity_negativePlanePerturbation_eqOn_pole ω (Hb q)
  have hΩZ : MeasurableSet (Ω \ ↑Z) := hΩ.measurableSet.diff Z.finite_toSet.measurableSet
  refine ⟨φ, Z, v, m, hφ, hZΩ, fun z hz ε hε ↦ (hconc z hz ε hε).mono fun n hn ↦
      hn.trans_eq (setIntegral_congr_fun (measurableSet_ball.inter hΩ.measurableSet)
        ((hdens _).mono (inter_subset_right.trans hΩD))), hv, hconv, hpt, hdconv,
    fun y hy ↦ ?_, hint.congr_fun ((hdens v).mono (sdiff_subset.trans hΩD)) hΩZ, hδm,
    fun z hz ↦ ?_, ?_⟩
  · have h := hvfl y hy
    rwa [ω.perturbedMFDeriv_congr_perturbation (Ks' := fun _ _ ↦ 0) (Kt' := fun _ _ ↦ 0) _
      (negativePlanePerturbation_eq_zero_of_mem_pole _ (hΩD hy.1) 1)
      (negativePlanePerturbation_eq_zero_of_mem_pole _ (hΩD hy.1) Complex.I)] at h
  -- Small discs about a bubbling point lie in `Ω`, so in the pole disc.
  · obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.1 hΩ z (hZΩ hz)
    filter_upwards [hm z hz, Ioo_mem_nhdsGT hr] with ε hε hεr
    have hεD : ball z ε ⊆ D := (ball_subset_ball hεr.2.le).trans (hrΩ.trans hΩD)
    rw [setIntegral_congr_fun (measurableSet_ball.diff (measurableSet_singleton z))
      ((hdens v).mono (sdiff_subset.trans hεD))] at hε
    exact hε.congr fun n ↦ setIntegral_congr_fun measurableSet_ball ((hdens _).mono hεD)
  · rwa [setIntegral_congr_fun hΩZ ((hdens v).mono (sdiff_subset.trans hΩD))] at hmE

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
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb r))) :
    ∃ δ > 0, ∃ κ : ℝ × ℝ → ℝ, (∀ z, 0 < κ z) ∧
      ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
        ⦃Jk : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃E₀ : ℝ≥0⦄,
      IsOpen Ω → Ω ⊆ equivRealProdCLM.symm ⁻¹' ball 0 (2 * Real.exp (2 * π)) →
      (∀ k, 4 < L k) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | equivRealProdCLM.symm z = q.endCenter ∨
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
  set D : Set (ℝ × ℝ) := equivRealProdCLM.symm ⁻¹' closedBall 0 (2 * Real.exp (2 * π))
  obtain ⟨c, hc, hJc⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_almostComplexStructureAt J₀
    isCompact_univ (fun x _ ↦ hJ₀ x) he
  obtain ⟨δ, hδ, h1⟩ :=
    hω.exists_pos_forall_tendsto_setIntegral_eval₂_ball_subseq_off_finset_capping_pole J₀ hJ₀ he
      he_inj hq hHb hHbs
  -- The bubbles on the closed pole disc as a window of the inserted plane, with `ρ = 1` and the
  -- constant structure `J₀`.
  obtain ⟨κ, hκ, hbub⟩ := exists_pos_forall_exists_rescale_capping_plane hω hq hHb hHbs (ρ := 1)
    (J' := fun _ ↦ J₀.almostComplexStructureAt) (subset_univ D)
    (fun w hw ↦ by simpa using mem_closedBall_zero_iff.1 hw)
    (fun α ↦ contDiffOn_almostComplexInChartAt_const J₀ α) (fun _ _ x ↦ hJ₀ x)
    (fun _ _ ↦ ⟨J₀, fun x v ↦ SmoothAlmostComplexStructure.almostComplexStructureAt_apply _ x v⟩)
    (fun x ↦ he.mdifferentiableAt one_ne_zero) he_inj hc (fun _ _ x v ↦ hJc x (mem_univ x) v)
    (fun _ hw ↦ norm_mvfderiv_hamiltonianVectorField_negativePlanePerturbation_le_zero ω e _ 1 hw)
    fun _ hw ↦
      norm_mvfderiv_hamiltonianVectorField_negativePlanePerturbation_le_zero ω e _ Complex.I hw
  refine ⟨δ, hδ, κ, hκ, fun Ω L u Jk E₀ hΩ hΩP hL hu hfl hJ hE ↦ ?_⟩
  obtain ⟨φ, Z, v, m, hφ, hZΩ, hconc, hv, hconv, hpt, hdconv, hvfl, hint_v, hδm, hm, hmE⟩ :=
    h1 hΩ hΩP hL hu hfl hJ hE
  refine ⟨φ, Z, v, m, hφ, hZΩ, hconc, hv, hconv, hpt, hdconv, hvfl, hint_v, hδm, hm, hmE,
    fun z hz ↦ ?_⟩
  -- On the pole disc the area densities are the energy densities of the plane datum, so energy at
  -- least `δ` concentrates at `z`, which carries the mass `m z`, and `z` carries a bubble of area
  -- at most `m z`.
  have hΩD : Ω ⊆ D := hΩP.trans (preimage_mono ball_subset_closedBall)
  have hdens := floerEnergyDensity_negativePlanePerturbation_eqOn_pole ω (Hb q)
  obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.1 hΩ z (hZΩ hz)
  exact hbub (L := fun n ↦ L (φ n)) (u := fun n ↦ u (φ n)) (Jk := fun n ↦ Jk (φ n)) hΩ hΩD
    (hZΩ hz) hδ (fun _ ↦ hL _) (fun n ↦ by linarith [hL (φ n)]) (fun _ ↦ hu _) (fun _ ↦ hfl _)
    (fun _ w hw ↦ hJ _ w (hΩP hw)) (fun _ ↦ hE _)
    (fun ε hε ↦ (hconc z hz ε hε).mono fun n hn ↦ hn.trans_eq
      (setIntegral_congr_fun (measurableSet_ball.inter hΩ.measurableSet)
        ((hdens _).mono (inter_subset_right.trans hΩD))).symm)
    (hint_v.congr_fun ((hdens v).symm.mono (sdiff_subset.trans hΩD))
      (hΩ.measurableSet.diff Z.finite_toSet.measurableSet))
    (by
      filter_upwards [hm z hz, Ioo_mem_nhdsGT hr] with ε hε hεr
      have hεD : ball z ε ⊆ D := (ball_subset_ball hεr.2.le).trans (hrΩ.trans hΩD)
      rw [← setIntegral_congr_fun (measurableSet_ball.diff (measurableSet_singleton z))
        ((hdens v).mono (sdiff_subset.trans hεD))] at hε
      exact hε.congr fun n ↦ (setIntegral_congr_fun measurableSet_ball ((hdens _).mono hεD)).symm)

end TauCeti.SmoothTwoForm.IsNondegenerate
