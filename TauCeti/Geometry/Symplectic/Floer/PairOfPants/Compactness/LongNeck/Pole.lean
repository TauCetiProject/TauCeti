/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Infinity.Bubble
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capped
import TauCeti.Geometry.Symplectic.Floer.Manifold.Pullback
import TauCeti.Geometry.Symplectic.JHolomorphic.RealChart

/-!
# The pole `∞` of the capped comparison family as the necks stretch

The comparison between the pair-of-pants product and the quantum product caps the three ends of
the pair of pants `S = ℂ ∖ {0, 1}` with Piunikhin–Salamon–Schwarz planes. The result is a sphere
with three poles `0`, `1` and `∞`, carrying the data
`K_R = TauCeti.Floer.cappedComparisonPerturbation H R` and the structures
`J_R = TauCeti.SmoothTwoForm.Compatible.cappedComparisonAlmostComplex h₀ J hJ R`, with necks of
length `L(R) = TauCeti.Floer.comparisonNeckLength R` along the three ends; for `R ≥ 2`,
`L(R) = R - 1`. The data are standard beyond the radius `2 exp (2π (L(R) + 3))`, which
grows without bound as `R → ∞`, so the theorem at the pole `∞` of
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capped.Pole`, which needs one radius for
all parameters of a compact window, does not apply to the long-neck end `R → ∞`.

This file treats the pole `∞` uniformly in `R ≥ 0`, in a chart moved with the neck. Let
`χ_R = TauCeti.ThricePuncturedSphere.Puncture.endShift ∞ (L(R))` be the translation by the neck
length along the output end, the dilation `w ↦ exp (2π L(R)) w`. For `R ≥ 2` it is the translation
under which `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LongNeck.Closed` reads the
cap of the output PSS plane. Beyond the fixed radius `2 exp (6π)` the data pulled back along `χ_R`
are standard for every `R`: the perturbation vanishes and the structure is the base structure `J₀`
(`cappedComparison_endShift_eq_of_lt_norm`, in the namespace
`TauCeti.SmoothTwoForm.Compatible`). So the translate `u ∘ χ_R` of a solution of symplectic area at
most `A` is `J₀`-holomorphic there, with area there at most `A + 2 (B₀ + B₁ + B_∞)`, the energy
bound of the family
(`isComplexLinearMap_and_integrableOn_and_setIntegral_le_comp_endShift_cappedComparison`, in the
same namespace).

The analysis at `∞` for maps that are `J₀`-holomorphic near `∞`
(`IsNondegenerate.exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_update_inv`, in the
namespace `TauCeti.SmoothTwoForm`) then applies to the translates, with one radius for all `R ≥ 0`
(in the namespace `TauCeti.SmoothTwoForm.Compatible`,
`exists_pos_forall_exists_rescale_lintegral_eval₂_le_cappedComparison_endShift_update_inv`). Each
translate `uₖ ∘ χ_{Rₖ}` has a limit `qₖ` at `∞`, and its expression `wₖ(y) = uₖ(χ_{Rₖ}(y⁻¹))` in
the chart at `∞`, filled with `qₖ` at `0`, is smooth and `J₀`-holomorphic on the disc
`‖y‖ < (2 exp (6π))⁻¹`. Along a subsequence the `wₖ`
converge in `C¹` on an open set `Ω` of that disc off a finite set `Z` of bubbling points; every
point of `Z` carries a mass and a bubble, a smooth `J₀`-holomorphic plane whose area lies between a
quantum fixed before the sequence and the mass. The pole `∞` itself is the point `0` of the chart:
at the long-neck end it is either a point of convergence or a bubbling point carrying a bubble.

The points `y ≠ 0` of the chart are the points `y⁻¹` of the cap windows of the output PSS plane in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LongNeck.Closed`. The energy accounting
of the limit at the pole jointly with the other pieces, the sphere trees at the bubbling points and
the Floer cylinders breaking off along the necks are not treated here.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on
  the comparison of the pair-of-pants product with the quantum product.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.5
  (removal of singularities) and Section 4.6 (bubbling off at the points where energy
  concentrates).
-/

public section

open Complex Filter Function MeasureTheory Metric Real Set Topology TauCeti.ThricePuncturedSphere
open scoped Manifold
open TauCeti.Complex (realChart det_fderiv_realChart_nonneg equivRealProdCLM_symm_realChart
  realChart_injective)

namespace TauCeti.SmoothTwoForm.Compatible

open Floer

section Standard

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I (⊤ : ℕ∞) M] {σ : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}
  {H : Puncture → ℝ → M → ℝ}

/-- **The data of the capped comparison family are standard beyond a fixed radius after the
translation by the neck length.** For every `R`, let `χ_R` be the translation
`TauCeti.ThricePuncturedSphere.Puncture.endShift ∞ (L(R))` by the neck length
`L(R) = TauCeti.Floer.comparisonNeckLength R` along the output end. At every point `χ_R(w)` with
`‖w‖ > 2 exp (6π)`, the perturbation `K_R` vanishes and the structure `J_R` is the base structure
`J₀`. -/
theorem cappedComparison_endShift_eq_of_lt_norm (h₀ : σ.Compatible J₀)
    (J : Puncture → ℝ → SmoothAlmostComplexStructure I M) (hJ : ∀ q t, σ.Tames (J q t)) (R : ℝ)
    {w : ℂ} (hw : 2 * Real.exp (6 * π) < ‖w‖) :
    (∀ x, cappedComparisonPerturbation H R (Puncture.inf.endShift (comparisonNeckLength R) w) x =
      0) ∧
      h₀.cappedComparisonAlmostComplex J hJ R
        (Puncture.inf.endShift (comparisonNeckLength R) w) = J₀ := by
  set L := comparisonNeckLength R
  -- The translation along the output end is the dilation by `exp (2π L)`.
  have hχ : ‖Puncture.inf.endShift L w‖ = Real.exp (2 * π * L) * ‖w‖ := by
    simp [Puncture.endShift_apply, Complex.norm_exp]
  have hT : Puncture.inf.endShift L w ∉ truncation (L + 3) := by
    refine notMem_truncation_of_lt_norm le_rfl ?_
    calc 2 * Real.exp (2 * π * (L + 3)) = Real.exp (2 * π * L) * (2 * Real.exp (6 * π)) := by
          rw [show 2 * π * (L + 3) = 2 * π * L + 6 * π by ring, Real.exp_add]; ring
      _ < Real.exp (2 * π * L) * ‖w‖ := mul_lt_mul_of_pos_left hw (Real.exp_pos _)
      _ = ‖Puncture.inf.endShift L w‖ := hχ.symm
  rw [cappedComparisonPerturbation_def, h₀.cappedComparisonAlmostComplex_def J hJ R]
  exact ⟨cappedPerturbation_eq_zero_of_notMem_truncation hT,
    h₀.cappedAlmostComplex_eq_base_of_notMem_truncation J hJ _ hT⟩

/-- **A solution of the capped comparison family near the pole `∞`, translated by the neck
length.** Let `σ` be a two-form on `M` compatible with a smooth almost complex structure `J₀`, let
the end structures `J q t` be tamed by `σ`, and let `H_q` be period-one `C¹` Hamiltonians with
`|H_q| ≤ B_q`. Let `R ≥ 0`, and let `χ_R` be the translation
`TauCeti.ThricePuncturedSphere.Puncture.endShift ∞ (L(R))` by the neck length
`L(R) = TauCeti.Floer.comparisonNeckLength R` along the output end. Let `u` be a `C¹` map of the
plane chart `ℝ × ℝ ≅ ℂ` of the three-pole sphere into `M` solving the Floer equation
`(du - X_{K_R})^{0,1} = 0` for the structures `J_R(z, u)` of the comparison family, with integrable
symplectic area density and area `∫ u^* σ ≤ A`. Then outside the disc of radius `2 exp (6π)`, which
does not depend on `R`, the translate `u ∘ χ_R` is `J₀`-holomorphic, its area density is
integrable, and its area is at most `A + 2 (B₀ + B₁ + B_∞)`. -/
theorem isComplexLinearMap_and_integrableOn_and_setIntegral_le_comp_endShift_cappedComparison
    (h₀ : σ.Compatible J₀) (J : Puncture → ℝ → SmoothAlmostComplexStructure I M)
    (hJ : ∀ q t, σ.Tames (J q t)) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) {R : ℝ} (hR : 0 ≤ R) {u : ℝ × ℝ → M}
    {A : ℝ} (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
    (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((h₀.cappedComparisonAlmostComplex J hJ R
        (equivRealProdCLM.symm z)).almostComplexStructureAt (u z))
      (σ.perturbedMFDeriv
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I)
        u z).toLinearMap)
    (hA : Integrable fun z ↦ (SmoothBundleForm.eval₂ σ (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ))
    (harea : ∫ z, (SmoothBundleForm.eval₂ σ (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ) ≤ A) :
    (∀ z ∈ equivRealProdCLM.symm ⁻¹' (closedBall 0 (2 * Real.exp (6 * π)))ᶜ,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J₀.almostComplexStructureAt
          ((u ∘ realChart (Puncture.inf.endShift (comparisonNeckLength R))) z))
        (σ.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0)
          (u ∘ realChart (Puncture.inf.endShift (comparisonNeckLength R))) z).toLinearMap) ∧
    IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ σ
      ((u ∘ realChart (Puncture.inf.endShift (comparisonNeckLength R))) z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ realChart (Puncture.inf.endShift (comparisonNeckLength R))) z
        stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ realChart (Puncture.inf.endShift (comparisonNeckLength R))) z
        stdComplexLineImag) : ℝ))
      (equivRealProdCLM.symm ⁻¹' (closedBall 0 (2 * Real.exp (6 * π)))ᶜ) ∧
    ∫ z in equivRealProdCLM.symm ⁻¹' (closedBall 0 (2 * Real.exp (6 * π)))ᶜ,
      (SmoothBundleForm.eval₂ σ
        ((u ∘ realChart (Puncture.inf.endShift (comparisonNeckLength R))) z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ realChart (Puncture.inf.endShift (comparisonNeckLength R)))
          z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ realChart (Puncture.inf.endShift (comparisonNeckLength R)))
          z stdComplexLineImag) : ℝ) ≤ A + 2 * ∑ q, B q := by
  set Ks : ℝ × ℝ → M → ℝ := fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1
  set Kt : ℝ × ℝ → M → ℝ :=
    fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I
  set χ := realChart (Puncture.inf.endShift (comparisonNeckLength R))
  set S : Set (ℝ × ℝ) := equivRealProdCLM.symm ⁻¹' (closedBall 0 (2 * Real.exp (6 * π)))ᶜ
  have hSm : MeasurableSet S := (isClosed_closedBall.isOpen_compl.preimage
    equivRealProdCLM.symm.continuous).measurableSet
  -- The translation is a holomorphic, orientation-preserving and injective change of coordinates.
  have hχd (z : ℝ × ℝ) : DifferentiableAt ℝ χ z :=
    (Puncture.inf.contDiff_realChart_endShift _ (n := 1)).differentiable one_ne_zero z
  have hdet (z : ℝ × ℝ) : 0 ≤ (fderiv ℝ χ z).det :=
    det_fderiv_realChart_nonneg (Puncture.inf.hasDerivAt_endShift _ _)
  have hinj : InjOn χ S := (realChart_injective (Puncture.inf.endShift_injective _)).injOn
  have hum (z : ℝ × ℝ) : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u z := (hu.mdifferentiable one_ne_zero) z
  -- At the image of a point of `S`, the comparison datum vanishes and the structure is `J₀`.
  have hstd {z : ℝ × ℝ} (hz : z ∈ S) :=
    h₀.cappedComparison_endShift_eq_of_lt_norm (H := H) J hJ R (w := equivRealProdCLM.symm z)
      (by simpa [S] using hz)
  have hK0 {z : ℝ × ℝ} (hz : z ∈ S) : Ks (χ z) = (fun _ ↦ 0) ∧ Kt (χ z) = fun _ ↦ 0 :=
    ⟨funext fun x ↦ by simp [Ks, χ, (hstd hz).1 x], funext fun x ↦ by simp [Kt, χ, (hstd hz).1 x]⟩
  refine ⟨fun z hz ↦ ?_, ?_, ?_⟩
  · -- `u` is `J₀`-holomorphic at `χ z`, and holomorphic changes of coordinates preserve this.
    have h := hfl (χ z)
    rw [equivRealProdCLM_symm_realChart, (hstd hz).2, σ.perturbedMFDeriv_congr_perturbation
      (Ks' := fun _ _ ↦ 0) (Kt' := fun _ _ ↦ 0) u (hK0 hz).1 (hK0 hz).2] at h
    have h' := σ.isComplexLinearMap_perturbedMFDeriv_perturbationPullback (Ks := fun _ _ ↦ 0)
      (Kt := fun _ _ ↦ 0) (hχd z) (hum _) mdifferentiableAt_const mdifferentiableAt_const
      (isComplexLinearMap_fderiv_realChart (Puncture.inf.hasDerivAt_endShift _ _)) h
    rwa [perturbationPullback_zero, perturbationPullback_zero] at h'
  · -- The area density of `u ∘ χ` is the Jacobian of `χ` times that of `u` at `χ z`.
    refine (integrableOn_image_iff_of_eq_abs_det_smul hSm hinj (fun z _ ↦ hχd z)
      fun z _ ↦ ?_).1 hA.integrableOn
    rw [abs_of_nonneg (hdet z), smul_eq_mul]
    exact σ.eval₂_mfderiv_comp_stdComplexLine (hχd z) (hum _)
  · -- The area of `u ∘ χ` over `S` is the area of `u` over `χ '' S`, where the area density is the
    -- energy density; the energy over any region is at most `A + 2 (B₀ + B₁ + B_∞)`.
    rw [← σ.integral_eval₂_mfderiv_stdComplexLine_image hSm hinj (fun z _ ↦ hχd z)
      (fun z _ ↦ hdet z) fun z _ ↦ hum _]
    have hSχ : MeasurableSet (χ '' S) := hSm.image_of_continuousOn_injOn
      (Puncture.inf.contDiff_realChart_endShift _ (n := 0)).continuous.continuousOn hinj
    rw [setIntegral_congr_fun hSχ (g := σ.floerEnergyDensity Ks Kt u) fun y ⟨z, hz, hzy⟩ ↦ ?_]
    · exact h₀.isNondegenerate.setIntegral_floerEnergyDensity_cappedComparisonPerturbation_le hH
        hHs hB hR hu (fun z ↦ h₀.tames_almostComplexStructureAt_cappedComparisonAlmostComplex J hJ
          R _ _) hfl hA harea _
    · subst hzy
      exact (σ.floerEnergyDensity_of_eq_zero u (hK0 hz).1 (hK0 hz).2).symm

end Standard

section Closed

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {σ : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}
  {H : Puncture → ℝ → M → ℝ} {e : M → F}

/-- **Bubbles at the pole `∞` of the capped comparison family as the necks stretch, in a closed
manifold.** Let `σ` be a two-form on a closed manifold `M` compatible with a smooth almost complex
structure `J₀`, let the end structures `J q t` be tamed by `σ`, and let `H_q` be period-one `C¹`
Hamiltonians with `|H_q| ≤ B_q`. Take the data `K_R` and the structures `J_R` of the capped
comparison family, and let `χ_R` be the translation
`TauCeti.ThricePuncturedSphere.Puncture.endShift ∞ (L(R))` by the neck length
`L(R) = TauCeti.Floer.comparisonNeckLength R` along the output end, which is `R - 1` for `R ≥ 2`.
Let `e : M → F` be an injective `C¹` map into a normed space, such as the Whitney embedding. There
are a threshold `δ > 0` and quanta `κ z > 0` with the following property. Let `uₖ` be `C¹` maps of
the plane chart `ℝ × ℝ ≅ ℂ` of the three-pole sphere into `M` solving the Floer equation
`(du - X_{K_{Rₖ}})^{0,1} = 0` for the structures `J_{Rₖ}(z, u)`, with `Rₖ ≥ 0` (for instance along
the long-neck end `Rₖ → ∞`), integrable symplectic area density and area `∫ uₖ^* σ ≤ A`. Then each
translate `uₖ ∘ χ_{Rₖ}` has a limit `qₖ` at the pole `∞`, and its expression
`wₖ(y) = uₖ(χ_{Rₖ}(y⁻¹))` in the chart at `∞`, filled with `qₖ` at `0`, is smooth and
`J₀`-holomorphic on the disc `‖y‖ < (2 exp (6π))⁻¹`. For every open set `Ω` of that disc there are
a subsequence `φ`, a finite set `Z ⊆ Ω`, a map `v` and masses `m` such that, along `φ`,

* every disc about a point of `Z` eventually carries area of `wₖ` at least `δ`;
* `v` is `C¹` and `J₀`-holomorphic on `Ω \ Z`, with integrable area density there, and the `wₖ`
  converge to `v` on `Ω \ Z`, locally uniformly after applying `e`, pointwise in `M`, and in `C¹`
  in every chart of `M`;
* every point `z ∈ Z` carries a mass `m z ≥ δ`, and the area of `v` over `Ω \ Z` and the masses
  together are at most `A + 2 (B₀ + B₁ + B_∞)`;
* every point `z ∈ Z` carries a bubble: along a further subsequence the maps `wₖ` rescaled at
  points `cₙ → z` by factors `εₙ → 0` converge to a smooth `J₀`-holomorphic plane, whose area lies
  between `κ z` and the mass `m z`.

The pole `∞` is the point `0` of the chart: if it lies in `Ω`, it is a point of `C¹` convergence
or a bubbling point carrying a bubble. -/
theorem exists_pos_forall_exists_rescale_lintegral_eval₂_le_cappedComparison_endShift_update_inv
    (h₀ : σ.Compatible J₀) (J : Puncture → ℝ → SmoothAlmostComplexStructure I M)
    (hJ : ∀ q t, σ.Tames (J q t)) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∃ κ : ℝ × ℝ → ℝ, (∀ z, 0 < κ z) ∧
      ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃R : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃A : ℝ⦄,
      IsOpen Ω → Ω ⊆ equivRealProdCLM.symm ⁻¹' ball 0 (2 * Real.exp (6 * π))⁻¹ →
      (∀ k, 0 ≤ R k) → (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 (u k)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.cappedComparisonAlmostComplex J hJ (R k)
          (equivRealProdCLM.symm z)).almostComplexStructureAt (u k z))
        (σ.perturbedMFDeriv
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap) →
      (∀ k, Integrable fun z ↦ (SmoothBundleForm.eval₂ σ (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) →
      (∀ k, ∫ z, (SmoothBundleForm.eval₂ σ (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ) ≤ A) →
      ∃ (q : ℕ → M) (w : ℕ → ℝ × ℝ → M),
        (∀ k, Tendsto (u k ∘ realChart (Puncture.inf.endShift (comparisonNeckLength (R k))))
          (cocompact (ℝ × ℝ)) (𝓝 (q k))) ∧
        (∀ k, w k = update (fun y ↦ (u k ∘ realChart
          (Puncture.inf.endShift (comparisonNeckLength (R k)))) (realChart (fun ζ ↦ ζ⁻¹) y)) 0
          (q k)) ∧
        (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (w k)
          (equivRealProdCLM.symm ⁻¹' ball 0 (2 * Real.exp (6 * π))⁻¹)) ∧
        (∀ k, ∀ y ∈ equivRealProdCLM.symm ⁻¹' ball 0 (2 * Real.exp (6 * π))⁻¹,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ)
            (J₀.almostComplexStructureAt (w k y))
            (σ.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) (w k) y).toLinearMap) ∧
        ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ), StrictMono φ ∧
          ↑Z ⊆ Ω ∧
          (∀ z ∈ Z, ∀ r > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z r ∩ Ω,
            (SmoothBundleForm.eval₂ σ (w (φ n) y)
              (mfderiv 𝓘(ℝ, ℝ × ℝ) I (w (φ n)) y stdComplexLineReal)
              (mfderiv 𝓘(ℝ, ℝ × ℝ) I (w (φ n)) y stdComplexLineImag) : ℝ)) ∧
          ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (Ω \ ↑Z) ∧
          TendstoLocallyUniformlyOn (fun n ↦ e ∘ w (φ n)) (e ∘ v) atTop (Ω \ ↑Z) ∧
          (∀ y ∈ Ω \ ↑Z, Tendsto (fun n ↦ w (φ n) y) atTop (𝓝 (v y))) ∧
          (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ w (φ n)))
            (fderiv ℝ (extChartAt I α ∘ v)) atTop ((Ω \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
          (∀ y ∈ Ω \ ↑Z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
            (J₀.almostComplexStructureAt (v y))
            (σ.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y).toLinearMap) ∧
          IntegrableOn (fun y ↦ (SmoothBundleForm.eval₂ σ (v y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I v y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I v y stdComplexLineImag) : ℝ)) (Ω \ ↑Z) ∧
          (∀ z ∈ Z, δ ≤ m z) ∧
          (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
              (SmoothBundleForm.eval₂ σ (w (φ n) y)
                (mfderiv 𝓘(ℝ, ℝ × ℝ) I (w (φ n)) y stdComplexLineReal)
                (mfderiv 𝓘(ℝ, ℝ × ℝ) I (w (φ n)) y stdComplexLineImag) : ℝ)) atTop
            (𝓝 (m z + ∫ y in ball z ε \ {z}, (SmoothBundleForm.eval₂ σ (v y)
              (mfderiv 𝓘(ℝ, ℝ × ℝ) I v y stdComplexLineReal)
              (mfderiv 𝓘(ℝ, ℝ × ℝ) I v y stdComplexLineImag) : ℝ)))) ∧
          (∫ y in Ω \ ↑Z, (SmoothBundleForm.eval₂ σ (v y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I v y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I v y stdComplexLineImag) : ℝ)) + ∑ z ∈ Z, m z ≤ A + 2 * ∑ q, B q ∧
          ∀ z ∈ Z, ∃ (ψ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (b : ℝ × ℝ → M), StrictMono ψ ∧
            (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z) ∧ Tendsto ε atTop (𝓝 0) ∧
            TendstoLocallyUniformly (fun n y ↦ e (w (φ (ψ n)) (c' n + ε n • y))) (e ∘ b) atTop ∧
            ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) b ∧
            (∀ y, mfderiv 𝓘(ℝ, ℝ × ℝ) I b y stdComplexLineImag =
              J₀.almostComplexStructureAt (b y) (mfderiv 𝓘(ℝ, ℝ × ℝ) I b y stdComplexLineReal)) ∧
            ENNReal.ofReal (κ z) ≤ ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ σ (b y)
              (mfderiv 𝓘(ℝ, ℝ × ℝ) I b y stdComplexLineReal)
              (mfderiv 𝓘(ℝ, ℝ × ℝ) I b y stdComplexLineImag)) ∧
            ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ σ (b y)
              (mfderiv 𝓘(ℝ, ℝ × ℝ) I b y stdComplexLineReal)
              (mfderiv 𝓘(ℝ, ℝ × ℝ) I b y stdComplexLineImag)) ≤ ENNReal.ofReal (m z) := by
  obtain ⟨δ, hδ, κ, hκ, hinf⟩ :=
    h₀.isNondegenerate.exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_update_inv
      J₀ (fun x ↦ (h₀.compatibleAt x).tames) he he_inj (2 * Real.exp (6 * π))
  refine ⟨δ, hδ, κ, hκ, fun Ω R u A hΩ hΩρ hR hu hfl hA harea ↦ ?_⟩
  -- Translated by the neck length, every solution is `J₀`-holomorphic outside the disc of radius
  -- `2 exp (6π)`, with area there at most `A + 2 (B₀ + B₁ + B_∞)`.
  have h (k : ℕ) :=
    h₀.isComplexLinearMap_and_integrableOn_and_setIntegral_le_comp_endShift_cappedComparison J hJ
      hH hHs hB (hR k) (hu k) (hfl k) (hA k) (harea k)
  exact hinf hΩ hΩρ
    (fun k ↦ ((hu k).comp (Puncture.inf.contDiff_realChart_endShift _).contMDiff).contMDiffOn)
    (fun k ↦ (h k).1) (fun k ↦ (h k).2.1) fun k ↦ (h k).2.2

end Closed

end TauCeti.SmoothTwoForm.Compatible
