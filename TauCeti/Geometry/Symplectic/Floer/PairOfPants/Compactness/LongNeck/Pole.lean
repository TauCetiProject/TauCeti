/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Infinity.Bubble
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capped
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart
import TauCeti.Geometry.Symplectic.Floer.Manifold.Affine

/-!
# The pole `∞` of the output plane at the long-neck end of the capped comparison family

The comparison between the pair-of-pants product and the quantum product caps the three ends of
the pair of pants `S = ℂ ∖ {0, 1}` with Piunikhin–Salamon–Schwarz planes, giving a sphere with
three poles `0`, `1` and `∞`, with the data `K_R = TauCeti.Floer.cappedComparisonPerturbation H R`
and the structures `J_R = TauCeti.SmoothTwoForm.Compatible.cappedComparisonAlmostComplex h₀ J hJ R`.
As `R → ∞` the necks of length `R - 1` along the three ends stretch, and the sphere breaks into the
pair of pants and three PSS planes. The pole `∞` of the sphere is the pole of the PSS plane capping
the output end. For parameters in a compact window it is treated in the chart `y ↦ y⁻¹`
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capped.Pole`). That chart does not see
the output plane at the long-neck end: the region where the data are standard moves off to `∞`
with `R`. This file treats the pole at the long-neck end, and in fact uniformly in `R ≥ 0`.

**The data near the pole.** For every `R ≥ 0` the datum `K_R` vanishes and `J_R` is the base
structure `J₀` outside the disc of radius `2 exp (2π (R + 3))`
(`TauCeti.SmoothTwoForm.Compatible.cappedComparison_eq_of_lt_norm`). So every solution `u` is
`J₀`-holomorphic there, with area there at most `A + 2 (B₀ + B₁ + B_∞)`.

**The chart at the pole.** Let `λ_R = 4 exp (2π (R + 3))`. The rescaled solution `w ↦ u (λ_R w)`
is `J₀`-holomorphic outside the disc of radius `1/2` (the Floer equation read through an affine
map, `TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_realChart_add_mul`), and its
area there is the area of `u` outside the disc of radius `λ_R / 2`, by the scaling of the area
density (`TauCeti.SmoothTwoForm.floerEnergyDensity_comp_realChart_add_mul`) and of Lebesgue
measure. So the expression of `u` in the chart `y ↦ λ_R y⁻¹` at the pole, `w(y) = u (λ_R y⁻¹)`,
falls under the analysis at `∞` of maps that are `J₀`-holomorphic outside a fixed disc
(`IsNondegenerate.exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_update_inv`, in
the namespace `TauCeti.SmoothTwoForm`), on the disc `‖y‖ < 2`, with a threshold and quanta that
do not depend on `R`.

This chart is the pole chart of the output plane piece. The plane piece at the long-neck end is the
solution read in the end coordinates `z = (s, t)` of the output end translated by `R + 3`,
`ψ_R(z) = φ'_∞(z + (R + 3, 0))`
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LongNeck.Plane`), and its pole is
`s → ∞`, where `y = φ_∞(z) = 2 exp (-2π (s + i t))` tends to `0`. The two readings agree:
`λ_R φ_∞(z)⁻¹ = ψ_R(z)` (`TauCeti.Floer.smul_realChart_inv_endChart_inf`). Hence `w ∘ φ_∞` is
the plane piece, and `w` extends it across its pole.

## Main results

* `exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_cappedComparison_longNeck_inv`,
  in the namespace `TauCeti.SmoothTwoForm.Compatible`: for solutions with arbitrary parameters
  `Rₖ ≥ 0`, in particular as `Rₖ → ∞`, each solution has a limit at the pole, its expression in
  the pole chart of the output plane, filled with that limit at `0`, is smooth and
  `J₀`-holomorphic on the disc `‖y‖ < 2`, and along a subsequence these expressions converge in
  `C¹` off finitely many bubbling points, each carrying a mass and a bubble. The pole itself is
  either a point of `C¹` convergence or a bubbling point.
* `TauCeti.Floer.smul_realChart_inv_endChart_inf`: the pole chart of the output plane, composed
  with its end chart, is the translated end chart of the output end.

The Floer cylinders breaking off along the necks and the sphere trees at the bubbling points are
not treated here.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on
  the comparison of the pair-of-pants product with the quantum product.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.5
  (removal of singularities) and Section 4.6 (bubbling off at the points where energy
  concentrates).
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
open scoped Manifold Pointwise
open TauCeti.Complex (realChart realChart_apply)

namespace TauCeti.Floer

/-- **The pole chart of the output plane at the long-neck end.** The end chart
`φ_∞(z) = 2 exp (-2π z)` of the output end, followed by the chart `y ↦ λ_R y⁻¹` with
`λ_R = 4 exp (2π (R + 3))`, is the positive end chart of the output end translated by `R + 3`. -/
theorem smul_realChart_inv_endChart_inf (R : ℝ) (z : ℝ × ℝ) :
    (4 * Real.exp (2 * Real.pi * (R + 3))) • realChart (fun ζ ↦ ζ⁻¹) (endChart .inf z) =
      positiveEndChart .inf (z + (R + 3, 0)) := by
  rw [positiveEndChart_apply, endChart_apply, endChart_apply, realChart_apply,
    ContinuousLinearEquiv.symm_apply_apply, ← map_smul]
  congr 1
  obtain ⟨s, t⟩ := z
  simp only [Puncture.endSign_inf, Puncture.cylindricalEndLift_inf, Complex.real_smul,
    Complex.ofReal_mul, Complex.ofReal_exp, Complex.equivRealProdCLM_symm_apply, Prod.smul_mk,
    Prod.mk_add_mk, smul_eq_mul, add_zero, Complex.ofReal_ofNat, Complex.ofReal_add,
    Complex.ofReal_neg, Complex.ofReal_one]
  rw [mul_inv, ← Complex.exp_neg,
    show ∀ a b : ℂ, 4 * a * (2⁻¹ * b) = 2 * (a * b) from fun a b ↦ by ring, ← Complex.exp_add]
  congr 2
  ring

end TauCeti.Floer

namespace TauCeti.SmoothTwoForm.Compatible

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {σ : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}
  {H : Puncture → ℝ → M → ℝ} {e : M → F}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- The affine map `w ↦ 0 + c w` of `ℂ`, for real `c`, read in real coordinates, is the scaling by
`c`. -/
private theorem realChart_zero_add_ofReal_mul (c : ℝ) :
    (realChart fun w ↦ 0 + (c : ℂ) * w) = fun z ↦ c • z := funext fun z ↦ by
  rw [realChart_apply, zero_add, ← Complex.real_smul, map_smul,
    ContinuousLinearEquiv.apply_symm_apply]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- A map `J₀`-holomorphic at `c • z` gives a map `w ↦ u (c • w)` `J₀`-holomorphic at `z`: the
case of the zero datum and a real scaling of
`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_realChart_add_mul`. -/
private theorem isComplexLinearMap_perturbedMFDeriv_zero_comp_smul {u : ℝ × ℝ → M} {c : ℝ}
    {z : ℝ × ℝ} (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (c • z))
    (h : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J₀.almostComplexStructureAt (u (c • z)))
      (σ.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) u (c • z)).toLinearMap) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J₀.almostComplexStructureAt (u (c • z)))
      (σ.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun w ↦ u (c • w)) z).toLinearMap := by
  have hc := realChart_zero_add_ofReal_mul c
  have h' := isComplexLinearMap_perturbedMFDeriv_comp_realChart_add_mul (ω := σ)
    (K := fun _ _ ↦ (0 : ℂ →L[ℝ] ℝ)) (c := 0) (a := (c : ℂ)) (w := z) (by rwa [hc])
    mdifferentiableAt_const mdifferentiableAt_const (J := J₀.almostComplexStructureAt _)
    (by rw [hc]; exact h)
  simp only [ContinuousLinearMap.zero_comp, zero_apply] at h'
  rw [hc] at h'
  exact h'

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- The area density of `w ↦ u (c • w)` at `z` is `c²` times that of `u` at `c • z`: the case of
the zero datum and a real scaling of
`TauCeti.SmoothTwoForm.floerEnergyDensity_comp_realChart_add_mul`. -/
private theorem eval₂_mfderiv_comp_smul {u : ℝ × ℝ → M} {c : ℝ} {z : ℝ × ℝ}
    (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (c • z)) :
    (SmoothBundleForm.eval₂ σ (u (c • z))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun w ↦ u (c • w)) z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun w ↦ u (c • w)) z stdComplexLineImag) : ℝ) =
      c ^ 2 * (SmoothBundleForm.eval₂ σ (u (c • z))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u (c • z) stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u (c • z) stdComplexLineImag) : ℝ) := by
  have hc := realChart_zero_add_ofReal_mul c
  have h := floerEnergyDensity_comp_realChart_add_mul (ω := σ)
    (K := fun _ _ ↦ (0 : ℂ →L[ℝ] ℝ)) (c := 0) (a := (c : ℂ)) (w := z) (by rwa [hc])
    mdifferentiableAt_const mdifferentiableAt_const
  simp only [ContinuousLinearMap.zero_comp, zero_apply, hc, floerEnergyDensity_zero,
    Complex.normSq_ofReal] at h
  rw [sq]
  exact h

omit [I.Boundaryless] [CompactSpace M] in
/-- **A solution of the capped comparison family, rescaled into the pole chart.** For `R ≥ 0` and
`λ = 4 exp (2π (R + 3))`, the rescaled solution `w ↦ u (λ w)` is `C¹`, `J₀`-holomorphic outside
the disc of radius `1/2`, and has integrable area density there, with area at most
`A + 2 (B₀ + B₁ + B_∞)`. -/
private theorem rescale_cappedComparison (h₀ : σ.Compatible J₀)
    (J : Puncture → ℝ → SmoothAlmostComplexStructure I M) (hJ : ∀ q t, σ.Tames (J q t))
    (hH : ∀ q, Periodic (H q) 1)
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
    (harea : ∫ z, (SmoothBundleForm.eval₂ σ (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ) ≤ A) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 (fun w ↦ u ((4 * Real.exp (2 * Real.pi * (R + 3))) • w)) ∧
    (∀ z ∈ equivRealProdCLM.symm ⁻¹' (closedBall 0 2⁻¹)ᶜ,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J₀.almostComplexStructureAt (u ((4 * Real.exp (2 * Real.pi * (R + 3))) • z)))
        (σ.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0)
          (fun w ↦ u ((4 * Real.exp (2 * Real.pi * (R + 3))) • w)) z).toLinearMap) ∧
    IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ σ
      (u ((4 * Real.exp (2 * Real.pi * (R + 3))) • z))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun w ↦ u ((4 * Real.exp (2 * Real.pi * (R + 3))) • w)) z
        stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun w ↦ u ((4 * Real.exp (2 * Real.pi * (R + 3))) • w)) z
        stdComplexLineImag) : ℝ)) (equivRealProdCLM.symm ⁻¹' (closedBall 0 2⁻¹)ᶜ) ∧
    ∫ z in equivRealProdCLM.symm ⁻¹' (closedBall 0 2⁻¹)ᶜ, (SmoothBundleForm.eval₂ σ
      (u ((4 * Real.exp (2 * Real.pi * (R + 3))) • z))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun w ↦ u ((4 * Real.exp (2 * Real.pi * (R + 3))) • w)) z
        stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun w ↦ u ((4 * Real.exp (2 * Real.pi * (R + 3))) • w)) z
        stdComplexLineImag) : ℝ) ≤ A + 2 * ∑ q, B q := by
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  set c : ℝ := 4 * Real.exp (2 * Real.pi * (R + 3))
  have hc : 0 < c := by positivity
  set S : Set (ℝ × ℝ) := equivRealProdCLM.symm ⁻¹' (closedBall 0 2⁻¹)ᶜ
  have hS : MeasurableSet S :=
    (isClosed_closedBall.isOpen_compl.preimage equivRealProdCLM.symm.continuous).measurableSet
  -- On the image `c • S` the data are standard, so `u` is `J₀`-holomorphic there, with area at
  -- most `A + 2 (B₀ + B₁ + B_∞)`.
  have hstd : ∀ w ∈ c • S,
      (∀ x, cappedComparisonPerturbation H R (equivRealProdCLM.symm w) x = 0) ∧
        h₀.cappedComparisonAlmostComplex J hJ R (equivRealProdCLM.symm w) = J₀ := by
    rintro _ ⟨z, hz, rfl⟩
    refine h₀.cappedComparison_eq_of_lt_norm J hJ hR ?_
    have hz' : 2⁻¹ < ‖equivRealProdCLM.symm z‖ := by simpa [S] using hz
    rw [map_smul, norm_smul, Real.norm_of_nonneg hc.le]
    calc 2 * Real.exp (2 * Real.pi * (R + 3)) = c * 2⁻¹ := by ring
      _ < c * ‖equivRealProdCLM.symm z‖ := mul_lt_mul_of_pos_left hz' hc
  obtain ⟨hhol, hle⟩ :=
    h₀.isNondegenerate.isComplexLinearMap_and_setIntegral_le_cappedComparison_of_eq h₀ hJ hH hHs
      hB hR (hS.const_smul₀ c) hstd hu hfl hA harea
  -- The area density of the rescaled map is `c²` times that of `u` at the image point.
  have hdens (z : ℝ × ℝ) :=
    eval₂_mfderiv_comp_smul (σ := σ) (hu.mdifferentiable one_ne_zero (c • z))
  refine ⟨hu.comp (contDiff_id.const_smul c).contMDiff, fun z hz ↦
    isComplexLinearMap_perturbedMFDeriv_zero_comp_smul (hu.mdifferentiable one_ne_zero _)
      (hhol _ (smul_mem_smul_set hz)), ?_, ?_⟩
  · refine (((hA.comp_smul hc.ne').const_mul (c ^ 2)).congr ?_).integrableOn
    exact Eventually.of_forall fun z ↦ (hdens z).symm
  · -- Scaling by `c` multiplies Lebesgue measure on `ℝ × ℝ` by `c²`.
    have hsc := Measure.setIntegral_comp_smul_of_pos volume (fun y ↦ (SmoothBundleForm.eval₂ σ
      (u y) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u y stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u y stdComplexLineImag) : ℝ)) S hc
    beta_reduce at hsc
    rw [setIntegral_congr_fun hS fun z _ ↦ hdens z, integral_const_mul, hsc]
    simp only [Module.finrank_prod, Module.finrank_self, smul_eq_mul]
    rw [← mul_assoc, show (1 + 1 : ℕ) = 2 from rfl, mul_inv_cancel₀ (by positivity), one_mul]
    exact hle

/-- **Bubbles at the pole of the output plane at the long-neck end of the capped comparison
family.** Let `σ` be a two-form on a closed manifold `M` compatible with a smooth almost complex
structure `J₀`, let the end structures `J q t` be tamed by `σ`, and let `H_q` be period-one `C¹`
Hamiltonians with `|H_q| ≤ B_q`. Take the data `K_R` and the structures `J_R` of the capped
comparison family. Let `e : M → F` be an injective `C¹` map into a normed space, such as the
Whitney embedding. There are a threshold `δ > 0` and quanta `κ z > 0` with the following property.
Let `uₖ` be `C¹` maps of the plane chart `ℝ × ℝ ≅ ℂ` of the three-pole sphere into `M` solving the
Floer equation `(du - X_{K_{Rₖ}})^{0,1} = 0` for the structures `J_{Rₖ}(z, u)`, with parameters
`Rₖ ≥ 0`, which may tend to infinity, integrable symplectic area density and area
`∫ uₖ^* σ ≤ A`. Then each `uₖ` has a limit `qₖ` at the pole `∞`, and its expression
`wₖ(y) = uₖ(λₖ y⁻¹)` in the pole chart of the output plane, with `λₖ = 4 exp (2π (Rₖ + 3))`,
filled with `qₖ` at `0`, is smooth and `J₀`-holomorphic on the disc `‖y‖ < 2`. For every open set
`Ω` of that disc there are a subsequence `φ`, a finite set `Z ⊆ Ω`, a map `v` and masses `m` such
that, along `φ`,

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
or a bubbling point carrying a bubble. Read through the end chart `φ_∞` of the output end, `wₖ` is
the solution on the output plane piece, `wₖ ∘ φ_∞ = uₖ ∘ ψ_{Rₖ}` with
`ψ_R(z) = φ'_∞(z + (R + 3, 0))` (`TauCeti.Floer.smul_realChart_inv_endChart_inf`). -/
theorem
    exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_cappedComparison_longNeck_inv
    (h₀ : σ.Compatible J₀) (J : Puncture → ℝ → SmoothAlmostComplexStructure I M)
    (hJ : ∀ q t, σ.Tames (J q t)) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∃ κ : ℝ × ℝ → ℝ, (∀ z, 0 < κ z) ∧
      ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃R : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃A : ℝ⦄,
      IsOpen Ω → Ω ⊆ equivRealProdCLM.symm ⁻¹' ball 0 2 →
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
        (∀ k, Tendsto (u k) (cocompact (ℝ × ℝ)) (𝓝 (q k))) ∧
        (∀ k, w k = update (fun y ↦ u k
          ((4 * Real.exp (2 * Real.pi * (R k + 3))) • realChart (fun ζ ↦ ζ⁻¹) y)) 0 (q k)) ∧
        (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (w k) (equivRealProdCLM.symm ⁻¹' ball 0 2)) ∧
        (∀ k, ∀ y ∈ equivRealProdCLM.symm ⁻¹' ball 0 2,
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
    h₀.isNondegenerate.exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_update_inv J₀
      (fun x ↦ (h₀.compatibleAt x).tames) he he_inj 2⁻¹
  refine ⟨δ, hδ, κ, hκ, fun Ω R u A hΩ hΩρ hR hu hfl hA harea ↦ ?_⟩
  -- The solutions rescaled into the pole chart of the output plane are `J₀`-holomorphic outside
  -- the disc of radius `1/2`, with area there at most `A + 2 (B₀ + B₁ + B_∞)`.
  have h (k : ℕ) :=
    rescale_cappedComparison h₀ J hJ hH hHs hB (hR k) (hu k) (hfl k) (hA k) (harea k)
  obtain ⟨q, w, hq, hw, hrest⟩ := hinf hΩ (by rwa [inv_inv]) (fun k ↦ (h k).1.contMDiffOn)
    (fun k ↦ (h k).2.1) (fun k ↦ (h k).2.2.1) fun k ↦ (h k).2.2.2
  rw [inv_inv] at hrest
  refine ⟨q, w, fun k ↦ ?_, hw, hrest⟩
  -- The limit at `∞` of the rescaled solution is the limit of the solution itself.
  have hc : 4 * Real.exp (2 * Real.pi * (R k + 3)) ≠ 0 := by positivity
  have hcocompact : Tendsto (fun z : ℝ × ℝ ↦ (4 * Real.exp (2 * Real.pi * (R k + 3)))⁻¹ • z)
      (cocompact _) (cocompact _) :=
    (Homeomorph.smul (Units.mk0 _ (inv_ne_zero hc))).isClosedEmbedding.tendsto_cocompact
  refine ((hq k).comp hcocompact).congr fun z ↦ ?_
  rw [comp_apply, smul_smul, mul_inv_cancel₀ hc, one_smul]

end TauCeti.SmoothTwoForm.Compatible
