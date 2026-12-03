/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
public import TauCeti.Geometry.Symplectic.Floer.Compactness.Infinity
import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.OnePoint
import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.Regularity

/-!
# Finite-energy planes in a closed manifold are pseudoholomorphic spheres

The bubbles of Gromov–Floer compactness are planes: maps `w : ℝ × ℝ → M` solving the
Cauchy–Riemann equation `∂ₜw = J₀(w) ∂ₛw` for an almost complex structure `J₀` frozen at the
bubbling point, of finite area `∫ ω(∂ₛw, ∂ₜw)`. The limits of Gromov compactness are trees of
pseudoholomorphic *spheres*, maps of the Riemann sphere `OnePoint ℂ`, and the energy of a sphere is
the area of its class in `π₂(M)` (`TauCeti.SmoothTwoForm.energy_eq_sphereIntegral`). This file
turns the first into the second.

Let `ω` be a nondegenerate two-form on a closed manifold `M` taming a smooth almost complex
structure `J₀`, uniformly tame with respect to an injective differentiable map `e : M → F`, such
as the Whitney embedding. A `C¹` plane `w` solving `∂ₜw = J₀(w) ∂ₛw`, with integrable area density,
has a limit `q` at infinity, and the map `v : OnePoint ℂ → M` equal to `w` in the plane chart and
to `q` at `∞` is smooth and pseudoholomorphic for the complex structure of the Riemann sphere and
`J₀` (in the namespace `TauCeti.SmoothTwoForm`,
`IsNondegenerate.exists_contMDiff_isPseudoholomorphic_onePoint`). Both properties are tested in
the two charts of the Riemann sphere (`TauCeti.contMDiff_onePoint_iff`,
`TauCeti.isPseudoholomorphic_onePoint_iff`). On the plane this is the smoothness of `C¹`
pseudoholomorphic planes (`TauCeti.contMDiff_of_mfderiv_stdComplexLineImag_eq`); at `∞`, read in
the inverted chart, it is the removal of the singularity at infinity
(`IsNondegenerate.exists_tendsto_cocompact_and_contMDiffOn_update_comp_inv`).

The bubble theorems state the finiteness of the area as a bound on its lower Lebesgue integral
`∫⁻ ω(∂ₛw, ∂ₜw)` by the mass lost at the bubbling point. For a `J₀`-holomorphic plane the area
density is nonnegative, since `ω` tames `J₀`, and continuous, so that bound already gives its
integrability, and the same conclusion holds
(`IsNondegenerate.exists_contMDiff_isPseudoholomorphic_onePoint_of_lintegral_ne_top`). So a bubble
of the compactness theorems in a closed manifold, such as those of
`TauCeti.Geometry.Symplectic.Floer.Rescaling.Concentration`, whose frozen structure is a smooth
almost complex structure tamed by `ω` and uniformly tame with respect to `e`, extends to a smooth
pseudoholomorphic sphere of `M`.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `IsNondegenerate.exists_contMDiff_isPseudoholomorphic_onePoint`: a `C¹` pseudoholomorphic plane
  of integrable area density in a closed manifold extends to a smooth pseudoholomorphic map of the
  Riemann sphere.
* `IsNondegenerate.exists_contMDiff_isPseudoholomorphic_onePoint_of_lintegral_ne_top`: the same
  for a plane whose area has finite lower Lebesgue integral, the form in which the bubbles of
  Gromov–Floer compactness come.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.5
  (removal of singularities) and Section 4.6 (bubbling off finitely many points).
-/

public section

open Complex Filter Function MeasureTheory Metric OnePoint Set Topology
open scoped Manifold TauCeti.ComplexManifold
open TauCeti.Complex (realChart realChart_apply)

namespace TauCeti.SmoothTwoForm

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M}

/-- **A finite-energy pseudoholomorphic plane in a closed manifold is a pseudoholomorphic
sphere.** Let `ω` be a nondegenerate two-form on a closed manifold `M` taming a smooth almost
complex structure `J₀`, uniformly tame with respect to an injective differentiable map `e : M → F`.
Let `w : ℝ × ℝ → M` be a `C¹` map solving the Cauchy–Riemann equation `∂ₜw = J₀(w) ∂ₛw`, with
integrable area density `ω(∂ₛw, ∂ₜw)`. Then there is a map `v` of the Riemann sphere `OnePoint ℂ`
into `M` which is `w` on the plane, read in the real coordinates `Complex.equivRealProdCLM`, whose
value at `∞` is the limit of `w` at infinity, and which is smooth and pseudoholomorphic for the
complex structure of the Riemann sphere and `J₀`. -/
theorem IsNondegenerate.exists_contMDiff_isPseudoholomorphic_onePoint
    (hω : ω.IsNondegenerate) (J₀ : SmoothAlmostComplexStructure I M)
    (hJ₀ : ∀ x, (hω.symplecticFormAt x).Tames (J₀.almostComplexStructureAt x)) {e : M → F}
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (J₀.almostComplexStructureAt x v))
    {w : ℝ × ℝ → M} (hw : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 w)
    (hCR : ∀ y, mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag =
      J₀ (w y) (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal))
    (hint : Integrable fun y ↦ (SmoothBundleForm.eval₂ ω (w y)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag) : ℝ)) :
    ∃ v : OnePoint ℂ → M, (∀ z : ℂ, v z = w (equivRealProdCLM z)) ∧
      Tendsto w (cocompact (ℝ × ℝ)) (𝓝 (v ∞)) ∧ ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) v ∧
      IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) J₀ v := by
  -- For the zero perturbation the perturbed derivative is the derivative; the two sides differ
  -- only in the tangent-space instances of the unfolded difference.
  have hpert (u : ℝ × ℝ → M) (y : ℝ × ℝ) :
      ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) u y = mfderiv 𝓘(ℝ, ℝ × ℝ) I u y :=
    ContinuousLinearMap.ext fun a ↦ by simp [perturbedMFDeriv_apply]; rfl
  -- The removal of the singularity at infinity, applied outside the unit disc.
  obtain ⟨q, hq, hgs, hgh⟩ := hω.exists_tendsto_cocompact_and_contMDiffOn_update_comp_inv J₀ hJ₀
    he he_inj hc hJc (T := 1) hw.contMDiffOn
    (fun y _ ↦ by
      rw [hpert]
      exact isComplexLinearMap_mfderiv_of_stdComplexLineImag_eq (hCR y))
    hint.integrableOn
  set g : ℝ × ℝ → M := update (fun y ↦ w (realChart (fun ζ ↦ ζ⁻¹) y)) 0 q
  set D : Set (ℝ × ℝ) := equivRealProdCLM.symm ⁻¹' ball 0 1⁻¹
  have h0D : equivRealProdCLM 0 ∈ D := by
    rw [mem_preimage, ContinuousLinearEquiv.symm_apply_apply]
    simp
  have hgD := hgs.contMDiffAt ((isOpen_ball.preimage equivRealProdCLM.symm.continuous).mem_nhds h0D)
  -- In the inverted chart of the Riemann sphere, the extension of `w` by `q` at `∞` is the filled
  -- map `g` read in complex coordinates.
  have hg : (fun x : OnePoint ℂ ↦ x.elim q fun z ↦ w (equivRealProdCLM z)) ∘ invChart.symm =
      g ∘ equivRealProdCLM := by
    funext z
    rcases eq_or_ne z 0 with rfl | hz
    · simp only [comp_apply, invChart_symm_zero, elim_infty, map_zero, g, update_self]
    · have hz' : equivRealProdCLM z ≠ 0 := (map_ne_zero_iff _ equivRealProdCLM.injective).2 hz
      simp only [comp_apply, invChart_symm_of_ne_zero hz, g, update_of_ne hz', realChart_apply,
        ContinuousLinearEquiv.symm_apply_apply]
      rfl
  -- The plane `w` is smooth and `J₀`-holomorphic, and so is `g` at `0`.
  have hws := contMDiff_of_mfderiv_stdComplexLineImag_eq hw hCR
  have hwh (y : ℝ × ℝ) : IsPseudoholomorphicAt (SmoothAlmostComplexStructure.product ℝ) J₀ w y :=
    (isPseudoholomorphicAt_stdComplexLine_iff J₀ w y).2
      ⟨_, ((hws y).mdifferentiableAt (by simp)).hasMFDerivAt, hCR y⟩
  have hgh₀ : IsPseudoholomorphicAt (SmoothAlmostComplexStructure.product ℝ) J₀ g
      (equivRealProdCLM 0) := by
    refine isPseudoholomorphicAt_iff_isComplexLinearMap.2
      ⟨_, (hgD.mdifferentiableAt (by simp)).hasMFDerivAt, ?_⟩
    rw [SmoothAlmostComplexStructure.product_almostComplexStructureAt, ← hpert]
    exact hgh _ h0D
  have hRe := isPseudoholomorphic_iff.1 isPseudoholomorphic_equivRealProdCLM
  have hRs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) (⊤ : ℕ∞) equivRealProdCLM :=
    equivRealProdCLM.contDiff.contMDiff
  refine ⟨fun x ↦ x.elim q fun z ↦ w (equivRealProdCLM z), fun _ ↦ rfl, hq,
    contMDiff_onePoint_iff.2 ⟨hws.comp hRs, hg ▸ hgD.comp 0 (hRs 0)⟩,
    isPseudoholomorphic_onePoint_iff.2 ⟨isPseudoholomorphic_iff.2 fun z ↦ (hwh _).comp (hRe z),
      hg ▸ hgh₀.comp (hRe 0)⟩⟩

/-- **Bubbles in a closed manifold are pseudoholomorphic spheres.** Let `ω` be a nondegenerate
two-form on a closed manifold `M` taming a smooth almost complex structure `J₀`, uniformly tame with
respect to an injective differentiable map `e : M → F`, and let `w : ℝ × ℝ → M` be a `C¹` map
solving the Cauchy–Riemann equation `∂ₜw = J₀(w) ∂ₛw` whose area `∫⁻ ω(∂ₛw, ∂ₜw)` is finite, as
for the bubbles of Gromov–Floer compactness, whose area is at most the energy lost at the bubbling
point. Then the area density of `w` is integrable, and `w` extends to a smooth pseudoholomorphic
map `v` of the Riemann sphere, as in
`IsNondegenerate.exists_contMDiff_isPseudoholomorphic_onePoint`. -/
theorem IsNondegenerate.exists_contMDiff_isPseudoholomorphic_onePoint_of_lintegral_ne_top
    (hω : ω.IsNondegenerate) (J₀ : SmoothAlmostComplexStructure I M)
    (hJ₀ : ∀ x, (hω.symplecticFormAt x).Tames (J₀.almostComplexStructureAt x)) {e : M → F}
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (J₀.almostComplexStructureAt x v))
    {w : ℝ × ℝ → M} (hw : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 w)
    (hCR : ∀ y, mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag =
      J₀ (w y) (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal))
    (hfin : ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ≠ ⊤) :
    ∃ v : OnePoint ℂ → M, (∀ z : ℂ, v z = w (equivRealProdCLM z)) ∧
      Tendsto w (cocompact (ℝ × ℝ)) (𝓝 (v ∞)) ∧ ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) v ∧
      IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) J₀ v := by
  -- The area density is nonnegative, since `ω` tames `J₀`, and continuous, as the energy density
  -- of the zero perturbation.
  have hnonneg (y : ℝ × ℝ) : 0 ≤ (SmoothBundleForm.eval₂ ω (w y)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag) : ℝ) := by
    have h := IsComplexLinearMap.symplecticForm_apply_stdComplexLineReal_stdComplexLineImag_nonneg
      (isComplexLinearMap_mfderiv_of_stdComplexLineImag_eq (hCR y)) (hJ₀ (w y))
    simp only [IsNondegenerate.symplecticFormAt_apply] at h
    exact h
  have hX : ContinuousOn (fun p : (ℝ × ℝ) × M ↦
      (⟨p.2, ω.hamiltonianVectorField (fun _ ↦ 0) p.2⟩ : TangentBundle I M)) (univ ×ˢ univ) := by
    simp only [hamiltonianVectorField_const, Pi.zero_apply]
    exact ((Bundle.Trivialization.continuous_zeroSection ℝ).comp continuous_snd).continuousOn
  have hcont := (continuousOn_univ.1 (ω.continuousOn_floerEnergyDensity (Ks := fun _ _ ↦ 0)
    (Kt := fun _ _ ↦ 0) isOpen_univ hw.contMDiffOn hX hX)).congr (ω.floerEnergyDensity_zero w)
  exact hω.exists_contMDiff_isPseudoholomorphic_onePoint J₀ hJ₀ he he_inj hc hJc hw hCR <|
    (lintegral_ofReal_ne_top_iff_integrable hcont.aestronglyMeasurable
      (ae_of_all _ hnonneg)).1 hfin

end TauCeti.SmoothTwoForm
