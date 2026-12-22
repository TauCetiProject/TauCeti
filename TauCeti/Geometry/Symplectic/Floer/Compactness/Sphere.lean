/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
public import TauCeti.Geometry.Symplectic.Floer.Compactness.Infinity
import TauCeti.Geometry.Manifold.Instances.OnePoint.Tangent.Basic
import TauCeti.Geometry.Symplectic.Floer.Manifold.Regularity
import TauCeti.Geometry.Symplectic.Floer.Tameness
import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.OnePoint
import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.Regularity
public import TauCeti.Geometry.Symplectic.Manifold.Energy.Sphere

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
(`IsNondegenerate.exists_tendsto_cocompact_and_contMDiffOn_update_comp_inv`). The extension needs
the Cauchy–Riemann equation only near `∞`: a smooth plane that is `J₀`-holomorphic outside a disc,
with integrable area density there, extends to a smooth map of the Riemann sphere whose expression
in the inverted chart is pseudoholomorphic at `∞`
(`IsNondegenerate.exists_tendsto_cocompact_and_contMDiff_onePoint`). This applies to solutions of
Floer equations whose data are standard near `∞`.

The bubble theorems state the finiteness of the area as a bound on its lower Lebesgue integral
`∫⁻ ω(∂ₛw, ∂ₜw)` by the mass lost at the bubbling point. For a `J₀`-holomorphic plane the area
density is nonnegative, since `ω` tames `J₀`, and continuous, so that bound already gives its
integrability, and the same conclusion holds
(`IsNondegenerate.exists_contMDiff_isPseudoholomorphic_onePoint_of_lintegral_ne_top`). So a bubble
of the compactness theorems in a closed manifold, such as those of
`TauCeti.Geometry.Symplectic.Floer.Rescaling.Concentration`, whose frozen structure is a smooth
almost complex structure tamed by `ω` and uniformly tame with respect to `e`, extends to a smooth
pseudoholomorphic sphere of `M`.

The area of a sphere `v` that is a plane `w` in the affine chart is the planar integral of the
area density of `w`, so when `ω` is closed and `M` Hausdorff the symplectic area `ω(B)` of the
class `B = v_*[S²] ∈ π₂(M, v ∞)` is the area `∫ ω(∂ₛw, ∂ₜw)` of the plane
(`sphereIntegral_eq_integral_eval₂_of_forall_eq`, in
`TauCeti.Geometry.Symplectic.Manifold.Energy.Sphere`). Hence the sphere extending a bubble has a
class whose area is the area of the bubble
(`IsNondegenerate.exists_ofReal_sphereIntegral_eq_lintegral_eval₂`): a bubble of area between a
quantum `κ` and the mass `m` lost at its bubbling point is a pseudoholomorphic sphere whose class
has area between `κ` and `m`
(`IsNondegenerate.exists_isPseudoholomorphic_onePoint_sphereIntegral_mem_Icc`). The same holds for
a bubble holomorphic for a frozen structure that agrees with a smooth one, and maps converging
locally uniformly to the bubble through `e` converge to the sphere on the plane
(`IsNondegenerate.exists_tendstoLocallyUniformly_sphereIntegral_mem_Icc_of_forall_eq`). This is the
form in which the bubbles enter the energy and class accounting of a Gromov–Floer limit and the
Chern numbers of its sphere components. When `e` is `C¹`, the uniform tameness of the frozen
structure comes from the compactness of `M`
(`IsNondegenerate.exists_rescale_sphereIntegral_mem_Icc_of_exists_rescale_lintegral_eval₂_le`).

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `IsNondegenerate.exists_tendsto_cocompact_and_contMDiff_onePoint`: a smooth plane in a closed
  manifold, holomorphic outside a disc with integrable area density there, extends to a smooth map
  of the Riemann sphere.
* `IsNondegenerate.exists_contMDiff_isPseudoholomorphic_onePoint`: a `C¹` pseudoholomorphic plane
  of integrable area density in a closed manifold extends to a smooth pseudoholomorphic map of the
  Riemann sphere.
* `IsNondegenerate.exists_contMDiff_isPseudoholomorphic_onePoint_of_lintegral_ne_top`: the same
  for a plane whose area has finite lower Lebesgue integral, the form in which the bubbles of
  Gromov–Floer compactness come.
* `IsNondegenerate.exists_ofReal_sphereIntegral_eq_lintegral_eval₂`: a pseudoholomorphic plane of
  finite area extends to a pseudoholomorphic sphere whose class has the area of the plane.
* `IsNondegenerate.exists_isPseudoholomorphic_onePoint_sphereIntegral_mem_Icc`: a bubble whose area
  lies between a quantum `κ > 0` and a mass `m` is a pseudoholomorphic sphere whose class has area
  in `[κ, m]`.
* `IsNondegenerate.exists_tendstoLocallyUniformly_sphereIntegral_mem_Icc_of_forall_eq`: the same
  for a bubble holomorphic for a frozen structure agreeing with a smooth one, together with the
  convergence through `e` of the rescaled maps to the sphere, the form used by the Gromov–Floer
  compactness theorems.
* `IsNondegenerate.exists_rescale_sphereIntegral_mem_Icc_of_mul_norm_mvfderiv_sq_le`: the bubble at
  a bubbling point, packaged with its subsequence, centres and scales as the bubble theorems state
  it, is a pseudoholomorphic sphere for the frozen structure with class area in `[κ, m]`, for a
  frozen structure that is uniformly tame with respect to a differentiable `e`, the form in which
  the compactness theorems of the families of Floer data on punctured spheres state their
  hypotheses.
* `IsNondegenerate.exists_rescale_sphereIntegral_mem_Icc_of_exists_rescale_lintegral_eval₂_le`:
  the same for a `C¹` map `e`, where the uniform tameness comes from the compactness of `M`.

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

/-- **A smooth plane, holomorphic near infinity with finite area there, is a smooth sphere.** Let
`ω` be a nondegenerate two-form on a closed manifold `M` taming a smooth almost complex structure
`J₀`, uniformly tame with respect to an injective differentiable map `e : M → F`. Let
`w : ℝ × ℝ → M` be a smooth map which is `J₀`-holomorphic at every point `z` with `‖z‖ > T`, in
complex coordinates, with integrable area density `ω(∂ₛw, ∂ₜw)` on that exterior. Then there is a
smooth map `v` of the Riemann sphere `OnePoint ℂ` into `M` which is `w` on the plane, read in the
real coordinates `Complex.equivRealProdCLM`, whose value at `∞` is the limit of `w` at infinity,
and whose expression `v ∘ invChart.symm` in the inverted chart is pseudoholomorphic at `0`, the
coordinate of `∞`. Away from `∞` no equation is imposed on `w`: this applies to solutions of a
Floer equation whose data are standard near `∞`, as on the three-pole sphere of the comparison
between the pair-of-pants product and the quantum product. -/
theorem IsNondegenerate.exists_tendsto_cocompact_and_contMDiff_onePoint
    (hω : ω.IsNondegenerate) (J₀ : SmoothAlmostComplexStructure I M)
    (hJ₀ : ∀ x, (hω.symplecticFormAt x).Tames (J₀.almostComplexStructureAt x)) {e : M → F}
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (J₀.almostComplexStructureAt x v))
    {T : ℝ} {w : ℝ × ℝ → M} (hw : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) w)
    (hhol : ∀ z ∈ equivRealProdCLM.symm ⁻¹' (closedBall 0 T)ᶜ,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J₀.almostComplexStructureAt (w z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) w z).toLinearMap)
    (hint : IntegrableOn (fun y ↦ (SmoothBundleForm.eval₂ ω (w y)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag) : ℝ))
      (equivRealProdCLM.symm ⁻¹' (closedBall 0 T)ᶜ)) :
    ∃ v : OnePoint ℂ → M, (∀ z : ℂ, v z = w (equivRealProdCLM z)) ∧
      Tendsto w (cocompact (ℝ × ℝ)) (𝓝 (v ∞)) ∧ ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) v ∧
      IsPseudoholomorphicAt (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ) J₀
        (v ∘ invChart.symm) 0 := by
  -- The removal of the singularity at infinity, applied outside a disc of positive radius `T'`.
  set T' := max T 1
  have hT' : 0 < T' := lt_max_of_lt_right one_pos
  have hS : equivRealProdCLM.symm ⁻¹' (closedBall (0 : ℂ) T')ᶜ ⊆
      equivRealProdCLM.symm ⁻¹' (closedBall 0 T)ᶜ :=
    preimage_mono (compl_subset_compl.2 (closedBall_subset_closedBall (le_max_left _ _)))
  obtain ⟨q, hq, hgs, hgh⟩ := hω.exists_tendsto_cocompact_and_contMDiffOn_update_comp_inv J₀ hJ₀
    he he_inj hc hJc (T := T') (hw.of_le (by simp)).contMDiffOn (fun y hy ↦ hhol y (hS hy))
    (hint.mono_set hS)
  set g : ℝ × ℝ → M := update (fun y ↦ w (realChart (fun ζ ↦ ζ⁻¹) y)) 0 q
  set D : Set (ℝ × ℝ) := equivRealProdCLM.symm ⁻¹' ball 0 T'⁻¹
  have h0D : equivRealProdCLM 0 ∈ D := by
    rw [mem_preimage, ContinuousLinearEquiv.symm_apply_apply]
    exact mem_ball_self (inv_pos.2 hT')
  have hgD := hgs.contMDiffAt ((isOpen_ball.preimage equivRealProdCLM.symm.continuous).mem_nhds h0D)
  -- In the inverted chart of the Riemann sphere, the extension of `w` by `q` at `∞` is the filled
  -- map `g` read in complex coordinates.
  have hg : (fun x : OnePoint ℂ ↦ x.elim q fun z ↦ w (equivRealProdCLM z)) ∘ invChart.symm =
      g ∘ equivRealProdCLM := by
    funext z
    rcases eq_or_ne z 0 with rfl | hz
    · simp only [comp_apply, invChart_symm_zero, elim_infty, map_zero, g, update_self]
    · have hz' : equivRealProdCLM z ≠ 0 := (map_ne_zero_iff _ equivRealProdCLM.injective).2 hz
      simp only [comp_apply, invChart_symm_of_ne_zero hz, elim_some, g, update_of_ne hz',
        realChart_apply, ContinuousLinearEquiv.symm_apply_apply]
  -- The filled map `g` is `J₀`-holomorphic at `0`.
  have hgh₀ : IsPseudoholomorphicAt (SmoothAlmostComplexStructure.product ℝ) J₀ g
      (equivRealProdCLM 0) := by
    refine isPseudoholomorphicAt_iff_isComplexLinearMap.2
      ⟨_, (hgD.mdifferentiableAt (by simp)).hasMFDerivAt, ?_⟩
    rw [SmoothAlmostComplexStructure.product_almostComplexStructureAt, ← perturbedMFDeriv_zero]
    exact hgh _ h0D
  have hRs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) (⊤ : ℕ∞) equivRealProdCLM :=
    equivRealProdCLM.contDiff.contMDiff
  exact ⟨fun x ↦ x.elim q fun z ↦ w (equivRealProdCLM z), fun _ ↦ rfl, hq,
    contMDiff_onePoint_iff.2 ⟨hw.comp hRs, hg ▸ hgD.comp 0 (hRs 0)⟩,
    hg ▸ hgh₀.comp ((isPseudoholomorphic_iff.1 isPseudoholomorphic_equivRealProdCLM) 0)⟩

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
  -- A `C¹` `J₀`-holomorphic plane is smooth, so the extension across infinity applies.
  have hws := contMDiff_of_mfderiv_stdComplexLineImag_eq hw hCR
  obtain ⟨v, hvw, hq, hv, hvinf⟩ := hω.exists_tendsto_cocompact_and_contMDiff_onePoint J₀ hJ₀ he
    he_inj hc hJc (T := 1) hws
    (fun y _ ↦ by
      rw [perturbedMFDeriv_zero]
      exact isComplexLinearMap_mfderiv_of_stdComplexLineImag_eq (hCR y))
    hint.integrableOn
  -- On the plane, `v` is the holomorphic plane `w` read in complex coordinates.
  have hvw' : (fun z : ℂ ↦ v z) = fun z ↦ w (equivRealProdCLM z) := funext hvw
  have hwh (y : ℝ × ℝ) : IsPseudoholomorphicAt (SmoothAlmostComplexStructure.product ℝ) J₀ w y :=
    (isPseudoholomorphicAt_stdComplexLine_iff J₀ w y).2
      ⟨_, ((hws y).mdifferentiableAt (by simp)).hasMFDerivAt, hCR y⟩
  have hRe := isPseudoholomorphic_iff.1 isPseudoholomorphic_equivRealProdCLM
  exact ⟨v, hvw, hq, hv, isPseudoholomorphic_onePoint_iff.2
    ⟨hvw' ▸ isPseudoholomorphic_iff.2 fun z ↦ (hwh _).comp (hRe z), hvinf⟩⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- The area density `ω(∂ₛw, ∂ₜw)` of a plane solving `∂ₜw = J₀(w) ∂ₛw` is nonnegative when `ω`
tames `J₀`. -/
private theorem IsNondegenerate.eval₂_mfderiv_nonneg (hω : ω.IsNondegenerate)
    {J₀ : SmoothAlmostComplexStructure I M}
    (hJ₀ : ∀ x, (hω.symplecticFormAt x).Tames (J₀.almostComplexStructureAt x)) {w : ℝ × ℝ → M}
    (hCR : ∀ y, mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag =
      J₀ (w y) (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)) (y : ℝ × ℝ) :
    0 ≤ (SmoothBundleForm.eval₂ ω (w y) (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag) : ℝ) := by
  have h := IsComplexLinearMap.symplecticForm_apply_stdComplexLineReal_stdComplexLineImag_nonneg
    (isComplexLinearMap_mfderiv_of_stdComplexLineImag_eq (hCR y)) (hJ₀ (w y))
  simp only [IsNondegenerate.symplecticFormAt_apply] at h
  exact h

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- A nonnegative area density `ω(∂ₛw, ∂ₜw)` of a `C¹` plane whose lower Lebesgue integral is
finite is integrable: it is continuous, as the energy density of the zero perturbation. -/
private theorem integrable_eval₂_mfderiv_of_lintegral_ne_top {w : ℝ × ℝ → M}
    (hw : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 w)
    (hnonneg : ∀ y, 0 ≤ (SmoothBundleForm.eval₂ ω (w y)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag) : ℝ))
    (hfin : ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ≠ ⊤) :
    Integrable fun y ↦ (SmoothBundleForm.eval₂ ω (w y)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag) : ℝ) := by
  have hX : ContinuousOn (fun p : (ℝ × ℝ) × M ↦
      (⟨p.2, ω.hamiltonianVectorField (fun _ ↦ 0) p.2⟩ : TangentBundle I M)) (univ ×ˢ univ) := by
    simp only [hamiltonianVectorField_const, Pi.zero_apply]
    exact ((Bundle.Trivialization.continuous_zeroSection ℝ).comp continuous_snd).continuousOn
  have hcont := (continuousOn_univ.1 (ω.continuousOn_floerEnergyDensity (Ks := fun _ _ ↦ 0)
    (Kt := fun _ _ ↦ 0) isOpen_univ hw.contMDiffOn hX hX)).congr (ω.floerEnergyDensity_zero w)
  exact (lintegral_ofReal_ne_top_iff_integrable hcont.aestronglyMeasurable
    (ae_of_all _ hnonneg)).1 hfin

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
  exact hω.exists_contMDiff_isPseudoholomorphic_onePoint J₀ hJ₀ he he_inj hc hJc hw hCR
    (integrable_eval₂_mfderiv_of_lintegral_ne_top hw (hω.eval₂_mfderiv_nonneg hJ₀ hCR) hfin)

/-- **The bubbles of Gromov–Floer compactness are pseudoholomorphic spheres, with the area of their
class.** Let `ω` be a closed nondegenerate two-form on a closed Hausdorff manifold `M`, such as the
symplectic form of a closed symplectic manifold, taming a smooth almost complex structure `J₀`,
uniformly tame with respect to an injective differentiable map `e : M → F`. Let `w : ℝ × ℝ → M`
be a `C¹` map solving the Cauchy–Riemann equation `∂ₜw = J₀(w) ∂ₛw` whose area `∫⁻ ω(∂ₛw, ∂ₜw)` is
finite. Then `w` extends to a smooth pseudoholomorphic map `v` of the Riemann sphere, as in
`IsNondegenerate.exists_contMDiff_isPseudoholomorphic_onePoint_of_lintegral_ne_top`, and the
symplectic area of the class `v_*[S²] ∈ π₂(M, v ∞)` is nonnegative and equal to the area of `w`.
So for a bubble whose area lies between a quantum `κ` and the mass `m` lost at its bubbling point,
the class of the sphere has area between `κ` and `m`. -/
theorem IsNondegenerate.exists_ofReal_sphereIntegral_eq_lintegral_eval₂ [T2Space M]
    (hω : ω.IsNondegenerate) (hωc : ω.IsClosed) (J₀ : SmoothAlmostComplexStructure I M)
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
      Tendsto w (cocompact (ℝ × ℝ)) (𝓝 (v ∞)) ∧ ∃ hv : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) v,
      IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) J₀ v ∧
      0 ≤ sphereIntegral ω.val (v ∞)
        (HomotopyGroup.map ⟨v, hv.continuous⟩ rfl ⟦riemannSphereSquare⟧) ∧
      ENNReal.ofReal (sphereIntegral ω.val (v ∞)
        (HomotopyGroup.map ⟨v, hv.continuous⟩ rfl ⟦riemannSphereSquare⟧)) =
        ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) := by
  obtain ⟨v, hvw, hlim, hv, hhol⟩ :=
    hω.exists_contMDiff_isPseudoholomorphic_onePoint_of_lintegral_ne_top J₀ hJ₀ he he_inj hc hJc
      hw hCR hfin
  have hnonneg := hω.eval₂_mfderiv_nonneg hJ₀ hCR
  have harea := sphereIntegral_eq_integral_eval₂_of_forall_eq hωc hv hvw
  refine ⟨v, hvw, hlim, hv, hhol, harea ▸ integral_nonneg hnonneg, ?_⟩
  rw [harea, ofReal_integral_eq_lintegral_ofReal
    (integrable_eval₂_mfderiv_of_lintegral_ne_top hw hnonneg hfin) (ae_of_all _ hnonneg)]

/-- **A bubble is a pseudoholomorphic sphere whose class has area between the quantum and the
mass.** Let `ω` be a closed nondegenerate two-form on a closed Hausdorff manifold `M` taming a
smooth almost complex structure `J₀`, uniformly tame, `c ‖de(v)‖² ≤ ω(v, J₀ v)` for some `c > 0`,
with respect to an injective differentiable map `e : M → F` into a normed space, such as the
Whitney embedding. Let `w : ℝ × ℝ → M` be a `C¹` map solving the Cauchy–Riemann equation
`∂ₜw = J₀(w) ∂ₛw` whose area `∫⁻ ω(∂ₛw, ∂ₜw)` lies between `κ > 0` and `m`, as for the bubbles of
Gromov–Floer compactness, whose area lies between a quantum and the mass lost at the bubbling
point. Then `w` is, on the plane read in the real coordinates `Complex.equivRealProdCLM`, a smooth
pseudoholomorphic map `v` of the Riemann sphere, and the symplectic area of its class
`v_*[S²] ∈ π₂(M, v ∞)` lies in `[κ, m]`, so it is positive. -/
theorem IsNondegenerate.exists_isPseudoholomorphic_onePoint_sphereIntegral_mem_Icc [T2Space M]
    (hω : ω.IsNondegenerate) (hωc : ω.IsClosed) (J₀ : SmoothAlmostComplexStructure I M)
    (hJ₀ : ∀ x, (hω.symplecticFormAt x).Tames (J₀.almostComplexStructureAt x)) {e : M → F}
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (J₀.almostComplexStructureAt x v))
    {w : ℝ × ℝ → M} (hw : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 w)
    (hCR : ∀ y, mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag =
      J₀ (w y) (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)) {κ m : ℝ} (hκ : 0 < κ)
    (hκw : ENNReal.ofReal κ ≤ ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)))
    (hwm : ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ≤ ENNReal.ofReal m) :
    ∃ v : OnePoint ℂ → M, (∀ z : ℂ, v z = w (equivRealProdCLM z)) ∧
      ∃ hv : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) v,
      IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) J₀ v ∧
      sphereIntegral ω.val (v ∞)
        (HomotopyGroup.map ⟨v, hv.continuous⟩ rfl ⟦riemannSphereSquare⟧) ∈ Icc κ m := by
  obtain ⟨v, hvw, -, hv, hhol, hS0, hS⟩ := hω.exists_ofReal_sphereIntegral_eq_lintegral_eval₂ hωc
    J₀ hJ₀ he he_inj hc hJc hw hCR (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hwm)
  have hκS := (ENNReal.ofReal_le_ofReal_iff hS0).1 (hS ▸ hκw)
  exact ⟨v, hvw, hv, hhol, hκS, ((ENNReal.ofReal_le_ofReal_iff').1 (hS ▸ hwm)).resolve_right
    (hκ.trans_le hκS).not_ge⟩

/-- **A bubble for a frozen structure is a pseudoholomorphic sphere whose class has area between the
quantum and the mass.** Let `ω` be a closed nondegenerate two-form on a closed Hausdorff manifold
`M`, and let `J'` be almost complex structures on the tangent spaces of `M`, tamed by `ω`, that
agree with a smooth almost complex structure `J₀`, such as a frozen structure of a Floer equation.
Let them be uniformly tame, `c ‖de(v)‖² ≤ ω(v, J' v)` for some `c > 0`, with respect to an
injective differentiable map `e : M → F` into a normed space, and let `w : ℝ × ℝ → M` be a `C¹`
map solving `∂ₜw = J'(w) ∂ₛw` whose area lies between `κ > 0` and `m`, the locally uniform limit
through `e` of maps `f i`. Then there is a smooth map `b` of the Riemann sphere, pseudoholomorphic
for `J₀`, to which the `f i` converge locally uniformly on the plane read in the real coordinates
`Complex.equivRealProdCLM`, and the symplectic area of its class `b_*[S²] ∈ π₂(M, b ∞)` lies in
`[κ, m]`. -/
theorem IsNondegenerate.exists_tendstoLocallyUniformly_sphereIntegral_mem_Icc_of_forall_eq
    [T2Space M] (hω : ω.IsNondegenerate) (hωc : ω.IsClosed)
    {J' : (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ' : ∀ x, (hω.symplecticFormAt x).Tames (J' x)) {J₀ : SmoothAlmostComplexStructure I M}
    (hJ'J₀ : ∀ x v, J' x v = J₀ x v) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J' x v))
    {w : ℝ × ℝ → M} (hw : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 w)
    (hCR : ∀ y, mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag =
      J' (w y) (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)) {κ m : ℝ} (hκ : 0 < κ)
    (hκw : ENNReal.ofReal κ ≤ ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)))
    (hwm : ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ≤ ENNReal.ofReal m)
    {ι : Type*} {l : Filter ι} {f : ι → ℝ × ℝ → F} (hf : TendstoLocallyUniformly f (e ∘ w) l) :
    ∃ b : OnePoint ℂ → M,
      TendstoLocallyUniformly f (fun y ↦ e (b (equivRealProdCLM.symm y : ℂ))) l ∧
      ∃ hb : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) b,
      IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) J₀ b ∧
      sphereIntegral ω.val (b ∞)
        (HomotopyGroup.map ⟨b, hb.continuous⟩ rfl ⟦riemannSphereSquare⟧) ∈ Icc κ m := by
  have hJeq (x : M) : J₀.almostComplexStructureAt x = J' x := by
    ext v
    rw [SmoothAlmostComplexStructure.almostComplexStructureAt_apply, hJ'J₀]
  obtain ⟨b, hbw, hb, hbhol, hbS⟩ := hω.exists_isPseudoholomorphic_onePoint_sphereIntegral_mem_Icc
    hωc J₀ (fun x ↦ (hJeq x).symm ▸ hJ' x) he he_inj hc (fun x v ↦ by rw [hJeq]; exact hJc x v)
    hw (fun y ↦ (hCR y).trans (hJ'J₀ _ _)) hκ hκw hwm
  have hwb : e ∘ w = fun y ↦ e (b (equivRealProdCLM.symm y : ℂ)) := funext fun y ↦ by
    rw [comp_apply, hbw, ContinuousLinearEquiv.apply_symm_apply]
  exact ⟨b, hwb ▸ hf, hb, hbhol, hbS⟩

/-- **A rescaled bubble for a uniformly tame frozen structure is a pseudoholomorphic sphere whose
class has area between the quantum and the mass.** Let `ω` be a closed nondegenerate two-form on a
closed Hausdorff manifold `M`, and let `J'` be almost complex structures on the tangent spaces of
`M`, tamed by `ω`, that agree with a smooth almost complex structure `J₀`, such as the frozen
structure of a Floer equation at a bubbling point `z`. Let them be uniformly tame,
`c ‖de(v)‖² ≤ ω(v, J' v)` for some `c > 0`, with respect to an injective differentiable map
`e : M → F`. Suppose that maps `uₙ : ℝ × ℝ → M` rescaled at points `c'ₙ → z` by factors `εₙ → 0`,
along a subsequence `ψ`, converge locally uniformly through `e` to a plane `w` of class `Cᵏ` for
some `k ≠ 0`, solving `∂ₜw = J'(w) ∂ₛw`, whose area lies between `κ > 0` and `m`, as the bubble
theorems of Gromov–Floer compactness provide. Then the same rescaled maps converge to a smooth map
`b` of the Riemann sphere, pseudoholomorphic for `J₀`, and the symplectic area of the class
`b_*[S²] ∈ π₂(M, b ∞)` lies in `[κ, m]`. -/
theorem IsNondegenerate.exists_rescale_sphereIntegral_mem_Icc_of_mul_norm_mvfderiv_sq_le
    [T2Space M] (hω : ω.IsNondegenerate) (hωc : ω.IsClosed)
    {J' : (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ' : ∀ x, (hω.symplecticFormAt x).Tames (J' x)) {J₀ : SmoothAlmostComplexStructure I M}
    (hJ'J₀ : ∀ x v, J' x v = J₀ x v) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J' x v)) {κ m : ℝ}
    (hκ : 0 < κ) {u : ℕ → ℝ × ℝ → M} {z : ℝ × ℝ} {k : WithTop ℕ∞} (hk : k ≠ 0)
    (h : ∃ (ψ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w : ℝ × ℝ → M), StrictMono ψ ∧
      (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z) ∧ Tendsto ε atTop (𝓝 0) ∧
      TendstoLocallyUniformly (fun n y ↦ e (u (ψ n) (c' n + ε n • y))) (e ∘ w) atTop ∧
      ContMDiff 𝓘(ℝ, ℝ × ℝ) I k w ∧
      (∀ y, mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag =
        J' (w y) (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)) ∧
      ENNReal.ofReal κ ≤ ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ∧
      ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ≤ ENNReal.ofReal m) :
    ∃ (ψ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (b : OnePoint ℂ → M), StrictMono ψ ∧
      (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z) ∧ Tendsto ε atTop (𝓝 0) ∧
      TendstoLocallyUniformly (fun n y ↦ e (u (ψ n) (c' n + ε n • y)))
        (fun y ↦ e (b (equivRealProdCLM.symm y : ℂ))) atTop ∧
      ∃ hb : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) b,
      IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) J₀ b ∧
      sphereIntegral ω.val (b ∞)
        (HomotopyGroup.map ⟨b, hb.continuous⟩ rfl ⟦riemannSphereSquare⟧) ∈ Icc κ m := by
  obtain ⟨ψ, c', ε, w, hψ, hε, hc', hε0, hwconv, hw, hhol, hκw, hwm⟩ := h
  obtain ⟨b, hbconv, hb, hbhol, hbS⟩ :=
    hω.exists_tendstoLocallyUniformly_sphereIntegral_mem_Icc_of_forall_eq hωc hJ' hJ'J₀ he he_inj
      hc hJc (hw.of_le (ENat.one_le_iff_ne_zero_withTop.mpr hk)) hhol hκ hκw hwm hwconv
  exact ⟨ψ, c', ε, b, hψ, hε, hc', hε0, hbconv, hb, hbhol, hbS⟩

/-- **A rescaled bubble for a frozen structure is a pseudoholomorphic sphere whose class has area
between the quantum and the mass.** Let `ω` be a closed nondegenerate two-form on a closed
Hausdorff manifold `M`, and let `J'` be almost complex structures on the tangent spaces of `M`,
tamed by `ω`, that agree with some smooth almost complex structure, such as the frozen structure of
a Floer equation at a bubbling point `z`. Suppose that maps `uₙ : ℝ × ℝ → M` rescaled at points
`c'ₙ → z` by factors `εₙ → 0`, along a subsequence `ψ`, converge locally uniformly through an
injective `C¹` map `e : M → F` to a plane `w` of class `Cᵏ` for some `k ≠ 0`, solving
`∂ₜw = J'(w) ∂ₛw`, whose area lies between `κ > 0` and `m`, as the bubble theorems of Gromov–Floer
compactness provide (with `k = ∞`). Then the same rescaled maps converge to a smooth map `b` of
the Riemann sphere, pseudoholomorphic for a smooth structure `J₀` agreeing with `J'`, and the
symplectic area of the class `b_*[S²] ∈ π₂(M, b ∞)` lies in `[κ, m]`. This is
`IsNondegenerate.exists_rescale_sphereIntegral_mem_Icc_of_mul_norm_mvfderiv_sq_le`, with the
uniform tameness of `J'` derived from the continuity of `de` on the compact manifold `M`. -/
theorem IsNondegenerate.exists_rescale_sphereIntegral_mem_Icc_of_exists_rescale_lintegral_eval₂_le
    [T2Space M] (hω : ω.IsNondegenerate) (hωc : ω.IsClosed)
    {J' : (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ' : ∀ x, (hω.symplecticFormAt x).Tames (J' x))
    (hJ₀ : ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J' x v = J₀ x v) {e : M → F}
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) {κ m : ℝ} (hκ : 0 < κ)
    {u : ℕ → ℝ × ℝ → M} {z : ℝ × ℝ} {k : WithTop ℕ∞} (hk : k ≠ 0)
    (h : ∃ (ψ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w : ℝ × ℝ → M), StrictMono ψ ∧
      (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z) ∧ Tendsto ε atTop (𝓝 0) ∧
      TendstoLocallyUniformly (fun n y ↦ e (u (ψ n) (c' n + ε n • y))) (e ∘ w) atTop ∧
      ContMDiff 𝓘(ℝ, ℝ × ℝ) I k w ∧
      (∀ y, mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag =
        J' (w y) (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)) ∧
      ENNReal.ofReal κ ≤ ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ∧
      ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ≤ ENNReal.ofReal m) :
    ∃ (ψ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (b : OnePoint ℂ → M)
      (J₀ : SmoothAlmostComplexStructure I M), StrictMono ψ ∧
      (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z) ∧ Tendsto ε atTop (𝓝 0) ∧
      TendstoLocallyUniformly (fun n y ↦ e (u (ψ n) (c' n + ε n • y)))
        (fun y ↦ e (b (equivRealProdCLM.symm y : ℂ))) atTop ∧
      (∀ x v, J' x v = J₀ x v) ∧ ∃ hb : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) b,
      IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) J₀ b ∧
      sphereIntegral ω.val (b ∞)
        (HomotopyGroup.map ⟨b, hb.continuous⟩ rfl ⟦riemannSphereSquare⟧) ∈ Icc κ m := by
  obtain ⟨J₀, hJ'J₀⟩ := hJ₀
  have hJeq (x : M) : J₀.almostComplexStructureAt x = J' x := by
    ext v
    rw [SmoothAlmostComplexStructure.almostComplexStructureAt_apply, hJ'J₀]
  -- The structure `J₀` is uniformly tame on the compact manifold `M`.
  obtain ⟨c, hc, hJc⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_almostComplexStructureAt J₀
    isCompact_univ (fun x _ ↦ (hJeq x).symm ▸ hJ' x) he
  obtain ⟨ψ, c', ε, b, hψ, hε, hc', hε0, hbconv, hb, hbhol, hbS⟩ :=
    hω.exists_rescale_sphereIntegral_mem_Icc_of_mul_norm_mvfderiv_sq_le hωc hJ' hJ'J₀
      (fun x ↦ (he x).mdifferentiableAt one_ne_zero) he_inj hc
      (fun x v ↦ by rw [← hJeq]; exact hJc x trivial v) hκ hk h
  exact ⟨ψ, c', ε, b, J₀, hψ, hε, hc', hε0, hbconv, hJ'J₀, hb, hbhol, hbS⟩

end TauCeti.SmoothTwoForm
