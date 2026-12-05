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

The area of a sphere `v` that is a plane `w` in the affine chart is the planar integral of the
area density of `w`, so when `ω` is closed and `M` Hausdorff the symplectic area `ω(B)` of the
class `B = v_*[S²] ∈ π₂(M, v ∞)` is the area `∫ ω(∂ₛw, ∂ₜw)` of the plane
(`sphereIntegral_eq_integral_eval₂_of_forall_eq`). Hence the sphere extending a bubble has a class
whose area is the area of the bubble
(`IsNondegenerate.exists_ofReal_sphereIntegral_eq_lintegral_eval₂`): a bubble of area between a
quantum `κ` and the mass `m` lost at its bubbling point is a pseudoholomorphic sphere whose class
has area between `κ` and `m`
(`IsNondegenerate.exists_isPseudoholomorphic_onePoint_sphereIntegral_mem_Icc`, where the uniform
tameness of `J₀` comes from the compactness of `M`). This is the form in which the bubbles enter
the energy and class accounting of a Gromov–Floer limit and the Chern numbers of its sphere
components.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `IsNondegenerate.exists_contMDiff_isPseudoholomorphic_onePoint`: a `C¹` pseudoholomorphic plane
  of integrable area density in a closed manifold extends to a smooth pseudoholomorphic map of the
  Riemann sphere.
* `IsNondegenerate.exists_contMDiff_isPseudoholomorphic_onePoint_of_lintegral_ne_top`: the same
  for a plane whose area has finite lower Lebesgue integral, the form in which the bubbles of
  Gromov–Floer compactness come.
* `sphereIntegral_eq_integral_eval₂_of_forall_eq`: the area of the class of a smooth sphere is the
  planar integral of the area density of its plane chart.
* `IsNondegenerate.exists_ofReal_sphereIntegral_eq_lintegral_eval₂`: a pseudoholomorphic plane of
  finite area extends to a pseudoholomorphic sphere whose class has the area of the plane.
* `IsNondegenerate.exists_isPseudoholomorphic_onePoint_sphereIntegral_mem_Icc`: a bubble whose area
  lies between a quantum `κ > 0` and a mass `m` is a pseudoholomorphic sphere whose class has area
  in `[κ, m]`.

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
  -- The removal of the singularity at infinity, applied outside the unit disc.
  obtain ⟨q, hq, hgs, hgh⟩ := hω.exists_tendsto_cocompact_and_contMDiffOn_update_comp_inv J₀ hJ₀
    he he_inj hc hJc (T := 1) hw.contMDiffOn
    (fun y _ ↦ by
      rw [perturbedMFDeriv_zero]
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
      simp only [comp_apply, invChart_symm_of_ne_zero hz, elim_some, g, update_of_ne hz',
        realChart_apply, ContinuousLinearEquiv.symm_apply_apply]
  -- The plane `w` is smooth and `J₀`-holomorphic, and so is `g` at `0`.
  have hws := contMDiff_of_mfderiv_stdComplexLineImag_eq hw hCR
  have hwh (y : ℝ × ℝ) : IsPseudoholomorphicAt (SmoothAlmostComplexStructure.product ℝ) J₀ w y :=
    (isPseudoholomorphicAt_stdComplexLine_iff J₀ w y).2
      ⟨_, ((hws y).mdifferentiableAt (by simp)).hasMFDerivAt, hCR y⟩
  have hgh₀ : IsPseudoholomorphicAt (SmoothAlmostComplexStructure.product ℝ) J₀ g
      (equivRealProdCLM 0) := by
    refine isPseudoholomorphicAt_iff_isComplexLinearMap.2
      ⟨_, (hgD.mdifferentiableAt (by simp)).hasMFDerivAt, ?_⟩
    rw [SmoothAlmostComplexStructure.product_almostComplexStructureAt, ← perturbedMFDeriv_zero]
    exact hgh _ h0D
  have hRe := isPseudoholomorphic_iff.1 isPseudoholomorphic_equivRealProdCLM
  have hRs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) (⊤ : ℕ∞) equivRealProdCLM :=
    equivRealProdCLM.contDiff.contMDiff
  refine ⟨fun x ↦ x.elim q fun z ↦ w (equivRealProdCLM z), fun _ ↦ rfl, hq,
    contMDiff_onePoint_iff.2 ⟨hws.comp hRs, hg ▸ hgD.comp 0 (hRs 0)⟩,
    isPseudoholomorphic_onePoint_iff.2 ⟨isPseudoholomorphic_iff.2 fun z ↦ (hwh _).comp (hRe z),
      hg ▸ hgh₀.comp (hRe 0)⟩⟩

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

/-- **The area of the class of a sphere, read on the plane.** Let `ω` be a closed two-form on a
compact boundaryless Hausdorff manifold `M`, and let `v : OnePoint ℂ → M` be a smooth map of the
Riemann sphere which on the plane is a map `w : ℝ × ℝ → M` read in the real coordinates
`Complex.equivRealProdCLM`. Then the integral of `ω` over the class `v_*[S²] ∈ π₂(M, v ∞)` is the
integral over `ℝ × ℝ` of the area density `ω(∂ₛw, ∂ₜw)` of `w`. -/
theorem sphereIntegral_eq_integral_eval₂_of_forall_eq [T2Space M] (hωc : ω.IsClosed)
    {v : OnePoint ℂ → M} (hv : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) v) {w : ℝ × ℝ → M}
    (hvw : ∀ z : ℂ, v z = w (equivRealProdCLM z)) :
    sphereIntegral ω.val (v ∞) (HomotopyGroup.map ⟨v, hv.continuous⟩ rfl ⟦riemannSphereSquare⟧) =
      ∫ y, SmoothBundleForm.eval₂ ω (w y) (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag) := by
  -- On the plane `w` is `v` after the inclusion `y ↦ s + it` of the affine chart, whose derivative
  -- is the identification `ℝ × ℝ ≃ ℂ`: it carries `∂ₛ` and `∂ₜ` to `1` and `i`.
  have hw : w = v ∘ fun y ↦ ((equivRealProdCLM.symm y : ℂ) : OnePoint ℂ) :=
    funext fun y ↦ by simp [hvw]
  have hdw (y : ℝ × ℝ) : mfderiv 𝓘(ℝ, ℝ × ℝ) I w y =
      (mfderiv 𝓘(ℝ, ℂ) I v (equivRealProdCLM.symm y)).comp
        (equivRealProdCLM.symm : (ℝ × ℝ) →L[ℝ] ℂ) := by
    rw [hw, ← mfderiv_coe_comp_equivRealProdCLM_symm]
    exact mfderiv_comp y ((hv _).mdifferentiableAt (by simp))
      ((hasMFDerivAt_coe _).comp y
        (equivRealProdCLM.symm : (ℝ × ℝ) →L[ℝ] ℂ).hasMFDerivAt).mdifferentiableAt
  have hd (y a : ℝ × ℝ) : mfderiv 𝓘(ℝ, ℝ × ℝ) I w y a =
      mfderiv 𝓘(ℝ, ℂ) I v (equivRealProdCLM.symm y) (equivRealProdCLM.symm a) :=
    congrArg (fun L ↦ L a) (hdw y)
  have hwy (y : ℝ × ℝ) : w y = v (equivRealProdCLM.symm y) := by
    rw [hvw, ContinuousLinearEquiv.apply_symm_apply]
  obtain ⟨g, hg⟩ : ∃ g : ℂ → ℝ, ∀ z : ℂ, g z = SmoothBundleForm.eval₂ ω (v z)
      (mfderiv 𝓘(ℝ, ℂ) I v z (1 : ℂ)) (mfderiv 𝓘(ℝ, ℂ) I v z (Complex.I : ℂ)) :=
    ⟨_, fun _ ↦ rfl⟩
  calc _ = ∫ z, g z := (sphereIntegral_eq_integral_eval₂ hωc hv).trans
        (integral_congr_ae (ae_of_all _ fun z ↦ (hg z).symm))
    _ = ∫ y, g (Complex.measurableEquivRealProd.symm y) :=
        ((Complex.volume_preserving_equiv_real_prod.symm).integral_comp
          Complex.measurableEquivRealProd.symm.measurableEmbedding g).symm
    _ = _ := integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  have hy : (Complex.measurableEquivRealProd.symm y : ℂ) = equivRealProdCLM.symm y := by
    apply Complex.ext <;> simp [Complex.measurableEquivRealProd_symm_apply]
  dsimp only
  rw [hy, hg, hd, hd, equivRealProdCLM_symm_stdComplexLineReal,
    equivRealProdCLM_symm_stdComplexLineImag, hwy]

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
smooth almost complex structure `J₀`, and let `e : M → F` be an injective `C¹` map into a normed
space, such as the Whitney embedding. Let `w : ℝ × ℝ → M` be a `C¹` map solving the Cauchy–Riemann
equation `∂ₜw = J₀(w) ∂ₛw` whose area `∫⁻ ω(∂ₛw, ∂ₜw)` lies between `κ > 0` and `m`, as for the
bubbles of Gromov–Floer compactness, whose area lies between a quantum and the mass lost at the
bubbling point. Then `w` is, on the plane read in the real coordinates `Complex.equivRealProdCLM`,
a smooth pseudoholomorphic map `v` of the Riemann sphere, and the symplectic area of its class
`v_*[S²] ∈ π₂(M, v ∞)` lies in `[κ, m]`, so it is positive. -/
theorem IsNondegenerate.exists_isPseudoholomorphic_onePoint_sphereIntegral_mem_Icc [T2Space M]
    (hω : ω.IsNondegenerate) (hωc : ω.IsClosed) (J₀ : SmoothAlmostComplexStructure I M)
    (hJ₀ : ∀ x, (hω.symplecticFormAt x).Tames (J₀.almostComplexStructureAt x)) {e : M → F}
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) {w : ℝ × ℝ → M}
    (hw : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 w)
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
  -- The structure `J₀` is uniformly tame on the compact manifold `M`.
  obtain ⟨c, hc, hJc⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_almostComplexStructureAt J₀
    isCompact_univ (fun x _ ↦ hJ₀ x) he
  obtain ⟨v, hvw, -, hv, hhol, hS0, hS⟩ := hω.exists_ofReal_sphereIntegral_eq_lintegral_eval₂ hωc
    J₀ hJ₀ (fun x ↦ (he x).mdifferentiableAt one_ne_zero) he_inj hc (fun x v ↦ hJc x trivial v) hw
    hCR (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hwm)
  have hκS := (ENNReal.ofReal_le_ofReal_iff hS0).1 (hS ▸ hκw)
  exact ⟨v, hvw, hv, hhol, hκS, ((ENNReal.ofReal_le_ofReal_iff').1 (hS ▸ hwm)).resolve_right
    (hκ.trans_le hκS).not_ge⟩

end TauCeti.SmoothTwoForm
