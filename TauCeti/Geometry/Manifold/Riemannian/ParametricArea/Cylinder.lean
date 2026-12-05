/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.ParametricArea.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Distance.Energy
public import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.Riemannian.Basic

/-!
# Energy bounds on a cylinder in rectangular coordinates

Cutting along a generator gives an angular interval of length `P` and a transverse interval of
length `r`. The energy is the sum of the integrals of the horizontal and vertical slice energies.
A length lower bound for horizontal slices bounds `r` from above. Separation of the two boundary
loops bounds `r` from below. The map is assumed to be `C¹` on an open neighborhood of the
rectangle.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Lemma 19.15.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "point" => euclideanPlaneEquivProdL.symm

private theorem hasDerivAt_point_horizontal (x y : ℝ) :
    HasDerivAt (fun t ↦ point (t, y)) (EuclideanSpace.single 0 1) x := by
  have hd : HasDerivAt (fun t : ℝ ↦ (t, y)) (1, 0) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe,
    euclideanPlaneEquivProdL_symm_one_zero] using
    (point).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x hd

private theorem hasDerivAt_point_vertical (x y : ℝ) :
    HasDerivAt (fun t ↦ point (x, t)) (EuclideanSpace.single 1 1) y := by
  have hd : HasDerivAt (fun t : ℝ ↦ (x, t)) (0, 1) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe,
    euclideanPlaneEquivProdL_symm_zero_one] using
    (point).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt y hd

variable (I) in
private def sliceDensity (f : Plane → M) (i : Fin 2) (z : Plane) : ℝ :=
  ‖mfderiv 𝓘(ℝ, Plane) I f z (EuclideanSpace.single i 1)‖ ^ 2 / 2

private theorem continuousOn_sliceDensity {f : Plane → M} {U : Set Plane}
    (hU : IsOpen U) (hf : ContMDiffOn 𝓘(ℝ, Plane) I 1 f U) (i : Fin 2) :
    ContinuousOn (sliceDensity I f i) U :=
  ((hf.continuousOn_norm_mfderiv (by simp) hU _).pow 2).div_const 2

private theorem setIntegral_plane_preimage (g : Plane → ℝ) {R : Set (ℝ × ℝ)}
    (hR : MeasurableSet R) :
    ∫ z in euclideanPlaneEquivProd ⁻¹' R, g z = ∫ z in R, g (point z) := by
  have hpre : euclideanPlaneEquivProd.symm ⁻¹' (euclideanPlaneEquivProd ⁻¹' R) = R := by
    ext z
    simp only [mem_preimage, MeasurableEquiv.apply_symm_apply]
  calc
    _ = ∫ z in R, g (euclideanPlaneEquivProd.symm z) := by
      simpa only [hpre] using
        (measurePreserving_euclideanPlaneEquivProd.symm.setIntegral_preimage_emb
          euclideanPlaneEquivProd.symm.measurableEmbedding g (euclideanPlaneEquivProd ⁻¹' R)).symm
    _ = _ := setIntegral_congr_fun hR fun z _ ↦ by
      rw [euclideanPlaneEquivProdL_symm_apply, euclideanPlaneEquivProd_symm_apply]

omit [IsManifold I 1 M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private theorem horizontal_slice_energy_eq {f : Plane → M} {U : Set Plane}
    {P r : ℝ} (hP : 0 ≤ P) (hU : IsOpen U)
    (hrect : euclideanPlaneEquivProd ⁻¹' (Icc 0 P ×ˢ Icc 0 r) ⊆ U)
    (hf : ContMDiffOn 𝓘(ℝ, Plane) I 1 f U) :
    EqOn (fun y ↦ ∫ x in Icc 0 P, sliceDensity I f 0 (point (x, y)))
      (fun y ↦ Manifold.energy I (fun x ↦ f (point (x, y))) 0 P) (Icc 0 r) := by
  intro y hy
  dsimp only
  rw [Manifold.energy_def, intervalIntegral.integral_of_le hP, ← integral_Icc_eq_integral_Ioc,
    ← integral_div]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  have hz : point (x, y) ∈ U := hrect (by
    simp only [mem_preimage, ← coe_euclideanPlaneEquivProdL,
      ContinuousLinearEquiv.apply_symm_apply]
    exact ⟨hx, hy⟩)
  have hder := ((hf _ hz).contMDiffAt (hU.mem_nhds hz)).mdifferentiableAt one_ne_zero
    |>.curveVelocity_comp_mfderiv (hasDerivAt_point_horizontal x y)
  dsimp only [Function.comp_def] at hder ⊢
  rw [hder, sliceDensity]

omit [IsManifold I 1 M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private theorem vertical_slice_energy_eq {f : Plane → M} {U : Set Plane}
    {P r : ℝ} (hr : 0 ≤ r) (hU : IsOpen U)
    (hrect : euclideanPlaneEquivProd ⁻¹' (Icc 0 P ×ˢ Icc 0 r) ⊆ U)
    (hf : ContMDiffOn 𝓘(ℝ, Plane) I 1 f U) :
    EqOn (fun x ↦ ∫ y in Icc 0 r, sliceDensity I f 1 (point (x, y)))
      (fun x ↦ Manifold.energy I (fun y ↦ f (point (x, y))) 0 r) (Icc 0 P) := by
  intro x hx
  dsimp only
  rw [Manifold.energy_def, intervalIntegral.integral_of_le hr, ← integral_Icc_eq_integral_Ioc,
    ← integral_div]
  apply setIntegral_congr_fun measurableSet_Icc
  intro y hy
  have hz : point (x, y) ∈ U := hrect (by
    simp only [mem_preimage, ← coe_euclideanPlaneEquivProdL,
      ContinuousLinearEquiv.apply_symm_apply]
    exact ⟨hx, hy⟩)
  have hder := ((hf _ hz).contMDiffAt (hU.mem_nhds hz)).mdifferentiableAt one_ne_zero
    |>.curveVelocity_comp_mfderiv (hasDerivAt_point_vertical x y)
  dsimp only [Function.comp_def] at hder ⊢
  rw [hder, sliceDensity]

private theorem rectangle_slice_energy {f : Plane → M} {U : Set Plane}
    {P r : ℝ} (hP : 0 ≤ P) (hr : 0 ≤ r) (hU : IsOpen U)
    (hrect : euclideanPlaneEquivProd ⁻¹' (Icc 0 P ×ˢ Icc 0 r) ⊆ U)
    (hf : ContMDiffOn 𝓘(ℝ, Plane) I 1 f U) :
    IntegrableOn (fun y ↦ Manifold.energy I (fun x ↦ f (point (x, y))) 0 P) (Icc 0 r) ∧
    IntegrableOn (fun x ↦ Manifold.energy I (fun y ↦ f (point (x, y))) 0 r) (Icc 0 P) ∧
    (mapDirichletEnergyOn I f (euclideanPlaneEquivProd ⁻¹' (Icc 0 P ×ˢ Icc 0 r))).toReal =
      (∫ y in Icc 0 r, Manifold.energy I (fun x ↦ f (point (x, y))) 0 P) +
      ∫ x in Icc 0 P, Manifold.energy I (fun y ↦ f (point (x, y))) 0 r := by
  let R := Icc 0 P ×ˢ Icc 0 r
  let s := euclideanPlaneEquivProd ⁻¹' R
  let D := sliceDensity I f
  have hs : IsCompact s := by
    have hR : IsCompact R := isCompact_Icc.prod isCompact_Icc
    have hh := euclideanPlaneEquivProdL.toHomeomorph.isCompact_preimage.2 hR
    simpa only [s, ContinuousLinearEquiv.coe_toHomeomorph, coe_euclideanPlaneEquivProdL] using hh
  have hc (i : Fin 2) : ContinuousOn (D i) s :=
    (continuousOn_sliceDensity hU hf i).mono hrect
  have hD : mapDirichletEnergyDensity I f = fun z ↦ D 0 z + D 1 z := by
    funext z
    rw [mapDirichletEnergyDensity_eq_sum (EuclideanSpace.basisFun (Fin 2) ℝ), Fin.sum_univ_two]
    simp only [EuclideanSpace.basisFun_apply, D, sliceDensity]
    ring
  have hI (i : Fin 2) : IntegrableOn (D i) s := (hc i).integrableOn_compact hs
  have hcR (i : Fin 2) : ContinuousOn (D i ∘ point) R :=
    (hc i).comp (point).continuous.continuousOn fun z hz ↦ by
      simpa only [s, mem_preimage, coe_euclideanPlaneEquivProdL_symm,
        MeasurableEquiv.apply_symm_apply] using hz
  have hIR (i : Fin 2) : IntegrableOn (D i ∘ point) R :=
    (hcR i).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hcoord (i : Fin 2) : ∫ z in s, D i z = ∫ z in R, D i (point z) :=
    setIntegral_plane_preimage (D i) (measurableSet_Icc.prod measurableSet_Icc)
  have hIR₀ : IntegrableOn (fun z : ℝ × ℝ ↦ D 0 (point z.swap)) (Icc 0 r ×ˢ Icc 0 P)
      ((volume : Measure ℝ).prod volume) := by
    rw [← Measure.volume_eq_prod]
    apply ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    exact (hcR 0).comp continuous_swap.continuousOn fun z hz ↦ ⟨hz.2, hz.1⟩
  rw [Measure.volume_eq_prod] at hIR
  have hIR₁ : IntegrableOn (fun z : ℝ × ℝ ↦ D 1 (point z)) (Icc 0 P ×ˢ Icc 0 r)
      ((volume : Measure ℝ).prod volume) := hIR 1
  have hhorizontal := horizontal_slice_energy_eq hP hU hrect hf
  have hvertical := vertical_slice_energy_eq hr hU hrect hf
  refine ⟨?_, ?_, ?_⟩
  · have h := hIR₀
    rw [IntegrableOn, ← Measure.prod_restrict] at h
    exact IntegrableOn.congr_fun h.integral_prod_left hhorizontal measurableSet_Icc
  · have h := hIR₁
    rw [IntegrableOn, ← Measure.prod_restrict] at h
    exact IntegrableOn.congr_fun h.integral_prod_left hvertical measurableSet_Icc
  · rw [mapDirichletEnergyOn_eq_lintegral, ← ofReal_integral_eq_lintegral_ofReal
      (hD.symm ▸ (hI 0).add (hI 1))
        (Eventually.of_forall (mapDirichletEnergyDensity_nonneg (I := I) f)),
      ENNReal.toReal_ofReal (integral_nonneg fun z ↦ mapDirichletEnergyDensity_nonneg (I := I) f z),
      hD, integral_add (hI 0) (hI 1), hcoord 0, hcoord 1, Measure.volume_eq_prod]
    dsimp only [R]
    rw [← setIntegral_prod_swap _ _ (fun z ↦ D 0 (point z)),
      setIntegral_prod _ hIR₀, setIntegral_prod _ hIR₁]
    exact congrArg₂ (· + ·)
      (setIntegral_congr_fun measurableSet_Icc hhorizontal)
      (setIntegral_congr_fun measurableSet_Icc hvertical)

/-- The real value of the Dirichlet energy of a first-order smooth map over a rectangle is the
sum of the integrated curve energies along the two families of parallel slices. -/
theorem mapDirichletEnergyOn_rectangle_toReal {f : Plane → M} {U : Set Plane}
    {P r : ℝ} (hP : 0 ≤ P) (hr : 0 ≤ r) (hU : IsOpen U)
    (hrect : euclideanPlaneEquivProd ⁻¹' (Icc 0 P ×ˢ Icc 0 r) ⊆ U)
    (hf : ContMDiffOn 𝓘(ℝ, Plane) I 1 f U) :
    (mapDirichletEnergyOn I f (euclideanPlaneEquivProd ⁻¹' (Icc 0 P ×ˢ Icc 0 r))).toReal =
      (∫ y in Icc 0 r, Manifold.energy I (fun x ↦ f (point (x, y))) 0 P) +
      ∫ x in Icc 0 P, Manifold.energy I (fun y ↦ f (point (x, y))) 0 r :=
  (rectangle_slice_energy hP hr hU hrect hf).2.2

private theorem contMDiff_point_horizontal (y : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) 1 (fun x ↦ point (x, y)) :=
  (point).contDiff.contMDiff.comp ((contDiff_id.prodMk contDiff_const).contMDiff)

private theorem contMDiff_point_vertical (x : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) 1 (fun y ↦ point (x, y)) :=
  (point).contDiff.contMDiff.comp ((contDiff_const.prodMk contDiff_id).contMDiff)

private theorem horizontal_energy_lower_bound {f : Plane → M} {U : Set Plane}
    {P r L y : ℝ} (hP : 0 < P) (hL : 0 ≤ L) (hy : y ∈ Icc 0 r)
    (hrect : euclideanPlaneEquivProd ⁻¹' (Icc 0 P ×ˢ Icc 0 r) ⊆ U)
    (hf : ContMDiffOn 𝓘(ℝ, Plane) I 1 f U)
    (hlen : ENNReal.ofReal L ≤ Manifold.pathELength I (fun x ↦ f (point (x, y))) 0 P) :
    L ^ 2 / (2 * P) ≤ Manifold.energy I (fun x ↦ f (point (x, y))) 0 P := by
  let γ := fun x ↦ f (point (x, y))
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc 0 P) :=
    hf.comp (contMDiff_point_horizontal y).contMDiffOn fun x hx ↦ hrect (by
      simp only [mem_preimage, ← coe_euclideanPlaneEquivProdL,
        ContinuousLinearEquiv.apply_symm_apply]
      exact ⟨hx, hy⟩)
  have hlt := hlen.trans (hγ.pathELength_le_ofReal_sqrt_energy Subset.rfl)
  have hs := (ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).mp hlt
  have henergy := Manifold.energy_nonneg (I := I) γ hP.le
  have hsq := Real.sq_sqrt (show 0 ≤ 2 * (P - 0) * Manifold.energy I γ 0 P by positivity)
  have hb := (sq_le_sq₀ hL (Real.sqrt_nonneg _)).mpr hs
  apply (div_le_iff₀ (mul_pos two_pos hP)).mpr
  nlinarith

private theorem vertical_energy_lower_bound {f : Plane → M} {U : Set Plane}
    [IsRiemannianManifold I M] {P r δ x : ℝ} (hr : 0 < r) (hδ : 0 ≤ δ) (hx : x ∈ Icc 0 P)
    (hrect : euclideanPlaneEquivProd ⁻¹' (Icc 0 P ×ˢ Icc 0 r) ⊆ U)
    (hf : ContMDiffOn 𝓘(ℝ, Plane) I 1 f U)
    (hsep : δ ≤ dist (f (point (x, 0))) (f (point (x, r)))) :
    δ ^ 2 / (2 * r) ≤ Manifold.energy I (fun y ↦ f (point (x, y))) 0 r := by
  let γ := fun y ↦ f (point (x, y))
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc 0 r) :=
    hf.comp (contMDiff_point_vertical x).contMDiffOn fun y hy ↦ hrect (by
      simp only [mem_preimage, ← coe_euclideanPlaneEquivProdL,
        ContinuousLinearEquiv.apply_symm_apply]
      exact ⟨hx, hy⟩)
  have hle := hsep.trans
    (IsRiemannianManifold.dist_le_sqrt_two_mul_energy hγ hr.le Subset.rfl)
  have henergy := Manifold.energy_nonneg (I := I) γ hr.le
  have hsq := Real.sq_sqrt (show 0 ≤ 2 * (r - 0) * Manifold.energy I γ 0 r by positivity)
  have hb := (sq_le_sq₀ hδ (Real.sqrt_nonneg _)).mpr hle
  apply (div_le_iff₀ (mul_pos two_pos hr)).mpr
  nlinarith

/-- A lower length bound on each core curve and a distance bound between matched boundary
points bound the rectangle energy from below in terms of the two side lengths. -/
theorem rectangle_energy_lower_bounds {f : Plane → M} {U : Set Plane}
    [IsRiemannianManifold I M] {P r L δ : ℝ}
    (hP : 0 < P) (hr : 0 < r) (hL : 0 ≤ L) (hδ : 0 ≤ δ) (hU : IsOpen U)
    (hrect : euclideanPlaneEquivProd ⁻¹' (Icc 0 P ×ˢ Icc 0 r) ⊆ U)
    (hf : ContMDiffOn 𝓘(ℝ, Plane) I 1 f U)
    (hlen : ∀ y ∈ Icc 0 r, ENNReal.ofReal L ≤
      Manifold.pathELength I (fun x ↦ f (point (x, y))) 0 P)
    (hsep : ∀ x ∈ Icc 0 P, δ ≤ dist (f (point (x, 0))) (f (point (x, r)))) :
    r * L ^ 2 / (2 * P) + P * δ ^ 2 / (2 * r) ≤
      (mapDirichletEnergyOn I f (euclideanPlaneEquivProd ⁻¹' (Icc 0 P ×ˢ Icc 0 r))).toReal := by
  obtain ⟨hH, hV, hE⟩ := rectangle_slice_energy hP.le hr.le hU hrect hf
  have hH' := setIntegral_mono_on (integrableOn_const isCompact_Icc.measure_ne_top) hH
    measurableSet_Icc fun y hy ↦ horizontal_energy_lower_bound hP hL hy hrect hf (hlen y hy)
  have hV' := setIntegral_mono_on (integrableOn_const isCompact_Icc.measure_ne_top) hV
    measurableSet_Icc fun x hx ↦ vertical_energy_lower_bound hr hδ hx hrect hf (hsep x hx)
  rw [hE]
  simp only [setIntegral_const, MeasureTheory.measureReal_def, Real.volume_Icc, sub_zero,
    ENNReal.toReal_ofReal hr.le, ENNReal.toReal_ofReal hP.le, smul_eq_mul] at hH' hV'
  simpa only [mul_div_assoc] using add_le_add hH' hV'

/-- A positive lower bound on every core length and on boundary separation confines the
cylinder height to an explicit compact interval. Any upper bound on the energy is positive. -/
theorem rectangle_height_bounds_of_energy_le {f : Plane → M} {U : Set Plane}
    [IsRiemannianManifold I M] {P r L δ B : ℝ}
    (hP : 0 < P) (hr : 0 < r) (hL : 0 < L) (hδ : 0 < δ) (hU : IsOpen U)
    (hrect : euclideanPlaneEquivProd ⁻¹' (Icc 0 P ×ˢ Icc 0 r) ⊆ U)
    (hf : ContMDiffOn 𝓘(ℝ, Plane) I 1 f U)
    (hlen : ∀ y ∈ Icc 0 r, ENNReal.ofReal L ≤
      Manifold.pathELength I (fun x ↦ f (point (x, y))) 0 P)
    (hsep : ∀ x ∈ Icc 0 P, δ ≤ dist (f (point (x, 0))) (f (point (x, r))))
    (hE : (mapDirichletEnergyOn I f
      (euclideanPlaneEquivProd ⁻¹' (Icc 0 P ×ˢ Icc 0 r))).toReal ≤ B) :
    r ∈ Icc (P * δ ^ 2 / (2 * B)) (2 * P * B / L ^ 2) := by
  have h := (rectangle_energy_lower_bounds hP hr hL.le hδ.le hU hrect hf hlen hsep).trans hE
  have hrad : P * δ ^ 2 / (2 * r) ≤ B :=
    (le_add_of_nonneg_left (by positivity)).trans h
  have hang : r * L ^ 2 / (2 * P) ≤ B :=
    (le_add_of_nonneg_right (by positivity)).trans h
  have hB : 0 < B :=
    (div_pos (mul_pos hr (sq_pos_of_pos hL)) (mul_pos two_pos hP)).trans_le hang
  constructor
  · apply (div_le_iff₀ (mul_pos two_pos hB)).mpr
    linarith [(div_le_iff₀ (mul_pos two_pos hr)).mp hrad]
  · apply (le_div_iff₀ (sq_pos_of_pos hL)).mpr
    linarith [(div_le_iff₀ (mul_pos two_pos hP)).mp hang]

end TauCeti
