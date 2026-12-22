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
import TauCeti.Analysis.Calculus.Deriv.EuclideanPlane
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.MeasureTheory.Integral.Rectangle

/-!
# Energy bounds on a cylinder in rectangular coordinates

Cutting along a generator gives a rectangle `[a, b] × [c, d]` with angular width `b - a` and
transverse height `d - c`. For a map that is `C¹` on an open neighborhood of the rectangle, the
horizontal and vertical slice energies are integrable, and their integrals sum to the
rectangle's Dirichlet energy. Given an upper bound `B` on that energy, a positive lower bound
on the horizontal slice lengths bounds `d - c` from above, and a lower bound on the separation
of the two boundary loops bounds it from below.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Lemma 19.15.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold

namespace TauCeti

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "point" => euclideanPlaneEquivProdL.symm

section Slices

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private theorem mapsTo_point_preimage (R : Set (ℝ × ℝ)) :
    MapsTo point R (euclideanPlaneEquivProd ⁻¹' R) := fun z hz ↦ by
  simpa only [mem_preimage, coe_euclideanPlaneEquivProdL_symm,
    MeasurableEquiv.apply_symm_apply] using hz

private theorem point_mem_of_mem_Icc {U : Set Plane} {a b c d x y : ℝ}
    (hrect : euclideanPlaneEquivProd ⁻¹' (Icc a b ×ˢ Icc c d) ⊆ U)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc c d) : point (x, y) ∈ U :=
  hrect (mapsTo_point_preimage _ (Set.mk_mem_prod hx hy))

variable (I) in
private def sliceDensity (f : Plane → M) (i : Fin 2) (z : Plane) : ℝ :=
  ‖mfderiv 𝓘(ℝ, Plane) I f z (EuclideanSpace.single i 1)‖ ^ 2 / 2

private theorem continuousOn_sliceDensity {f : Plane → M} {U : Set Plane}
    (hU : IsOpen U) (hf : ContMDiffOn 𝓘(ℝ, Plane) I 1 f U) (i : Fin 2) :
    ContinuousOn (sliceDensity I f i) U :=
  ((hf.continuousOn_norm_mfderiv (by simp) hU _).pow 2).div_const 2

omit [IsManifold I 1 M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private theorem integral_sliceDensity_eq_energy {f : Plane → M} {U : Set Plane}
    {γ : ℝ → Plane} {a b : ℝ} {i : Fin 2} (hab : a ≤ b) (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ, Plane) I 1 f U) (hγ : MapsTo γ (Icc a b) U)
    (hder : ∀ t ∈ Icc a b, HasDerivAt γ (EuclideanSpace.single i 1) t) :
    (∫ t in Icc a b, sliceDensity I f i (γ t)) = Manifold.energy I (f ∘ γ) a b := by
  rw [Manifold.energy_def, intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
    ← integral_div]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  have hz := hγ ht
  have hv := ((hf _ hz).contMDiffAt (hU.mem_nhds hz)).mdifferentiableAt one_ne_zero
    |>.curveVelocity_comp_mfderiv (hder t ht)
  dsimp only
  rw [hv, sliceDensity]

private theorem integrableOn_sliceDensity_preimage_prod {f : Plane → M} {U : Set Plane}
    {R : Set (ℝ × ℝ)} (hR : IsCompact R) (hU : IsOpen U)
    (hsub : euclideanPlaneEquivProd ⁻¹' R ⊆ U)
    (hf : ContMDiffOn 𝓘(ℝ, Plane) I 1 f U) (i : Fin 2) :
    IntegrableOn (sliceDensity I f i ∘ point) R := by
  have hc := (continuousOn_sliceDensity hU hf i).mono hsub
  exact (hc.comp (point).continuous.continuousOn (mapsTo_point_preimage R)).integrableOn_compact hR

omit [IsManifold I 1 M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private theorem eqOn_integral_horizontalSliceDensity {f : Plane → M} {U : Set Plane}
    {a b c d : ℝ} (hab : a ≤ b) (hU : IsOpen U)
    (hrect : euclideanPlaneEquivProd ⁻¹' (Icc a b ×ˢ Icc c d) ⊆ U)
    (hf : ContMDiffOn 𝓘(ℝ, Plane) I 1 f U) :
    EqOn (fun y ↦ ∫ x in Icc a b, sliceDensity I f 0 (point (x, y)))
      (fun y ↦ Manifold.energy I (fun x ↦ f (point (x, y))) a b) (Icc c d) :=
  fun y hy ↦ integral_sliceDensity_eq_energy hab hU hf
    (fun _ hx ↦ point_mem_of_mem_Icc hrect hx hy)
    (fun x _ ↦ hasDerivAt_euclideanPlaneEquivProdL_symm_fst x y)

omit [IsManifold I 1 M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private theorem eqOn_integral_verticalSliceDensity {f : Plane → M} {U : Set Plane}
    {a b c d : ℝ} (hcd : c ≤ d) (hU : IsOpen U)
    (hrect : euclideanPlaneEquivProd ⁻¹' (Icc a b ×ˢ Icc c d) ⊆ U)
    (hf : ContMDiffOn 𝓘(ℝ, Plane) I 1 f U) :
    EqOn (fun x ↦ ∫ y in Icc c d, sliceDensity I f 1 (point (x, y)))
      (fun x ↦ Manifold.energy I (fun y ↦ f (point (x, y))) c d) (Icc a b) :=
  fun x hx ↦ integral_sliceDensity_eq_energy hcd hU hf
    (fun _ hy ↦ point_mem_of_mem_Icc hrect hx hy)
    (fun y _ ↦ hasDerivAt_euclideanPlaneEquivProdL_symm_snd x y)

/-- The horizontal curve energies of a `C¹` map on an open neighborhood of a rectangle
are integrable over the vertical interval. -/
theorem integrableOn_energy_horizontalSlice_rectangle {f : Plane → M} {U : Set Plane}
    {a b c d : ℝ} (hab : a ≤ b) (hU : IsOpen U)
    (hrect : euclideanPlaneEquivProd ⁻¹' (Icc a b ×ˢ Icc c d) ⊆ U)
    (hf : ContMDiffOn 𝓘(ℝ, Plane) I 1 f U) :
    IntegrableOn (fun y ↦ Manifold.energy I (fun x ↦ f (point (x, y))) a b) (Icc c d) := by
  have hI := integrableOn_sliceDensity_preimage_prod
    (isCompact_Icc.prod isCompact_Icc) hU hrect hf 0
  rw [Measure.volume_eq_prod] at hI
  have hSwap : IntegrableOn (sliceDensity I f 0 ∘ point ∘ Prod.swap) (Icc c d ×ˢ Icc a b) := by
    rw [Measure.volume_eq_prod]
    exact hI.swap
  exact (integrableOn_setIntegral_slice hSwap).congr_fun
    (eqOn_integral_horizontalSliceDensity hab hU hrect hf) measurableSet_Icc

/-- The vertical curve energies of a `C¹` map on an open neighborhood of a rectangle
are integrable over the horizontal interval. -/
theorem integrableOn_energy_verticalSlice_rectangle {f : Plane → M} {U : Set Plane}
    {a b c d : ℝ} (hcd : c ≤ d) (hU : IsOpen U)
    (hrect : euclideanPlaneEquivProd ⁻¹' (Icc a b ×ˢ Icc c d) ⊆ U)
    (hf : ContMDiffOn 𝓘(ℝ, Plane) I 1 f U) :
    IntegrableOn (fun x ↦ Manifold.energy I (fun y ↦ f (point (x, y))) c d) (Icc a b) :=
  (integrableOn_setIntegral_slice
    (integrableOn_sliceDensity_preimage_prod (isCompact_Icc.prod isCompact_Icc) hU hrect hf 1))
      |>.congr_fun (eqOn_integral_verticalSliceDensity hcd hU hrect hf) measurableSet_Icc

/-- The real value of the Dirichlet energy of a first-order smooth map over a rectangle is the
sum of the integrated curve energies along the two families of parallel slices. -/
theorem mapDirichletEnergyOn_rectangle_toReal {f : Plane → M} {U : Set Plane}
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hU : IsOpen U)
    (hrect : euclideanPlaneEquivProd ⁻¹' (Icc a b ×ˢ Icc c d) ⊆ U)
    (hf : ContMDiffOn 𝓘(ℝ, Plane) I 1 f U) :
    (mapDirichletEnergyOn I f (euclideanPlaneEquivProd ⁻¹' (Icc a b ×ˢ Icc c d))).toReal =
      (∫ y in Icc c d, Manifold.energy I (fun x ↦ f (point (x, y))) a b) +
      ∫ x in Icc a b, Manifold.energy I (fun y ↦ f (point (x, y))) c d := by
  let R := Icc a b ×ˢ Icc c d
  let s := euclideanPlaneEquivProd ⁻¹' R
  let D := sliceDensity I f
  -- Compactness gives integrable directional densities before and after the coordinate change.
  have hR : IsCompact R := isCompact_Icc.prod isCompact_Icc
  have hs : IsCompact s := by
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
  have hProd (i : Fin 2) : IntegrableOn (D i ∘ point) R ((volume : Measure ℝ).prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact integrableOn_sliceDensity_preimage_prod hR hU hrect hf i
  have hDensity : IntegrableOn (mapDirichletEnergyDensity I f) s := by
    rw [hD]
    exact (hI 0).add (hI 1)
  rw [mapDirichletEnergyOn_toReal_eq_integral hDensity,
    hD, integral_add (hI 0) (hI 1),
    setIntegral_preimage_euclideanPlaneEquivProd_eq_iterated_swap (hProd 0),
    setIntegral_preimage_euclideanPlaneEquivProd_eq_iterated (hProd 1)]
  exact congrArg₂ (· + ·)
    (setIntegral_congr_fun measurableSet_Icc (eqOn_integral_horizontalSliceDensity hab hU hrect hf))
    (setIntegral_congr_fun measurableSet_Icc (eqOn_integral_verticalSliceDensity hcd hU hrect hf))

omit [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private theorem contMDiffOn_comp_planeCoordinates {f : Plane → M} {U : Set Plane}
    {γ : ℝ → ℝ × ℝ} {s : Set ℝ} (hγ : ContDiff ℝ 1 γ) (hγU : MapsTo (point ∘ γ) s U)
    (hf : ContMDiffOn 𝓘(ℝ, Plane) I 1 f U) :
    ContMDiffOn 𝓘(ℝ, ℝ) I 1 (f ∘ point ∘ γ) s :=
  hf.comp ((point).contDiff.contMDiff.comp hγ.contMDiff).contMDiffOn hγU

private theorem horizontal_energy_lower_bound {f : Plane → M} {U : Set Plane}
    {a b c d L y : ℝ} (hab : a ≤ b) (hL : 0 ≤ L) (hy : y ∈ Icc c d)
    (hrect : euclideanPlaneEquivProd ⁻¹' (Icc a b ×ˢ Icc c d) ⊆ U)
    (hf : ContMDiffOn 𝓘(ℝ, Plane) I 1 f U)
    (hlen : ENNReal.ofReal L ≤ Manifold.pathELength I (fun x ↦ f (point (x, y))) a b) :
    L ^ 2 / (2 * (b - a)) ≤ Manifold.energy I (fun x ↦ f (point (x, y))) a b := by
  let γ := fun x ↦ f (point (x, y))
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc a b) :=
    contMDiffOn_comp_planeCoordinates (contDiff_id.prodMk contDiff_const)
      (fun _ hx ↦ point_mem_of_mem_Icc hrect hx hy) hf
  have hlt := hlen.trans (hγ.pathELength_le_ofReal_sqrt_energy Subset.rfl)
  have hs := (ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).mp hlt
  exact Real.sq_div_le_of_le_sqrt_mul hL (Manifold.energy_nonneg (I := I) γ hab) hs

end Slices

section EMetric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [PseudoEMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private theorem vertical_energy_lower_bound {f : Plane → M} {U : Set Plane}
    [IsRiemannianManifold I M] {a b c d δ x : ℝ} (hcd : c ≤ d) (hδ : 0 ≤ δ) (hx : x ∈ Icc a b)
    (hrect : euclideanPlaneEquivProd ⁻¹' (Icc a b ×ˢ Icc c d) ⊆ U)
    (hf : ContMDiffOn 𝓘(ℝ, Plane) I 1 f U)
    (hsep : ENNReal.ofReal δ ≤ edist (f (point (x, c))) (f (point (x, d)))) :
    δ ^ 2 / (2 * (d - c)) ≤ Manifold.energy I (fun y ↦ f (point (x, y))) c d := by
  let γ := fun y ↦ f (point (x, y))
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc c d) :=
    contMDiffOn_comp_planeCoordinates (contDiff_const.prodMk contDiff_id)
      (fun _ hy ↦ point_mem_of_mem_Icc hrect hx hy) hf
  have hle := hsep.trans
    (IsRiemannianManifold.edist_le_ofReal_sqrt_two_mul_energy hγ hcd Subset.rfl)
  exact Real.sq_div_le_of_le_sqrt_mul hδ (Manifold.energy_nonneg (I := I) γ hcd)
    ((ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).mp hle)

/-- A lower length bound on each core curve and an extended distance bound between matched boundary
points bound the rectangle energy from below in terms of the two side lengths. -/
theorem add_le_mapDirichletEnergyOn_rectangle_toReal {f : Plane → M} {U : Set Plane}
    [IsRiemannianManifold I M] {a b c d L δ : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hL : 0 ≤ L) (hδ : 0 ≤ δ) (hU : IsOpen U)
    (hrect : euclideanPlaneEquivProd ⁻¹' (Icc a b ×ˢ Icc c d) ⊆ U)
    (hf : ContMDiffOn 𝓘(ℝ, Plane) I 1 f U)
    (hlen : ∀ y ∈ Icc c d, ENNReal.ofReal L ≤
      Manifold.pathELength I (fun x ↦ f (point (x, y))) a b)
    (hsep : ∀ x ∈ Icc a b, ENNReal.ofReal δ ≤ edist (f (point (x, c))) (f (point (x, d)))) :
    (d - c) * L ^ 2 / (2 * (b - a)) + (b - a) * δ ^ 2 / (2 * (d - c)) ≤
      (mapDirichletEnergyOn I f (euclideanPlaneEquivProd ⁻¹' (Icc a b ×ˢ Icc c d))).toReal := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  rcases hcd.eq_or_lt with rfl | hcd
  · simp
  have hH := integrableOn_energy_horizontalSlice_rectangle hab.le hU hrect hf
  have hV := integrableOn_energy_verticalSlice_rectangle hcd.le hU hrect hf
  have hH' := setIntegral_mono_on (integrableOn_const isCompact_Icc.measure_ne_top) hH
    measurableSet_Icc fun y hy ↦ horizontal_energy_lower_bound hab.le hL hy hrect hf (hlen y hy)
  have hV' := setIntegral_mono_on (integrableOn_const isCompact_Icc.measure_ne_top) hV
    measurableSet_Icc fun x hx ↦ vertical_energy_lower_bound hcd.le hδ hx hrect hf (hsep x hx)
  rw [mapDirichletEnergyOn_rectangle_toReal hab.le hcd.le hU hrect hf]
  simp only [setIntegral_const, MeasureTheory.measureReal_def, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hcd.le),
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le), smul_eq_mul] at hH' hV'
  simpa only [mul_div_assoc] using add_le_add hH' hV'

/-- With Dirichlet energy at most `B`, a positive core-length lower bound `L` and a nonnegative
boundary separation lower bound `δ` confine the cylinder height `d - c` to the interval
`[(b - a) * δ ^ 2 / (2 * B), 2 * (b - a) * B / L ^ 2]`. -/
theorem mem_Icc_of_mapDirichletEnergyOn_rectangle_toReal_le
    {f : Plane → M} {U : Set Plane}
    [IsRiemannianManifold I M] {a b c d L δ B : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hL : 0 < L) (hδ : 0 ≤ δ) (hU : IsOpen U)
    (hrect : euclideanPlaneEquivProd ⁻¹' (Icc a b ×ˢ Icc c d) ⊆ U)
    (hf : ContMDiffOn 𝓘(ℝ, Plane) I 1 f U)
    (hlen : ∀ y ∈ Icc c d, ENNReal.ofReal L ≤
      Manifold.pathELength I (fun x ↦ f (point (x, y))) a b)
    (hsep : ∀ x ∈ Icc a b, ENNReal.ofReal δ ≤ edist (f (point (x, c))) (f (point (x, d))))
    (hE : (mapDirichletEnergyOn I f
      (euclideanPlaneEquivProd ⁻¹' (Icc a b ×ˢ Icc c d))).toReal ≤ B) :
    d - c ∈ Icc ((b - a) * δ ^ 2 / (2 * B)) (2 * (b - a) * B / L ^ 2) := by
  have hab' : a < b := by
    rcases hab.eq_or_lt with rfl | hpos
    · have hL₀ : L ≤ 0 := by simpa using hlen c ⟨le_rfl, hcd⟩
      exact (not_le_of_gt hL hL₀).elim
    · exact hpos
  rcases hcd.eq_or_lt with rfl | hcd
  · have hδ₀ : δ = 0 := le_antisymm (by simpa using hsep a ⟨le_rfl, hab⟩) hδ
    have hB₀ : 0 ≤ B := ENNReal.toReal_nonneg.trans hE
    simp only [sub_self, mem_Icc]
    exact ⟨by simp [hδ₀],
      div_nonneg (mul_nonneg (mul_nonneg two_pos.le (sub_nonneg.mpr hab)) hB₀) (sq_nonneg L)⟩
  have hwidth := sub_pos.mpr hab'
  have hheight := sub_pos.mpr hcd
  have h := add_le_mapDirichletEnergyOn_rectangle_toReal
    hab hcd.le hL.le hδ hU hrect hf hlen hsep
  have htotal := h.trans hE
  have hrad : (b - a) * δ ^ 2 / (2 * (d - c)) ≤ B :=
    (le_add_of_nonneg_left (by positivity)).trans htotal
  have hang : (d - c) * L ^ 2 / (2 * (b - a)) ≤ B :=
    (le_add_of_nonneg_right (by positivity)).trans htotal
  have hB : 0 < B :=
    (div_pos (mul_pos hheight (sq_pos_of_pos hL)) (mul_pos two_pos hwidth)).trans_le hang
  constructor
  · apply (div_le_iff₀ (mul_pos two_pos hB)).mpr
    linarith [(div_le_iff₀ (mul_pos two_pos hheight)).mp hrad]
  · apply (le_div_iff₀ (sq_pos_of_pos hL)).mpr
    linarith [(div_le_iff₀ (mul_pos two_pos hwidth)).mp hang]

end EMetric

end TauCeti
