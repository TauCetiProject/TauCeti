/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.AsymptoticMap.Basic
public import TauCeti.Geometry.Symplectic.Floer.Plane.ConleyZehnder.FiniteEnergy
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Sobolev.Conformal.Frame
import TauCeti.Analysis.Sobolev.Conformal.W1p
import TauCeti.Geometry.Symplectic.AlmostComplex.Topology
import TauCeti.Geometry.Symplectic.Cayley.Smooth
import TauCeti.Geometry.Symplectic.Complex.ImInner.Basic
import TauCeti.Geometry.Symplectic.Floer.Plane.End.Data
import TauCeti.Geometry.Symplectic.Floer.Plane.End.Lift
import TauCeti.Geometry.Symplectic.Floer.Plane.Truncation

/-!
# Fredholm operators along the maps of the plane with a fixed asymptotic loop

Let `K` and `J` be a perturbation and almost complex structures on a symplectic vector space
`(V, ω)`, over the plane, which far out on the end are `H(t) dt` and `J_e(t, x)` in the end lift of
the positive PSS plane. Let `u` be a map of the plane asymptotic to a loop `y`, not necessarily a
solution of the Floer equation. This file studies the linearized Floer operator
`D_u : W^{1,2}(ℂ) → L²(ℂ)` as a function of `u`.

* `D_u` depends continuously on `u` in the operator norm. On maps whose values and derivatives, in
  the cylindrical metric, are bounded by `R`, the coefficients of `D_u` are a Lipschitz function of
  the values and derivatives of `u`, uniformly over the plane.
* Let `J` be tamed by `ω`, and let `u` and `w` be asymptotic to the same loop. If `D_w` is Fredholm,
  so is `D_u`, with the same index. Neither nondegeneracy of `y` nor a rate of convergence is
  needed, and `y` need not be an orbit. To prove it, write `A_u` for the structures `J(z, u z)` and
  put `Φ = 1 - A_u A_w`. This is invertible, since `A_u` and `A_w` are tamed by the same form, and
  `A_u Φ = A_u + A_w = Φ A_w`. So `D_u Φ` and `Φ D_w` have the same principal part. At infinity `Φ`
  tends to `2` and its derivative to zero, so their zeroth-order parts approach each other, and
  `D_u Φ - Φ D_w` is compact by Rellich's theorem.
* If `y` is a nondegenerate one-periodic orbit of `H`, then `D_u` is Fredholm of index
  `dim_ℂ F + CZ(y)`, for every `u` asymptotic to `y`. By the previous point, it is enough to know
  this for one map, and for a map which is equal to `y` far out on the end it is the index theorem
  for planes of finite energy.

## Main results

* `TauCeti.Floer.PlaneAsymptoticMap.continuous_floerConformalSobolevOperator`: `D_u` depends
  continuously on `u`.
* `TauCeti.Floer.PlaneAsymptoticMap.isFredholm_and_index_eq_of_isFredholm`: the Fredholm property
  and the index of `D_u` only depend on the asymptotic loop.
* `TauCeti.Floer.PlaneAsymptoticMap.isFredholm_floerConformalSobolevOperator_and_index_eq`: `D_u`
  is Fredholm of index `dim_ℂ F + CZ(y)` when `y` is a nondegenerate orbit.

## References

* A. Floer and H. Hofer, *Coherent orientations for periodic orbit problems in symplectic
  geometry*, Math. Z. 212 (1993), 13–38, on families of Fredholm operators over the maps with fixed
  asymptotics.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the Fredholm theory for surfaces with cylindrical ends.
* D. McDuff and D. Salamon, *Introduction to symplectic topology*, 3rd ed., Oxford University Press
  (2017), Section 2.5, on tame linear complex structures.

## Provenance

The continuity of `D_u` in `u`, through the closeness of the coefficient fields of nearby maps, is
adapted from the formalization for the pair of pants in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.AsymptoticMap.Fredholm`.
-/

public section

noncomputable section

open Filter Function Set Topology MeasureTheory
open TauCeti.Complex (realChart contDiff_realChart)
open TauCeti.Floer TauCeti.Floer.PSSPlane TauCeti.ConformalSobolev
open scoped ENNReal NNReal Manifold

namespace TauCeti.Floer.PlaneAsymptoticMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : ℝ → V → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V} {y : ℝ → V}

/-! ### The coefficients of the linearized operator -/

section Coefficients

omit [FiniteDimensional ℝ V] in
/-- The slices in the second variable of a `C²` map of two variables are differentiable. -/
private theorem hasFDerivAt_slice {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → V → F} (hf : ContDiff ℝ 2 (uncurry f))
    (z : E) (x : V) : HasFDerivAt (f z) (fderiv ℝ (f z) x) x :=
  ((hf.comp (contDiff_const.prodMk contDiff_id)).differentiable two_ne_zero x).hasFDerivAt

variable (ω K J) in
/-- The coefficient field on conformal jets of the linearized Floer operator along `u`. -/
private abbrev coeff (u : ℝ × ℝ → V) : ℝ × ℝ → V × V × V →L[ℝ] V :=
  ω.floerConformalJetCoeff cylindricalWeight
    (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap)
    (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
    (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u

variable
  (hKH : ∀ w x, w ≠ 0 → T₀ ≤ (positive.endCoord w).re →
    K w x = H (positive.endCoord w).im x • positive.endAngularForm w)
  (hH : Periodic H 1)
  (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
  (hKs : ContDiff ℝ 3 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1))
  (hKt : ContDiff ℝ 3 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I))
  (hJ : ContDiff ℝ 2 (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))

include hKH hH hJeq hKs hKt hJ

/-- **The coefficients of the linearized operator over a compact set.** For maps with values in a
compact set `B`, the coefficient field of the linearized Floer operator on conformal jets is
`(A(z, v), dA(z, v) (ρ^(-1/2) ∂t v) + dG(z, v))`, for a `C²` field `A` of endomorphisms and a `C²`
zeroth-order term `G`. The field `A` and the derivatives `dA`, `dG` in the target point are bounded,
and `dA`, `dG` are Lipschitz in the target point, uniformly over the plane. -/
private theorem exists_coeff_eq {B : Set V} (hB : IsCompact B) :
    ∃ (A : ℝ × ℝ → V → V →L[ℝ] V) (G : ℝ × ℝ → V → V) (C : ℝ≥0),
      ContDiff ℝ 2 (uncurry A) ∧ ContDiff ℝ 2 (uncurry G) ∧ (∀ z x, ‖A z x‖ ≤ C) ∧
      (∀ z x, ‖fderiv ℝ (A z) x‖ ≤ C) ∧ (∀ z, LipschitzWith C (fderiv ℝ (A z))) ∧
      (∀ z x, ‖fderiv ℝ (G z) x‖ ≤ C) ∧ (∀ z, LipschitzWith C (fderiv ℝ (G z))) ∧
      ∀ v : ℝ × ℝ → V, ∀ z, v z ∈ B → coeff ω K J v z =
        firstOrderJetCoeff (A z (v z)) ((fderiv ℝ (A z) (v z)).flip
          ((√(cylindricalWeight z))⁻¹ • fderiv ℝ v z (0, 1)) + fderiv ℝ (G z) (v z)) := by
  obtain ⟨A, Ks, Kt, hA, hKs', hKt', hev, C, h₀, h₁, h₂, h₃, h₄⟩ :=
    ω.exists_planeData_eventually_nhdsSet_eq_and_bounds
      (J := fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap)
      (Je := fun t x ↦ (Je t x).toLinearMap.toContinuousLinearMap) hKH hH
      (fun ζ hζ ↦ by simp only [hJeq ζ hζ]) hKs hKt hJ hB
  have hG := ω.contDiff_uncurry_floerConformalZerothOrder contDiff_cylindricalWeight
    (fun z ↦ isWeight_cylindricalWeight.pos z (mem_univ z)) hA hKs' hKt'
  refine ⟨A, _, C, hA, hG, h₀, h₁, h₂, h₃, h₄, fun v z hv ↦ ?_⟩
  have hev' := eventually_nhdsSet_iff_forall.1 hev (v z) hv
  have hX : DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) (v z) :=
    (ω.contDiff_hamiltonianVectorField (n := 1) ((hKt'.comp
      (contDiff_const.prodMk contDiff_id)).of_le (by norm_num))).differentiable one_ne_zero _
  rw [← ω.floerConformalJetCoeff_eq_firstOrderJetCoeff
    (hasFDerivAt_slice hA z _)
    (hasFDerivAt_slice hG z _) hX, coeff,
    SymplecticForm.floerConformalJetCoeff_def, SymplecticForm.floerConformalJetCoeff_def,
    ω.floerLinearizationCoeff_congr_data_of_eventuallyEq v
      (hev'.mono fun x hx ↦ ((hx z).1).symm) (hev'.mono fun x hx ↦ ((hx z).2.1).symm)
      (hev'.mono fun x hx ↦ ((hx z).2.2).symm), (hev'.self_of_nhds z).1]

/-- On the maps whose values and derivatives in the cylindrical metric are bounded by `R` at a point
`z`, the coefficients of the linearized operator at `z` are bounded, and they are a Lipschitz
function of the value and the derivative, with constants which do not depend on `z`. -/
private theorem exists_forall_norm_coeff_le_and_sub_le (R : ℝ) : ∃ C, ∀ (u v : ℝ × ℝ → V) z,
    ‖(u z, (√(cylindricalWeight z))⁻¹ • fderiv ℝ u z)‖ ≤ R →
    ‖(v z, (√(cylindricalWeight z))⁻¹ • fderiv ℝ v z)‖ ≤ R →
    ‖coeff ω K J u z‖ ≤ C ∧ ‖coeff ω K J u z - coeff ω K J v z‖ ≤
      C * ‖(u z, (√(cylindricalWeight z))⁻¹ • fderiv ℝ u z) -
        (v z, (√(cylindricalWeight z))⁻¹ • fderiv ℝ v z)‖ := by
  obtain ⟨A, G, C, hA, -, hC, hA₁, hA₂, hG₁, hG₂, hM⟩ := exists_coeff_eq (ω := ω) hKH hH hJeq hKs
    hKt hJ (isCompact_closedBall (0 : V) R)
  refine ⟨max (1 + C + (C * R + C)) ((C + 1) * (2 + C + R)), fun u v z hu hv ↦ ?_⟩
  have ht {w : ℝ × ℝ → V} (hw : ‖(w z, (√(cylindricalWeight z))⁻¹ • fderiv ℝ w z)‖ ≤ R) :
      ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ R :=
    (((√(cylindricalWeight z))⁻¹ • fderiv ℝ w z).unit_le_opNorm (0, 1) (by simp)).trans
      ((norm_snd_le _).trans hw)
  rw [hM u z (by simpa using (norm_fst_le _).trans hu),
    hM v z (by simpa using (norm_fst_le _).trans hv)]
  refine ⟨le_trans ?_ (le_max_left _ _), le_trans ?_
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩
  · refine (norm_firstOrderJetCoeff_le _ _).trans (add_le_add (by gcongr; exact hC z _)
      ((norm_add_le _ _).trans (add_le_add ?_ (hG₁ z _))))
    refine ((fderiv ℝ (A z) (u z)).flip.le_opNorm _).trans ?_
    rw [ContinuousLinearMap.opNorm_flip]
    exact mul_le_mul (hA₁ z _) (ht hu) (norm_nonneg _) C.coe_nonneg
  · set d := ‖(u z, (√(cylindricalWeight z))⁻¹ • fderiv ℝ u z) -
      (v z, (√(cylindricalWeight z))⁻¹ • fderiv ℝ v z)‖
    have hd : 0 ≤ d := norm_nonneg _
    have h₀ : ‖u z - v z‖ ≤ d := norm_fst_le ((u z, (√(cylindricalWeight z))⁻¹ • fderiv ℝ u z) -
      (v z, (√(cylindricalWeight z))⁻¹ • fderiv ℝ v z))
    have hdt : ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z (0, 1) -
        (√(cylindricalWeight z))⁻¹ • fderiv ℝ v z (0, 1)‖ ≤ d :=
      (((√(cylindricalWeight z))⁻¹ • fderiv ℝ u z -
        (√(cylindricalWeight z))⁻¹ • fderiv ℝ v z).unit_le_opNorm (0, 1) (by simp)).trans
          (norm_snd_le ((u z, (√(cylindricalWeight z))⁻¹ • fderiv ℝ u z) -
            (v z, (√(cylindricalWeight z))⁻¹ • fderiv ℝ v z)))
    have hCd {a : ℝ} (h : a ≤ C * ‖u z - v z‖) : a ≤ (C + 1) * d := by
      nlinarith [mul_le_mul_of_nonneg_left h₀ C.coe_nonneg]
    have hdiff : Differentiable ℝ (A z) := fun x ↦
      (hasFDerivAt_slice hA z x).differentiableAt
    refine (norm_firstOrderJetCoeff_flip_add_sub_le (η := (C + 1) * d) (L := C) (C := R)
      (hCd (convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun x _ ↦ hdiff x)
        (fun x _ ↦ hA₁ z x) (mem_univ _) (mem_univ _)))
      (hCd ((hA₂ z).norm_sub_le _ _)) (hCd ((hG₂ z).norm_sub_le _ _)) (hA₁ z _)
      (hdt.trans (by nlinarith [C.coe_nonneg])) (ht hv)).trans_eq (by ring)

/-- The coefficients of the linearized Floer operator along an asymptotic map are essentially
bounded. -/
theorem memLp_floerConformalJetCoeff (u : PlaneAsymptoticMap y) :
    MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u) ∞
      (volume.restrict univ) := by
  obtain ⟨R, hR⟩ := u.exists_forall_norm_le
  obtain ⟨A, G, C, hA, hG, hC, hA₁, -, hG₁, -, hM⟩ := exists_coeff_eq (ω := ω) hKH hH hJeq hKs hKt
    hJ (isCompact_closedBall (0 : V) R)
  have hdA : Continuous (uncurry fun z x ↦ fderiv ℝ (A z) x) :=
    continuous_fderiv_slice_right (hA.of_le one_le_two)
  have hdG : Continuous (uncurry fun z x ↦ fderiv ℝ (G z) x) :=
    continuous_fderiv_slice_right (hG.of_le one_le_two)
  refine (memLp_congr_ae (.of_forall fun z ↦ hM u z ?_)).2
    (memLp_top_firstOrderJetCoeff_flip_add (.of_forall mem_univ) hA.continuous.continuousOn
      hdA.continuousOn hdG.continuousOn u.contDiff.continuous.aestronglyMeasurable
      (aestronglyMeasurable_inv_sqrt_smul_fderiv
        continuous_cylindricalWeight.measurable.aemeasurable u (0, 1))
      (.of_forall fun z ↦ hC z _) (.of_forall fun z ↦ hA₁ z _) (.of_forall fun z ↦ hG₁ z _)
      (B := R) (.of_forall fun z ↦ ?_))
  · simpa using (norm_fst_le _).trans (hR z)
  · exact (((√(cylindricalWeight z))⁻¹ • fderiv ℝ u z).unit_le_opNorm (0, 1) (by simp)).trans
      ((norm_snd_le _).trans (hR z))

/-- **The linearized Floer operator of the plane depends continuously on the map.** For the topology
of uniform convergence of the maps and of their derivatives in the cylindrical metric, `u ↦ D_u` is
continuous in the operator norm on `W^{1,2} → L²`, on the maps with a fixed asymptotic loop. -/
theorem continuous_floerConformalSobolevOperator :
    Continuous fun u : PlaneAsymptoticMap y ↦
      ω.floerConformalSobolevOperator univ cylindricalWeight
        (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u := by
  have hM := memLp_floerConformalJetCoeff (ω := ω) (y := y) hKH hH hJeq hKs hKt hJ
  simp only [SymplecticForm.floerConformalSobolevOperator_def]
  refine Continuous.clm_comp (continuous_iff_continuousAt.2 fun u ↦
    Metric.tendsto_nhds.2 fun ε hε ↦ ?_) continuous_const
  obtain ⟨R, hR⟩ := u.exists_forall_norm_le
  obtain ⟨C, hC⟩ := exists_forall_norm_coeff_le_and_sub_le (ω := ω) hKH hH hJeq hKs hKt hJ (R + 1)
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans
    (hC u u 0 ((hR 0).trans (by linarith)) ((hR 0).trans (by linarith))).1
  filter_upwards [Metric.tendstoUniformly_iff.1 (tendsto_nhds_iff.1 tendsto_id)
    (min 1 (ε / (2 * (C + 1)))) (by positivity)] with v hv
  rw [dist_eq_norm]
  refine (norm_jetOperator_sub_le_of_ae_norm_sub_le
    ((hM v).aestronglyMeasurable.sub (hM u).aestronglyMeasurable) (half_pos hε).le
    (.of_forall fun z ↦ ?_)).trans_lt (half_lt_self hε)
  have hd := hv z
  rw [dist_eq_norm', id, lt_min_iff] at hd
  refine (hC v u z ?_ ((hR z).trans (by linarith))).2.trans ?_
  · exact (norm_le_norm_add_norm_sub' _ _).trans (add_le_add (hR z) hd.1.le)
  · refine (mul_le_mul (le_add_of_nonneg_right zero_le_one) hd.2.le (norm_nonneg _)
      (by positivity)).trans_eq ?_
    field_simp

/-- At infinity, the coefficients of the linearized operators along two maps with the same
asymptotic loop approach each other. -/
private theorem tendsto_coeff_sub_cocompact (u w : PlaneAsymptoticMap y) :
    Tendsto (fun z ↦ coeff ω K J u z - coeff ω K J w z) (cocompact (ℝ × ℝ)) (𝓝 0) := by
  obtain ⟨R, hR⟩ := u.exists_forall_norm_le
  obtain ⟨R', hR'⟩ := w.exists_forall_norm_le
  obtain ⟨C, hC⟩ := exists_forall_norm_coeff_le_and_sub_le (ω := ω) hKH hH hJeq hKs hKt hJ
    (max R R')
  exact squeeze_zero_norm (fun z ↦ (hC u w z ((hR z).trans (le_max_left _ _))
    ((hR' z).trans (le_max_right _ _))).2)
    (by simpa using (u.tendsto_sub_cocompact w).norm.const_mul C)

end Coefficients

/-! ### The frame between two maps -/

section Frame

omit [FiniteDimensional ℝ V] in
/-- **Composites with two asymptotic maps converge in `C¹` along the end.** For a `C¹` function `g`
of an angle and two points, and two maps `u` and `w` asymptotic to `y`, the function
`g(t, u(φ(s, t)), w(φ(s, t)))` converges to `g(t, y(t), y(t))` as `s → ∞` and `t → t₀`, and so does
its derivative. -/
private theorem tendsto_comp_end {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ × V × V → E} (hg : ContDiff ℝ 1 g) (u w : PlaneAsymptoticMap y) (t₀ : ℝ) :
    Tendsto (fun ζ : ℝ × ℝ ↦ g (ζ.2, (u ∘ realChart positive.cylindricalEndLift) ζ,
        (w ∘ realChart positive.cylindricalEndLift) ζ)) (atTop ×ˢ 𝓝 t₀) (𝓝 (g (t₀, y t₀, y t₀))) ∧
      Tendsto (fderiv ℝ fun ζ : ℝ × ℝ ↦ g (ζ.2, (u ∘ realChart positive.cylindricalEndLift) ζ,
        (w ∘ realChart positive.cylindricalEndLift) ζ)) (atTop ×ˢ 𝓝 t₀)
          (𝓝 (fderiv ℝ (fun ζ : ℝ × ℝ ↦ g (ζ.2, y ζ.2, y ζ.2)) (0, t₀))) := by
  have hmt : Tendsto (fun ζ : ℝ × ℝ ↦ (ζ.2, (u ∘ realChart positive.cylindricalEndLift) ζ,
      (w ∘ realChart positive.cylindricalEndLift) ζ)) (atTop ×ˢ 𝓝 t₀) (𝓝 (t₀, y t₀, y t₀)) :=
    tendsto_snd.prodMk_nhds
      ((u.tendsto_comp_realChart t₀).prodMk_nhds (w.tendsto_comp_realChart t₀))
  have hd (ζ : ℝ × ℝ) := ((hg.differentiable one_ne_zero _).hasFDerivAt.comp ζ
    (hasFDerivAt_snd.prodMk
      ((u.contDiff_comp_realChart.differentiable one_ne_zero ζ).hasFDerivAt.prodMk
        (w.contDiff_comp_realChart.differentiable one_ne_zero ζ).hasFDerivAt))).fderiv
  have hy := (u.hasDerivAt_end t₀).hasFDerivAt_comp_snd (z := ((0 : ℝ), t₀))
  have hlim := ((hg.differentiable one_ne_zero (t₀, y t₀, y t₀)).hasFDerivAt.comp ((0 : ℝ), t₀)
    (hasFDerivAt_snd.prodMk (hy.prodMk hy))).fderiv
  have hc : Continuous fun q : (ℝ × V × V →L[ℝ] E) × (ℝ × ℝ →L[ℝ] V) × (ℝ × ℝ →L[ℝ] V) ↦
      q.1.comp ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (q.2.1.prod q.2.2)) :=
    continuous_fst.clm_comp ((ContinuousLinearMap.prodL ℝ).continuous.comp
      (continuous_const.prodMk ((ContinuousLinearMap.prodL ℝ).continuous.comp continuous_snd)))
  refine ⟨(hg.continuous.tendsto _).comp hmt, ?_⟩
  simp only [comp_def] at hlim hd
  rw [hlim]
  exact ((hc.tendsto _).comp ((((hg.continuous_fderiv one_ne_zero).tendsto _).comp hmt).prodMk_nhds
    ((u.tendsto_fderiv_comp_realChart t₀).prodMk_nhds
      (w.tendsto_fderiv_comp_realChart t₀)))).congr fun ζ ↦ (hd ζ).symm

variable (J) in
/-- The family `Φ = 1 - A_u A_w` of endomorphisms, for the structures `A_u = J(z, u z)` and
`A_w = J(z, w z)` along two maps `u` and `w`. It satisfies `A_u Φ = Φ A_w`. -/
private def frame (u w : ℝ × ℝ → V) (z : ℝ × ℝ) : V →L[ℝ] V :=
  1 - (J z (u z)).toLinearMap.toContinuousLinearMap * (J z (w z)).toLinearMap.toContinuousLinearMap

variable (hJ : ContDiff ℝ 1 (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))

include hJ in
private theorem contDiff_frame (u w : PlaneAsymptoticMap y) : ContDiff ℝ 1 (frame J u w) :=
  contDiff_const.sub ((hJ.comp (contDiff_id.prodMk u.contDiff)).clm_comp
    (hJ.comp (contDiff_id.prodMk w.contDiff)))

/-- The frame between two maps is invertible when the structures are tamed by the same form. -/
private theorem isInvertible_frame (hJt : ∀ z x, ω.Tames (J z x)) (u w : ℝ × ℝ → V) (z : ℝ × ℝ) :
    (frame J u w z).IsInvertible := by
  obtain ⟨e, he⟩ := (hJt z (u z)).isUnit_one_sub_mul_of_toLinearMap (hJt z (w z))
    (LinearMap.coe_toContinuousLinearMap _) (LinearMap.coe_toContinuousLinearMap _)
  exact ⟨ContinuousLinearEquiv.unitsEquiv ℝ V e, he⟩

/-- The frame intertwines the two structures: `A_u Φ = Φ A_w`, as both sides are `A_u + A_w`. -/
private theorem apply_frame (u w : ℝ × ℝ → V) (z : ℝ × ℝ) (a : V) :
    J z (u z) (frame J u w z a) = frame J u w z (J z (w z) a) := by
  simp [frame, add_comm]

variable
  (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)

include hJ hJeq

/-- **At infinity the frame between two maps with the same asymptotic loop is `2`**, to first order
in the cylindrical metric. In the end lift it converges in `C¹` to `1 - J_e(t, y(t))²`. -/
private theorem tendsto_frame (u w : PlaneAsymptoticMap y) :
    Tendsto (frame J u w) (cocompact (ℝ × ℝ)) (𝓝 2) ∧
      Tendsto (fun z ↦ (√(cylindricalWeight z))⁻¹ * ‖fderiv ℝ (frame J u w) z‖)
        (cocompact (ℝ × ℝ)) (𝓝 0) := by
  have hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap :=
    contDiff_uncurry_endStructure_of_eq (fun ζ hζ ↦ hJeq ζ hζ.le) hJ
  -- On the end, `Φ ∘ φ` is `g(t, u ∘ φ, w ∘ φ)` for the following `g`, with `g(t, x, x) = 2`.
  let g : ℝ × V × V → V →L[ℝ] V := fun p ↦ 1 - (Je p.1 p.2.1).toLinearMap.toContinuousLinearMap *
    (Je p.1 p.2.2).toLinearMap.toContinuousLinearMap
  have hg : ContDiff ℝ 1 g := contDiff_const.sub
    ((hJe.comp (contDiff_fst.prodMk contDiff_snd.fst)).clm_comp
      (hJe.comp (contDiff_fst.prodMk contDiff_snd.snd)))
  have hgy (t : ℝ) : g (t, y t, y t) = 2 := by
    simp only [g, AlmostComplexStructure.toContinuousLinearMap_mul_self, sub_neg_eq_add,
      one_add_one_eq_two]
  have hend {ζ : ℝ × ℝ} (hζ : T₀ ≤ ζ.1) :
      (frame J u w ∘ realChart positive.cylindricalEndLift) ζ =
        g (ζ.2, (u ∘ realChart positive.cylindricalEndLift) ζ,
          (w ∘ realChart positive.cylindricalEndLift) ζ) := by
    simp only [comp_apply, frame, hJeq ζ hζ, g]
  refine ⟨tendsto_cocompact_of_forall_tendsto_comp_realChart fun t _ ↦ ?_,
    tendsto_inv_sqrt_mul_norm_fderiv_cocompact
      ((contDiff_frame hJ u w).differentiable one_ne_zero) fun t _ ↦ ?_⟩
  · rw [← hgy t]
    refine (tendsto_comp_end hg u w t).1.congr' ?_
    filter_upwards [tendsto_fst.eventually (eventually_ge_atTop T₀)] with ζ hζ
    exact (hend hζ).symm
  · have h := (tendsto_comp_end hg u w t).2
    simp only [hgy, fderiv_fun_const] at h
    refine h.congr' ?_
    filter_upwards [tendsto_fst.eventually (eventually_gt_atTop T₀)] with ζ hζ
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hζ] with ζ' hζ'
    exact (hend (le_of_lt hζ')).symm

end Frame

/-! ### The Fredholm property and the index -/

/-- A continuous map of the plane with a limit at infinity is bounded. -/
private theorem exists_forall_norm_le_of_tendsto_cocompact {E : Type*} [NormedAddCommGroup E]
    {f : ℝ × ℝ → E} (hf : Continuous f) {c : E} (hc : Tendsto f (cocompact (ℝ × ℝ)) (𝓝 c)) :
    ∃ C, ∀ z, ‖f z‖ ≤ C := by
  obtain ⟨S, hS, hSf⟩ := mem_cocompact.1
    (hc.norm.eventually (Iic_mem_nhds (lt_add_one ‖c‖)))
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max C (‖c‖ + 1), fun z ↦ ?_⟩
  by_cases hz : z ∈ S
  · exact (hC z hz).trans (le_max_left _ _)
  · exact (hSf hz).trans (le_max_right _ _)

omit [FiniteDimensional ℝ V] in
/-- If two coefficient fields `M` and `M'` approach each other at infinity, `M'` is bounded, and `Φ`
tends to `2` with derivative tending to zero in the metric, then `M ∘ Φ - Φ ∘ M'` tends to zero at
infinity. -/
private theorem tendsto_comp_frameJetCoeff_sub {M M' : ℝ × ℝ → V × V × V →L[ℝ] V}
    {Φ : ℝ × ℝ → V →L[ℝ] V} {C : ℝ} (hM' : ∀ z, ‖M' z‖ ≤ C)
    (hM : Tendsto (fun z ↦ M z - M' z) (cocompact (ℝ × ℝ)) (𝓝 0))
    (hΦ : Tendsto Φ (cocompact (ℝ × ℝ)) (𝓝 2))
    (hdΦ : Tendsto (fun z ↦ (√(cylindricalWeight z))⁻¹ * ‖fderiv ℝ Φ z‖) (cocompact (ℝ × ℝ))
      (𝓝 0)) :
    Tendsto (fun z ↦ (M z).comp (frameJetCoeff cylindricalWeight Φ z) - (Φ z).comp (M' z))
      (cocompact (ℝ × ℝ)) (𝓝 0) := by
  -- Write `Φ = 2 + Ψ`. The coefficient field of `Ψ` tends to zero.
  set Ψ : ℝ × ℝ → V →L[ℝ] V := fun z ↦ Φ z - 2
  set N := frameJetCoeff cylindricalWeight Ψ
  have hΨ : Tendsto Ψ (cocompact (ℝ × ℝ)) (𝓝 0) := by
    simpa [Ψ] using hΦ.sub_const 2
  have hdΨ (z : ℝ × ℝ) : fderiv ℝ Ψ z = fderiv ℝ Φ z := fderiv_sub_const _
  have hN : Tendsto N (cocompact (ℝ × ℝ)) (𝓝 0) :=
    squeeze_zero_norm (fun z ↦ (norm_frameJetCoeff_le cylindricalWeight Ψ z).trans_eq
      (by rw [hdΨ])) (by simpa using hΨ.norm.add hdΦ)
  have hΦN (z : ℝ × ℝ) : frameJetCoeff cylindricalWeight Φ z =
      N z + (2 : ℝ) • ContinuousLinearMap.id ℝ (V × V × V) := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    simp only [N, frameJetCoeff_apply, hdΨ, Ψ, sub_apply, add_apply,
      smul_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.ofNat_apply]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd] <;> module
  have hsplit (z : ℝ × ℝ) :
      (M z).comp (frameJetCoeff cylindricalWeight Φ z) - (Φ z).comp (M' z) =
        (M z - M' z).comp (N z) + (2 : ℝ) • (M z - M' z) + (M' z).comp (N z) -
          (Ψ z).comp (M' z) := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    rw [hΦN]
    simp only [Ψ, sub_apply, add_apply, ContinuousLinearMap.comp_apply,
      smul_apply, ContinuousLinearMap.id_apply, map_add, map_smul,
      ContinuousLinearMap.ofNat_apply]
    module
  refine squeeze_zero_norm (a := fun z ↦ ‖M z - M' z‖ * ‖N z‖ + 2 * ‖M z - M' z‖ + C * ‖N z‖ +
    ‖Ψ z‖ * C) (fun z ↦ ?_) ?_
  · rw [hsplit]
    refine (norm_sub_le _ _).trans (add_le_add (norm_add₃_le.trans (add_le_add (add_le_add
      (ContinuousLinearMap.opNorm_comp_le _ _) ?_) ?_)) ?_)
    · rw [norm_smul, Real.norm_two]
    · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (hM' z) (norm_nonneg _))
    · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (hM' z) (norm_nonneg _))
  · simpa using (((hM.norm.mul hN.norm).add (hM.norm.const_mul 2)).add (hN.norm.const_mul C)).add
      (hΨ.norm.mul_const C)

/-- **The Fredholm property and the index of the linearized Floer operator only depend on the
asymptotic loop.** Let `K` be equal to `H(t) dt` beyond the height `T₀` of the end, for a
`1`-periodic Hamiltonian `H`, and let `J(z, x)` be tamed by `ω` and equal to `J_e(t, x)` beyond `T₀`
in the end lift. If `u` and `w` are maps of the plane asymptotic to the same loop, and the
linearized operator `D_w : W^{1,2}(ℂ) → L²(ℂ)` is Fredholm, then so is `D_u`, with the same index.
The loop need not be an orbit of `H`. -/
theorem isFredholm_and_index_eq_of_isFredholm
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ (positive.endCoord w).re →
      K w x = H (positive.endCoord w).im x • positive.endAngularForm w)
    (hH : Periodic H 1)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    (hKs : ContDiff ℝ 3 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1))
    (hKt : ContDiff ℝ 3 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I))
    (hJ : ContDiff ℝ 2 (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJt : ∀ z x, ω.Tames (J z x)) (u w : PlaneAsymptoticMap y)
    (hw : (ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) w).IsFredholm) :
    (ω.floerConformalSobolevOperator univ cylindricalWeight
        (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u).IsFredholm ∧
      (ω.floerConformalSobolevOperator univ cylindricalWeight
        (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u).index =
      (ω.floerConformalSobolevOperator univ cylindricalWeight
        (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) w).index := by
  have hJ₁ := hJ.of_le one_le_two
  have hΦ := contDiff_frame hJ₁ u w
  have hΦi := isInvertible_frame hJt u w
  obtain ⟨hlim, hdlim⟩ := tendsto_frame hJ₁ hJeq u w
  -- The frame, its derivative in the cylindrical metric and its inverse are bounded.
  have hρ (z : ℝ × ℝ) : 0 < √(cylindricalWeight z) :=
    Real.sqrt_pos.2 (isWeight_cylindricalWeight.pos z (mem_univ z))
  obtain ⟨B, hB⟩ := exists_forall_norm_le_of_tendsto_cocompact hΦ.continuous hlim
  obtain ⟨B', hB'⟩ := exists_forall_norm_le_of_tendsto_cocompact
    ((continuous_cylindricalWeight.sqrt.inv₀ fun z ↦ (hρ z).ne').mul
      (hΦ.continuous_fderiv one_ne_zero).norm) hdlim
  have hinv {L : V →L[ℝ] V} (hL : L.IsInvertible) : ContinuousAt ContinuousLinearMap.inverse L :=
    (hL.contDiffAt_map_inverse (n := 0)).continuousAt
  have h2 : (2 : V →L[ℝ] V).IsInvertible :=
    ⟨ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : ℝ) two_ne_zero), by ext; simp [two_smul]⟩
  obtain ⟨D, hD⟩ := exists_forall_norm_le_of_tendsto_cocompact
    (f := fun z ↦ (frame J u w z).inverse)
    (continuous_iff_continuousAt.2 fun z ↦ (hinv (hΦi z)).comp hΦ.continuous.continuousAt)
    ((hinv h2).tendsto.comp hlim)
  obtain ⟨R, hR⟩ := w.exists_forall_norm_le
  obtain ⟨C, hC⟩ := exists_forall_norm_coeff_le_and_sub_le (ω := ω) hKH hH hJeq hKs hKt hJ R
  have hzero := tendsto_comp_frameJetCoeff_sub (fun z ↦ (hC w w z (hR z) (hR z)).1)
    (tendsto_coeff_sub_cocompact (ω := ω) hKH hH hJeq hKs hKt hJ u w) hlim hdlim
  simp only [SymplecticForm.floerConformalSobolevOperator_def] at hw ⊢
  refine isFredholm_and_index_eq_of_frame isWeight_cylindricalWeight hΦ.contDiffOn
    (fun z _ ↦ hΦi z) (fun z _ ↦ hB z) (B' := B') (fun z _ ↦ ?_)
    (fun z _ ↦ hD z) (memLp_floerConformalJetCoeff hKH hH hJeq hKs hKt hJ u)
    (memLp_floerConformalJetCoeff hKH hH hJeq hKs hKt hJ w) (fun z _ a b ↦ ?_) (fun ε hε ↦ ?_) hw
  · have h : (√(cylindricalWeight z))⁻¹ * ‖fderiv ℝ (frame J u w) z‖ ≤ B' :=
      (le_abs_self _).trans (hB' z)
    rwa [inv_mul_le_iff₀ (hρ z), mul_comm] at h
  · simp only [SymplecticForm.floerConformalJetCoeff_apply, map_zero, smul_zero, add_zero, map_add]
    exact congrArg _ (apply_frame u w z b)
  · obtain ⟨S, hS, hSf⟩ := mem_cocompact.1 ((tendsto_zero_iff_norm_tendsto_zero.1 hzero).eventually
      (Iic_mem_nhds hε))
    exact ⟨S, hS, subset_univ S, fun z _ hz ↦ hSf hz⟩

section Index

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {K : ℂ → F → ℂ →L[ℝ] ℝ} {H : ℝ → F → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → F → AlmostComplexStructure F} {Je : ℝ → F → AlmostComplexStructure F}
  {L : ℝ≥0} {y : ℝ → F}

attribute [local instance] InnerProductSpace.complexToReal

open SymplecticForm in
/-- **The linearized Floer operator along a map of the plane asymptotic to a nondegenerate orbit is
Fredholm**, and its index depends only on the orbit. Let `F` be a complex inner product space with
the symplectic form `ω = Im ⟪·, ·⟫`. Let `K` be equal to `H(t) dt` beyond the height `T₀` of the
end, for a `1`-periodic Hamiltonian `H` with globally Lipschitz suspended vector field, and let
`J(z, x)` be compatible with `ω` and equal to `J_e(t, x)` beyond `T₀` in the end lift. Let `y` be a
`1`-periodic orbit of `H` such that the `1`-periodic orbits with values in the image of `y`, among
them `y`, are nondegenerate. Then for every map `u` of the plane asymptotic to `y` the operator
`D_u : W^{1,2}(ℂ) → L²(ℂ)` is Fredholm, of index `dim_ℂ F + CZ(y)`. The map `u` need not solve the
Floer equation, and it may converge to `y` at any rate. -/
theorem isFredholm_floerConformalSobolevOperator_and_index_eq
    (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ (positive.endCoord w).re →
      K w x = H (positive.endCoord w).im x • positive.endAngularForm w)
    (hH : Periodic H 1)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    (hKs : ContDiff ℝ 4 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1))
    (hKt : ContDiff ℝ 4 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I))
    (hJ : ContDiff ℝ 3 (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJc : ∀ z x, ω.Compatible (J z x))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t)
    (hnd : ∀ x : ℝ → F, Periodic x 1 →
      (∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) → (∀ t, x t ∈ range y) →
      IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (x 0))
    (hHs : ContDiff ℝ 2 (uncurry H)) (u : PlaneAsymptoticMap y) :
    (ω.floerConformalSobolevOperator univ cylindricalWeight
        (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u).IsFredholm ∧
      ((ω.floerConformalSobolevOperator univ cylindricalWeight
        (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u).index : ℝ) =
      Module.finrank ℂ F + ω.orbitConleyZehnderIndex hHs u.contDiff_end.continuous := by
  obtain rfl : ω = imInnerSymplecticForm F := toBilinForm_injective <|
    LinearMap.ext₂ fun v w ↦ (hω v w).trans (imInnerSymplecticForm_apply v w).symm
  have hHs₄ : ContDiff ℝ 4 (uncurry H) := contDiff_uncurry_of_forall_eq_smul_endAngularForm
    (p := positive) (T₀ := T₀) (by simpa using hKH) hH hKs hKt
  have hy₃ : ContDiff ℝ 3 y := contDiff_of_hasDerivAt_hamiltonianVectorField _
    (n := 2) (hHs₄.of_le (by norm_num)) hy
  -- Compare `u` with a map `w` which is equal to the orbit far out.
  obtain ⟨w, hw, hwy⟩ := exists_contDiff_forall_realChart_eq (n := 3) (by norm_num) hy₃
    u.periodic_end
  have hwy' (ζ : ℝ × ℝ) (hζ : 2 ≤ positive.endSign * ζ.1) :
      w (realChart positive.cylindricalEndLift ζ) = y ζ.2 := hwy ζ (by simpa using hζ)
  have hpert {z : ℝ × ℝ} (hz : Real.exp (2 * Real.pi * max T₀ 3) <
      ‖Complex.equivRealProdCLM.symm z‖) : K (Complex.equivRealProdCLM.symm z) =
        positive.perturbation H (Complex.equivRealProdCLM.symm z) :=
    eq_perturbation_of_forall_eq_smul_endAngularForm (p := positive) (T₀ := T₀) (by simpa using hKH)
      ((max_le_max le_rfl (by norm_num)).trans
        (positive.lt_endSign_mul_re_endCoord_of_exp_lt_norm hz).le)
  have hexp : Real.exp (2 * Real.pi * (2 + 1)) ≤ Real.exp (2 * Real.pi * max T₀ 3) := by
    gcongr
    exact (by norm_num : (2 : ℝ) + 1 ≤ 3).trans (le_max_right _ _)
  have h := isFredholm_and_index_eq_finrank_add_orbitConleyZehnderIndex_of_finite_energy
    hH hHs₄ hL (u.periodic_end.compact_of_continuous one_ne_zero u.contDiff_end.continuous) hnd hJ
    hJc (T₀ := max T₀ 3) (fun ζ hζ ↦ hJeq ζ ((le_max_left _ _).trans hζ)) hw
    (fun z hz ↦ positive.mem_of_comp_realChart_cylindricalEndLift_eq (fun t ↦ mem_range_self t)
      hwy' (lt_of_le_of_lt (by gcongr; exact (by norm_num : (2 : ℝ) ≤ 3).trans (le_max_right _ _))
        hz))
    (fun z hz ↦ isComplexLinearMap_perturbedFDeriv_of_comp_realChart_cylindricalEndLift_eq
      hH (hHs.of_le one_le_two) hy w.contDiff one_le_two hwy' (hexp.trans_lt hz) _)
    (by
      rw [setLIntegral_floerEnergyDensity_eq_zero_of_comp_realChart_cylindricalEndLift_eq
        hH (hHs.of_le one_le_two) hy w.contDiff one_le_two hwy' hexp]
      exact ENNReal.zero_ne_top)
    u.contDiff_end.continuous w.tendstoUniformly.tendsto_at
    (fun z ↦ (hKs.of_le (by norm_num)).contDiffAt) (fun z ↦ (hKt.of_le (by norm_num)).contDiffAt)
    (fun z hz ↦ by simp only [hpert hz]) (fun z hz ↦ by simp only [hpert hz])
  obtain ⟨hF, hi⟩ := isFredholm_and_index_eq_of_isFredholm hKH hH hJeq (hKs.of_le (by norm_num))
    (hKt.of_le (by norm_num)) (hJ.of_le (by norm_num)) (fun z x ↦ (hJc z x).tames) u w h.1
  exact ⟨hF, by rw [hi]; exact h.2⟩

end Index

end TauCeti.Floer.PlaneAsymptoticMap
