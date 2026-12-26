/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.PrescribedAction
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal
import TauCeti.Analysis.Normed.Operator.Prod
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Linearization
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Restriction
import TauCeti.Geometry.Symplectic.Floer.QuadraticEstimate
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Isolation.Quadratic
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation

/-!
# The quadratic estimate for Floer pairs of pants

On the pair of pants `S = ℂ ∖ {0, 1}`, in the real coordinates `ℝ × ℝ ≃ ℂ`, let `ρ` be the
cylindrical weight, let `K` be a perturbation which is `H_q(t) dt` far out on every end `q`, and let
`J(z, x)` be almost complex structures which far out on every end depend only on `t` and `x`. Let
`v` be a solution of the Floer equation `(du - X_K)^{0,1} = 0` in a compact set `B`, with bounded
derivative in the cylindrical metric, and `D_v` its linearized operator. This file proves that there
are `δ > 0` and `A` such that for every other solution `w` in `B`, with `ξ = w - v`,

`‖D_v ξ(z)‖ ≤ A ‖ξ(z)‖ ‖(√ρ ξ, ∂s ξ, ∂t ξ)(z)‖` at every `z ∈ S` with `‖ξ(z)‖ ≤ δ`

(`TauCeti.SymplecticForm.exists_pos_forall_mem_floerPairsOfPants_norm_floerLinearization_le`). It is
the hypothesis under which regular rigid solutions are isolated in `W^{1,2}`
(`TauCeti.SymplecticForm.eventually_eqOn_of_injective_floerConformalSobolevOperator`).

The constants are uniform over the noncompact surface `S`. On the compact core this is the quadratic
estimate on compact sets. On an end, the maps read in the end chart solve the Floer equation of data
that do not depend on `s`, so the estimate there only involves the compact set `[0, 1] × B` of pairs
`(t, x)`; and the end chart is conformal, with scale comparable to `ρ^(-1/2)`, so the estimate is
the one above when it is read on `S`. No bound on `J` or `K` outside `B` is needed.

## Main results

* `TauCeti.SymplecticForm.perturbation_eq_pairOfPantsPerturbation`: far out on an end, a
  perturbation equal to `H_q(t) dt` there is the pair-of-pants perturbation of the `H_q`.
* `TauCeti.SymplecticForm.exists_pos_forall_mem_floerPairsOfPants_norm_floerLinearization_le`: the
  quadratic estimate.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Proposition 3.5.3, on the quadratic estimate.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the Floer equation on surfaces with cylindrical ends.
-/

public section

open Filter Set Function Topology MeasureTheory TauCeti.ThricePuncturedSphere
open TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.ConformalSobolev TauCeti.Floer
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {B : Set V}

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- Beyond the heights `T₀` and `2` of an end, a perturbation equal to `H_r(t) dt` there is the
pair-of-pants perturbation of the end Hamiltonians. -/
theorem perturbation_eq_pairOfPantsPerturbation {r : Puncture}
    (hKH : ∀ w x, T₀ ≤ r.endSign * (r.endCoord w).re →
      K w x = H r (r.endCoord w).im x • r.endAngularForm w) {z : ℝ × ℝ}
    (hz : max T₀ 2 ≤ (positiveEndCoord r z).1) :
    K (Complex.equivRealProdCLM.symm z) =
      pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) := by
  rw [fst_positiveEndCoord] at hz
  exact funext fun x ↦ (hKH _ x ((le_max_left _ _).trans hz)).trans
    (pairOfPantsPerturbation_eq_smul_endAngularForm ((le_max_right _ _).trans hz) x).symm

omit [FiniteDimensional ℝ V] in
/-- The angular derivative of `ξ ∘ φ'_r` at a point `ζ` of the end chart is at most `20 π` times the
conformal jet of `ξ` over `√ρ`, at the image point. -/
private theorem norm_fderiv_comp_positiveEndChart_stdComplexLineImag_le {r : Puncture}
    {ξ : ℝ × ℝ → V} {ζ : ℝ × ℝ} (hζ : 0 ≤ ζ.1)
    (hξ : DifferentiableAt ℝ ξ (positiveEndChart r ζ)) :
    ‖fderiv ℝ (ξ ∘ positiveEndChart r) ζ stdComplexLineImag‖ ≤
      20 * Real.pi * ((√(cylindricalWeight (positiveEndChart r ζ)))⁻¹ *
        ‖jet cylindricalWeight ξ (positiveEndChart r ζ)‖) := by
  set z := positiveEndChart r ζ
  have hj : ‖fderiv ℝ ξ z‖ ≤ 2 * ‖jet cylindricalWeight ξ z‖ := by
    have h₁ := (fderiv ℝ ξ z).opNorm_le_norm_apply_one_zero_add_norm_apply_zero_one
    have h₂ := norm_snd_le (jet cylindricalWeight ξ z)
    rw [jet_apply] at h₂ ⊢
    have h₃ := (norm_fst_le (fderiv ℝ ξ z (1, 0), fderiv ℝ ξ z (0, 1))).trans h₂
    have h₄ := (norm_snd_le (fderiv ℝ ξ z (1, 0), fderiv ℝ ξ z (0, 1))).trans h₂
    linarith
  have h₁ := norm_fderiv_comp_positiveEndChart_le r hζ hξ
    (B := (√(cylindricalWeight z))⁻¹ * (2 * ‖jet cylindricalWeight ξ z‖)) (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
      gcongr)
  refine ((ContinuousLinearMap.le_opNorm_of_le _ (c := 1) ?_).trans_eq (mul_one _)).trans
    (h₁.trans_eq (by ring))
  simp [stdComplexLineImag_eq]

/-- **From the end chart back to the plane.** Let `z = φ'_r(ζ)` lie at height at least `T₀` and `2`
on the end `r`, let `v` solve the Floer equation at `z`, and let `ξ` be differentiable there. If
`D'` is the linearized operator of the end datum along `v ∘ φ'_r`, then a bound
`‖D' (ξ ∘ φ'_r)(ζ)‖ ≤ A ‖ξ(z)‖ (‖∂t (ξ ∘ φ'_r)(ζ)‖ + ‖ξ(z)‖)` gives a bound of `‖D_v ξ(z)‖` by
the conformal jet, since the conformal scale of the chart is comparable to `ρ^(-1/2)`. -/
private theorem norm_floerLinearization_le_of_comp_positiveEndChart {r : Puncture}
    {Je : ℝ → V → AlmostComplexStructure V}
    (hKH : ∀ w x, T₀ ≤ r.endSign * (r.endCoord w).re →
      K w x = H r (r.endCoord w).im x • r.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ t, ContDiff ℝ 2 (H r t))
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je ζ.2) {v ξ : ℝ × ℝ → V}
    {ζ : ℝ × ℝ} (hζ : max T₀ 2 ≤ ζ.1) (hv : DifferentiableAt ℝ v (positiveEndChart r ζ))
    (hξ : DifferentiableAt ℝ ξ (positiveEndChart r ζ))
    (hfl : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart r ζ) (v (positiveEndChart r ζ)))
      (ω.perturbedFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) v (positiveEndChart r ζ) :
          ℝ × ℝ →ₗ[ℝ] V)) {A C : ℝ} (hA : 0 ≤ A)
    (hC : ‖(Je ζ.2 (v (positiveEndChart r ζ))).toLinearMap.toContinuousLinearMap‖ ≤ C)
    (h : ‖ω.floerLinearization (fun ζ y ↦ (Je ζ.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun ζ ↦ positiveEndHamiltonian H r ζ.2) (v ∘ positiveEndChart r)
        (ξ ∘ positiveEndChart r) ζ‖ ≤ A * ‖ξ (positiveEndChart r ζ)‖ *
          (‖fderiv ℝ (ξ ∘ positiveEndChart r) ζ stdComplexLineImag‖ +
            ‖ξ (positiveEndChart r ζ)‖)) :
    ‖ω.floerLinearization (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) v ξ (positiveEndChart r ζ)‖ ≤
      (1 + C) * (A * (20 * Real.pi + 1)) * ‖ξ (positiveEndChart r ζ)‖ *
        ‖jet cylindricalWeight ξ (positiveEndChart r ζ)‖ := by
  have hζ₀ : T₀ ≤ ζ.1 := (le_max_left _ _).trans hζ
  have hζ₂ : 2 ≤ ζ.1 := (le_max_right _ _).trans hζ
  have hKz : K (Complex.equivRealProdCLM.symm (positiveEndChart r ζ)) =
      pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm (positiveEndChart r ζ)) :=
    perturbation_eq_pairOfPantsPerturbation hKH (by rwa [fst_positiveEndCoord_positiveEndChart])
  set z := positiveEndChart r ζ with hz
  have hρ : 0 < √(cylindricalWeight z) := sqrt_cylindricalWeight_positiveEndChart_pos r ζ
  -- The end operator on `ξ ∘ φ'_r` is `a D ξ - b J D ξ`, for `(a, b) = dφ'_r (1, 0)`.
  have hD := ω.floerLinearization_comp_positiveEndChart hH hHs (J := J) hζ₂ hv hξ (by
    rw [ω.perturbedFDeriv_congr v (Ks' := fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (Kt' := fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
      (by rw [← hz, hKz]) (by rw [← hz, hKz])]
    exact hfl)
  rw [ω.floerLinearization_congr_data (J' := fun ζ y ↦ (Je ζ.2 y).toLinearMap.toContinuousLinearMap)
    (Ks' := fun _ _ ↦ 0) (Kt' := fun ζ ↦ positiveEndHamiltonian H r ζ.2) _ _
    (by rw [hJeq ζ hζ₀]) rfl rfl] at hD
  rw [ω.floerLinearization_congr_data v ξ
    (J' := fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
    (Ks' := fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
    (Kt' := fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) rfl
    (by rw [hKz]) (by rw [hKz])]
  set D := ω.floerLinearization (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
    (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
    (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) v ξ z
  rw [hD] at h
  have hr := positiveEndChartScale_pos r ζ
  have hinv := (J z (v z)).mul_norm_le_mul_norm_smul_sub_smul
    (sq_positiveEndChartScale_eq_sq_add_sq r ζ).symm hr D
  rw [← stdComplexLineReal_eq, hz, hJeq ζ hζ₀, ← hz] at hinv
  rw [← hz, hJeq ζ hζ₀] at h
  have hdt := norm_fderiv_comp_positiveEndChart_stdComplexLineImag_le (by linarith) hξ
  have h0 : ‖ξ z‖ ≤ (√(cylindricalWeight z))⁻¹ * ‖jet cylindricalWeight ξ z‖ := by
    rw [inv_mul_eq_div, le_div_iff₀' hρ, ← Real.norm_of_nonneg hρ.le, ← norm_smul, jet_apply]
    exact norm_fst_le (_, _)
  -- The conformal scale is at least `ρ^(-1/2)`.
  have hscale : 1 ≤ positiveEndChartScale r ζ * √(cylindricalWeight z) := by
    simpa only [positiveEndBandChart_scale, positiveEndBandChart_chart] using
      one_le_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight r ζ
  have hrD : positiveEndChartScale r ζ * ‖D‖ ≤ (1 + C) * (A * ‖ξ z‖ *
      ((20 * Real.pi + 1) * ((√(cylindricalWeight z))⁻¹ * ‖jet cylindricalWeight ξ z‖))) := by
    have hC₀ : 0 ≤ C := (norm_nonneg _).trans hC
    refine hinv.trans (mul_le_mul (by linarith) (h.trans ?_) (norm_nonneg _) (by linarith))
    gcongr
    linarith
  calc ‖D‖ ≤ (positiveEndChartScale r ζ * √(cylindricalWeight z)) * ‖D‖ :=
        le_mul_of_one_le_left (norm_nonneg _) hscale
    _ = √(cylindricalWeight z) * (positiveEndChartScale r ζ * ‖D‖) := by ring
    _ ≤ √(cylindricalWeight z) * _ := mul_le_mul_of_nonneg_left hrD hρ.le
    _ = _ := by field_simp

/-- **The quadratic estimate on an end.** Beyond the heights `T₀` and `2` of the end `r`, and for
the angular coordinate in `[0, 1]`, the error of the linearized operator at a solution `v` with
bounded derivative in the cylindrical metric is quadratic, uniformly along the end. -/
private theorem exists_pos_forall_positiveEndChart_norm_floerLinearization_le {r : Puncture}
    {Je : ℝ → V → AlmostComplexStructure V}
    (hKH : ∀ w x, T₀ ≤ r.endSign * (r.endCoord w).re →
      K w x = H r (r.endCoord w).im x • r.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ContDiff ℝ 3 (uncurry (H r))) (hB : IsCompact B)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je ζ.2)
    (hJe : ContDiff ℝ 2 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    {E : ℝ} {a : Puncture → ℝ} {v : ℝ × ℝ → V} (hv : v ∈ ω.floerPairsOfPants K J H B E a) {C : ℝ}
    (hC : ∀ z ∈ thricePuncturedSphereReal, ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ v z‖ ≤ C) :
    ∃ δ > 0, ∃ A ≥ 0, ∀ w ∈ ω.floerPairsOfPants K J H B E a, ∀ ζ : ℝ × ℝ, max T₀ 2 ≤ ζ.1 →
      ζ.2 ∈ Icc 0 1 → ‖(w - v) (positiveEndChart r ζ)‖ ≤ δ →
        ‖ω.floerLinearization (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) v (w - v)
          (positiveEndChart r ζ)‖ ≤ A * ‖(w - v) (positiveEndChart r ζ)‖ *
            ‖jet cylindricalWeight (w - v) (positiveEndChart r ζ)‖ := by
  have hHe := contDiff_uncurry_positiveEndHamiltonian hHs
  have hL : IsCompact (Icc (0 : ℝ) 1 ×ˢ B) := isCompact_Icc.prod hB
  have hHt (t : ℝ) : ContDiff ℝ 2 (H r t) :=
    (hHs.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id)
  -- The end structure and the end vector field are bounded on `[0, 1] × B`.
  obtain ⟨CJ, hCJ⟩ := hL.exists_bound_of_continuousOn hJe.continuous.continuousOn
  have hXc : Continuous fun p : ℝ × V ↦
      ω.hamiltonianVectorField (positiveEndHamiltonian H r p.1) p.2 :=
    continuous_iff_continuousAt.2 fun p ↦ (ω.contDiffAt_hamiltonianVectorField_uncurry (n := 2)
      (hHe.of_le (by norm_num)).contDiffAt).continuousAt
  obtain ⟨CX, hCX⟩ := hL.exists_bound_of_continuousOn hXc.continuousOn
  obtain ⟨δ, hδ, A, hA, h⟩ :=
    ω.exists_pos_forall_norm_floerLinearization_le_of_floerOperator_eq_zero
    hL (J := fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap) (Ks := fun _ _ ↦ 0)
    (Kt := positiveEndHamiltonian H r) (fun _ _ ↦ hJe.contDiffAt) (fun _ _ ↦ contDiffAt_const)
    (fun _ _ ↦ hHe.contDiffAt) (10 * Real.pi * C + CX)
  refine ⟨δ, hδ, (1 + |CJ|) * (A * (20 * Real.pi + 1)), by positivity, fun w hw ζ hζ hζt hξ ↦ ?_⟩
  have hζ₀ : T₀ ≤ ζ.1 := (le_max_left _ _).trans hζ
  have hζ₂ : 0 < ζ.1 := two_pos.trans_le ((le_max_right _ _).trans hζ)
  have hz := positiveEndChart_mem_thricePuncturedSphereReal (q := r) hζ₂
  have hφ := (contDiff_positiveEndChart r 1).differentiable one_ne_zero ζ
  have hd {f : ℝ × ℝ → V} (hf : f ∈ ω.floerPairsOfPants K J H B E a) :
      DifferentiableAt ℝ f (positiveEndChart r ζ) :=
    ((contDiffOn_one_of_mem_floerPairsOfPants hf).contDiffAt
      (isOpen_thricePuncturedSphereReal.mem_nhds hz)).differentiableAt one_ne_zero
  -- Read in the end chart, the maps solve the Floer equation of the end datum.
  have hF {f : ℝ × ℝ → V} (hf : f ∈ ω.floerPairsOfPants K J H B E a) :=
    (ω.floerOperator_eq_zero_iff (fun ζ ↦ Je ζ.2) _ _ _ ζ).2
      (isComplexLinearMap_perturbedFDeriv_comp_positiveEndChart_of_mem_floerPairsOfPants hKH (hH r)
        (fun t ↦ (hHt t).differentiable (by norm_num)) hJeq hf hζ₀ hζ₂)
  have hvB : (ζ.2, (v ∘ positiveEndChart r) ζ) ∈ Icc (0 : ℝ) 1 ×ˢ B :=
    ⟨hζt, mapsTo_of_mem_floerPairsOfPants hv hz⟩
  refine norm_floerLinearization_le_of_comp_positiveEndChart hKH hH hHt hJeq hζ (hd hv)
    ((hd hw).sub (hd hv)) (isComplexLinearMap_of_mem_floerPairsOfPants hv hz) hA.le
    ((hCJ _ hvB).trans (le_abs_self _)) ?_
  refine h Prod.snd (v ∘ positiveEndChart r) ((w - v) ∘ positiveEndChart r) ζ
    ((hd hv).comp ζ hφ) (((hd hw).sub (hd hv)).comp ζ hφ) hvB ?_ hξ (hF hv) ?_
  · refine (norm_sub_le _ _).trans (add_le_add ?_ (hCX _ hvB))
    refine ((ContinuousLinearMap.le_opNorm_of_le _ (c := 1) ?_).trans_eq (mul_one _)).trans
      (norm_fderiv_comp_positiveEndChart_le r hζ₂.le (hd hv) (hC _ hz))
    simp [stdComplexLineImag_eq]
  · have hsum : v ∘ positiveEndChart r + (w - v) ∘ positiveEndChart r = w ∘ positiveEndChart r := by
      funext ζ'
      simp
    rw [hsum]
    exact hF hw

/-- **The quadratic estimate for Floer pairs of pants.** Let `K` be equal to `H_q(t) dt` beyond `T₀`
on each end `q`, for `1`-periodic Hamiltonians `H_q`, let the perturbation be `C³` and `J(z, x)` be
`C²` on `S × V`, for `S = ℂ ∖ {0, 1}`, and suppose that beyond `T₀` the structures `J(z, x)` read in
the positive end chart `φ'_r` of every end are `J_r(t, x)`. Let `v` be a Floer pair of pants in the
compact set `B` whose derivative is bounded by `C` in the cylindrical metric.

Then there are `δ > 0` and `A` such that for every Floer pair of pants `w` in `B` with the same
energy bound and actions, and every `z ∈ S` with `‖ξ(z)‖ ≤ δ`, where `ξ = w - v`, one has
`‖D_v ξ(z)‖ ≤ A ‖ξ(z)‖ ‖(√ρ ξ, ∂s ξ, ∂t ξ)(z)‖`. -/
theorem exists_pos_forall_mem_floerPairsOfPants_norm_floerLinearization_le
    {Je : Puncture → ℝ → V → AlmostComplexStructure V}
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hB : IsCompact B)
    (hJeq : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je r ζ.2)
    (hKs : ContDiffOn ℝ 3 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt : ContDiffOn ℝ 3 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ : ContDiffOn ℝ 2 (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    {E : ℝ} {a : Puncture → ℝ} {v : ℝ × ℝ → V} (hv : v ∈ ω.floerPairsOfPants K J H B E a) {C : ℝ}
    (hC : ∀ z ∈ thricePuncturedSphereReal, ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ v z‖ ≤ C) :
    ∃ δ > 0, ∃ A, ∀ w ∈ ω.floerPairsOfPants K J H B E a, ∀ z ∈ thricePuncturedSphereReal,
      ‖(w - v) z‖ ≤ δ →
        ‖ω.floerLinearization (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) v (w - v) z‖ ≤
            A * ‖(w - v) z‖ * ‖jet cylindricalWeight (w - v) z‖ := by
  have hF {f : ℝ × ℝ → V} (hf : f ∈ ω.floerPairsOfPants K J H B E a) (z : ℝ × ℝ)
      (hz : z ∈ thricePuncturedSphereReal) := (ω.floerOperator_eq_zero_iff J _ _ f z).2
    (isComplexLinearMap_of_mem_floerPairsOfPants hf hz)
  have hcore := preimage_truncation_subset_thricePuncturedSphereReal (max T₀ 2)
  -- On the compact core this is the quadratic estimate on compact sets.
  obtain ⟨δ₀, hδ₀, A₀, -, h₀⟩ := exists_pos_forall_mem_norm_floerLinearization_le_mul_norm_jet
    isWeight_cylindricalWeight (isCompact_preimage_truncation (max T₀ 2)) hcore hJ hKs hKt
    (contDiffOn_one_of_mem_floerPairsOfPants hv) fun z hz ↦ hF hv z (hcore hz)
  choose δ hδ A _ h using fun r ↦ exists_pos_forall_positiveEndChart_norm_floerLinearization_le
    (hKH r) hH (contDiff_uncurry_of_forall_eq_smul_endAngularForm (hKH r) (hH r) hKs hKt) hB
    (hJeq r) (contDiff_toContinuousLinearMap_of_forall_positiveEndChart_eq hJ (hJeq r)) hv hC
  obtain ⟨A₁, hA₁⟩ := (finite_range A).bddAbove
  have : Nonempty Puncture := ⟨inf⟩
  obtain ⟨r₀, hr₀⟩ := Finite.exists_min δ
  refine ⟨min δ₀ (δ r₀), lt_min hδ₀ (hδ r₀), max A₀ A₁, fun w hw z hz hξ ↦ ?_⟩
  by_cases hzT : z ∈ Complex.equivRealProdCLM.symm ⁻¹' truncation (max T₀ 2)
  · refine (h₀ w (contDiffOn_one_of_mem_floerPairsOfPants hw) (fun z hz ↦ hF hw z (hcore hz)) z
      hzT (hξ.trans (min_le_left _ _))).trans ?_
    gcongr
    exact le_max_left _ _
  -- Off the core, `z` is read in an end chart.
  obtain ⟨r, hr⟩ := exists_lt_fst_positiveEndCoord_of_notMem_truncation hz hzT
  have hzζ : positiveEndChart r (endBandCoord r z) = z :=
    positiveEndChart_endBandCoord r (ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz) r)
  have hend := h r w hw (endBandCoord r z) (by rw [endBandCoord_apply]; exact hr.le)
    (Ico_subset_Icc_self (endBandCoord_mem r z).2)
  rw [hzζ] at hend
  refine (hend (hξ.trans ((min_le_right _ _).trans (hr₀ r)))).trans ?_
  gcongr
  exact (hA₁ ⟨r, rfl⟩).trans (le_max_right _ _)

end TauCeti.SymplecticForm
