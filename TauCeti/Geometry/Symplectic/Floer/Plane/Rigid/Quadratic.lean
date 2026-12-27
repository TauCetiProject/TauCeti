/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.PrescribedAction
public import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.Transfer
import TauCeti.Geometry.Symplectic.Floer.QuadraticEstimate
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.BandChart
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Isolation.Quadratic

/-!
# The quadratic estimate for Floer planes

On the plane `ℂ`, in the real coordinates `ℝ × ℝ ≃ ℂ`, let `ρ` be the cylindrical weight, let `K` be
a perturbation which is `H(t) dt` far out on the end, and let `J(z, x)` be almost complex structures
which far out on the end depend only on `t` and `x`. Let `v` be a solution of the Floer equation
`(du - X_K)^{0,1} = 0` in a compact set `B`, with bounded derivative in the cylindrical metric, and
`D_v` its linearized operator. This file proves that there are `δ > 0` and `A` such that for every
other solution `w` in `B`, of any energy and with any action at the end, and `ξ = w - v`,

`‖D_v ξ(z)‖ ≤ A ‖ξ(z)‖ ‖(√ρ ξ, ∂s ξ, ∂t ξ)(z)‖` at every `z` with `‖ξ(z)‖ ≤ δ`

(`TauCeti.SymplecticForm.exists_pos_forall_mem_floerPlanes_norm_floerLinearization_le`). It is the
hypothesis under which regular rigid solutions are isolated in `W^{1,2}`
(`TauCeti.SymplecticForm.eventually_eqOn_of_injective_floerConformalSobolevOperator`).

The constants are uniform over the plane. On a disc this is the quadratic estimate on compact sets.
On the end, the maps read in the end lift solve the Floer equation of data that do not depend on
`s`, so the estimate there only involves the compact set `[0, 1] × B` of pairs `(t, x)`; and the end
lift is conformal, with scale comparable to `ρ^(-1/2)`, so the estimate is the one above when it is
read on the plane. No bound on `J` or `K` outside `B` is needed.

## Main results

* `TauCeti.SymplecticForm.exists_pos_forall_mem_floerPlanes_norm_floerLinearization_le`: the
  quadratic estimate.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Proposition 3.5.3, on the quadratic estimate.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  Floer equation on planes with a cylindrical end.
-/

public section

open Set Function MeasureTheory
open TauCeti.Complex (realChart contDiff_realChart)
open TauCeti.ConformalSobolev TauCeti.Floer TauCeti.Floer.PSSPlane

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : ℝ → V → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V} {B : Set V}

/-- **From the end lift back to the plane.** Let `z = φ(ζ)` lie at height at least `T₀` and `2` on
the end, let `v` solve the Floer equation at `z`, and let `ξ` be differentiable there. If `D'` is
the linearized operator of the end datum along `v ∘ φ`, then a bound
`‖D' (ξ ∘ φ)(ζ)‖ ≤ A ‖ξ(z)‖ (‖∂t (ξ ∘ φ)(ζ)‖ + ‖ξ(z)‖)` gives a bound of `‖D_v ξ(z)‖` by the
conformal jet, since the conformal scale of the end lift is comparable to `ρ^(-1/2)`. -/
private theorem norm_floerLinearization_le_of_comp_realChart
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ (positive.endCoord w).re →
      K w x = H (positive.endCoord w).im x • positive.endAngularForm w)
    (hH : Periodic H 1) (hHs : ∀ t, ContDiff ℝ 2 (H t))
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {v ξ : ℝ × ℝ → V} {ζ : ℝ × ℝ} (hζ : max T₀ 2 ≤ ζ.1)
    (hv : DifferentiableAt ℝ v (realChart positive.cylindricalEndLift ζ))
    (hξ : DifferentiableAt ℝ ξ (realChart positive.cylindricalEndLift ζ))
    (hfl : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (realChart positive.cylindricalEndLift ζ) (v (realChart positive.cylindricalEndLift ζ)))
      (ω.perturbedFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) v
          (realChart positive.cylindricalEndLift ζ) : ℝ × ℝ →ₗ[ℝ] V)) {A C : ℝ} (hA : 0 ≤ A)
    (hC : ‖(Je ζ.2 (v (realChart positive.cylindricalEndLift ζ))).toLinearMap.toContinuousLinearMap‖
      ≤ C)
    (h : ‖ω.floerLinearization (fun ζ y ↦ (Je ζ.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun ζ ↦ H ζ.2) (v ∘ realChart positive.cylindricalEndLift)
        (ξ ∘ realChart positive.cylindricalEndLift) ζ‖ ≤
          A * ‖ξ (realChart positive.cylindricalEndLift ζ)‖ *
          (‖fderiv ℝ (ξ ∘ realChart positive.cylindricalEndLift) ζ stdComplexLineImag‖ +
            ‖ξ (realChart positive.cylindricalEndLift ζ)‖)) :
    ‖ω.floerLinearization (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) v ξ
        (realChart positive.cylindricalEndLift ζ)‖ ≤
      (1 + C) * (A * (4 * (2 * Real.pi) + 1)) * ‖ξ (realChart positive.cylindricalEndLift ζ)‖ *
        ‖jet cylindricalWeight ξ (realChart positive.cylindricalEndLift ζ)‖ := by
  have hζ₀ : T₀ ≤ ζ.1 := (le_max_left _ _).trans hζ
  have hζ₂ : 2 ≤ ζ.1 := (le_max_right _ _).trans hζ
  have hre : (positive.endCoord (Complex.equivRealProdCLM.symm
      (realChart positive.cylindricalEndLift ζ))).re = ζ.1 :=
    re_endCoord_realChart_cylindricalEndLift positive ζ
  -- At `z` the perturbation is that of the positive plane.
  have hKz : positive.perturbation H
        (Complex.equivRealProdCLM.symm (realChart positive.cylindricalEndLift ζ)) =
      K (Complex.equivRealProdCLM.symm (realChart positive.cylindricalEndLift ζ)) := by
    funext x
    rw [hKH _ x (equivRealProdCLM_symm_realChart_positive_ne_zero ζ) (by rwa [hre]),
      positive.perturbation_eq_smul_endAngularForm (by rwa [hre, endSign_positive, one_mul])]
  -- The end operator on `ξ ∘ φ` is `a D ξ - b J D ξ`, for `(a, b) = dφ (1, 0)`.
  have hD := ω.floerLinearization_comp_realChart_cylindricalEndLift (p := positive) hH hHs (J := J)
    (by simpa using hζ₂) hv hξ (by
      rw [ω.perturbedFDeriv_congr v (Ks' := fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (Kt' := fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
        (by simp only [hKz]) (by simp only [hKz])]
      exact hfl)
  rw [ω.floerLinearization_congr_data (J' := fun ζ y ↦ (Je ζ.2 y).toLinearMap.toContinuousLinearMap)
      (Ks' := fun _ _ ↦ 0) (Kt' := fun ζ ↦ H ζ.2) _ _ (by simp only [hJeq ζ hζ₀]) rfl rfl,
    ω.floerLinearization_congr_data v ξ
      (J' := fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (Ks' := fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (Kt' := fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) rfl
      (by simp only [hKz]) (by simp only [hKz])] at hD
  rw [hD] at h
  rw [hJeq ζ hζ₀] at h
  -- The conformal scale of the end lift is comparable to `ρ^(-1/2)`.
  have := endLiftBandChart.norm_le_mul_norm_mul_norm_jet_of_norm_smul_sub_smul_le (ζ := ζ) (ξ := ξ)
    (isWeight_cylindricalWeight.pos _ (mem_univ _))
    (one_le_endLiftBandChart_scale_mul_sqrt_cylindricalWeight (by linarith))
    (endLiftBandChart_scale_mul_sqrt_cylindricalWeight_le_two_mul_pi ζ)
  rw [endLiftBandChart_chart] at this
  exact this hξ _ hA hC h

/-- **The quadratic estimate on the end.** Beyond the heights `T₀` and `2`, and for the angular
coordinate in `[0, 1]`, the error of the linearized operator at a solution `v` with bounded
derivative in the cylindrical metric is quadratic, uniformly along the end and over all solutions
`w`, whatever their energy and action. -/
private theorem exists_pos_forall_realChart_norm_floerLinearization_le
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ (positive.endCoord w).re →
      K w x = H (positive.endCoord w).im x • positive.endAngularForm w)
    (hH : Periodic H 1) (hHs : ContDiff ℝ 3 (uncurry H)) (hB : IsCompact B)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    (hJe : ContDiff ℝ 2 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    {E a : ℝ} {v : ℝ × ℝ → V} (hv : v ∈ ω.floerPlanes K J H B E a) {C : ℝ}
    (hC : ∀ z, ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ v z‖ ≤ C) :
    ∃ δ > 0, ∃ A ≥ 0, ∀ E' b, ∀ w ∈ ω.floerPlanes K J H B E' b, ∀ ζ : ℝ × ℝ,
      max T₀ 2 ≤ ζ.1 → ζ.2 ∈ Icc 0 1 → ‖(w - v) (realChart positive.cylindricalEndLift ζ)‖ ≤ δ →
        ‖ω.floerLinearization (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) v (w - v)
          (realChart positive.cylindricalEndLift ζ)‖ ≤
            A * ‖(w - v) (realChart positive.cylindricalEndLift ζ)‖ *
              ‖jet cylindricalWeight (w - v) (realChart positive.cylindricalEndLift ζ)‖ := by
  have hL : IsCompact (Icc (0 : ℝ) 1 ×ˢ B) := isCompact_Icc.prod hB
  have hHt (t : ℝ) : ContDiff ℝ 2 (H t) :=
    (hHs.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id)
  -- The end structure and the end vector field are bounded on `[0, 1] × B`.
  obtain ⟨CJ, hCJ⟩ := hL.exists_bound_of_continuousOn hJe.continuous.continuousOn
  obtain ⟨CX, hCX⟩ := hL.exists_bound_of_continuousOn
    (ω.contDiff_hamiltonianVectorField_uncurry (n := 2)
      (hHs.of_le (by norm_num))).continuous.continuousOn
  obtain ⟨δ, hδ, A, hA, h⟩ :=
    ω.exists_pos_forall_norm_floerLinearization_le_of_floerOperator_eq_zero
    hL (J := fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap) (Ks := fun _ _ ↦ 0)
    (Kt := H) (fun _ _ ↦ hJe.contDiffAt) (fun _ _ ↦ contDiffAt_const)
    (fun _ _ ↦ hHs.contDiffAt) (4 * Real.pi * C + CX)
  refine ⟨δ, hδ, (1 + |CJ|) * (A * (4 * (2 * Real.pi) + 1)), by positivity,
    fun E' b w hw ζ hζ hζt hξ ↦ ?_⟩
  have hφ := (contDiff_realChart (positive.contDiff_cylindricalEndLift (n := 1))).differentiable
    one_ne_zero ζ
  have hd {f : ℝ × ℝ → V} {E a} (hf : f ∈ ω.floerPlanes K J H B E a) : Differentiable ℝ f :=
    (contDiff_one_of_mem_floerPlanes hf).differentiable one_ne_zero
  -- Read in the end lift, the maps solve the Floer equation of the end datum.
  have hF {f : ℝ × ℝ → V} {E a} (hf : f ∈ ω.floerPlanes K J H B E a) :=
    (ω.floerOperator_eq_zero_iff (fun ζ ↦ Je ζ.2) _ _ _ ζ).2
      (isComplexLinearMap_perturbedFDeriv_comp_realChart_of_mem_floerPlanes hKH hH
        (fun t ↦ (hHt t).differentiable (by norm_num)) hJeq hf ((le_max_left _ _).trans hζ))
  have hvB : (ζ.2, (v ∘ realChart positive.cylindricalEndLift) ζ) ∈ Icc (0 : ℝ) 1 ×ˢ B :=
    ⟨hζt, apply_mem_of_mem_floerPlanes hv _⟩
  refine norm_floerLinearization_le_of_comp_realChart hKH hH hHt hJeq hζ (hd hv _)
    ((hd hw).sub (hd hv) _) (isComplexLinearMap_of_mem_floerPlanes hv _) hA.le
    ((hCJ _ hvB).trans (le_abs_self _)) ?_
  refine h Prod.snd (v ∘ realChart positive.cylindricalEndLift)
    ((w - v) ∘ realChart positive.cylindricalEndLift) ζ
    ((hd hv _).comp ζ hφ) (((hd hw).sub (hd hv) _).comp ζ hφ) hvB ?_ hξ (hF hv) ?_
  · refine (norm_sub_le _ _).trans (add_le_add ?_ (hCX _ hvB))
    refine ((ContinuousLinearMap.le_opNorm_of_le _ (c := 1) ?_).trans_eq (mul_one _)).trans
      (norm_fderiv_comp_realChart_cylindricalEndLift_le (hd hv _) (hC _))
    simp [stdComplexLineImag_eq]
  · rw [← Pi.add_comp, add_sub_cancel]
    exact hF hw

/-- **The quadratic estimate for Floer planes.** Let `K` be equal to `H(t) dt` beyond the height
`T₀` of the end, for a `1`-periodic Hamiltonian `H`, let the perturbation be `C³` and `J(z, x)` be
`C²`, and suppose that beyond `T₀` the structures `J(z, x)` read in the end lift are `J_e(t, x)`.
Let `v` be a Floer plane in the compact set `B` whose derivative is bounded by `C` in the
cylindrical metric.

Then there are `δ > 0` and `A` such that for every Floer plane `w` in `B`, of any energy and with
any action at the end, and every `z` with `‖ξ(z)‖ ≤ δ`, where `ξ = w - v`, one has
`‖D_v ξ(z)‖ ≤ A ‖ξ(z)‖ ‖(√ρ ξ, ∂s ξ, ∂t ξ)(z)‖`. -/
theorem exists_pos_forall_mem_floerPlanes_norm_floerLinearization_le
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ (positive.endCoord w).re →
      K w x = H (positive.endCoord w).im x • positive.endAngularForm w)
    (hH : Periodic H 1) (hB : IsCompact B)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    (hKs : ContDiff ℝ 3 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1))
    (hKt : ContDiff ℝ 3 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I))
    (hJ : ContDiff ℝ 2 (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    {E a : ℝ} {v : ℝ × ℝ → V} (hv : v ∈ ω.floerPlanes K J H B E a) {C : ℝ}
    (hC : ∀ z, ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ v z‖ ≤ C) :
    ∃ δ > 0, ∃ A, ∀ E' b, ∀ w ∈ ω.floerPlanes K J H B E' b, ∀ z, ‖(w - v) z‖ ≤ δ →
      ‖ω.floerLinearization (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) v (w - v) z‖ ≤
          A * ‖(w - v) z‖ * ‖jet cylindricalWeight (w - v) z‖ := by
  have hF {f : ℝ × ℝ → V} {E a} (hf : f ∈ ω.floerPlanes K J H B E a) (z : ℝ × ℝ) :=
    (ω.floerOperator_eq_zero_iff J _ _ f z).2 (isComplexLinearMap_of_mem_floerPlanes hf z)
  -- On a disc this is the quadratic estimate on compact sets, and beyond it that on the end.
  obtain ⟨δ₀, hδ₀, A₀, -, h₀⟩ := exists_pos_forall_mem_norm_floerLinearization_le_mul_norm_jet
    isWeight_cylindricalWeight
    (isCompact_setOf_norm_equivRealProdCLM_symm_le (Real.exp (2 * Real.pi * max T₀ 2)))
    (subset_univ _) hJ.contDiffOn hKs.contDiffOn hKt.contDiffOn
    (contDiff_one_of_mem_floerPlanes hv).contDiffOn fun z _ ↦ hF hv z
  obtain ⟨δ₁, hδ₁, A₁, -, h₁⟩ := exists_pos_forall_realChart_norm_floerLinearization_le hKH hH
    (contDiff_uncurry_of_forall_eq_smul_endAngularForm (p := positive) (T₀ := T₀)
      (by simpa using hKH) hH hKs hKt) hB hJeq
    (contDiff_uncurry_endStructure_of_eq (fun ζ hζ ↦ hJeq ζ hζ.le) hJ) hv hC
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, max A₀ A₁, fun E' b w hw z hξ ↦ ?_⟩
  rcases le_or_gt ‖Complex.equivRealProdCLM.symm z‖ (Real.exp (2 * Real.pi * max T₀ 2)) with hz | hz
  · refine (h₀ w (contDiff_one_of_mem_floerPlanes hw).contDiffOn (fun z _ ↦ hF hw z) z hz
      (hξ.trans (min_le_left _ _))).trans ?_
    gcongr
    exact le_max_left _ _
  · obtain ⟨ζ, hζ, hζt, rfl⟩ := positive.exists_realChart_cylindricalEndLift_eq hz
    rw [endSign_positive, one_mul] at hζ
    refine (h₁ E' b w hw ζ hζ.le (Ico_subset_Icc_self hζt)
      (hξ.trans (min_le_right _ _))).trans ?_
    gcongr
    exact le_max_right _ _

end TauCeti.SymplecticForm
