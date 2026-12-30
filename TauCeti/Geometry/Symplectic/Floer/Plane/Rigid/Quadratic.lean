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
read on the plane. On the end `w` may solve the equation for other data than `v`, as long as they
have the same end. No bound on `J` or `K` outside `B` is needed.

## Main results

* `TauCeti.SymplecticForm.exists_pos_forall_exp_lt_norm_norm_floerLinearization_le`: the quadratic
  estimate on the end, for solutions `w` of data with the same end.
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

/-- **The linearized operator in the end lift.** Let `ζ` lie at height at least `T₀` and `2`, let
`v` solve the Floer equation at `φ(ζ)`, for the end lift `φ`, and let `ξ` be differentiable there.
Then the linearized operator of the end datum along `v ∘ φ` sends `ξ ∘ φ` to `a D_v ξ - b J D_v ξ`
at `ζ`, for `(a, b) = dφ(ζ)(1, 0)`. -/
private theorem floerLinearization_comp_realChart_eq_sub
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
          (realChart positive.cylindricalEndLift ζ) : ℝ × ℝ →ₗ[ℝ] V)) :
    ω.floerLinearization (fun ζ y ↦ (Je ζ.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun ζ ↦ H ζ.2) (v ∘ realChart positive.cylindricalEndLift)
        (ξ ∘ realChart positive.cylindricalEndLift) ζ =
      (fderiv ℝ (realChart positive.cylindricalEndLift) ζ stdComplexLineReal).1 •
          ω.floerLinearization (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) v ξ
            (realChart positive.cylindricalEndLift ζ) -
        (fderiv ℝ (realChart positive.cylindricalEndLift) ζ stdComplexLineReal).2 •
          Je ζ.2 (v (realChart positive.cylindricalEndLift ζ))
            (ω.floerLinearization (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
              (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) v ξ
              (realChart positive.cylindricalEndLift ζ)) := by
  have hJζ := hJeq ζ ((le_max_left _ _).trans hζ)
  -- At `φ(ζ)` the perturbation is that of the positive plane.
  have hKz := positive.eq_perturbation_of_forall_eq_smul_endAngularForm (T₀ := T₀)
    (by simpa using hKH) (w := Complex.equivRealProdCLM.symm
      (realChart positive.cylindricalEndLift ζ))
    (by rwa [endSign_positive, one_mul, re_endCoord_realChart_cylindricalEndLift])
  have hD := ω.floerLinearization_comp_realChart_cylindricalEndLift (p := positive) hH hHs (J := J)
    (by simpa using (le_max_right _ _).trans hζ) hv hξ (by
      rw [ω.perturbedFDeriv_congr v (Ks' := fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (Kt' := fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
        (by simp only [hKz]) (by simp only [hKz])]
      exact hfl)
  rwa [ω.floerLinearization_congr_data
      (J' := fun ζ y ↦ (Je ζ.2 y).toLinearMap.toContinuousLinearMap)
      (Ks' := fun _ _ ↦ 0) (Kt' := fun ζ ↦ H ζ.2) _ _ (by simp only [hJζ]) rfl rfl,
    ω.floerLinearization_congr_data v ξ
      (J' := fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (Ks' := fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (Kt' := fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) rfl
      (by simp only [hKz]) (by simp only [hKz]), hJζ] at hD

/-- **The quadratic estimate in the end lift.** Let `(K_c, J_c)` be data indexed by a set of `c`,
with the same end: beyond `T₀` every `K_c` is equal to `H(t) dt`, and the structures `J_c(z, x)`
read in the end lift are `J_e(t, x)`. Beyond the heights `T₀` and `2`, and for the angular
coordinate in `[0, 1]`, the error of the linearized operator at a solution `v` for
`(K_{c₀}, J_{c₀})` with bounded derivative in the cylindrical metric is quadratic, uniformly along
the end and over all solutions `w` for all the data `(K_c, J_c)`, whatever their energy and action.
This is
`TauCeti.SymplecticForm.exists_pos_forall_norm_le_mul_norm_mul_norm_jet_of_floerOperator_eq_zero`
for the end lift. -/
private theorem exists_pos_forall_realChart_norm_floerLinearization_le {Q : Type*}
    {K : Q → ℂ → V → ℂ →L[ℝ] ℝ} {J : Q → ℝ × ℝ → V → AlmostComplexStructure V}
    (hKH : ∀ c w x, w ≠ 0 → T₀ ≤ (positive.endCoord w).re →
      K c w x = H (positive.endCoord w).im x • positive.endAngularForm w)
    (hH : Periodic H 1) (hHs : ContDiff ℝ 3 (uncurry H)) (hB : IsCompact B)
    (hJeq : ∀ c, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J c (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    (hJe : ContDiff ℝ 2 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    {E a : ℝ} {c₀ : Q} {v : ℝ × ℝ → V} (hv : v ∈ ω.floerPlanes (K c₀) (J c₀) H B E a) {C : ℝ}
    (hC : ∀ z, ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ v z‖ ≤ C) :
    ∃ δ > 0, ∃ A ≥ 0, ∀ c E' b, ∀ w ∈ ω.floerPlanes (K c) (J c) H B E' b,
      ∀ ζ : ℝ × ℝ, max T₀ 2 ≤ ζ.1 → ζ.2 ∈ Icc 0 1 →
        ‖(w - v) (realChart positive.cylindricalEndLift ζ)‖ ≤ δ →
        ‖ω.floerLinearization (fun z y ↦ (J c₀ z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ K c₀ (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K c₀ (Complex.equivRealProdCLM.symm z) x Complex.I) v (w - v)
          (realChart positive.cylindricalEndLift ζ)‖ ≤
            A * ‖(w - v) (realChart positive.cylindricalEndLift ζ)‖ *
              ‖jet cylindricalWeight (w - v) (realChart positive.cylindricalEndLift ζ)‖ := by
  have hHt (t : ℝ) : ContDiff ℝ 2 (H t) :=
    (hHs.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨δ, hδ, A, hA, h⟩ :=
    ω.exists_pos_forall_norm_le_mul_norm_mul_norm_jet_of_floerOperator_eq_zero hB hJe hHs C
      (2 * Real.pi)
  refine ⟨δ, hδ, A, hA, fun c E' b w hw ζ hζ hζt hξ ↦ ?_⟩
  have hd {c} {f : ℝ × ℝ → V} {E a} (hf : f ∈ ω.floerPlanes (K c) (J c) H B E a) :
      Differentiable ℝ f :=
    (contDiff_one_of_mem_floerPlanes hf).differentiable one_ne_zero
  -- Read in the end lift, the maps solve the Floer equation of the end datum.
  have hF {c} {f : ℝ × ℝ → V} {E a} (hf : f ∈ ω.floerPlanes (K c) (J c) H B E a) :=
    (ω.floerOperator_eq_zero_iff (fun ζ ↦ Je ζ.2) _ _ _ ζ).2
      (isComplexLinearMap_perturbedFDeriv_comp_realChart_of_mem_floerPlanes (hKH c) hH
        (fun t ↦ (hHt t).differentiable (by norm_num)) (hJeq c) hf ((le_max_left _ _).trans hζ))
  have h1 := one_le_endLiftBandChart_scale_mul_sqrt_cylindricalWeight
    (zero_le_two.trans ((le_max_right _ _).trans hζ))
  have h2 := endLiftBandChart_scale_mul_sqrt_cylindricalWeight_le_two_mul_pi ζ
  have h := fun D ↦ h endLiftBandChart (ρ := cylindricalWeight) (v := v) (w := w) (D := D) hζt h1 h2
  rw [endLiftBandChart_chart] at h
  exact h _ (hd hv _) (hd hw _) (apply_mem_of_mem_floerPlanes hv _) (hC _) hξ (hF hv) (hF hw)
    (floerLinearization_comp_realChart_eq_sub (hKH c₀) hH hHt (hJeq c₀) hζ (hd hv _)
      ((hd hw).sub (hd hv) _) (isComplexLinearMap_of_mem_floerPlanes hv _))

/-- **The quadratic estimate on the end.** Let `(K_c, J_c)` be data indexed by a set of `c`, with
the same end: beyond the height `T₀` every `K_c` is equal to `H(t) dt`, for a `1`-periodic
Hamiltonian `H`, and the structures `J_c(z, x)` read in the end lift are `J_e(t, x)`. Let `v` be a
Floer plane for `(K_{c₀}, J_{c₀})` in the compact set `B` whose derivative is bounded by `C` in the
cylindrical metric, with the perturbation `C³` and `J` of class `C²` at `c₀`.

Then there are `δ > 0` and `A` such that for every `c`, every Floer plane `w` for `(K_c, J_c)` in
`B`, of any energy and with any action at the end, and every `z` off the disc of heights at most
`max T₀ 2`, one has `‖D_v ξ(z)‖ ≤ A ‖ξ(z)‖ ‖(√ρ ξ, ∂s ξ, ∂t ξ)(z)‖` if `‖ξ(z)‖ ≤ δ`, where
`ξ = w - v`. -/
theorem exists_pos_forall_exp_lt_norm_norm_floerLinearization_le {Q : Type*}
    {K : Q → ℂ → V → ℂ →L[ℝ] ℝ} {J : Q → ℝ × ℝ → V → AlmostComplexStructure V}
    (hKH : ∀ c w x, w ≠ 0 → T₀ ≤ (positive.endCoord w).re →
      K c w x = H (positive.endCoord w).im x • positive.endAngularForm w)
    (hH : Periodic H 1) (hB : IsCompact B)
    (hJeq : ∀ c, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J c (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {c₀ : Q}
    (hKs : ContDiff ℝ 3 (uncurry fun z x ↦ K c₀ (Complex.equivRealProdCLM.symm z) x 1))
    (hKt : ContDiff ℝ 3 (uncurry fun z x ↦ K c₀ (Complex.equivRealProdCLM.symm z) x Complex.I))
    (hJ : ContDiff ℝ 2 (fun p : (ℝ × ℝ) × V ↦ (J c₀ p.1 p.2).toLinearMap.toContinuousLinearMap))
    {E a : ℝ} {v : ℝ × ℝ → V} (hv : v ∈ ω.floerPlanes (K c₀) (J c₀) H B E a) {C : ℝ}
    (hC : ∀ z, ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ v z‖ ≤ C) :
    ∃ δ > 0, ∃ A, ∀ c E' b, ∀ w ∈ ω.floerPlanes (K c) (J c) H B E' b, ∀ z,
      Real.exp (2 * Real.pi * max T₀ 2) < ‖Complex.equivRealProdCLM.symm z‖ → ‖(w - v) z‖ ≤ δ →
        ‖ω.floerLinearization (fun z y ↦ (J c₀ z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ K c₀ (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K c₀ (Complex.equivRealProdCLM.symm z) x Complex.I) v (w - v) z‖ ≤
            A * ‖(w - v) z‖ * ‖jet cylindricalWeight (w - v) z‖ := by
  obtain ⟨δ, hδ, A, -, h⟩ := exists_pos_forall_realChart_norm_floerLinearization_le hKH hH
    (contDiff_uncurry_of_forall_eq_smul_endAngularForm (p := positive) (T₀ := T₀)
      (by simpa using hKH c₀) hH hKs hKt) hB hJeq
    (contDiff_uncurry_endStructure_of_eq (fun ζ hζ ↦ hJeq c₀ ζ hζ.le) hJ) hv hC
  refine ⟨δ, hδ, A, fun c E' b w hw z hz hξ ↦ ?_⟩
  -- Off the disc, `z` is read in the end lift.
  obtain ⟨ζ, hζ, hζt, rfl⟩ := positive.exists_realChart_cylindricalEndLift_eq hz
  rw [endSign_positive, one_mul] at hζ
  exact h c E' b w hw ζ hζ.le (Ico_subset_Icc_self hζt) hξ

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
  obtain ⟨δ₁, hδ₁, A₁, h₁⟩ := exists_pos_forall_exp_lt_norm_norm_floerLinearization_le
    (K := fun _ : Unit ↦ K) (J := fun _ ↦ J) (c₀ := ()) (fun _ ↦ hKH) hH hB (fun _ ↦ hJeq) hKs hKt
    hJ hv hC
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, max A₀ A₁, fun E' b w hw z hξ ↦ ?_⟩
  rcases le_or_gt ‖Complex.equivRealProdCLM.symm z‖ (Real.exp (2 * Real.pi * max T₀ 2)) with hz | hz
  · refine (h₀ w (contDiff_one_of_mem_floerPlanes hw).contDiffOn (fun z _ ↦ hF hw z) z hz
      (hξ.trans (min_le_left _ _))).trans ?_
    gcongr
    exact le_max_left _ _
  · refine (h₁ () E' b w hw z hz (hξ.trans (min_le_right _ _))).trans ?_
    gcongr
    exact le_max_right _ _

end TauCeti.SymplecticForm
