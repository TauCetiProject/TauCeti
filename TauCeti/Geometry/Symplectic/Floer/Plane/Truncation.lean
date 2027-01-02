/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Curvature
public import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Section
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ContDiff.CompactFamily
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.FDeriv.Congr
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Geometry.Symplectic.Floer.Plane.End.Lift

/-!
# Truncating Floer data on a plane with a cylindrical end

Let `K` be a Hamiltonian perturbation and `J(z, y)` a family of endomorphisms of a symplectic vector
space `(V, ω)`, on the plane, which on the cylindrical end are `H(t) dt` and `J_e(t, y)`. The
nonlinear Floer operator between Sobolev spaces is differentiable when the data and their
derivatives in the target point `y` are bounded, uniformly in the domain point `z`, in the
orthonormal frame of the cylindrical metric. General smooth data are not bounded in `y`. For
solutions with values in a compact set `B` only the data near `B` matter, so they can be multiplied
by a cutoff function of `y`.

* `TauCeti.SymplecticForm.exists_planeData_eventually_nhdsSet_eq_and_bounds` gives data that agree
  with the given ones for `y` near `B` and satisfy the uniform bounds. Over a disc in the domain the
  bounds hold by compactness. On the end, the form `dt` has components bounded by `1` in the
  orthonormal frame, so the data there run through a compact family as well.
* `TauCeti.SymplecticForm.exists_forall_planeFamily_eq_mul_of_exp_lt_norm`: far out on the end, the
  data of a family with a fixed end are `J_e(t, y)`, `a H(t, y)` and `b H(t, y)`, with `t ∈ [0, 1]`
  and with `a`, `b` bounded by `1` in the orthonormal frame, independently of the parameter.
* `TauCeti.SymplecticForm.exists_almostComplexStructure_eventually_nhdsSet_eq_and_bounds` does the
  same as the first point for almost complex structures `J(z, y)`, which a cutoff function `χ` would
  not keep almost complex. They are composed with `y ↦ χ(y) y` instead, and only the Hamiltonian is
  multiplied by `χ`.
* By `TauCeti.SymplecticForm.floerConformalW1pOperator_congr_data_of_eventuallyEq`, data which
  agree near the values of a map have the same linearized operator along it, so the linearized
  operator of the truncated data is the original one.

The counterpart for data that depend only on `t` is in
`TauCeti.Geometry.Symplectic.Floer.Linearization.Truncation`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 3, on the Fredholm description of moduli spaces, and
  Chapter 10, on uniform estimates.
-/

public section

open Filter Function Set Topology
open TauCeti.Complex (realChart contDiff_realChart)
open TauCeti.ConformalSobolev
open scoped ENNReal NNReal

namespace TauCeti.SymplecticForm

open Floer Floer.PSSPlane

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [NormedSpace ℝ V] in
/-- The angular form of the end, in the orthonormal frame of the cylindrical weight, is bounded by
`1` off the unit disc. -/
private theorem abs_inv_sqrt_cylindricalWeight_mul_endAngularForm_le {z : ℝ × ℝ}
    (hz : 1 ≤ ‖Complex.equivRealProdCLM.symm z‖) {v : ℂ} (hv : ‖v‖ ≤ 1) :
    |(√(cylindricalWeight z))⁻¹ * positive.endAngularForm (Complex.equivRealProdCLM.symm z) v| ≤
      1 := by
  set w := Complex.equivRealProdCLM.symm z
  have h1 : (√(cylindricalWeight z))⁻¹ ≤ 2 * ‖w‖ := by
    linarith [inv_sqrt_cylindricalWeight_le z]
  have h2 : |positive.endAngularForm w v| ≤ (2 * Real.pi * ‖w‖)⁻¹ := by
    rw [endAngularForm_apply]
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [norm_mul, norm_inv, norm_mul, Complex.norm_real, endSign_positive, mul_one,
      Real.norm_of_nonneg Real.two_pi_pos.le]
    exact mul_le_of_le_one_right (by positivity) hv
  rw [abs_mul, abs_of_nonneg (by positivity)]
  calc _ ≤ 2 * ‖w‖ * (2 * Real.pi * ‖w‖)⁻¹ := by gcongr
    _ = Real.pi⁻¹ := by field_simp
    _ ≤ 1 := inv_le_one_of_one_le₀ (one_le_two.trans Real.two_le_pi)

/-- The bounds of a map, of its derivative and of the Lipschitz constant of the derivative persist
when the constant grows. -/
private theorem bounds_mono {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {C C' : ℝ≥0} (h : C ≤ C')
    (hf : (∀ y, ‖f y‖ ≤ C) ∧ (∀ y, ‖fderiv ℝ f y‖ ≤ C) ∧ LipschitzWith C (fderiv ℝ f)) :
    (∀ y, ‖f y‖ ≤ C') ∧ (∀ y, ‖fderiv ℝ f y‖ ≤ C') ∧ LipschitzWith C' (fderiv ℝ f) :=
  ⟨fun y ↦ (hf.1 y).trans h, fun y ↦ (hf.2.1 y).trans h, hf.2.2.weaken h⟩

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- **The data on the end of the plane form a compact family.** For `p ∈ O` let `K_p` be `H(t) dt`
beyond the height `T₀` of the end of the positive plane, for a one-periodic Hamiltonian `H`, and let
`J_p(z, y)`, read in the end lift, be `J_e(t, y)` there. At the points `z` of the end of height
above `max T₀ 2` the components of `K_p` are `a H(t, y)` and `b H(t, y)`, and `J_p(z, y)` is
`J_e(t, y)`, for some `t ∈ [0, 1]` and for numbers `a` and `b`, the components of `dt`, which in the
orthonormal frame of the cylindrical weight are at most one in absolute value. None of these depends
on `p`. -/
theorem exists_forall_planeFamily_eq_mul_of_exp_lt_norm {P X : Type*} {O : Set P}
    {K : P → ℂ → V → ℂ →L[ℝ] ℝ} {H : ℝ → V → ℝ} {T₀ : ℝ} {J : P → ℝ × ℝ → X} {Je : ℝ → X}
    (hKH : ∀ p ∈ O, ∀ w x, w ≠ 0 → T₀ ≤ (positive.endCoord w).re →
      K p w x = H (positive.endCoord w).im x • positive.endAngularForm w)
    (hH : Periodic H 1)
    (hJeq : ∀ p ∈ O, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
      J p (realChart positive.cylindricalEndLift ζ) = Je ζ.2) {z : ℝ × ℝ}
    (hz : Real.exp (2 * Real.pi * max T₀ 2) < ‖Complex.equivRealProdCLM.symm z‖) :
    ∃ t ∈ Icc (0 : ℝ) 1, ∃ a b : ℝ,
      |(√(cylindricalWeight z))⁻¹ * a| ≤ 1 ∧ |(√(cylindricalWeight z))⁻¹ * b| ≤ 1 ∧
        ∀ p ∈ O, J p z = Je t ∧
          (∀ y, K p (Complex.equivRealProdCLM.symm z) y 1 = a * H t y) ∧
          ∀ y, K p (Complex.equivRealProdCLM.symm z) y Complex.I = b * H t y := by
  obtain ⟨ζ, hζ, hζt, rfl⟩ := positive.exists_realChart_cylindricalEndLift_eq hz
  rw [endSign_positive, one_mul] at hζ
  have hζ₀ := (le_max_left T₀ 2).trans hζ.le
  have hn : 1 ≤ ‖Complex.equivRealProdCLM.symm (realChart positive.cylindricalEndLift ζ)‖ :=
    (Real.one_le_exp (by positivity)).trans hz.le
  set w := Complex.equivRealProdCLM.symm (realChart positive.cylindricalEndLift ζ)
  have hK (p) (hp : p ∈ O) (v : ℂ) (y : V) : K p w y v = positive.endAngularForm w v * H ζ.2 y := by
    have hHk : H (positive.endCoord w).im = H ζ.2 := by
      rw [show w = _ from TauCeti.Complex.equivRealProdCLM_symm_realChart _ _,
        apply_im_endCoord_cylindricalEndLift hH, Complex.equivRealProdCLM_symm_apply_im]
    have hw0 : w ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans_le hn)
    rw [hKH p hp _ y hw0 (by rwa [re_endCoord_realChart_cylindricalEndLift]), hHk,
      _root_.smul_apply, smul_eq_mul, mul_comm]
  exact ⟨ζ.2, Ico_subset_Icc_self hζt, _, _,
    abs_inv_sqrt_cylindricalWeight_mul_endAngularForm_le hn (v := 1) (by simp),
    abs_inv_sqrt_cylindricalWeight_mul_endAngularForm_le hn (v := Complex.I) (by simp),
    fun p hp ↦ ⟨hJeq p hp ζ hζ₀, hK p hp 1, hK p hp Complex.I⟩⟩

variable [FiniteDimensional ℝ V]

variable {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : ℝ → V → ℝ} {T₀ : ℝ} {J : ℝ × ℝ → V → V →L[ℝ] V}
  {Je : ℝ → V → V →L[ℝ] V} {B : Set V} {χ : V → ℝ}

/-- **The truncated zeroth-order term on the end.** Far out on the end, the zeroth-order term of the
data multiplied by a function `χ` of the target point is
`-a X_{χ H_t}(y) - χ(y) J_e(t, y) (b X_{χ H_t}(y))` for two numbers `a`, `b ∈ [-1, 1]`, the
components of `ρ^(-1/2) dt`, and `t ∈ [0, 1]`. -/
private theorem exists_floerConformalZerothOrder_eq_of_exp_lt_norm (ω : SymplecticForm V)
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ (positive.endCoord w).re →
      K w x = H (positive.endCoord w).im x • positive.endAngularForm w)
    (hH : Periodic H 1)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    (χ : V → ℝ) {z : ℝ × ℝ}
    (hz : Real.exp (2 * Real.pi * max T₀ 2) < ‖Complex.equivRealProdCLM.symm z‖) :
    ∃ q : (ℝ × ℝ) × ℝ, q ∈ (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1 ∧ J z = Je q.2 ∧
      ω.floerConformalZerothOrder cylindricalWeight (fun z y ↦ χ y • J z y)
          (fun z y ↦ χ y * K (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ χ y * K (Complex.equivRealProdCLM.symm z) y Complex.I) z =
        fun y ↦ -(q.1.1 • ω.hamiltonianVectorField (fun y ↦ χ y * H q.2 y) y) -
          χ y • Je q.2 y (q.1.2 • ω.hamiltonianVectorField (fun y ↦ χ y * H q.2 y) y) := by
  obtain ⟨t, ht, a, b, ha, hb, h⟩ := exists_forall_planeFamily_eq_mul_of_exp_lt_norm (O := univ)
    (K := fun _ : Unit ↦ K) (J := fun _ ↦ J) (fun _ _ ↦ hKH) hH (fun _ _ ↦ hJeq) hz
  obtain ⟨hJt, hs, hk⟩ := h () (mem_univ _)
  refine ⟨(((√(cylindricalWeight z))⁻¹ * a, (√(cylindricalWeight z))⁻¹ * b), t),
    ⟨⟨abs_le.1 ha, abs_le.1 hb⟩, ht⟩, hJt, funext fun y ↦ ?_⟩
  rw [ω.floerConformalZerothOrder_eq_of_eq_const_mul cylindricalWeight _ (k := fun y ↦ χ y * H t y)
    (a := a) (b := b) (funext fun y ↦ by rw [hs]; ring) (funext fun y ↦ by rw [hk]; ring)]
  simp only [hJt, _root_.smul_apply]

/-- The model terms of
`TauCeti.SymplecticForm.exists_floerConformalZerothOrder_eq_of_exp_lt_norm` are a compact family of
`C²` maps with supports in one compact set, so they are uniformly bounded with their derivatives. -/
private theorem exists_forall_bounds_end (ω : SymplecticForm V) (hH : ContDiff ℝ 3 (uncurry H))
    (hJe : ContDiff ℝ 2 (uncurry Je)) (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ) :
    ∃ C : ℝ≥0, ∀ q ∈ (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1,
      letI g : V → V := fun y ↦ -(q.1.1 • ω.hamiltonianVectorField (fun y ↦ χ y * H q.2 y) y) -
        χ y • Je q.2 y (q.1.2 • ω.hamiltonianVectorField (fun y ↦ χ y * H q.2 y) y)
      (∀ y, ‖g y‖ ≤ C) ∧ (∀ y, ‖fderiv ℝ g y‖ ≤ C) ∧ LipschitzWith C (fderiv ℝ g) := by
  have hχ2 := hχ.of_le (show (2 : WithTop ℕ∞) ≤ 3 by norm_num)
  have hHχ : ContDiff ℝ 3 (uncurry fun t y ↦ χ y * H t y) := (hχ.comp contDiff_snd).mul hH
  have hX : ContDiff ℝ 2 fun q : ((ℝ × ℝ) × ℝ) × V ↦
      ω.hamiltonianVectorField (fun y ↦ χ y * H q.1.2 y) q.2 :=
    (ω.contDiff_hamiltonianVectorField_uncurry (n := 2) (hHχ.of_le (by norm_num))).comp
      (contDiff_fst.snd.prodMk contDiff_snd)
  have hJq : ContDiff ℝ 2 fun q : ((ℝ × ℝ) × ℝ) × V ↦ Je q.1.2 q.2 :=
    hJe.comp (contDiff_fst.snd.prodMk contDiff_snd)
  have hg : ContDiff ℝ 2 (uncurry fun (q : (ℝ × ℝ) × ℝ) y ↦
      -(q.1.1 • ω.hamiltonianVectorField (fun y ↦ χ y * H q.2 y) y) -
        χ y • Je q.2 y (q.1.2 • ω.hamiltonianVectorField (fun y ↦ χ y * H q.2 y) y)) :=
    (contDiff_fst.fst.fst.smul hX).neg.sub ((hχ2.comp contDiff_snd).smul
      (hJq.clm_apply (contDiff_fst.fst.snd.smul hX)))
  refine hg.exists_forall_norm_le_and_lipschitzWith_fderiv_of_isCompact
    ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc) hχc.isCompact fun q _ y hy ↦ ?_
  rw [ω.hamiltonianVectorField_eq_zero_of_notMem_tsupport fun h ↦ hy (tsupport_mul_subset_left h),
    smul_zero, smul_zero, map_zero, smul_zero, neg_zero, sub_zero]

/-- **Truncated Floer data on a plane with a cylindrical end.** Let `K` be a perturbation of class
`C³` which is `H(t) dt` beyond the height `T₀` of the end, for a one-periodic Hamiltonian `H`, and
let `J(z, y)` be a `C²` family of endomorphisms which beyond `T₀`, read in the end lift, is
`J_e(t, y)`. For a compact set `B` there are data `J'`, `K_s'`, `K_t'` of the same regularity that
agree with `J` and the components of `K` for `y` near `B` and all `z`, and for which `J'`, its
derivative in `y`, and the derivative in `y` of the zeroth-order term of the Floer operator, in the
orthonormal frame of the cylindrical weight, are bounded, with derivatives Lipschitz in `y`, by a
constant that does not depend on `z`. The truncated `J'` is a family of endomorphisms, which are
complex structures only near `B` when the `J(z, y)` are. -/
theorem exists_planeData_eventually_nhdsSet_eq_and_bounds (ω : SymplecticForm V)
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ (positive.endCoord w).re →
      K w x = H (positive.endCoord w).im x • positive.endAngularForm w)
    (hH : Periodic H 1)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    (hKs : ContDiff ℝ 3 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1))
    (hKt : ContDiff ℝ 3 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I))
    (hJ : ContDiff ℝ 2 (uncurry J)) (hB : IsCompact B) :
    ∃ (J' : ℝ × ℝ → V → V →L[ℝ] V) (Ks' Kt' : ℝ × ℝ → V → ℝ), ContDiff ℝ 2 (uncurry J') ∧
      ContDiff ℝ 3 (uncurry Ks') ∧ ContDiff ℝ 3 (uncurry Kt') ∧
      (∀ᶠ y in 𝓝ˢ B, ∀ z, J' z y = J z y ∧ Ks' z y = K (Complex.equivRealProdCLM.symm z) y 1 ∧
        Kt' z y = K (Complex.equivRealProdCLM.symm z) y Complex.I) ∧
      ∃ C : ℝ≥0, (∀ z y, ‖J' z y‖ ≤ C) ∧ (∀ z y, ‖fderiv ℝ (J' z) y‖ ≤ C) ∧
        (∀ z, LipschitzWith C (fderiv ℝ (J' z))) ∧
        (∀ z y, ‖fderiv ℝ (ω.floerConformalZerothOrder cylindricalWeight J' Ks' Kt' z) y‖ ≤ C) ∧
        ∀ z, LipschitzWith C
          (fderiv ℝ (ω.floerConformalZerothOrder cylindricalWeight J' Ks' Kt' z)) := by
  obtain ⟨χ, hχs, -, hχ1, hχc, -⟩ := hB.exists_contDiff_cutoff_eventuallyEq_one isOpen_univ
    (subset_univ B)
  have hχ (m : ℕ∞) : ContDiff ℝ m χ := hχs.of_le (mod_cast le_top)
  have hHs : ContDiff ℝ 3 (uncurry H) := contDiff_uncurry_of_forall_eq_smul_endAngularForm
    (p := positive) (T₀ := T₀) (by simpa using hKH) hH hKs hKt
  have hJe : ContDiff ℝ 2 (uncurry Je) := contDiff_uncurry_of_comp_eq (U := univ) hJ.contDiffOn
    ((contDiff_realChart positive.contDiff_cylindricalEndLift).comp
      (contDiff_const.prodMk contDiff_id)) (fun _ ↦ trivial) fun t ↦ hJeq (T₀, t) le_rfl
  set J' : ℝ × ℝ → V → V →L[ℝ] V := fun z y ↦ χ y • J z y
  set Kv : ℂ → ℝ × ℝ → V → ℝ := fun v z y ↦ χ y * K (Complex.equivRealProdCLM.symm z) y v
  have hχ0 {y : V} (hy : y ∉ tsupport χ) : χ y = 0 := image_eq_zero_of_notMem_tsupport hy
  have hJ' : ContDiff ℝ 2 (uncurry J') := ((hχ 2).comp contDiff_snd).smul hJ
  have hK' (v : ℂ) (h : ContDiff ℝ 3
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x v)) :
      ContDiff ℝ 3 (uncurry (Kv v)) := ((hχ 3).comp contDiff_snd).mul h
  have hG := ω.contDiff_uncurry_floerConformalZerothOrder contDiff_cylindricalWeight
    (fun z ↦ isWeight_cylindricalWeight.pos z (mem_univ z)) hJ' (hK' 1 hKs) (hK' Complex.I hKt)
  set G := ω.floerConformalZerothOrder cylindricalWeight J' (Kv 1) (Kv Complex.I)
  -- On a disc the data are those of a compact family.
  have hDc := isCompact_setOf_norm_equivRealProdCLM_symm_le (Real.exp (2 * Real.pi * max T₀ 2))
  obtain ⟨C₁, hC₁⟩ := hJ'.exists_forall_norm_le_and_lipschitzWith_fderiv_of_isCompact hDc
    hχc.isCompact fun z _ y hy ↦ by simp only [J', hχ0 hy, zero_smul]
  obtain ⟨C₂, hC₂⟩ := hG.exists_forall_norm_le_and_lipschitzWith_fderiv_of_isCompact hDc
    hχc.isCompact fun z _ _ ↦ ω.floerConformalZerothOrder_mul_eq_zero _ J' _ _ z
  -- On the end they only depend on the angular coordinate and on two bounded factors.
  obtain ⟨C₃, hC₃⟩ := ContDiff.exists_forall_norm_le_and_lipschitzWith_fderiv_of_isCompact
    (f := fun t y ↦ χ y • Je t y) (((hχ 2).comp contDiff_snd).smul hJe)
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)) hχc.isCompact fun z _ y hy ↦ by
      simp only [hχ0 hy, zero_smul]
  obtain ⟨C₄, hC₄⟩ := ω.exists_forall_bounds_end hHs hJe (hχ 3) hχc
  have hall (z : ℝ × ℝ) := by
    by_cases hz : ‖Complex.equivRealProdCLM.symm z‖ ≤ Real.exp (2 * Real.pi * max T₀ 2)
    · exact And.intro (bounds_mono (C' := (C₁ ⊔ C₂) ⊔ (C₃ ⊔ C₄))
        (le_sup_left.trans le_sup_left) (hC₁ z hz))
        (bounds_mono (C' := (C₁ ⊔ C₂) ⊔ (C₃ ⊔ C₄)) (le_sup_right.trans le_sup_left) (hC₂ z hz))
    · obtain ⟨q, hq, hJq, hGq⟩ := ω.exists_floerConformalZerothOrder_eq_of_exp_lt_norm hKH hH hJeq
        χ (not_le.1 hz)
      have hJ'q : J' z = fun y ↦ χ y • Je q.2 y := by simp only [J', hJq]
      have hGq' : G z = _ := hGq
      exact ⟨hJ'q ▸ bounds_mono (le_sup_left.trans le_sup_right) (hC₃ q.2 hq.2),
        hGq' ▸ bounds_mono (le_sup_right.trans le_sup_right) (hC₄ q hq)⟩
  exact ⟨J', Kv 1, Kv Complex.I, hJ', hK' 1 hKs, hK' _ hKt,
    (eventually_nhdsSet_iff_forall.2 hχ1).mono fun y hy z ↦ by simp [J', Kv, hy],
    (C₁ ⊔ C₂) ⊔ (C₃ ⊔ C₄), fun z ↦ (hall z).1.1, fun z ↦ (hall z).1.2.1, fun z ↦ (hall z).1.2.2,
    fun z ↦ (hall z).2.2.1, fun z ↦ (hall z).2.2.2⟩

/-! ### Truncations through almost complex structures -/

/-- **Uniform bounds for data that are constant off a compact set.** Let `H` be a one-periodic
Hamiltonian of class `C³` and `J(z, y)` a `C²` family on the positive PSS plane which beyond the
height `T₀` of the end, read in the end lift, is `J_e(t, y)`. If off a compact set `D ∋ 0` the maps
`J(z, ·)` are constant and the zeroth-order term of the Floer operator with the perturbation of the
plane given by `H` vanishes, then `J`, its derivative in `y`, and the derivative in `y` of that
zeroth-order term are bounded, with derivatives Lipschitz in `y`, uniformly in `z`. They agree near
`D` with the truncated data of
`TauCeti.SymplecticForm.exists_planeData_eventually_nhdsSet_eq_and_bounds`, whose bounds carry
over. -/
private theorem exists_bounds_of_eq_off_isCompact (ω : SymplecticForm V)
    {J : ℝ × ℝ → V → V →L[ℝ] V} {Je : ℝ → V → V →L[ℝ] V} (hH : Periodic H 1)
    (hHs : ContDiff ℝ 3 (uncurry H))
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    (hJ : ContDiff ℝ 2 (uncurry J)) {D : Set V} (hD : IsCompact D) (h0 : (0 : V) ∈ D)
    (hJ0 : ∀ z, ∀ y ∉ D, J z y = J z 0)
    (hG0 : ∀ z, ∀ y ∉ D, ω.floerConformalZerothOrder cylindricalWeight J
      (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y Complex.I) z y = 0) :
    ∃ C : ℝ≥0,
      letI G := ω.floerConformalZerothOrder cylindricalWeight J
        (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y Complex.I)
      (∀ z y, ‖J z y‖ ≤ C) ∧ (∀ z y, ‖fderiv ℝ (J z) y‖ ≤ C) ∧
        (∀ z, LipschitzWith C (fderiv ℝ (J z))) ∧ (∀ z y, ‖fderiv ℝ (G z) y‖ ≤ C) ∧
        ∀ z, LipschitzWith C (fderiv ℝ (G z)) := by
  set Kv : ℂ → ℝ × ℝ → V → ℝ :=
    fun v z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y v
  have hK (v : ℂ) : ContDiff ℝ 3 (uncurry (Kv v)) := contDiff_uncurry_perturbation hH hHs v
  obtain ⟨J₂, Ks₂, Kt₂, -, -, -, hD₂, C, hC, hC₁, hC₂, hC₃, hC₄⟩ :=
    ω.exists_planeData_eventually_nhdsSet_eq_and_bounds (T₀ := max T₀ 2)
      (K := positive.perturbation H) (J := J) (Je := Je)
      (fun w y _ hw ↦ perturbation_eq_smul_endAngularForm
        (by simpa using (le_max_right _ _).trans hw) y) hH
      (fun ζ hζ ↦ hJeq ζ ((le_max_left _ _).trans hζ)) (hK 1) (hK Complex.I) hJ hD
  have hJD (z : ℝ × ℝ) : J z =ᶠ[𝓝ˢ D] J₂ z := hD₂.mono fun y hy ↦ (hy z).1.symm
  have hGD (z : ℝ × ℝ) : ω.floerConformalZerothOrder cylindricalWeight J (Kv 1) (Kv Complex.I) z
      =ᶠ[𝓝ˢ D] ω.floerConformalZerothOrder cylindricalWeight J₂ Ks₂ Kt₂ z :=
    hD₂.eventually_nhdsSet.mono fun y hy ↦ by
      simp only [floerConformalZerothOrder_def, floerZerothOrder_def, (hy.self_of_nhds z).1,
        ω.hamiltonianVectorField_congr_of_eventuallyEq (hy.mono fun _ h ↦ (h z).2.1),
        ω.hamiltonianVectorField_congr_of_eventuallyEq (hy.mono fun _ h ↦ (h z).2.2), Kv]
  refine ⟨C, fun z y ↦ ?_,
    fun z ↦ (hJD z).norm_fderiv_le_of_isClosed hD.isClosed (hJ0 z) (hC₁ z),
    fun z ↦ (hJD z).lipschitzWith_fderiv_of_isClosed hD.isClosed (hJ0 z) (hC₂ z),
    fun z ↦ (hGD z).norm_fderiv_le_of_isClosed hD.isClosed (hG0 z) (hC₃ z),
    fun z ↦ (hGD z).lipschitzWith_fderiv_of_isClosed hD.isClosed (hG0 z) (hC₄ z)⟩
  have h (y : V) (hy : y ∈ D) : ‖J z y‖ ≤ C := (hD₂.self_of_nhdsSet y hy z).1 ▸ hC z y
  by_cases hy : y ∈ D
  · exact h y hy
  · exact (congrArg norm (hJ0 z y hy)).trans_le (h 0 h0)

/-- **Truncated Floer data that remain almost complex.** Let `H` be a one-periodic Hamiltonian of
class `C³` and `J(z, y)` a `C²` family of almost complex structures on the positive PSS plane which
beyond the height `T₀` of the end, read in the end lift, is `J_e(t, y)`. For a compact set `B` there
are families `J'`, `J_e'` of almost complex structures and a one-periodic Hamiltonian `H'`, of the
same regularity and in the same relation beyond `T₀`, that agree with `J`, `J_e` and `H` for `y`
near `B`, and for which `J'`, its derivative in `y`, and the derivative in `y` of the zeroth-order
term of the Floer operator with the perturbation of the plane given by `H'`, in the orthonormal
frame of the cylindrical weight, are bounded, with derivatives Lipschitz in `y`, uniformly in `z`.

Unlike in `TauCeti.SymplecticForm.exists_planeData_eventually_nhdsSet_eq_and_bounds`, the structures
are not multiplied by a cutoff function `χ` but composed with the map `y ↦ χ(y) y`, so that they
remain almost complex. -/
theorem exists_almostComplexStructure_eventually_nhdsSet_eq_and_bounds (ω : SymplecticForm V)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V}
    (hH : Periodic H 1) (hHs : ContDiff ℝ 3 (uncurry H))
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    (hJ : ContDiff ℝ 2 (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap))
    (hB : IsCompact B) :
    ∃ (J' : ℝ × ℝ → V → AlmostComplexStructure V) (Je' : ℝ → V → AlmostComplexStructure V)
      (H' : ℝ → V → ℝ),
      ContDiff ℝ 2 (uncurry fun z y ↦ (J' z y).toLinearMap.toContinuousLinearMap) ∧
      ContDiff ℝ 3 (uncurry H') ∧ Periodic H' 1 ∧
      (∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J' (realChart positive.cylindricalEndLift ζ) = Je' ζ.2) ∧
      (∀ᶠ y in 𝓝ˢ B, (∀ z, J' z y = J z y) ∧ ∀ t, Je' t y = Je t y ∧ H' t y = H t y) ∧
      ∃ C : ℝ≥0,
        letI Jc : ℝ × ℝ → V → V →L[ℝ] V := fun z y ↦ (J' z y).toLinearMap.toContinuousLinearMap
        letI G := ω.floerConformalZerothOrder cylindricalWeight Jc
          (fun z y ↦ positive.perturbation H' (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ positive.perturbation H' (Complex.equivRealProdCLM.symm z) y Complex.I)
        (∀ z y, ‖Jc z y‖ ≤ C) ∧ (∀ z y, ‖fderiv ℝ (Jc z) y‖ ≤ C) ∧
          (∀ z, LipschitzWith C (fderiv ℝ (Jc z))) ∧ (∀ z y, ‖fderiv ℝ (G z) y‖ ≤ C) ∧
          ∀ z, LipschitzWith C (fderiv ℝ (G z)) := by
  obtain ⟨χ, hχs, -, hχ1, hχc, -⟩ := hB.exists_contDiff_cutoff_eventuallyEq_one isOpen_univ
    (subset_univ B)
  have hχ (m : ℕ∞) : ContDiff ℝ m χ := hχs.of_le (mod_cast le_top)
  set Jc : ℝ × ℝ → V → V →L[ℝ] V :=
    fun z y ↦ (J z (χ y • y)).toLinearMap.toContinuousLinearMap
  set H' : ℝ → V → ℝ := fun t y ↦ χ y * H t y
  have hJc : ContDiff ℝ 2 (uncurry Jc) :=
    hJ.comp (contDiff_fst.prodMk (((hχ 2).comp contDiff_snd).smul contDiff_snd))
  have hH's : ContDiff ℝ 3 (uncurry H') := ((hχ 3).comp contDiff_snd).mul hHs
  have hH' : Periodic H' 1 := fun t ↦ by simp only [H', hH t]
  -- Off the compact set `D` the structures `J(z, χ(y) y)` are constant and `χ H` vanishes.
  set D : Set V := insert 0 (tsupport χ)
  have hoff {y : V} (hy : y ∉ D) : y ∉ tsupport χ := fun h ↦ hy (mem_insert_of_mem _ h)
  obtain ⟨C, hC⟩ := ω.exists_bounds_of_eq_off_isCompact (T₀ := T₀)
    (Je := fun t y ↦ (Je t (χ y • y)).toLinearMap.toContinuousLinearMap) hH' hH's
    (fun ζ hζ ↦ by simp only [Jc, hJeq ζ hζ]) hJc (hχc.isCompact.insert 0) (mem_insert _ _)
    (fun z y hy ↦ by
      simp only [Jc, image_eq_zero_of_notMem_tsupport (hoff hy), zero_smul, smul_zero])
    fun z y hy ↦ by
      have hK (v : ℂ) : (fun z y ↦ positive.perturbation H' (Complex.equivRealProdCLM.symm z) y v) =
          fun z y ↦ χ y * positive.perturbation H (Complex.equivRealProdCLM.symm z) y v := by
        funext z y
        simp only [H', perturbation_def, _root_.smul_apply, smul_eq_mul]
        ring
      rw [hK, hK]
      exact ω.floerConformalZerothOrder_mul_eq_zero _ Jc _ _ z (hoff hy)
  refine ⟨fun z y ↦ J z (χ y • y), fun t y ↦ Je t (χ y • y), H', hJc, hH's, hH',
    fun ζ hζ ↦ by simp only [hJeq ζ hζ], (eventually_nhdsSet_iff_forall.2 hχ1).mono fun y hy ↦ ?_,
    C, hC⟩
  simp [H', hy]

end TauCeti.SymplecticForm
