/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.ChangeOfVariables.Affine
public import TauCeti.Examples.Analysis.Sobolev.Wkp.Interval.SquareBoundaryValues

/-!
# Affine scaling under `F(x) = 2x + 1` on intervals

On the Euclidean line `ℝ¹ = EuclideanSpace ℝ (Fin 1)`, the affine map `F(x) = 2x + 1` has linear
part `B = 2`, with `‖B‖ = 2`, `‖B⁻¹‖ = 1/2` and `det B = 2`, and it maps `(0, 1)` onto `(1, 3)`.
This file follows Sobolev functions and polynomials through the pullback `u ↦ u ∘ F`, from
`W^{k,p}(1, 3)` to `W^{k,p}(0, 1)`.

* **Affine scaling is exact in one dimension.** The general scaling bounds
  `|u ∘ F|_{j,p} ≤ ‖B‖^j |det B|^{-1/p} |u|_{j,p}` and
  `|u|_{j,p} ≤ ‖B⁻¹‖^j |det B|^{1/p} |u ∘ F|_{j,p}` (`TauCeti.Wkp.exists_affine_scaling`) combine,
  since `‖B‖ ‖B⁻¹‖ = 1`, into the equality `|u ∘ F|_{j,p} = 2^j 2^{-1/p} |u|_{j,p}` for every
  `u ∈ W^{k,p}(1, 3)`, every `j ≤ k` and every `1 ≤ p ≤ ∞`, with exponent `0` at `p = ∞`
  (`TauCeti.Examples.IntervalAffineScaling.seminorm_pullbackL`).
* **The coordinate function.** For `u = x` in `W^{1,p}(1, 3)`, the pullback is `2x + 1`. Computed
  directly, `|x|_{1,p} = 2^{1/p}` and `|2x + 1|_{1,p} = 2`, so at `p = ∞` the scaling reads
  `2 = 2 · 1`, the exponent-zero convention. At `p = 2`, `|x|_{0,2} = √(26/3)` and
  `|2x + 1|_{0,2} = √(13/3) = 2^{-1/2} √(26/3)`, while `|2x + 1|_{1,2} = 2 = 2 · 2^{-1/2} · √2`.
* **Polynomials.** The pullback of the Sobolev class of a polynomial `q` of degree at most `m` is
  the class of the polynomial `q ∘ F` of degree at most `m`
  (`TauCeti.Examples.IntervalAffineScaling.pullbackL_polynomialL`). For `q = x²`,
  `q ∘ F = 4x² + 4x + 1`, still of degree exactly `2`: it is not affine.

## References

* P. G. Ciarlet, *The Finite Element Method for Elliptic Problems*, SIAM, 2002, §3.1.
-/

public section

noncomputable section

open MeasureTheory Set TauCeti.PDE
open scoped ENNReal

namespace TauCeti.Examples.IntervalAffineScaling

open Wkp

/-! ### The affine map `F(x) = 2x + 1` -/

/-- Multiplication by `2` on the line `ℝ¹`, the linear part of `F(x) = 2x + 1`. -/
def scaleL : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : ℝ) two_ne_zero)

/-- `B x = 2 x`. -/
@[simp]
theorem scaleL_apply (x : EuclideanSpace ℝ (Fin 1)) : scaleL x = (2 : ℝ) • x := by
  simp [scaleL, Units.smul_def]

/-- `B⁻¹ x = x / 2`. -/
@[simp]
theorem scaleL_symm_apply (x : EuclideanSpace ℝ (Fin 1)) : scaleL.symm x = (1 / 2 : ℝ) • x := by
  rw [ContinuousLinearEquiv.symm_apply_eq, scaleL_apply, smul_smul]
  norm_num

/-- The linear part of `F` is `2` times the identity. -/
theorem coe_scaleL :
    (scaleL : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) =
      (2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
  ext1 x
  simp

/-- `‖B‖ = 2`. -/
theorem norm_scaleL : ‖(scaleL : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))‖ = 2 := by
  rw [coe_scaleL, norm_smul, ContinuousLinearMap.norm_id]
  norm_num

/-- `‖B⁻¹‖ = 1/2`. -/
theorem norm_scaleL_symm :
    ‖(scaleL.symm : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))‖ = 1 / 2 := by
  have h : (scaleL.symm : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) =
      (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
    ext1 x
    simp
  rw [h, norm_smul, ContinuousLinearMap.norm_id]
  norm_num

/-- `det B = 2`. -/
theorem det_scaleL :
    (scaleL : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)).det = 2 := by
  rw [coe_scaleL, ContinuousLinearMap.det]
  simp [LinearMap.det_smul]

/-- The coordinate of `F x` is `2 x + 1`. -/
theorem scaleL_add_lineEquiv_one_apply_zero (x : EuclideanSpace ℝ (Fin 1)) :
    (scaleL x + lineEquiv 1) 0 = 2 * x 0 + 1 := by
  simp

/-- `F` pulls the interval `(a, b)` back to `((a - 1) / 2, (b - 1) / 2)`. -/
theorem preimage_intervalDomain (a b : ℝ) :
    (fun x => scaleL x + lineEquiv 1) ⁻¹' (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1))) =
      intervalDomain ((a - 1) / 2) ((b - 1) / 2) := by
  ext x
  simp only [mem_preimage, SetLike.mem_coe, mem_intervalDomain, mem_Ioo,
    scaleL_add_lineEquiv_one_apply_zero]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- `F` pulls `(1, 3)` back to `(0, 1)`. -/
theorem preimage_intervalDomain_one_three :
    (fun x => scaleL x + lineEquiv 1) ⁻¹' (intervalDomain 1 3 : Set (EuclideanSpace ℝ (Fin 1))) =
      intervalDomain 0 1 := by
  rw [preimage_intervalDomain]
  norm_num

/-- `F` maps `(0, 1)` into `(1, 3)`. -/
theorem mapsTo_intervalDomain :
    MapsTo (fun x => scaleL x + lineEquiv 1) (intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1)))
      (intervalDomain 1 3) := by
  rw [← preimage_intervalDomain_one_three]
  exact mapsTo_preimage _ _

/-- `F` as an affine equivalence of the line. -/
def affineEquiv : EuclideanSpace ℝ (Fin 1) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 1) :=
  scaleL.toLinearEquiv.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ _ (lineEquiv 1))

/-- The affine equivalence `TauCeti.Examples.IntervalAffineScaling.affineEquiv` is `F`. -/
@[simp]
theorem affineEquiv_apply (x : EuclideanSpace ℝ (Fin 1)) :
    affineEquiv x = scaleL x + lineEquiv 1 := by
  simp [affineEquiv, add_comm]

/-! ### Affine scaling of the Sobolev seminorms -/

variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- The pullback `u ↦ u ∘ F`, a continuous linear map `W^{k,p}(1, 3) → W^{k,p}(0, 1)`. -/
def pullbackL (k : ℕ) :
    Wkp volume (intervalDomain 1 3) p k →L[ℝ] Wkp volume (intervalDomain 0 1) p k :=
  compL (IsChangeOfVariables.continuousLinearEquiv_add (k := k) scaleL (lineEquiv 1)
    mapsTo_intervalDomain)

variable {p}

/-- The value of the pullback of `u` is `u ∘ F` almost everywhere on `(0, 1)`. -/
theorem value_pullbackL_ae {k : ℕ} (u : Wkp volume (intervalDomain 1 3) p k) :
    (value k (pullbackL p k u) : EuclideanSpace ℝ (Fin 1) → ℝ)
      =ᵐ[volume.restrict (intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1)))]
        fun x => value k u (scaleL x + lineEquiv 1) :=
  value_compL_ae _ u

/-- A class in `W^{k,p}(0, 1)` is the pullback of `u` exactly when its value is `u ∘ F` almost
everywhere. -/
theorem pullbackL_eq_iff {k : ℕ} (u : Wkp volume (intervalDomain 1 3) p k)
    (w : Wkp volume (intervalDomain 0 1) p k) :
    pullbackL p k u = w ↔
      (value k w : EuclideanSpace ℝ (Fin 1) → ℝ)
        =ᵐ[volume.restrict (intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1)))]
          fun x => value k u (scaleL x + lineEquiv 1) :=
  compL_eq_iff _ u w

/-- **Affine scaling under `F(x) = 2x + 1` is exact.** For every `u ∈ W^{k,p}(1, 3)` and `j ≤ k`,
`|u ∘ F|_{j,p} = 2^j 2^{-1/p} |u|_{j,p}` on `(0, 1)`, with `2^{-1/p} = 1` at `p = ∞`: the upper
and lower affine scaling bounds of `TauCeti.Wkp.exists_affine_scaling` coincide, because
`‖B‖ ‖B⁻¹‖ = 2 · (1/2) = 1`. -/
theorem seminorm_pullbackL {k : ℕ} (u : Wkp volume (intervalDomain 1 3) p k) (j : ℕ)
    (hj : j ≤ k) :
    seminorm k j hj (pullbackL p k u) = 2 ^ j * 2 ^ (-1 / p.toReal) * seminorm k j hj u := by
  obtain ⟨v, hv, hle, hge⟩ :=
    exists_affine_scaling scaleL (lineEquiv 1) preimage_intervalDomain_one_three.symm u
  obtain rfl : pullbackL p k u = v := (pullbackL_eq_iff u v).2 hv
  have hle := hle j hj
  have hge := hge j hj
  rw [norm_scaleL, det_scaleL, abs_two] at hle
  rw [norm_scaleL_symm, det_scaleL, abs_two] at hge
  have hc : (2 : ℝ) ^ j * 2 ^ (-1 / p.toReal) * ((1 / 2) ^ j * 2 ^ (1 / p.toReal)) = 1 := by
    rw [mul_mul_mul_comm, ← mul_pow, ← Real.rpow_add two_pos, neg_div, neg_add_cancel]
    norm_num
  refine hle.antisymm ?_
  calc 2 ^ j * 2 ^ (-1 / p.toReal) * seminorm k j hj u
      ≤ 2 ^ j * 2 ^ (-1 / p.toReal) *
          ((1 / 2) ^ j * 2 ^ (1 / p.toReal) * seminorm k j hj (pullbackL p k u)) := by
        gcongr
    _ = seminorm k j hj (pullbackL p k u) := by rw [← mul_assoc, hc, one_mul]

/-! ### Polynomials -/

/-- The pullback of the Sobolev class of a polynomial `q` of degree at most `m` is the Sobolev
class of the polynomial `q ∘ F`, also of degree at most `m`. -/
theorem pullbackL_polynomialL {k m : ℕ} (q : polynomialsDegLE (Fin 1) m) :
    pullbackL p k (polynomialL isBounded_intervalDomain k m q) =
      polynomialL isBounded_intervalDomain k m (affineEquiv.polynomialsDegLECongr m q) := by
  refine (pullbackL_eq_iff _ _).2 ((value_polynomialL_ae _ k m _).trans ?_)
  filter_upwards [(IsChangeOfVariables.continuousLinearEquiv_add (k := k) scaleL (lineEquiv 1)
    mapsTo_intervalDomain).ae_comp
      (P := fun y => (value k (polynomialL (mu := volume) (p := p) isBounded_intervalDomain k m q) :
        EuclideanSpace ℝ (Fin 1) → ℝ) y = (q : EuclideanSpace ℝ (Fin 1) → ℝ) y)
      (value_polynomialL_ae isBounded_intervalDomain k m q)] with x hx
  rw [hx, AffineEquiv.coe_polynomialsDegLECongr_apply, Function.comp_apply, affineEquiv_apply]

open UnitIntervalSquare (square coe_square) in
/-- The square pulled back along `F` is `4x² + 4x + 1`. -/
theorem coe_polynomialsDegLECongr_square :
    (affineEquiv.polynomialsDegLECongr 2 square : EuclideanSpace ℝ (Fin 1) → ℝ) =
      fun x => 4 * x 0 ^ 2 + 4 * x 0 + 1 := by
  ext x
  simp only [AffineEquiv.coe_polynomialsDegLECongr_apply, coe_square, Function.comp_apply,
    affineEquiv_apply, scaleL_add_lineEquiv_one_apply_zero]
  ring

/-- `4x² + 4x + 1` is not affine, so the square pulled back along `F` still has degree exactly
`2`. -/
theorem notMem_polynomialsDegLE_one_square_comp :
    (fun x : EuclideanSpace ℝ (Fin 1) => 4 * x 0 ^ 2 + 4 * x 0 + 1) ∉
      polynomialsDegLE (Fin 1) 1 := by
  rintro hmem
  obtain ⟨g, hg⟩ := mem_polynomialsDegLE_one_iff.1 hmem
  -- An affine function takes the average of its values at `± e₀` at `0`.
  have hsum : g (lineEquiv 1) + g (lineEquiv (-1)) = 2 * g 0 := by
    have hneg : lineEquiv (-1) = -lineEquiv 1 := by simp
    rw [hneg]
    conv_lhs => rw [g.decomp]
    simp only [Pi.add_apply, map_neg]
    ring
  rw [hg] at hsum
  norm_num at hsum

/-! ### The coordinate function -/

/-- The coordinate function `x ↦ x`, as a polynomial of degree at most `1` on `ℝ¹`. -/
def coord : polynomialsDegLE (Fin 1) 1 :=
  ⟨fun x => x 0, (coordinate_mem_polynomialsDegLE_iff (Fin 1) 1 0).2 le_rfl⟩

/-- The coordinate polynomial is the function `x ↦ x 0`. -/
@[simp]
theorem coe_coord : (coord : EuclideanSpace ℝ (Fin 1) → ℝ) = fun x => x 0 :=
  (rfl)

variable (p) in
/-- The coordinate function `x` as an element of `W^{1,p}(1, 3)`. -/
def coordClass : Wkp volume (intervalDomain 1 3) p 1 :=
  polynomialL isBounded_intervalDomain 1 1 coord

/-- The value of the class of `x` is `x` almost everywhere on `(1, 3)`. -/
theorem value_coordClass_ae :
    (value 1 (coordClass p) : EuclideanSpace ℝ (Fin 1) → ℝ)
      =ᵐ[volume.restrict (intervalDomain 1 3 : Set (EuclideanSpace ℝ (Fin 1)))]
        fun x => x 0 :=
  value_polynomialL_ae _ 1 1 coord

/-- The pullback of the coordinate function `x` along `F` is `2x + 1`. -/
theorem value_pullbackL_coordClass_ae :
    (value 1 (pullbackL p 1 (coordClass p)) : EuclideanSpace ℝ (Fin 1) → ℝ)
      =ᵐ[volume.restrict (intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1)))]
        fun x => 2 * x 0 + 1 := by
  rw [coordClass, pullbackL_polynomialL]
  refine (value_polynomialL_ae _ 1 1 _).trans (Filter.Eventually.of_forall fun x => ?_)
  simp

/-- On a nonempty interval `(a, b)`, a class whose value is the affine function `c x + d` has
order-one seminorm `|c| (b - a)^{1/p}`. -/
private theorem seminorm_one_of_value_ae_eq_affine {a b c d : ℝ} (hab : a < b) {k : ℕ}
    (hk : 1 ≤ k) {w : Wkp volume (intervalDomain a b) p k}
    (hw : (value k w : EuclideanSpace ℝ (Fin 1) → ℝ)
      =ᵐ[volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))]
        fun x => c * x 0 + d) :
    seminorm k 1 hk w = |c| * (b - a) ^ (1 / p.toReal) := by
  let g : ℝ → ℝ := fun t => c * t + d
  have hg : ContDiff ℝ 1 (g ∘ lineEquiv.symm) := by unfold g; fun_prop
  have he : (value k w : EuclideanSpace ℝ (Fin 1) → ℝ)
      =ᵐ[volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))]
        g ∘ lineEquiv.symm := by
    simpa only [Function.comp_def, lineEquiv_symm_apply, g] using hw
  have hnorm (x : EuclideanSpace ℝ (Fin 1)) :
      ‖iteratedFDeriv ℝ 1 (g ∘ lineEquiv.symm) x‖ = |c| := by
    rw [LinearIsometryEquiv.norm_iteratedFDeriv_comp_right,
      norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_one, Real.norm_eq_abs]
    congr 1
    simp [g]
  have hp : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hμ : volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1))) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero, volume_intervalDomain, ENNReal.ofReal_eq_zero, not_le]
    exact sub_pos.2 hab
  rw [seminorm_eq_lpNorm_of_contDiffOn hk w hg.contDiffOn he,
    ← lpNorm_norm (hg.continuous_iteratedFDeriv le_rfl).aestronglyMeasurable, funext hnorm,
    lpNorm_const hp hμ, measureReal_restrict_apply_univ,
    volume_real_intervalDomain_of_le hab.le, Real.norm_eq_abs, abs_abs, one_div]

/-- On an interval `(a, b)` with `a ≤ b`, a class of `W^{k,2}` whose value is the affine function
`c x + d` has squared order-zero seminorm
`∫_a^b (c t + d)² dt = c² (b³ - a³) / 3 + c d (b² - a²) + d² (b - a)`. -/
private theorem seminorm_zero_sq_of_value_ae_eq_affine {a b c d : ℝ} (hab : a ≤ b) {k : ℕ}
    {w : Wkp volume (intervalDomain a b) 2 k}
    (hw : (value k w : EuclideanSpace ℝ (Fin 1) → ℝ)
      =ᵐ[volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))]
        fun x => c * x 0 + d) :
    seminorm k 0 (Nat.zero_le k) w ^ 2 =
      c ^ 2 * (b ^ 3 - a ^ 3) / 3 + c * d * (b ^ 2 - a ^ 2) + d ^ 2 * (b - a) := by
  have hf : ContDiffOn ℝ 0 (fun x : EuclideanSpace ℝ (Fin 1) => c * x 0 + d)
      (intervalDomain a b) :=
    ((contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff).add
      contDiff_const).contDiffOn
  rw [seminorm_sq_eq_integral_norm_iteratedFDeriv_sq_of_contDiffOn _ w hf hw]
  simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, sq_abs]
  rw [setIntegral_intervalDomain (fun t => (c * t + d) ^ 2), ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hab]
  have expand (t : ℝ) : (c * t + d) ^ 2 = c ^ 2 * t ^ 2 + 2 * c * d * t + d ^ 2 := by ring
  simp only [expand]
  repeat' rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul _ (fun x : ℝ => x)]
  norm_num [integral_pow, integral_id]
  ring

/-- The order-one seminorm of `x` in `W^{1,p}(1, 3)` is `2^{1/p}`; it is `1` at `p = ∞`. -/
theorem seminorm_one_coordClass : seminorm 1 1 le_rfl (coordClass p) = 2 ^ (1 / p.toReal) := by
  rw [seminorm_one_of_value_ae_eq_affine (c := 1) (d := 0) (by norm_num) le_rfl
    (by simpa using value_coordClass_ae (p := p))]
  norm_num

/-- The order-one seminorm of the pullback `2x + 1` of `x` in `W^{1,p}(0, 1)` is `2`, for every
`p`: at `p = ∞` the scaling `2 = 2^1 · 2^0 · 1` uses the exponent-zero convention. -/
theorem seminorm_one_pullbackL_coordClass :
    seminorm 1 1 le_rfl (pullbackL p 1 (coordClass p)) = 2 := by
  rw [seminorm_one_of_value_ae_eq_affine (c := 2) (d := 1) zero_lt_one le_rfl
    value_pullbackL_coordClass_ae]
  norm_num

/-- The seminorms of `x` in `W^{1,2}(1, 3)`: `|x|_{0,2} = √(26/3)` and `|x|_{1,2} = √2`. -/
theorem seminorms_coordClass_two :
    seminorm 1 0 (Nat.zero_le 1) (coordClass 2) = √(26 / 3) ∧
      seminorm 1 1 le_rfl (coordClass 2) = √2 := by
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_sq (apply_nonneg _ _), seminorm_zero_sq_of_value_ae_eq_affine (c := 1) (d := 0)
      (by norm_num) (by simpa using value_coordClass_ae (p := 2))]
    norm_num
  · rw [seminorm_one_coordClass, Real.sqrt_eq_rpow]
    norm_num

/-- The seminorms of the pullback `2x + 1` of `x` in `W^{1,2}(0, 1)`: `|2x + 1|_{0,2} = √(13/3)`,
which is `2^{-1/2} √(26/3)`, and `|2x + 1|_{1,2} = 2`, which is `2 · 2^{-1/2} · √2`. -/
theorem seminorms_pullbackL_coordClass_two :
    seminorm 1 0 (Nat.zero_le 1) (pullbackL 2 1 (coordClass 2)) = √(13 / 3) ∧
      seminorm 1 1 le_rfl (pullbackL 2 1 (coordClass 2)) = 2 := by
  refine ⟨?_, seminorm_one_pullbackL_coordClass⟩
  rw [← Real.sqrt_sq (apply_nonneg _ _), seminorm_zero_sq_of_value_ae_eq_affine zero_le_one
    value_pullbackL_coordClass_ae]
  norm_num

end TauCeti.Examples.IntervalAffineScaling
