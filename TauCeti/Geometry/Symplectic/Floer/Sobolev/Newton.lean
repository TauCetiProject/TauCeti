/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.QuasilinearSection.Newton
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Section
import TauCeti.Analysis.Calculus.MeanValue

/-!
# Floer cylinders near an approximate solution

Let `(V, ω)` be a finite-dimensional symplectic vector space and `w` a map of the cylinder that
approximately solves the Floer equation `F(u) = ∂s u + J(z, u) ∂t u + G(z, u) = 0`, with
`G = -X_{K_s} - J X_{K_t}` (`TauCeti.SymplecticForm.floerOperator`,
`TauCeti.SymplecticForm.floerZerothOrder`): its defect `F(w)` is small in `Lᵖ`, `2 < p < ∞`. If the
realization `D_w : W^{1,p}(ℝ × S¹, V) → Lᵖ(ℝ × S¹, V)` of the linearized operator along `w` has a
bounded right inverse `Q`, the Newton iteration finds an actual solution nearby: there is
`ξ ∈ W^{1,p}` in the range of `Q`, of norm at most `2 ‖Q‖ ‖F(w)‖`, such that `w + ξ` solves the
Floer equation weakly, with the weak derivatives of `ξ`
(`TauCeti.SymplecticForm.exists_mem_range_norm_le_ae_floer_add`). The smallness condition is
`2 ‖Q‖² Λ ‖F(w)‖ < 1`, where `Λ = ‖e‖ (2 K + M B + N)` is built from a bound `B` on `∂t w`, a bound
`K` and a Lipschitz constant `M` of the derivative `J'` of `J` in the target point, a Lipschitz
constant `N` of the derivative `G'` of `G`, and the norm of the continuous representative
`e = TauCeti.CylinderSobolev.continuousValue p` of the values.

This is `TauCeti.exists_mem_range_norm_le_add_quasilinearSection_eq_zero` for the Floer section
`TauCeti.SymplecticForm.floerSection`, whose linearization at `0` is `D_w`
(`TauCeti.SymplecticForm.quasilinearLinearization_zero_eq_floerSobolevOperator`), with the zero of
the section unpacked into the weak Floer equation (`TauCeti.SymplecticForm.floerSection_apply_ae`).
When `w` and `J` are `C^ℓ`, `ℓ ≥ 1`, and `Ks`, `Kt` are `C^(ℓ+1)`, all of period one in `t`, and
`J(z, w + ξ)² = -1` almost everywhere on the strip, the weak solution `w + ξ` is a `C^ℓ` solution
(`TauCeti.SymplecticForm.floerOperator_add_continuousValue_eq_zero_of_ae_floer`). Applied to
pre-glued maps, this is the gluing of broken Floer trajectories.

The solution in the range of `Q` is one among many when `D_w` has a kernel. All weak solutions
`w + ξ` with `ξ` small are described by their kernel components `ξ - Q (D_w ξ) ∈ ker D_w`. Two weak
solutions `w + ξ`, `w + η` with `‖ξ‖, ‖η‖ ≤ r` satisfy
`(1 - ‖Q‖ Λ r) ‖ξ - η‖ ≤ ‖(ξ - Q (D_w ξ)) - (η - Q (D_w η))‖`
(`TauCeti.SymplecticForm.one_sub_mul_norm_sub_le_norm_sub_sub_of_ae_floer_add`), with no
smallness of the defect, and every `k ∈ ker D_w` with `‖k‖ ≤ κ` is the kernel component of a weak
solution `w + ξ` with `‖ξ - k‖ ≤ ρ`, as soon as `2 ‖Q‖ Λ (κ + ρ) ≤ 1` and
`2 ‖Q‖ ‖F(w)‖ + ‖Q‖ Λ κ² ≤ ρ`
(`TauCeti.SymplecticForm.exists_norm_sub_le_ae_floer_add_and_sub_apply_eq`). Near an approximate
solution the Floer cylinders thus form a Lipschitz graph over a ball in `ker D_w`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.5,
  on the zeros of the nonlinear Cauchy–Riemann section near an approximate solution.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), on gluing Floer trajectories.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti.SymplecticForm

open CylinderSobolev (W1p continuousValue fst_ae_eq_continuousValue)
open StripSobolev (stripMeasure)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {ω : SymplecticForm V} {J : ℝ × ℝ → V → V →L[ℝ] V}
  {Ks Kt : ℝ × ℝ → V → ℝ} {w : ℝ × ℝ → V} {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V}
  {G' : ℝ × ℝ → V → V →L[ℝ] V}

/-- The `t`-derivative of a map of the strip is measurable. -/
private theorem aestronglyMeasurable_fderiv_apply_snd (w : ℝ × ℝ → V) :
    AEStronglyMeasurable (fun z ↦ fderiv ℝ w z (0, 1)) stripMeasure := by
  borelize V
  exact (measurable_fderiv_apply_const ℝ w (0, 1)).aestronglyMeasurable

/-- The Floer section around `w` at a weak solution `w + ξ` of the Floer equation is `-F(w)`. -/
private theorem floerSection_ae_eq_neg_floerOperator_of_ae_floer (hp : 2 < p) (hpt : p ≠ ∞)
    (hJc : Continuous (Function.uncurry J))
    (hGc : Continuous (Function.uncurry (ω.floerZerothOrder J Ks Kt)))
    (hw : AEStronglyMeasurable w stripMeasure) {B C : ℝ} {K L : ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJL : ∀ z, LipschitzWith K (J z)) (hGL : ∀ z, LipschitzWith L (ω.floerZerothOrder J Ks Kt z))
    {ξ : W1p V p}
    (hξ : ∀ᵐ z ∂stripMeasure,
      fderiv ℝ w z (1, 0) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.1 +
          J z (w z + continuousValue p ξ z)
            (fderiv ℝ w z (0, 1) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.2) +
        ω.floerZerothOrder J Ks Kt z (w z + continuousValue p ξ z) = 0) :
    ω.floerSection (continuousValue p) J Ks Kt w ξ =ᵐ[stripMeasure]
      fun z ↦ -ω.floerOperator J Ks Kt w z := by
  filter_upwards [quasilinearSection_apply_ae (fst_ae_eq_continuousValue hp hpt) hJc hGc hw
    (aestronglyMeasurable_fderiv_apply_snd w) hwB hJC hJL hGL ξ, hξ] with z h₁ h₂
  rw [floerSection_def, h₁, floerOperator_eq_add_floerZerothOrder, ← sub_eq_zero, ← h₂]
  abel

/-- A zero of `F(w) + S` for the Floer section `S` around `w` is a weak solution `w + ξ` of the
Floer equation. -/
private theorem ae_floer_add_of_toLp_add_quasilinearSection_eq_zero (hp : 2 < p) (hpt : p ≠ ∞)
    (hJc : Continuous (Function.uncurry J))
    (hGc : Continuous (Function.uncurry (ω.floerZerothOrder J Ks Kt)))
    (hw : AEStronglyMeasurable w stripMeasure) {B C : ℝ} {K L : ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJL : ∀ z, LipschitzWith K (J z)) (hGL : ∀ z, LipschitzWith L (ω.floerZerothOrder J Ks Kt z))
    (hF : MemLp (ω.floerOperator J Ks Kt w) p stripMeasure) {ξ : W1p V p}
    (hξc : hF.toLp + quasilinearSection (continuousValue p) J (ω.floerZerothOrder J Ks Kt) w
      (fun z ↦ fderiv ℝ w z (0, 1)) ξ = 0) :
    ∀ᵐ z ∂stripMeasure,
      fderiv ℝ w z (1, 0) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.1 +
          J z (w z + continuousValue p ξ z)
            (fderiv ℝ w z (0, 1) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.2) +
        ω.floerZerothOrder J Ks Kt z (w z + continuousValue p ξ z) = 0 := by
  have h0 : ⇑(hF.toLp + quasilinearSection (continuousValue p) J (ω.floerZerothOrder J Ks Kt) w
      (fun z ↦ fderiv ℝ w z (0, 1)) ξ) =ᵐ[stripMeasure] 0 := by
    rw [hξc]
    exact Lp.coeFn_zero _ _ _
  filter_upwards [h0, Lp.coeFn_add hF.toLp (quasilinearSection (continuousValue p) J
      (ω.floerZerothOrder J Ks Kt) w (fun z ↦ fderiv ℝ w z (0, 1)) ξ), hF.coeFn_toLp,
    quasilinearSection_apply_ae (fst_ae_eq_continuousValue hp hpt) hJc hGc hw
      (aestronglyMeasurable_fderiv_apply_snd w) hwB hJC hJL hGL ξ] with z e₀ e₁ e₂ e₃
  rw [e₁, Pi.add_apply, e₂, e₃, Pi.zero_apply, floerOperator_eq_add_floerZerothOrder] at e₀
  rw [← e₀]
  abel

/-- **Floer cylinders near an approximate solution.** Let `2 < p < ∞`, let `w` be a measurable map
of the cylinder with `∂t w` bounded by `B`, and let `J` be bounded and continuous, with
derivative `J'` in the target point bounded by `K` and `M`-Lipschitz, and let the zeroth-order term
`G = -X_{K_s} - J X_{K_t}` be continuous, with derivative `G'` in the target point bounded and
`N`-Lipschitz, uniformly in the domain point, the Hamiltonian vector fields being differentiable
along `w`. Let `Q` be a right inverse of `D_w : W^{1,p}(ℝ × S¹, V) → Lᵖ(ℝ × S¹, V)`, and let the
defect `F(w)` lie in `Lᵖ` with `2 ‖Q‖² Λ ‖F(w)‖ < 1`, `Λ = ‖e‖ (2 K + M B + N)`. Then some `ξ`
in the range of `Q`, of norm at most `2 ‖Q‖ ‖F(w)‖`, makes `w + ξ` a weak solution of the Floer
equation: with the continuous value of `ξ` and its weak derivatives `ξ_s`, `ξ_t`, almost
everywhere on the strip, `∂s w + ξ_s + J(w + ξ) (∂t w + ξ_t) + G(w + ξ) = 0`. -/
theorem exists_mem_range_norm_le_ae_floer_add (hp : 2 < p) (hpt : p ≠ ∞)
    (hJc : Continuous (Function.uncurry J))
    (hGc : Continuous (Function.uncurry (ω.floerZerothOrder J Ks Kt)))
    (hJ'c : Continuous (Function.uncurry J')) (hG'c : Continuous (Function.uncurry G'))
    (hw : AEStronglyMeasurable w stripMeasure) {B C : ℝ} {K M L N : ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B)
    (hJC : ∀ z y, ‖J z y‖ ≤ C) (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKs : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) (w z))
    (hKt : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) (w z))
    {Q : Lp V p stripMeasure →L[ℝ] W1p V p}
    (hQ : (ω.floerSobolevOperator p J Ks Kt w).comp Q = ContinuousLinearMap.id ℝ _)
    (hF : MemLp (ω.floerOperator J Ks Kt w) p stripMeasure)
    (hsmall : 2 * ‖Q‖ ^ 2 * (‖continuousValue (V := V) p‖ * (2 * K + M * B + N)) *
      (eLpNorm (ω.floerOperator J Ks Kt w) p stripMeasure).toReal < 1) :
    ∃ ξ ∈ range Q,
      ‖ξ‖ ≤ 2 * ‖Q‖ * (eLpNorm (ω.floerOperator J Ks Kt w) p stripMeasure).toReal ∧
      ∀ᵐ z ∂stripMeasure,
        fderiv ℝ w z (1, 0) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.1 +
            J z (w z + continuousValue p ξ z)
              (fderiv ℝ w z (0, 1) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.2) +
          ω.floerZerothOrder J Ks Kt z (w z + continuousValue p ξ z) = 0 := by
  have hb := aestronglyMeasurable_fderiv_apply_snd w
  have hJL (z : ℝ × ℝ) : LipschitzWith K (J z) :=
    lipschitzWith_of_norm_hasFDerivAt_le (hJ z) (hJ'K z)
  have hGL (z : ℝ × ℝ) : LipschitzWith L (ω.floerZerothOrder J Ks Kt z) :=
    lipschitzWith_of_norm_hasFDerivAt_le (hG z) (hG'K z)
  -- `D_w` is the linearization of the Floer section at `0`, so `Q` is a right inverse of it.
  have hQ' : (quasilinearLinearization (continuousValue p) J J' G' w
      (fun z ↦ fderiv ℝ w z (0, 1)) 0).comp Q = ContinuousLinearMap.id ℝ _ := by
    rw [quasilinearLinearization_zero_eq_floerSobolevOperator hp hpt hJc hJ'c hG'c
      hw hwB hJC hJ'K hG'K (fun z ↦ hJ z _) (fun z ↦ hG z _) hKs hKt]
    exact hQ
  obtain ⟨ξ, hξQ, hξn, hξc⟩ := exists_mem_range_norm_le_add_quasilinearSection_eq_zero
    (fst_ae_eq_continuousValue hp hpt) hJc hGc hJ'c hG'c hw hb hwB hJC hJ hJ'K
    hJ'L hG hG'K hG'L hQ' (c := hF.toLp) (by rwa [Lp.norm_toLp])
  exact ⟨ξ, hξQ, by rwa [Lp.norm_toLp] at hξn,
    ae_floer_add_of_toLp_add_quasilinearSection_eq_zero hp hpt hJc hGc hw hwB hJC hJL hGL hF hξc⟩

/-- **Floer cylinders near an approximate solution are determined by their kernel components.**
Under the hypotheses of `TauCeti.SymplecticForm.exists_mem_range_norm_le_ae_floer_add`, let `Q` be
any bounded linear map `Lᵖ → W^{1,p}(ℝ × S¹, V)`, typically a right inverse of `D_w`, and let
`Λ = ‖e‖ (2 K + M B + N)`. If `w + ξ` and `w + η` are weak solutions of the Floer equation with
`‖ξ‖, ‖η‖ ≤ r`, then `(1 - ‖Q‖ Λ r) ‖ξ - η‖ ≤ ‖(ξ - Q (D_w ξ)) - (η - Q (D_w η))‖`. When `Q` is a
right inverse of `D_w`, `ξ - Q (D_w ξ)` is the component of `ξ` in the kernel of `D_w`, so for
`‖Q‖ Λ r < 1` a weak solution `w + ξ` with `‖ξ‖ ≤ r` is determined by it, Lipschitz in it. No
smallness of the defect `F(w)` is assumed. -/
theorem one_sub_mul_norm_sub_le_norm_sub_sub_of_ae_floer_add (hp : 2 < p) (hpt : p ≠ ∞)
    (hJc : Continuous (Function.uncurry J))
    (hGc : Continuous (Function.uncurry (ω.floerZerothOrder J Ks Kt)))
    (hJ'c : Continuous (Function.uncurry J')) (hG'c : Continuous (Function.uncurry G'))
    (hw : AEStronglyMeasurable w stripMeasure) {B C : ℝ} {K M L N : ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B)
    (hJC : ∀ z y, ‖J z y‖ ≤ C) (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKs : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) (w z))
    (hKt : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) (w z))
    (Q : Lp V p stripMeasure →L[ℝ] W1p V p) {r : ℝ} {ξ η : W1p V p} (hξ : ‖ξ‖ ≤ r)
    (hη : ‖η‖ ≤ r)
    (hξF : ∀ᵐ z ∂stripMeasure,
      fderiv ℝ w z (1, 0) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.1 +
          J z (w z + continuousValue p ξ z)
            (fderiv ℝ w z (0, 1) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.2) +
        ω.floerZerothOrder J Ks Kt z (w z + continuousValue p ξ z) = 0)
    (hηF : ∀ᵐ z ∂stripMeasure,
      fderiv ℝ w z (1, 0) + ((η : Lp (V × V × V) p stripMeasure) z).2.1 +
          J z (w z + continuousValue p η z)
            (fderiv ℝ w z (0, 1) + ((η : Lp (V × V × V) p stripMeasure) z).2.2) +
        ω.floerZerothOrder J Ks Kt z (w z + continuousValue p η z) = 0) :
    (1 - ‖Q‖ * (‖continuousValue (V := V) p‖ * (2 * K + M * B + N)) * r) * ‖ξ - η‖ ≤
      ‖(ξ - Q (ω.floerSobolevOperator p J Ks Kt w ξ)) -
        (η - Q (ω.floerSobolevOperator p J Ks Kt w η))‖ := by
  have hJL (z : ℝ × ℝ) : LipschitzWith K (J z) :=
    lipschitzWith_of_norm_hasFDerivAt_le (hJ z) (hJ'K z)
  have hGL (z : ℝ × ℝ) : LipschitzWith L (ω.floerZerothOrder J Ks Kt z) :=
    lipschitzWith_of_norm_hasFDerivAt_le (hG z) (hG'K z)
  -- Both sections equal `-F(w)`, so `ξ` and `η` are zeros of `-S ξ + S`.
  have hS : ω.floerSection (continuousValue p) J Ks Kt w ξ =
      ω.floerSection (continuousValue p) J Ks Kt w η :=
    Lp.ext ((floerSection_ae_eq_neg_floerOperator_of_ae_floer hp hpt hJc hGc hw hwB hJC hJL hGL
      hξF).trans (floerSection_ae_eq_neg_floerOperator_of_ae_floer hp hpt hJc hGc hw hwB hJC hJL
        hGL hηF).symm)
  have h := one_sub_mul_norm_sub_le_norm_sub_sub_of_add_quasilinearSection_eq_zero
    (fst_ae_eq_continuousValue hp hpt) hJc hGc hJ'c hG'c hw
    (aestronglyMeasurable_fderiv_apply_snd w) hwB hJC hJ hJ'K hJ'L hG hG'K hG'L Q
    (c := -ω.floerSection (continuousValue p) J Ks Kt w ξ)
    hξ hη (by rw [← floerSection_def]; exact neg_add_cancel _)
    (by rw [← floerSection_def, hS]; exact neg_add_cancel _)
  rwa [quasilinearLinearization_zero_eq_floerSobolevOperator hp hpt hJc hJ'c hG'c hw hwB hJC hJ'K
    hG'K (fun z ↦ hJ z _) (fun z ↦ hG z _) hKs hKt] at h

/-- **A Floer cylinder near an approximate solution with a prescribed kernel component.** Under
the hypotheses of `TauCeti.SymplecticForm.exists_mem_range_norm_le_ae_floer_add`, let `Q` be a
right inverse of `D_w`, let `Λ = ‖e‖ (2 K + M B + N)`, and let `k` lie in the kernel of `D_w` with
`‖k‖ ≤ κ`. If `2 ‖Q‖ Λ (κ + ρ) ≤ 1` and `2 ‖Q‖ ‖F(w)‖ + ‖Q‖ Λ κ² ≤ ρ`, then some
`ξ ∈ W^{1,p}` with `‖ξ - k‖ ≤ ρ` and kernel component `ξ - Q (D_w ξ) = k` makes `w + ξ` a weak
solution of the Floer equation. -/
theorem exists_norm_sub_le_ae_floer_add_and_sub_apply_eq (hp : 2 < p) (hpt : p ≠ ∞)
    (hJc : Continuous (Function.uncurry J))
    (hGc : Continuous (Function.uncurry (ω.floerZerothOrder J Ks Kt)))
    (hJ'c : Continuous (Function.uncurry J')) (hG'c : Continuous (Function.uncurry G'))
    (hw : AEStronglyMeasurable w stripMeasure) {B C : ℝ} {K M L N : ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B)
    (hJC : ∀ z y, ‖J z y‖ ≤ C) (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKs : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) (w z))
    (hKt : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) (w z))
    {Q : Lp V p stripMeasure →L[ℝ] W1p V p}
    (hQ : (ω.floerSobolevOperator p J Ks Kt w).comp Q = ContinuousLinearMap.id ℝ _)
    (hF : MemLp (ω.floerOperator J Ks Kt w) p stripMeasure) {k : W1p V p}
    (hk : ω.floerSobolevOperator p J Ks Kt w k = 0) {κ ρ : ℝ} (hkκ : ‖k‖ ≤ κ)
    (hκρ : 2 * ‖Q‖ * (‖continuousValue (V := V) p‖ * (2 * K + M * B + N)) * (κ + ρ) ≤ 1)
    (hρ : 2 * ‖Q‖ * (eLpNorm (ω.floerOperator J Ks Kt w) p stripMeasure).toReal +
      ‖Q‖ * (‖continuousValue (V := V) p‖ * (2 * K + M * B + N)) * κ ^ 2 ≤ ρ) :
    ∃ ξ : W1p V p, ‖ξ - k‖ ≤ ρ ∧
      (∀ᵐ z ∂stripMeasure,
        fderiv ℝ w z (1, 0) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.1 +
            J z (w z + continuousValue p ξ z)
              (fderiv ℝ w z (0, 1) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.2) +
          ω.floerZerothOrder J Ks Kt z (w z + continuousValue p ξ z) = 0) ∧
      ξ - Q (ω.floerSobolevOperator p J Ks Kt w ξ) = k := by
  have hJL (z : ℝ × ℝ) : LipschitzWith K (J z) :=
    lipschitzWith_of_norm_hasFDerivAt_le (hJ z) (hJ'K z)
  have hGL (z : ℝ × ℝ) : LipschitzWith L (ω.floerZerothOrder J Ks Kt z) :=
    lipschitzWith_of_norm_hasFDerivAt_le (hG z) (hG'K z)
  -- `D_w` is the linearization of the Floer section at `0`.
  have hD := quasilinearLinearization_zero_eq_floerSobolevOperator hp hpt hJc hJ'c hG'c hw hwB hJC
    hJ'K hG'K (fun z ↦ hJ z _) (fun z ↦ hG z _) hKs hKt
  rw [← hD] at hQ hk ⊢
  obtain ⟨ξ, hξk, hξc, hξ⟩ := exists_norm_sub_le_add_quasilinearSection_eq_zero_and_sub_apply_eq
    (fst_ae_eq_continuousValue hp hpt) hJc hGc hJ'c hG'c hw
    (aestronglyMeasurable_fderiv_apply_snd w) hwB hJC hJ hJ'K hJ'L hG hG'K hG'L hQ (c := hF.toLp)
    hk hkκ hκρ (by rwa [Lp.norm_toLp])
  exact ⟨ξ, hξk, ae_floer_add_of_toLp_add_quasilinearSection_eq_zero hp hpt hJc hGc hw hwB hJC
    hJL hGL hF hξc, hξ⟩

end TauCeti.SymplecticForm
