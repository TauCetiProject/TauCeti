/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.QuasilinearSection.Newton
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Section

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
  have hb : AEStronglyMeasurable (fun z ↦ fderiv ℝ w z (0, 1)) stripMeasure := by
    borelize V
    exact (measurable_fderiv_apply_const ℝ w (0, 1)).aestronglyMeasurable
  have hJL (z : ℝ × ℝ) : LipschitzWith K (J z) :=
    lipschitzWith_of_nnNorm_fderiv_le (fun y ↦ (hJ z y).differentiableAt) fun y ↦ by
      rw [(hJ z y).fderiv]
      exact NNReal.coe_le_coe.1 (hJ'K z y)
  have hGL (z : ℝ × ℝ) : LipschitzWith L (ω.floerZerothOrder J Ks Kt z) :=
    lipschitzWith_of_nnNorm_fderiv_le (fun y ↦ (hG z y).differentiableAt) fun y ↦ by
      rw [(hG z y).fderiv]
      exact NNReal.coe_le_coe.1 (hG'K z y)
  -- `D_w` is the linearization of the Floer section at `0`, so `Q` is a right inverse of it.
  have hQ' : (quasilinearLinearization (continuousValue p) J J' G' w
      (fun z ↦ fderiv ℝ w z (0, 1)) 0).comp Q = ContinuousLinearMap.id ℝ _ := by
    rw [quasilinearLinearization_zero_eq_floerSobolevOperator hp hpt hJc hJ'c hG'c
      hw hwB hJC hJ'K hG'K (fun z ↦ hJ z _) (fun z ↦ hG z _) hKs hKt]
    exact hQ
  obtain ⟨ξ, hξQ, hξn, hξc⟩ := exists_mem_range_norm_le_add_quasilinearSection_eq_zero
    (fst_ae_eq_continuousValue hp hpt) hJc hGc hJ'c hG'c hw hb hwB hJC hJ hJ'K
    hJ'L hG hG'K hG'L hQ' (c := hF.toLp) (by rwa [Lp.norm_toLp])
  refine ⟨ξ, hξQ, by rwa [Lp.norm_toLp] at hξn, ?_⟩
  -- The zero of `F(w) + S ξ` is the weak Floer equation for `w + ξ`.
  have h0 : ⇑(hF.toLp + quasilinearSection (continuousValue p) J (ω.floerZerothOrder J Ks Kt) w
      (fun z ↦ fderiv ℝ w z (0, 1)) ξ) =ᵐ[stripMeasure] 0 := by
    rw [hξc]
    exact Lp.coeFn_zero _ _ _
  filter_upwards [h0, Lp.coeFn_add hF.toLp (quasilinearSection (continuousValue p) J
      (ω.floerZerothOrder J Ks Kt) w (fun z ↦ fderiv ℝ w z (0, 1)) ξ), hF.coeFn_toLp,
    quasilinearSection_apply_ae (fst_ae_eq_continuousValue hp hpt) hJc hGc hw
      hb hwB hJC hJL hGL ξ] with z e₀ e₁ e₂ e₃
  rw [e₁, Pi.add_apply, e₂, e₃, Pi.zero_apply, floerOperator_eq_add_floerZerothOrder] at e₀
  rw [← e₀]
  abel

end TauCeti.SymplecticForm
