/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.QuasilinearSection.Newton
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Section
import Mathlib.Topology.MetricSpace.UniformConvergence
import TauCeti.Analysis.Calculus.MeanValue

/-!
# Floer solutions near an approximate solution for a conformal metric

Let `(V, ω)` be a finite-dimensional symplectic vector space, `U ⊆ ℝ × ℝ` open and `ρ` a conformal
weight of bounded geometry on `U`, the conformal factor of a metric `ρ (ds² + dt²)` such as the
cylindrical metric of the pair of pants or of a PSS plane. Let `w` be a map that approximately
solves the Floer equation `F(u) = ∂s u + J(z, u) ∂t u + G(z, u) = 0`, with
`G = -X_{K_s} - J X_{K_t}` (`TauCeti.SymplecticForm.floerOperator`,
`TauCeti.SymplecticForm.floerZerothOrder`): its defect `ρ^(-1/2) F(w)`, the Floer operator in the
orthonormal frame of the metric, is small in `Lᵖ(U, ρ ds dt)`, `2 < p < ∞`. If the realization
`D_w : W^{1,p}_0(U, V) → Lᵖ(U, ρ ds dt; V)` of the linearized operator along `w`
(`TauCeti.SymplecticForm.floerConformalW1pOperator`) has a bounded right inverse `Q`, the Newton
iteration finds an actual solution nearby. This is the analytic step of gluing on surfaces with
cylindrical ends: applied to a pre-glued map, a small defect and a right inverse bounded
independently of the gluing parameter give a glued solution.

Throughout, `e = TauCeti.ConformalSobolev.continuousValue p hρ` is the Sobolev embedding
`W^{1,p}_0(U, V) → C⁰_b`, and `Λ = ‖e‖ (2 K + M B + N)` is built from a bound `B` on
`ρ^(-1/2) ∂t w`, a bound `K` and a Lipschitz constant `M` of the derivative `J'` of `J` in the
target point, and a Lipschitz constant `N` of the derivative `G'` of the zeroth-order term
`ρ^(-1/2) G` in the orthonormal frame (`TauCeti.SymplecticForm.floerConformalZerothOrder`).

* **The quadratic estimate.** The conformal Floer section `S` around `w` satisfies
  `‖S x - S y - D_w (x - y)‖ ≤ (Λ / 2) (‖x‖ + ‖y‖) ‖x - y‖`
  (`TauCeti.SymplecticForm.norm_floerConformalSection_sub_sub_le`).
* **Zeros of the conformal Floer section.** For `c ∈ Lᵖ` with `2 ‖Q‖² Λ ‖c‖ < 1`, `c + S` has a
  zero in the range of `Q` of norm at most `2 ‖Q‖ ‖c‖`, for the conformal Floer section `S`
  (`TauCeti.SymplecticForm.floerConformalSection`,
  `TauCeti.SymplecticForm.exists_mem_range_norm_le_add_floerConformalSection_eq_zero`). Two such
  zeros in the range of `Q` of norm at most `r`, with `‖Q‖ Λ r < 1`, coincide
  (`TauCeti.SymplecticForm.eq_of_add_floerConformalSection_eq_zero`).
* **Regularity of the zeros.** At every `x` with `2 ‖Q‖ Λ ‖x‖ ≤ 1` the derivative of the conformal
  Floer section has a right inverse of norm at most `2 ‖Q‖`
  (`TauCeti.SymplecticForm.exists_rightInverse_fderiv_floerConformalSection_of_mul_norm_le`), so
  every zero in that ball is a regular zero.
* **Solutions in jet form.** With `c` representing `ρ^(-1/2) F(w)`, the zeros of `c + S` are the
  `ξ` for which `w + ξ` solves the Floer equation in jet form, read in the orthonormal frame
  (`TauCeti.SymplecticForm.add_floerConformalSection_eq_zero_iff`):
  `ρ^(-1/2) ∂s w + ξ_s + J(w + ξ) (ρ^(-1/2) ∂t w + ξ_t) + ρ^(-1/2) G(w + ξ) = 0` almost everywhere,
  with `∂s w`, `∂t w` the pointwise derivative `fderiv ℝ w` and `ξ_s`, `ξ_t` the orthonormal jet
  components of `ξ`. Without any integrability of the defect, these are the `ξ` at which the
  section is `-ρ^(-1/2) F(w)` (`TauCeti.SymplecticForm.floerConformalSection_ae_eq_neg_iff`). If
  `2 ‖Q‖² Λ ‖ρ^(-1/2) F(w)‖ < 1`, some `ξ` in the range of `Q` of norm at most
  `2 ‖Q‖ ‖ρ^(-1/2) F(w)‖` makes `w + ξ` a solution in jet form
  (`TauCeti.SymplecticForm.exists_mem_range_norm_le_ae_floerConformal_add`). No regularity of `w`
  beyond measurability is assumed, so the jet form is an identity of these components; it makes
  `w + ξ` a weak solution of the Floer equation when `fderiv ℝ w` is the weak derivative of `w`,
  for instance for `w` continuously differentiable on `U`, as for a pre-glued map.
* **All solutions in jet form near `w`.** Two solutions `w + ξ`, `w + η` with `‖ξ‖, ‖η‖ ≤ r`
  satisfy `(1 - ‖Q‖ Λ r) ‖ξ - η‖ ≤ ‖(ξ - Q (D_w ξ)) - (η - Q (D_w η))‖`, with no smallness of the
  defect
  (`TauCeti.SymplecticForm.one_sub_mul_norm_sub_le_norm_sub_sub_of_ae_floerConformal_add`), and
  every `k ∈ ker D_w` with `‖k‖ ≤ κ` is the kernel component `ξ - Q (D_w ξ)` of a solution
  `w + ξ` with `‖ξ - k‖ ≤ r`, as soon as `2 ‖Q‖ Λ (κ + r) ≤ 1` and
  `2 ‖Q‖ ‖ρ^(-1/2) F(w)‖ + ‖Q‖ Λ κ² ≤ r`
  (`TauCeti.SymplecticForm.exists_norm_sub_le_ae_floerConformal_add_and_sub_apply_eq`). Near an
  approximate solution the solutions in jet form thus form a Lipschitz graph over a ball in
  `ker D_w`.
* **Moving the base map.** If `δ ∈ W^{1,p}_0(U, V)` represents the difference `w - w'` of two maps,
  then `w' + (ξ + δ)` is a solution in jet form when `w + ξ` is
  (`TauCeti.SymplecticForm.ae_floerConformal_add_of_ae_eq_orthonormalJet_sub`).

Each of the statements about solutions near one map is the corresponding statement for the
quasilinear section of `TauCeti.Analysis.Sobolev.QuasilinearSection.Newton` for the coefficients of
the conformal Floer section, whose linearization at `0` is `D_w`
(`TauCeti.SymplecticForm.quasilinearLinearization_zero_eq_floerConformalW1pOperator`). For the flat
cylinder, the three results on the zeros of the section and their regularity are those of
`TauCeti.Geometry.Symplectic.Floer.Sobolev.Section`
(`TauCeti.SymplecticForm.exists_mem_range_norm_le_add_floerSection_eq_zero`,
`TauCeti.SymplecticForm.eq_of_add_floerSection_eq_zero`,
`TauCeti.SymplecticForm.exists_rightInverse_fderiv_floerSection_of_mul_norm_le`), and the three
results on solutions in jet form are those of `TauCeti.Geometry.Symplectic.Floer.Sobolev.Newton`
(`TauCeti.SymplecticForm.exists_mem_range_norm_le_ae_floer_add`,
`TauCeti.SymplecticForm.one_sub_mul_norm_sub_le_norm_sub_sub_of_ae_floer_add`,
`TauCeti.SymplecticForm.exists_norm_sub_le_ae_floer_add_and_sub_apply_eq`), and the change of the
base map is that of `TauCeti.SymplecticForm.ae_floer_add_of_ae_eq_jet_sub`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.5
  and Chapter 10, on the zeros of the nonlinear Cauchy–Riemann section near an approximate solution
  and on gluing.
-/

public section

open MeasureTheory Set Function ContinuousLinearMap TauCeti.ConformalSobolev
open scoped ENNReal NNReal

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {ω : SymplecticForm V}
  {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {w : ℝ × ℝ → V}
  {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}

/-! ### Zeros of the conformal Floer section near an approximate solution -/

/-- **The quadratic estimate of the conformal Floer section.** Under the bounds on the data of
`TauCeti.SymplecticForm.exists_mem_range_norm_le_add_floerConformalSection_eq_zero`, the conformal
Floer section `S` around `w` differs from the linearized Floer operator `D_w` by a quadratic
remainder: `‖S x - S y - D_w (x - y)‖ ≤ (Λ / 2) (‖x‖ + ‖y‖) ‖x - y‖` for all `x`, `y` in
`W^{1,p}_0(U, V)`, where `Λ = ‖e‖ (2 K + M B + N)` with `e` the Sobolev embedding. -/
theorem norm_floerConformalSection_sub_sub_le (hρ : HasBoundedGeometry U ρ)
    (hp : 2 < p) (hpt : p ≠ ∞) (hJc : ContinuousOn (uncurry J) (U ×ˢ univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ univ)) (hG'c : ContinuousOn (uncurry G') (U ×ˢ univ))
    (hw : AEStronglyMeasurable w (areaMeasure U ρ)) {B C : ℝ} {K L M N : ℝ≥0}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKt : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) (w z)) (x y : W1p V U ρ p) :
    ‖ω.floerConformalSection ρ (continuousValue p hρ) J Ks Kt w x -
        ω.floerConformalSection ρ (continuousValue p hρ) J Ks Kt w y -
          ω.floerConformalW1pOperator U ρ p J Ks Kt w (x - y)‖ ≤
      ‖continuousValue (V := V) p hρ‖ * (2 * K + M * B + N) / 2 * (‖x‖ + ‖y‖) * ‖x - y‖ := by
  rw [← quasilinearLinearization_zero_eq_floerConformalW1pOperator hρ hp hpt hJc hJ'c hG'c hw hwB
    hJC hJ'K hG'K (.of_forall fun z ↦ hJ z _) (.of_forall fun z ↦ hG z _) (.of_forall hKt)]
  simp only [floerConformalSection_def]
  exact norm_quasilinearSection_sub_sub_le
    (fst_ae_eq_continuousValue hρ hp hpt) (ae_areaMeasure_mem hρ.isWeight.isOpen.measurableSet)
    hJc hGc hJ'c hG'c hw (aestronglyMeasurable_inv_sqrt_smul_fderiv hρ.isWeight.aemeasurable w _)
    hwB hJC hJ hJ'K hJ'L hG hG'K hG'L x y

/-- **Zeros of the conformal Floer section near an approximate solution.** Let `2 < p < ∞`, let
`ρ` have bounded geometry on `U`, let `ρ^(-1/2) ∂t w` be bounded by `B`, let `J` be bounded, and
let `J` and the zeroth-order term `ρ^(-1/2) G` in the orthonormal frame be differentiable in `y`,
with `J`, `ρ^(-1/2) G` and their derivatives `J'`, `G'` continuous in `(z, y)` on `U × V`, `J'`
bounded by `K` and `M`-Lipschitz in `y`, `G'` bounded and `N`-Lipschitz in `y`, uniformly in `z`;
let the Hamiltonian vector field of `K_t` be differentiable at the values of `w`. Let `Q` be a right
inverse of the realization `D_w` of the linearized Floer operator on `W^{1,p}_0(U, V)`, and let `c ∈
Lᵖ` satisfy `2 ‖Q‖² Λ ‖c‖ < 1`, where `Λ = ‖e‖ (2 K + M B + N)` with `e` the Sobolev embedding. Then
`c + S` has a zero `x` in the range of `Q` with `‖x‖ ≤ 2 ‖Q‖ ‖c‖`, for the conformal Floer section
`S` around `w`. For `c` representing `ρ^(-1/2) F(w)`, such a zero is a solution of the Floer
equation in jet form near `w` (`TauCeti.SymplecticForm.add_floerConformalSection_eq_zero_iff`). -/
theorem exists_mem_range_norm_le_add_floerConformalSection_eq_zero (hρ : HasBoundedGeometry U ρ)
    (hp : 2 < p) (hpt : p ≠ ∞) (hJc : ContinuousOn (uncurry J) (U ×ˢ univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ univ)) (hG'c : ContinuousOn (uncurry G') (U ×ˢ univ))
    (hw : AEStronglyMeasurable w (areaMeasure U ρ)) {B C : ℝ} {K L M N : ℝ≥0}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKt : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) (w z))
    {Q : Lp V p (areaMeasure U ρ) →L[ℝ] W1p V U ρ p}
    (hQ : (ω.floerConformalW1pOperator U ρ p J Ks Kt w).comp Q = ContinuousLinearMap.id ℝ _)
    {c : Lp V p (areaMeasure U ρ)}
    (hc : 2 * ‖Q‖ ^ 2 * (‖continuousValue (V := V) p hρ‖ * (2 * K + M * B + N)) * ‖c‖ < 1) :
    ∃ x ∈ range Q, ‖x‖ ≤ 2 * ‖Q‖ * ‖c‖ ∧
      c + ω.floerConformalSection ρ (continuousValue p hρ) J Ks Kt w x = 0 := by
  rw [← quasilinearLinearization_zero_eq_floerConformalW1pOperator hρ hp hpt hJc hJ'c hG'c hw hwB
    hJC hJ'K hG'K (.of_forall fun z ↦ hJ z _) (.of_forall fun z ↦ hG z _) (.of_forall hKt)] at hQ
  simp only [floerConformalSection_def]
  exact exists_mem_range_norm_le_add_quasilinearSection_eq_zero
    (fst_ae_eq_continuousValue hρ hp hpt) (ae_areaMeasure_mem hρ.isWeight.isOpen.measurableSet)
    hJc hGc hJ'c hG'c hw (aestronglyMeasurable_inv_sqrt_smul_fderiv hρ.isWeight.aemeasurable w _)
    hwB hJC hJ hJ'K hJ'L hG hG'K hG'L hQ hc

/-- **Uniqueness of the zeros of the conformal Floer section near an approximate solution.** Under
the hypotheses of
`TauCeti.SymplecticForm.exists_mem_range_norm_le_add_floerConformalSection_eq_zero`, without the
smallness of `c`, two zeros of `c + S` in the range of the right inverse `Q` of `D_w`, both of norm
at most `r` with `‖Q‖ Λ r < 1`, where `Λ = ‖e‖ (2 K + M B + N)`, coincide. -/
theorem eq_of_add_floerConformalSection_eq_zero (hρ : HasBoundedGeometry U ρ) (hp : 2 < p)
    (hpt : p ≠ ∞) (hJc : ContinuousOn (uncurry J) (U ×ˢ univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ univ)) (hG'c : ContinuousOn (uncurry G') (U ×ˢ univ))
    (hw : AEStronglyMeasurable w (areaMeasure U ρ)) {B C : ℝ} {K L M N : ℝ≥0}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKt : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) (w z))
    {Q : Lp V p (areaMeasure U ρ) →L[ℝ] W1p V U ρ p}
    (hQ : (ω.floerConformalW1pOperator U ρ p J Ks Kt w).comp Q = ContinuousLinearMap.id ℝ _)
    {c : Lp V p (areaMeasure U ρ)} {r : ℝ}
    (hr : ‖Q‖ * (‖continuousValue (V := V) p hρ‖ * (2 * K + M * B + N)) * r < 1)
    {x y : W1p V U ρ p} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) (hxQ : x ∈ range Q)
    (hxc : c + ω.floerConformalSection ρ (continuousValue p hρ) J Ks Kt w x = 0)
    (hyQ : y ∈ range Q)
    (hyc : c + ω.floerConformalSection ρ (continuousValue p hρ) J Ks Kt w y = 0) : x = y := by
  rw [← quasilinearLinearization_zero_eq_floerConformalW1pOperator hρ hp hpt hJc hJ'c hG'c hw hwB
    hJC hJ'K hG'K (.of_forall fun z ↦ hJ z _) (.of_forall fun z ↦ hG z _) (.of_forall hKt)] at hQ
  rw [floerConformalSection_def] at hxc hyc
  exact eq_of_add_quasilinearSection_eq_zero (fst_ae_eq_continuousValue hρ hp hpt)
    (ae_areaMeasure_mem hρ.isWeight.isOpen.measurableSet) hJc hGc hJ'c hG'c hw
    (aestronglyMeasurable_inv_sqrt_smul_fderiv hρ.isWeight.aemeasurable w _) hwB hJC hJ hJ'K hJ'L
    hG hG'K hG'L hQ hr hx hy hxQ hxc hyQ hyc

/-- **The derivative of the conformal Floer section is onto near the reference map.** Under the
hypotheses of
`TauCeti.SymplecticForm.exists_mem_range_norm_le_add_floerConformalSection_eq_zero`, let `Q` be a
right inverse of the realization `D_w` of the linearized Floer operator on `W^{1,p}_0(U, V)`. At
every `x ∈ W^{1,p}_0(U, V)` with `2 ‖Q‖ Λ ‖x‖ ≤ 1`, where `Λ = ‖e‖ (2 K + M B + N)` with `e` the
Sobolev embedding, the derivative of the conformal Floer section around `w` has a bounded linear
right inverse of norm at most `2 ‖Q‖`. In particular every zero of the section in that ball is a
regular zero. -/
theorem exists_rightInverse_fderiv_floerConformalSection_of_mul_norm_le
    (hρ : HasBoundedGeometry U ρ) (hp : 2 < p) (hpt : p ≠ ∞)
    (hJc : ContinuousOn (uncurry J) (U ×ˢ univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ univ)) (hG'c : ContinuousOn (uncurry G') (U ×ˢ univ))
    (hw : AEStronglyMeasurable w (areaMeasure U ρ)) {B C : ℝ} {K L M N : ℝ≥0}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKt : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) (w z))
    {Q : Lp V p (areaMeasure U ρ) →L[ℝ] W1p V U ρ p}
    (hQ : (ω.floerConformalW1pOperator U ρ p J Ks Kt w).comp Q = ContinuousLinearMap.id ℝ _)
    {x : W1p V U ρ p}
    (hx : 2 * ‖Q‖ * (‖continuousValue (V := V) p hρ‖ * (2 * K + M * B + N)) * ‖x‖ ≤ 1) :
    ∃ Q' : Lp V p (areaMeasure U ρ) →L[ℝ] W1p V U ρ p,
      (fderiv ℝ (ω.floerConformalSection ρ (continuousValue p hρ) J Ks Kt w) x).comp Q' =
        ContinuousLinearMap.id ℝ _ ∧ ‖Q'‖ ≤ 2 * ‖Q‖ := by
  rw [← quasilinearLinearization_zero_eq_floerConformalW1pOperator hρ hp hpt hJc hJ'c hG'c hw hwB
    hJC hJ'K hG'K (.of_forall fun z ↦ hJ z _) (.of_forall fun z ↦ hG z _) (.of_forall hKt)] at hQ
  -- `J` is `K`-Lipschitz in `y`, as its derivative is bounded by `K`.
  have hJL (z : ℝ × ℝ) : LipschitzWith K (J z) :=
    lipschitzWith_of_norm_hasFDerivAt_le (hJ z) (hJ'K z)
  rw [(hasStrictFDerivAt_floerConformalSection (fst_ae_eq_continuousValue hρ hp hpt)
    (ae_areaMeasure_mem hρ.isWeight.isOpen.measurableSet) hJc hGc hJ'c hG'c
    hρ.isWeight.aemeasurable hw hwB hJC hJ hJ'K (LipschitzWith.uniformEquicontinuous J' M hJ'L)
    hG hG'K (LipschitzWith.uniformEquicontinuous G' N hG'L) x).hasFDerivAt.fderiv]
  exact exists_rightInverse_quasilinearLinearization_of_mul_norm_le
    (ae_areaMeasure_mem hρ.isWeight.isOpen.measurableSet) hJc hJ'c hG'c hw
    (aestronglyMeasurable_inv_sqrt_smul_fderiv hρ.isWeight.aemeasurable w _) hwB hJC hJL hJ'K hJ'L
    hG'K hG'L hQ (by rwa [← two_mul])

/-! ### Solutions in jet form near an approximate solution -/

/-- **Floer solutions near an approximate solution for a conformal metric.** Let `2 < p < ∞`, let
`ρ` have bounded geometry on `U`, let `ρ^(-1/2) ∂t w` be bounded by `B`, let `J` be bounded, and
let `J` and the zeroth-order term `ρ^(-1/2) G` in the orthonormal frame be differentiable in `y`,
with `J`, `ρ^(-1/2) G` and their derivatives `J'`, `G'` continuous in `(z, y)` on `U × V`, `J'`
bounded by `K` and `M`-Lipschitz in `y`, `G'` bounded and `N`-Lipschitz in `y`, uniformly in `z`;
let the Hamiltonian vector field of `K_t` be differentiable along `w`. Let `Q` be a right inverse of
the realization `D_w` of the linearized Floer operator on `W^{1,p}_0(U, V)`, and let the defect
`ρ^(-1/2) F(w)` lie in `Lᵖ(U, ρ ds dt)` with `2 ‖Q‖² Λ ‖ρ^(-1/2) F(w)‖ < 1`, where `Λ = ‖e‖ (2 K + M
B + N)` with `e` the Sobolev embedding. Then some `ξ` in the range of `Q`, of norm at most `2 ‖Q‖
‖ρ^(-1/2) F(w)‖`, makes `w + ξ` a solution of the Floer equation in jet form: with the continuous
value of `ξ` and its orthonormal jet components `ξ_s`, `ξ_t`, almost everywhere on `U`, `ρ^(-1/2) ∂s
w + ξ_s + J(w + ξ) (ρ^(-1/2) ∂t w + ξ_t) + ρ^(-1/2) G(w + ξ) = 0`, with `∂s w`, `∂t w` the pointwise
derivative `fderiv ℝ w`. This is a weak solution when `fderiv ℝ w` is the weak derivative of `w`,
for instance for `w` continuously differentiable on `U`. -/
theorem exists_mem_range_norm_le_ae_floerConformal_add (hρ : HasBoundedGeometry U ρ) (hp : 2 < p)
    (hpt : p ≠ ∞) (hJc : ContinuousOn (uncurry J) (U ×ˢ univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ univ)) (hG'c : ContinuousOn (uncurry G') (U ×ˢ univ))
    (hw : AEStronglyMeasurable w (areaMeasure U ρ)) {B C : ℝ} {K L M N : ℝ≥0}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKt : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) (w z))
    {Q : Lp V p (areaMeasure U ρ) →L[ℝ] W1p V U ρ p}
    (hQ : (ω.floerConformalW1pOperator U ρ p J Ks Kt w).comp Q = ContinuousLinearMap.id ℝ _)
    (hF : MemLp (fun z ↦ (√(ρ z))⁻¹ • ω.floerOperator J Ks Kt w z) p (areaMeasure U ρ))
    (hsmall : 2 * ‖Q‖ ^ 2 * (‖continuousValue (V := V) p hρ‖ * (2 * K + M * B + N)) *
      (eLpNorm (fun z ↦ (√(ρ z))⁻¹ • ω.floerOperator J Ks Kt w z) p
        (areaMeasure U ρ)).toReal < 1) :
    ∃ ξ ∈ range Q,
      ‖ξ‖ ≤ 2 * ‖Q‖ * (eLpNorm (fun z ↦ (√(ρ z))⁻¹ • ω.floerOperator J Ks Kt w z) p
        (areaMeasure U ρ)).toReal ∧
      ∀ᵐ z ∂(areaMeasure U ρ),
        (√(ρ z))⁻¹ • fderiv ℝ w z (1, 0) + ((ξ : Lp (V × V × V) p (areaMeasure U ρ)) z).2.1 +
            J z (w z + continuousValue p hρ ξ z)
              ((√(ρ z))⁻¹ • fderiv ℝ w z (0, 1) +
                ((ξ : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2) +
          ω.floerConformalZerothOrder ρ J Ks Kt z (w z + continuousValue p hρ ξ z) = 0 := by
  have hJL (z : ℝ × ℝ) : LipschitzWith K (J z) :=
    lipschitzWith_of_norm_hasFDerivAt_le (hJ z) (hJ'K z)
  have hGL (z : ℝ × ℝ) : LipschitzWith L (ω.floerConformalZerothOrder ρ J Ks Kt z) :=
    lipschitzWith_of_norm_hasFDerivAt_le (hG z) (hG'K z)
  obtain ⟨ξ, hξQ, hξn, hξc⟩ := exists_mem_range_norm_le_add_floerConformalSection_eq_zero hρ hp hpt
    hJc hGc hJ'c hG'c hw hwB hJC hJ hJ'K hJ'L hG hG'K hG'L hKt hQ (c := hF.toLp)
    (by rwa [Lp.norm_toLp])
  -- The zero of `ρ^(-1/2) F(w) + S ξ` is the Floer equation for `w + ξ` in jet form.
  exact ⟨ξ, hξQ, by rwa [Lp.norm_toLp] at hξn,
    (add_floerConformalSection_eq_zero_iff (fst_ae_eq_continuousValue hρ hp hpt)
      (ae_areaMeasure_mem hρ.isWeight.isOpen.measurableSet) hJc hGc hρ.isWeight.aemeasurable hw hwB
      hJC hJL hGL hF.coeFn_toLp ξ).1 hξc⟩

/-- **Floer solutions near an approximate solution for a conformal metric are determined by their
kernel components.** Under the hypotheses of
`TauCeti.SymplecticForm.exists_mem_range_norm_le_ae_floerConformal_add`, let `Q` be any bounded
linear map `Lᵖ → W^{1,p}_0(U, V)`, typically a right inverse of `D_w`, and let
`Λ = ‖e‖ (2 K + M B + N)`. If `w + ξ` and `w + η` solve the Floer equation in jet form in the
orthonormal frame with `‖ξ‖, ‖η‖ ≤ r`, then
`(1 - ‖Q‖ Λ r) ‖ξ - η‖ ≤ ‖(ξ - Q (D_w ξ)) - (η - Q (D_w η))‖`. When `Q` is a right inverse of
`D_w`, `ξ - Q (D_w ξ)` is the component of `ξ` in the kernel of `D_w`, so for `‖Q‖ Λ r < 1` a
solution `w + ξ` with `‖ξ‖ ≤ r` is determined by it, Lipschitz in it. No smallness of the defect is
assumed. -/
theorem one_sub_mul_norm_sub_le_norm_sub_sub_of_ae_floerConformal_add (hρ : HasBoundedGeometry U ρ)
    (hp : 2 < p) (hpt : p ≠ ∞) (hJc : ContinuousOn (uncurry J) (U ×ˢ univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ univ)) (hG'c : ContinuousOn (uncurry G') (U ×ˢ univ))
    (hw : AEStronglyMeasurable w (areaMeasure U ρ)) {B C : ℝ} {K L M N : ℝ≥0}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKt : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) (w z))
    (Q : Lp V p (areaMeasure U ρ) →L[ℝ] W1p V U ρ p) {r : ℝ} {ξ η : W1p V U ρ p}
    (hξ : ‖ξ‖ ≤ r) (hη : ‖η‖ ≤ r)
    (hξF : ∀ᵐ z ∂(areaMeasure U ρ),
      (√(ρ z))⁻¹ • fderiv ℝ w z (1, 0) + ((ξ : Lp (V × V × V) p (areaMeasure U ρ)) z).2.1 +
          J z (w z + continuousValue p hρ ξ z)
            ((√(ρ z))⁻¹ • fderiv ℝ w z (0, 1) +
              ((ξ : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2) +
        ω.floerConformalZerothOrder ρ J Ks Kt z (w z + continuousValue p hρ ξ z) = 0)
    (hηF : ∀ᵐ z ∂(areaMeasure U ρ),
      (√(ρ z))⁻¹ • fderiv ℝ w z (1, 0) + ((η : Lp (V × V × V) p (areaMeasure U ρ)) z).2.1 +
          J z (w z + continuousValue p hρ η z)
            ((√(ρ z))⁻¹ • fderiv ℝ w z (0, 1) +
              ((η : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2) +
        ω.floerConformalZerothOrder ρ J Ks Kt z (w z + continuousValue p hρ η z) = 0) :
    (1 - ‖Q‖ * (‖continuousValue (V := V) p hρ‖ * (2 * K + M * B + N)) * r) * ‖ξ - η‖ ≤
      ‖(ξ - Q (ω.floerConformalW1pOperator U ρ p J Ks Kt w ξ)) -
        (η - Q (ω.floerConformalW1pOperator U ρ p J Ks Kt w η))‖ := by
  have hJL (z : ℝ × ℝ) : LipschitzWith K (J z) :=
    lipschitzWith_of_norm_hasFDerivAt_le (hJ z) (hJ'K z)
  have hGL (z : ℝ × ℝ) : LipschitzWith L (ω.floerConformalZerothOrder ρ J Ks Kt z) :=
    lipschitzWith_of_norm_hasFDerivAt_le (hG z) (hG'K z)
  -- Both sections equal `-ρ^(-1/2) F(w)`, so `ξ` and `η` are zeros of `-S ξ + S`.
  have hS : ω.floerConformalSection ρ (continuousValue p hρ) J Ks Kt w ξ =
      ω.floerConformalSection ρ (continuousValue p hρ) J Ks Kt w η :=
    Lp.ext (((floerConformalSection_ae_eq_neg_iff (fst_ae_eq_continuousValue hρ hp hpt)
      (ae_areaMeasure_mem hρ.isWeight.isOpen.measurableSet) hJc hGc hρ.isWeight.aemeasurable hw hwB
      hJC hJL hGL ξ).2 hξF).trans ((floerConformalSection_ae_eq_neg_iff
        (fst_ae_eq_continuousValue hρ hp hpt) (ae_areaMeasure_mem hρ.isWeight.isOpen.measurableSet)
        hJc hGc hρ.isWeight.aemeasurable hw hwB hJC hJL hGL η).2 hηF).symm)
  have h := one_sub_mul_norm_sub_le_norm_sub_sub_of_add_quasilinearSection_eq_zero
    (fst_ae_eq_continuousValue hρ hp hpt) (ae_areaMeasure_mem hρ.isWeight.isOpen.measurableSet)
    hJc hGc hJ'c hG'c hw (aestronglyMeasurable_inv_sqrt_smul_fderiv hρ.isWeight.aemeasurable w _)
    hwB hJC hJ hJ'K hJ'L hG hG'K hG'L Q
    (c := -ω.floerConformalSection ρ (continuousValue p hρ) J Ks Kt w ξ) hξ hη
    (by rw [← floerConformalSection_def]; exact neg_add_cancel _)
    (by rw [← floerConformalSection_def, hS]; exact neg_add_cancel _)
  rwa [quasilinearLinearization_zero_eq_floerConformalW1pOperator hρ hp hpt hJc hJ'c hG'c hw hwB
    hJC hJ'K hG'K (.of_forall fun z ↦ hJ z _) (.of_forall fun z ↦ hG z _) (.of_forall hKt)] at h

/-- **A Floer solution near an approximate solution with a prescribed kernel component, for a
conformal metric.** Under the hypotheses of
`TauCeti.SymplecticForm.exists_mem_range_norm_le_ae_floerConformal_add`, let `Q` be a right inverse
of `D_w`, let `Λ = ‖e‖ (2 K + M B + N)`, and let `k` lie in the kernel of `D_w` with `‖k‖ ≤ κ`. If
`2 ‖Q‖ Λ (κ + r) ≤ 1` and `2 ‖Q‖ ‖ρ^(-1/2) F(w)‖ + ‖Q‖ Λ κ² ≤ r`, then some
`ξ ∈ W^{1,p}_0(U, V)` with `‖ξ - k‖ ≤ r` and kernel component `ξ - Q (D_w ξ) = k` makes `w + ξ` a
solution of the Floer equation in jet form in the orthonormal frame. -/
theorem exists_norm_sub_le_ae_floerConformal_add_and_sub_apply_eq (hρ : HasBoundedGeometry U ρ)
    (hp : 2 < p) (hpt : p ≠ ∞) (hJc : ContinuousOn (uncurry J) (U ×ˢ univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ univ)) (hG'c : ContinuousOn (uncurry G') (U ×ˢ univ))
    (hw : AEStronglyMeasurable w (areaMeasure U ρ)) {B C : ℝ} {K L M N : ℝ≥0}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKt : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) (w z))
    {Q : Lp V p (areaMeasure U ρ) →L[ℝ] W1p V U ρ p}
    (hQ : (ω.floerConformalW1pOperator U ρ p J Ks Kt w).comp Q = ContinuousLinearMap.id ℝ _)
    (hF : MemLp (fun z ↦ (√(ρ z))⁻¹ • ω.floerOperator J Ks Kt w z) p (areaMeasure U ρ))
    {k : W1p V U ρ p} (hk : ω.floerConformalW1pOperator U ρ p J Ks Kt w k = 0) {κ r : ℝ}
    (hkκ : ‖k‖ ≤ κ)
    (hκr : 2 * ‖Q‖ * (‖continuousValue (V := V) p hρ‖ * (2 * K + M * B + N)) * (κ + r) ≤ 1)
    (hr : 2 * ‖Q‖ * (eLpNorm (fun z ↦ (√(ρ z))⁻¹ • ω.floerOperator J Ks Kt w z) p
        (areaMeasure U ρ)).toReal +
      ‖Q‖ * (‖continuousValue (V := V) p hρ‖ * (2 * K + M * B + N)) * κ ^ 2 ≤ r) :
    ∃ ξ : W1p V U ρ p, ‖ξ - k‖ ≤ r ∧
      (∀ᵐ z ∂(areaMeasure U ρ),
        (√(ρ z))⁻¹ • fderiv ℝ w z (1, 0) + ((ξ : Lp (V × V × V) p (areaMeasure U ρ)) z).2.1 +
            J z (w z + continuousValue p hρ ξ z)
              ((√(ρ z))⁻¹ • fderiv ℝ w z (0, 1) +
                ((ξ : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2) +
          ω.floerConformalZerothOrder ρ J Ks Kt z (w z + continuousValue p hρ ξ z) = 0) ∧
      ξ - Q (ω.floerConformalW1pOperator U ρ p J Ks Kt w ξ) = k := by
  have hJL (z : ℝ × ℝ) : LipschitzWith K (J z) :=
    lipschitzWith_of_norm_hasFDerivAt_le (hJ z) (hJ'K z)
  have hGL (z : ℝ × ℝ) : LipschitzWith L (ω.floerConformalZerothOrder ρ J Ks Kt z) :=
    lipschitzWith_of_norm_hasFDerivAt_le (hG z) (hG'K z)
  -- `D_w` is the linearization of the conformal Floer section at `0`.
  have hD := quasilinearLinearization_zero_eq_floerConformalW1pOperator hρ hp hpt hJc hJ'c hG'c hw
    hwB hJC hJ'K hG'K (.of_forall fun z ↦ hJ z _) (.of_forall fun z ↦ hG z _) (.of_forall hKt)
  rw [← hD] at hQ hk ⊢
  obtain ⟨ξ, hξk, hξc, hξ⟩ := exists_norm_sub_le_add_quasilinearSection_eq_zero_and_sub_apply_eq
    (fst_ae_eq_continuousValue hρ hp hpt) (ae_areaMeasure_mem hρ.isWeight.isOpen.measurableSet)
    hJc hGc hJ'c hG'c hw (aestronglyMeasurable_inv_sqrt_smul_fderiv hρ.isWeight.aemeasurable w _)
    hwB hJC hJ hJ'K hJ'L hG hG'K hG'L hQ (c := hF.toLp) hk hkκ hκr (by rwa [Lp.norm_toLp])
  exact ⟨ξ, hξk, (add_floerConformalSection_eq_zero_iff
    (fst_ae_eq_continuousValue hρ hp hpt) (ae_areaMeasure_mem hρ.isWeight.isOpen.measurableSet) hJc
    hGc hρ.isWeight.aemeasurable hw hwB hJC hJL hGL hF.coeFn_toLp ξ).1
      (by rwa [floerConformalSection_def]), hξ⟩

/-- **Moving the base map of a solution, for a conformal metric.** If `δ ∈ W^{1,p}_0(U, V)`,
`2 < p < ∞`, represents the orthonormal jet of the difference `w - w'` of two maps that are
differentiable at the points of `U`, then `w' + (ξ + δ)` solves the Floer equation in jet form in
the orthonormal frame when `w + ξ` does. -/
theorem ae_floerConformal_add_of_ae_eq_orthonormalJet_sub (hρ : HasBoundedGeometry U ρ)
    (hp : 2 < p) (hpt : p ≠ ∞) {w' : ℝ × ℝ → V} (hw : ∀ z ∈ U, DifferentiableAt ℝ w z)
    (hw' : ∀ z ∈ U, DifferentiableAt ℝ w' z) {δ ξ : W1p V U ρ p}
    (hδ : (δ : Lp (V × V × V) p (areaMeasure U ρ)) =ᵐ[areaMeasure U ρ]
      orthonormalJet ρ (w - w'))
    (hξF : ∀ᵐ z ∂(areaMeasure U ρ),
      (√(ρ z))⁻¹ • fderiv ℝ w z (1, 0) + ((ξ : Lp (V × V × V) p (areaMeasure U ρ)) z).2.1 +
          J z (w z + continuousValue p hρ ξ z)
            ((√(ρ z))⁻¹ • fderiv ℝ w z (0, 1) +
              ((ξ : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2) +
        ω.floerConformalZerothOrder ρ J Ks Kt z (w z + continuousValue p hρ ξ z) = 0) :
    ∀ᵐ z ∂(areaMeasure U ρ),
      (√(ρ z))⁻¹ • fderiv ℝ w' z (1, 0) +
            (((ξ + δ : W1p V U ρ p) : Lp (V × V × V) p (areaMeasure U ρ)) z).2.1 +
          J z (w' z + continuousValue p hρ (ξ + δ) z)
            ((√(ρ z))⁻¹ • fderiv ℝ w' z (0, 1) +
              (((ξ + δ : W1p V U ρ p) : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2) +
        ω.floerConformalZerothOrder ρ J Ks Kt z (w' z + continuousValue p hρ (ξ + δ) z) = 0 := by
  filter_upwards [hξF, hδ, fst_ae_eq_continuousValue hρ hp hpt δ,
    Lp.coeFn_add (ξ : Lp (V × V × V) p (areaMeasure U ρ)) δ,
    ae_areaMeasure_mem hρ.isWeight.isOpen.measurableSet] with z hz hδz heδ hadd hzU
  have h0 : w' z + continuousValue p hρ (ξ + δ) z = w z + continuousValue p hρ ξ z := by
    rw [map_add, add_apply, ← heδ, hδz, orthonormalJet_apply]
    dsimp only [Pi.sub_apply]
    abel
  rw [h0, Submodule.coe_add, hadd, Pi.add_apply, hδz, orthonormalJet_apply]
  simp only [fderiv_sub (hw z hzU) (hw' z hzU), sub_apply, Prod.snd_add, Prod.fst_add, smul_sub]
  have hadd' (a b c : V) : a + (b + (c - a)) = c + b := by abel
  rw [hadd', hadd', hz]

end TauCeti.SymplecticForm
