/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Hessian.ChangeOfVariables
public import TauCeti.Analysis.PDE.Regularity.Hessian.HalfSpace.ContinuousCoefficient
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Flattening
public import TauCeti.Analysis.Sobolev.Wkp.ChangeOfVariables.Bounds
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Analysis.Holder.Jet.Bounds
import TauCeti.Analysis.Sobolev.Wkp.Gluing
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm.Basic

/-!
# The Calderón–Zygmund estimate up to a `C^{1,1}` boundary for continuous coefficients

Let `E` be a finite-dimensional real inner product space, `1 < p < ∞`, and let `Ω ⊆ ℝ × E` be open.
This file proves the `W^{2,p}` estimate up to the boundary for strong solutions of the
non-divergence-form equation

`tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = f` in `Ω`, `u = 0` on `∂Ω`,

whose principal coefficients are continuous up to the boundary and elliptic there, and whose
lower-order coefficients are bounded:

* `TauCeti.exists_lpNorm_iteratedGradient_le_of_continuousWithinAt_of_lipschitzOnWith_fderiv`:
  the estimate `‖D²u‖_{Lᵖ(Ω ∩ K)} ≤ C (‖f‖ + ‖∇u‖ + ‖u‖)` for a compact `K` inside an open set
  `U` on which a change of variables of class `C^{1,1}`, of order one with Lipschitz derivative,
  straightens `Ω` to a half-space, for solutions vanishing on `∂Ω ∩ U`; it is the curved
  counterpart of the estimate near a flat boundary portion
  (`TauCeti.exists_lpNorm_iteratedGradient_le_of_continuousWithinAt_of_normalHalfSpace`), and such
  charts flatten the boundary of a domain of class `C^{1,1}`;
* `TauCeti.exists_lpNorm_iteratedGradient_le_of_forall_lpNorm_iteratedGradient_le`: the step
  shared with other classes of coefficients, which transports an estimate for the equation
  satisfied by `u ∘ Φ` on the flat side back to `Ω`, together with the measurability and bounds of
  the lower-order coefficients of that equation
  (`TauCeti.aestronglyMeasurable_comp_and_ae_norm_apply_sub_sum_le`);
* `TauCeti.exists_lpNorm_iteratedGradient_le_of_continuousWithinAt_of_isChangeOfVariables`: the
  same estimate for a change of variables of order two, whose derivative is Lipschitz on compact
  subsets of its domain;
* near a boundary portion which, in rigid coordinates, is the graph of a differentiable function
  with locally Lipschitz derivative, the estimate `‖D²u‖_{Lᵖ(Ω ∩ V)} ≤ C (‖f‖ + ‖∇u‖ + ‖u‖)` holds
  on a neighbourhood `V` of each of its points
  (`exists_lpNorm_iteratedGradient_le_of_continuousWithinAt_of_locallyLipschitz_fderiv_graph`,
  in the `TauCeti` namespace);
* on a bounded open set with `C^{1,1}` boundary, `‖D²u‖_{Lᵖ(Ω)} ≤ C (‖f‖ + ‖∇u‖ + ‖u‖)` for every
  `u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` solving the equation
  (`exists_norm_iteratedGradient_le_of_continuousWithinAt_of_locallyLipschitz_fderiv_graph`, in
  the `TauCeti` namespace).

Norms without a subscript are those of `Lᵖ(Ω)`. As in the flat case, the principal coefficients
`A` need only be measurable, continuous within `Ω` at the points where the estimate is taken
and elliptic there, and need not be symmetric. The local estimates ask the measurability of the
coefficients, the bounds on `b` and `c` and the equation only on the part of `Ω` in the open set
where the solution vanishes on `∂Ω`. The constants depend on the domain, the coefficients and `p`,
not on `u` or `f`. The global estimate is Gilbarg–Trudinger's Theorem 9.13 with the gradient term
still on the right; an interpolation inequality for `‖∇u‖` removes it, and it is the a priori
estimate behind the solvability of the Dirichlet problem in `W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)`
(Gilbarg–Trudinger, Theorem 9.15). The boundary of `Ω` is described as in Evans, Appendix C.1, by
height functions, here differentiable with locally Lipschitz derivative, which is the class
`C^{1,1}` of Gilbarg–Trudinger's Theorem 9.13; a `C²` height function is one. The flattening chart
and its inverse are then of class `C^{1,1}` too.

## The argument

This is the proof of Gilbarg–Trudinger, Theorem 9.13, by flattening the boundary.

* **Flattening.** Let `Φ` map the part of `U'` in the half-space `H = {a < x.fst}` onto `Ω ∩ U`,
  with inverse `Ψ`, both of class `C^{1,1}`. Then `v = u ∘ Φ` solves an equation of the same form
  on `H ∩ U'`
  (`TauCeti.PDE.ae_traceCLM_comp_iteratedGradient_compOfLipschitzFDerivL_add_inner_add_mul_eq`,
  with the right inverse `DΨ(Φ x)` of `DΦ(x)`), with principal part `DΨ ∘ A ∘ DΨ†` and a
  first-order coefficient involving `A`, `DΨ` and the almost everywhere defined, bounded `D²Φ`
  (`OrthonormalBasis.norm_apply_sub_sum_le`). The principal part is again continuous and elliptic at
  the points of `Ψ(K)`. The new first-order coefficient is bounded once `A` is: since `A` is
  continuous within `Ω` at the points of `K`, it is bounded near `K`, and the chart is first
  restricted there. Zero boundary values are carried along by cutting off
  (`TauCeti.Wkp.IsChangeOfVariables.exists_w1p0_value_ae_eq_mul_value_of_ae_eq`).
* **The flat estimate.** The flat estimate on `H ∩ U'`, for the compact set `Ψ(K)`, bounds
  `‖D²v‖_{Lᵖ(H ∩ Ψ(K))}` by the `Lᵖ` norms of `f ∘ Φ`, `∇v` and `v`.
* **Back to `Ω`.** Since `u = v ∘ Ψ`, the chain rule bounds `‖D²u‖` by `‖D²v ∘ Ψ‖` and
  `‖∇v ∘ Ψ‖` (`TauCeti.Wkp.norm_iteratedGradient_compOfLipschitzFDerivL_le_ae`), and precomposition
  with a change of variables is bounded on `Lᵖ` (`TauCeti.Wkp.IsChangeOfVariables.lpNorm_comp_le`),
  as are `∇v` and `v` by `∇u` and `u`.
* **Charts of order two.** The derivatives of a change of variables of order two are `C¹`, hence
  Lipschitz on compact sets. Restricting the chart to `U ∩ W` for an open `W ⊇ K` with compact
  closure in `U` gives a chart of class `C^{1,1}`.
* **Graphs.** In rigid coordinates `e` the map `Φ = e⁻¹ ∘ G⁻¹`, with `G` graph flattening by
  the height function, carries a neighbourhood of `0` in the half-space `{0 < x.fst}` onto `Ω`
  near the boundary point; `Φ` and its inverse `Ψ = G ∘ e` are changes of variables of order one
  with Lipschitz derivatives
  (`TauCeti.exists_isChangeOfVariables_normalHalfSpace_of_locallyLipschitz_fderiv`).
* **Covering.** Interior points are handled by the same flat estimate on a ball inside `Ω` and
  inside a half-space. Finitely many of the neighbourhoods cover the compact closure of `Ω`, and
  the `Lᵖ` norm on `Ω` is at most the sum of those on the pieces
  (`TauCeti.Wkp.exists_norm_iteratedGradient_le_of_forall_mem_closure`).

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Section 6.2 (straightening the boundary) and Theorem 9.13 with its proof.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., Appendix C.1 (`Cᵏ` boundaries).
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Metric InnerProductSpace Filter
open scoped ENNReal NNReal Gradient ContDiff Topology

namespace TauCeti

open Wkp

section Transport

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {mu : Measure F} [mu.IsAddHaarMeasure] {p : ℝ≥0∞}
  [Fact (1 ≤ p)] {Omega U U' Ω' : Opens F} {Φ Ψ : F → F} {L L' c c' : ℝ} {M M' : ℝ≥0}

/-- **The equation along a straightening chart.** If `u ∈ W^{2,p}(Ω)` solves
`tr (A ∘ D²u) + ⟪b, ∇u⟫ + c₀ u = f` almost everywhere on `Ω ∩ U`, then `u ∘ Φ` solves the
transformed equation of
`TauCeti.PDE.ae_traceCLM_comp_iteratedGradient_compOfLipschitzFDerivL_add_inner_add_mul_eq` on
`Ω'`, for a change of variables `Φ` of class `C^{1,1}` from `Ω'` into `Ω ∩ U` and right inverses
`N(x)` of `DΦ(x)`. -/
theorem ae_traceCLM_comp_iteratedGradient_compOfLipschitzFDerivL_restrictL_eq {ι : Type*}
    [Fintype ι] (e : OrthonormalBasis ι ℝ F) (hΦ : IsChangeOfVariables 1 Ω' (Omega ⊓ U) Φ L c)
    (hM : LipschitzOnWith M (fderiv ℝ Φ) Ω') {N : F → F →L[ℝ] F}
    (hN : ∀ x ∈ (Ω' : Set F), fderiv ℝ Φ x ∘L N x = ContinuousLinearMap.id ℝ F) (hp : p ≠ ⊤)
    {u : Wkp mu Omega p 2} {A : F → F →L[ℝ] F} {b : F → F} {c₀ f : F → ℝ}
    (hu : ∀ᵐ y ∂mu.restrict ((Omega : Set F) ∩ U),
      traceCLM ℝ F (A y ∘L iteratedGradient 1 u y) +
        ⟪b y, iteratedGradient 0 (lowerOrder 1 u) y⟫_ℝ + c₀ y * value 2 u y = f y) :
    ∀ᵐ x ∂mu.restrict Ω',
      traceCLM ℝ F ((N x ∘L A (Φ x) ∘L (N x).adjoint) ∘L
          iteratedGradient 1 (compOfLipschitzFDerivL hΦ hM hp (restrictL inf_le_left 2 u)) x) +
        ⟪N x (b (Φ x) - ∑ i, fderiv ℝ (fderiv ℝ Φ) x (e i)
            (N x ((A (Φ x)).adjoint ((N x).adjoint (e i))))),
          iteratedGradient 0
            (lowerOrder 1 (compOfLipschitzFDerivL hΦ hM hp (restrictL inf_le_left 2 u))) x⟫_ℝ +
        c₀ (Φ x) * value 2 (compOfLipschitzFDerivL hΦ hM hp (restrictL inf_le_left 2 u)) x =
          f (Φ x) := by
  refine PDE.ae_traceCLM_comp_iteratedGradient_compOfLipschitzFDerivL_add_inner_add_mul_eq hΦ hM
    hp hN e ?_
  rw [← Opens.coe_inf] at hu
  filter_upwards [hu, iteratedGradient_restrictL_ae inf_le_left 1 u,
    iteratedGradient_restrictL_ae inf_le_left 0 (lowerOrder 1 u),
    value_restrictL_ae inf_le_left 2 u] with y h1 h2 h3 h4
  rw [lowerOrder_restrictL, h2, h3, h4]
  exact h1

/-- **The Hessian back along a straightening chart.** Let `Ψ` be a change of variables of order one
from `Ω ∩ U` into `Ω'` with constants `L'` and `c'`, whose derivative is `M'`-Lipschitz, and
let `u` restrict on `Ω ∩ U` to `v ∘ Ψ`. Then for every compact `K ⊆ U`,
`‖D²u‖_{Lᵖ(Ω ∩ K)} ≤ L'² c'^(-1/p) ‖D²v‖_{Lᵖ(Ω' ∩ Ψ(K))} + M' c'^(-1/p) ‖∇v‖_{Lᵖ(Ω')}`. -/
private theorem lpNorm_iteratedGradient_inter_le
    (hΨ : IsChangeOfVariables 1 (Omega ⊓ U) Ω' Ψ L' c')
    (hM' : LipschitzOnWith M' (fderiv ℝ Ψ) (Omega ⊓ U : Opens F)) (hp : p ≠ ⊤) {K : Set F}
    (hK : IsCompact K) (hKU : K ⊆ U) (u : Wkp mu Omega p 2) (v : Wkp mu Ω' p 2)
    (hv : compOfLipschitzFDerivL hΨ hM' hp v = restrictL inf_le_left 2 u) :
    lpNorm (iteratedGradient 1 u) p (mu.restrict ((Omega : Set F) ∩ K)) ≤
      L' ^ 2 * (c'⁻¹ ^ (1 / p).toReal *
          lpNorm (iteratedGradient 1 v) p (mu.restrict ((Ω' : Set F) ∩ Ψ '' K))) +
        M' * (c'⁻¹ ^ (1 / p).toReal * ‖iteratedGradient 0 (lowerOrder 1 v)‖) := by
  have hsub : (Omega : Set F) ∩ K ⊆ (Omega ⊓ U : Opens F) := fun y hy => ⟨hy.1, hKU hy.2⟩
  have hS : MeasurableSet ((Omega : Set F) ∩ K) :=
    Omega.isOpen.measurableSet.inter hK.isClosed.measurableSet
  -- Pointwise, by the chain rule for `u = v ∘ Ψ`.
  have hpt : ∀ᵐ y ∂mu.restrict ((Omega : Set F) ∩ K), ‖iteratedGradient 1 u y‖ ≤
      ‖L' ^ 2 * ‖iteratedGradient 1 v (Ψ y)‖ +
        M' * ‖iteratedGradient 0 (lowerOrder 1 v) (Ψ y)‖‖ := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub
        (norm_iteratedGradient_compOfLipschitzFDerivL_le_ae hΨ hM' hp v),
      ae_restrict_of_ae_restrict_of_subset hsub
        (iteratedGradient_restrictL_ae inf_le_left 1 u)] with y h1 h2
    rw [hv, h2] at h1
    rwa [Real.norm_of_nonneg (by positivity)]
  -- Both terms on the right are compositions with `Ψ`, bounded on `Lᵖ`.
  have hmaps1 : MapsTo Ψ ((Omega : Set F) ∩ K) ((Ω' : Set F) ∩ Ψ '' K) := fun y hy =>
    ⟨hΨ.mapsTo (hsub hy), mem_image_of_mem Ψ hy.2⟩
  have hmaps2 : MapsTo Ψ ((Omega : Set F) ∩ K) Ω' := fun y hy => hΨ.mapsTo (hsub hy)
  have hv1 : MemLp (iteratedGradient 1 v) p (mu.restrict ((Ω' : Set F) ∩ Ψ '' K)) :=
    (Lp.memLp _).mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
  have hm1 := (hΨ.memLp_comp hS hsub hmaps1 hv1).norm.const_mul (L' ^ 2)
  have hm2 := (hΨ.memLp_comp hS hsub hmaps2
    (Lp.memLp (iteratedGradient 0 (lowerOrder 1 v)))).norm.const_mul (M' : ℝ)
  rw [Lp.norm_def, toReal_eLpNorm]
  calc lpNorm (iteratedGradient 1 u) p (mu.restrict ((Omega : Set F) ∩ K))
      ≤ 1 * lpNorm (fun y => L' ^ 2 * ‖iteratedGradient 1 v (Ψ y)‖ +
          M' * ‖iteratedGradient 0 (lowerOrder 1 v) (Ψ y)‖) p
          (mu.restrict ((Omega : Set F) ∩ K)) :=
        lpNorm_le_mul_lpNorm_of_ae_le_mul ((Lp.aestronglyMeasurable _).mono_measure
          (Measure.restrict_mono inter_subset_left le_rfl))
          (hm1.add hm2) (by simpa only [one_mul] using hpt)
    _ ≤ lpNorm (fun y => L' ^ 2 * ‖iteratedGradient 1 v (Ψ y)‖) p
          (mu.restrict ((Omega : Set F) ∩ K)) +
        lpNorm (fun y => (M' : ℝ) * ‖iteratedGradient 0 (lowerOrder 1 v) (Ψ y)‖) p
          (mu.restrict ((Omega : Set F) ∩ K)) := by
      rw [one_mul]
      exact lpNorm_add_le hm1 Fact.out
    _ ≤ _ := by
      gcongr
      · exact hΨ.lpNorm_le_of_ae_le_mul_comp hS hsub hmaps1 (sq_nonneg L')
          hm1.aestronglyMeasurable hv1
          (ae_of_all _ fun y => by rw [norm_mul, norm_norm, Real.norm_of_nonneg (sq_nonneg L')])
      · exact hΨ.lpNorm_le_of_ae_le_mul_comp hS hsub hmaps2 M'.coe_nonneg
          hm2.aestronglyMeasurable (Lp.memLp _)
          (ae_of_all _ fun y => by rw [norm_mul, norm_norm, Real.norm_of_nonneg M'.coe_nonneg])

/-- **The lower-order terms along a straightening chart.** For a change of variables `Φ` of class
`C^{1,1}` from `Ω'` into `Ω ∩ U` with constants `L ≥ 0` and `c`, the gradient and the value of
`v = u ∘ Φ` are bounded on `Ω'` by `L c^(-1/p)` times the gradient and by `c^(-1/p)` times the value
of `u` on `Ω`. -/
private theorem norm_lowerOrder_compOfLipschitzFDerivL_restrictL_le
    (hΦ : IsChangeOfVariables 1 Ω' (Omega ⊓ U) Φ L c) (hM : LipschitzOnWith M (fderiv ℝ Φ) Ω')
    (hp : p ≠ ⊤) (hL : 0 ≤ L) (u : Wkp mu Omega p 2) :
    ‖iteratedGradient 0 (lowerOrder 1 (compOfLipschitzFDerivL hΦ hM hp
        (restrictL inf_le_left 2 u)))‖ ≤
      L * (c⁻¹ ^ (1 / p).toReal * ‖iteratedGradient 0 (lowerOrder 1 u)‖) ∧
    ‖value 2 (compOfLipschitzFDerivL hΦ hM hp (restrictL inf_le_left 2 u))‖ ≤
      c⁻¹ ^ (1 / p).toReal * ‖value 2 u‖ := by
  have hD : mu.restrict ((Omega ⊓ U : Opens F) : Set F) ≤ mu.restrict Omega :=
    Measure.restrict_mono_set _ (SetLike.coe_subset_coe.2 inf_le_left)
  have hκ : 0 ≤ c⁻¹ ^ (1 / p).toReal := Real.rpow_nonneg (inv_nonneg.2 hΦ.pos.le) _
  constructor
  · have h := norm_gradient_firstOrder_compOfLipschitzFDerivL_le hΦ hM hp hL
      (restrictL inf_le_left 2 u)
    rw [gradient_firstOrder_one, gradient_firstOrder_one, lowerOrder_restrictL] at h
    refine h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hκ) hL)
    exact (Lp.norm_eq_lpNorm_of_ae_eq EventuallyEq.rfl).trans_le (lpNorm_le_norm_of_ae_eq_of_le hD
      (iteratedGradient_restrictL_ae inf_le_left 0 (lowerOrder 1 u)))
  · refine (norm_value_compOfLipschitzFDerivL_le hΦ hM hp _).trans
      (mul_le_mul_of_nonneg_left ?_ hκ)
    exact (Lp.norm_eq_lpNorm_of_ae_eq EventuallyEq.rfl).trans_le (lpNorm_le_norm_of_ae_eq_of_le hD
      (value_restrictL_ae inf_le_left 2 u))

/-- The arithmetic combining the estimates in
`TauCeti.exists_lpNorm_iteratedGradient_le_of_forall_lpNorm_iteratedGradient_le`. -/
private theorem le_mul_add_add_of_le_add {Y X F G V f g w κ κ' L L' M' C₀ : ℝ} (hκ : 0 ≤ κ)
    (hκ' : 0 ≤ κ') (hL : 0 ≤ L) (hM' : 0 ≤ M') (hF0 : 0 ≤ F) (hG0 : 0 ≤ G)
    (hV0 : 0 ≤ V) (hf : 0 ≤ f) (hg : 0 ≤ g) (hw : 0 ≤ w) (hX : X ≤ C₀ * (F + G + V))
    (hF : F ≤ κ * f) (hG : G ≤ L * (κ * g)) (hV : V ≤ κ * w)
    (hY : Y ≤ L' ^ 2 * (κ' * X) + M' * (κ' * G)) :
    Y ≤ (L' ^ 2 * κ' * max C₀ 0 + M' * κ') * (κ * (1 + L)) * (f + g + w) := by
  have hX' : X ≤ max C₀ 0 * (F + G + V) :=
    hX.trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (by positivity))
  have hsum : F + G + V ≤ κ * (1 + L) * (f + g + w) := by
    nlinarith [mul_nonneg (mul_nonneg hκ hL) hf, mul_nonneg (mul_nonneg hκ hL) hw,
      mul_nonneg hκ hg]
  have h1 : L' ^ 2 * (κ' * X) ≤ L' ^ 2 * κ' * max C₀ 0 * (F + G + V) := by
    have := mul_le_mul_of_nonneg_left hX' (by positivity : 0 ≤ L' ^ 2 * κ')
    linarith
  have h2 : M' * (κ' * G) ≤ M' * κ' * (F + G + V) := by
    have := mul_nonneg (mul_nonneg hM' hκ') (add_nonneg hF0 hV0)
    nlinarith
  calc Y ≤ (L' ^ 2 * κ' * max C₀ 0 + M' * κ') * (F + G + V) := by linarith
    _ ≤ _ := by
      rw [mul_assoc _ (κ * (1 + L))]
      exact mul_le_mul_of_nonneg_left hsum (add_nonneg (mul_nonneg (mul_nonneg (sq_nonneg L') hκ')
        (le_max_right C₀ 0)) (mul_nonneg hM' hκ'))

/-- **A flat estimate transported along a straightening chart.** Let `Φ` and `Ψ` be mutually
inverse changes of variables of order one between `U'` and `U`, with Lipschitz derivatives and
`L ≥ 0`, such that `Φ` maps the part of `U'` in an open set `S` onto `Ω ∩ U`, and let `K ⊆ U` be
compact. Suppose that, with a constant `C₀`, the estimate
`‖D²v‖_{Lᵖ(S ∩ U' ∩ Ψ(K))} ≤ C₀ (‖g‖ + ‖∇v‖ + ‖v‖)` holds for every `v ∈ W^{2,p}(S ∩ U')` with
`ψ v ∈ W^{1,p}_0(S ∩ U')` for every smooth `ψ` compactly supported in `U'` that solves the
equation of `TauCeti.ae_traceCLM_comp_iteratedGradient_compOfLipschitzFDerivL_restrictL_eq`, the
equation satisfied by `u ∘ Φ`, with right-hand side `g ∈ Lᵖ(S ∩ U')` and the right inverses
`DΨ(Φ x)` of `DΦ(x)`. Then there is a constant `C`, depending only on `C₀`, the chart, `K` and
`p`, and not on the coefficients `A`, `b` and `c₀`, such that every `u ∈ W^{2,p}(Ω)` with
`ψ u ∈ W^{1,p}_0(Ω)` for every smooth `ψ` compactly supported in `U` and solving
`tr (A ∘ D²u) + ⟪b, ∇u⟫ + c₀ u = f ∈ Lᵖ(Ω)` almost everywhere on `Ω ∩ U` satisfies
`‖D²u‖_{Lᵖ(Ω ∩ K)} ≤ C (‖f‖ + ‖∇u‖ + ‖u‖)`, with the norms on the right those of `Lᵖ(Ω)`. -/
theorem exists_lpNorm_iteratedGradient_le_of_forall_lpNorm_iteratedGradient_le {ι : Type*}
    [Fintype ι] (e : OrthonormalBasis ι ℝ F) (hp_top : p ≠ ⊤) {S : Opens F} (hL : 0 ≤ L)
    (hΦ : IsChangeOfVariables 1 U' U Φ L c) (hΦM : LipschitzOnWith M (fderiv ℝ Φ) U')
    (hΨ : IsChangeOfVariables 1 U U' Ψ L' c') (hΨM : LipschitzOnWith M' (fderiv ℝ Ψ) U)
    (hΨΦ : LeftInvOn Ψ Φ U') (hΦΨ : RightInvOn Ψ Φ U)
    (himage : Φ '' ((S : Set F) ∩ U') = (Omega : Set F) ∩ U) {K : Set F} (hK : IsCompact K)
    (hKU : K ⊆ U) (C₀ : ℝ) :
    ∃ C : ℝ, ∀ {A : F → F →L[ℝ] F} {b : F → F} {c₀ : F → ℝ},
    (∀ (v : Wkp mu (S ⊓ U') p 2) (g : Lp ℝ p (mu.restrict (S ⊓ U' : Opens F))),
      (∀ ψ : F → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U' →
        ∃ w : W1p0 mu (S ⊓ U') p, W1p.value (w : W1p mu (S ⊓ U') p) =ᵐ[mu.restrict
          (S ⊓ U' : Opens F)] fun x => ψ x * value 2 v x) →
      (∀ᵐ x ∂mu.restrict (S ⊓ U' : Opens F),
        traceCLM ℝ F ((fderiv ℝ Ψ (Φ x) ∘L A (Φ x) ∘L (fderiv ℝ Ψ (Φ x)).adjoint) ∘L
            iteratedGradient 1 v x) +
          ⟪fderiv ℝ Ψ (Φ x) (b (Φ x) - ∑ i, fderiv ℝ (fderiv ℝ Φ) x (e i)
              (fderiv ℝ Ψ (Φ x) ((A (Φ x)).adjoint ((fderiv ℝ Ψ (Φ x)).adjoint (e i))))),
            iteratedGradient 0 (lowerOrder 1 v) x⟫_ℝ + c₀ (Φ x) * value 2 v x = g x) →
      lpNorm (iteratedGradient 1 v) p (mu.restrict ((S ⊓ U' : Opens F) ∩ Ψ '' K)) ≤
        C₀ * (‖g‖ + ‖iteratedGradient 0 (lowerOrder 1 v)‖ + ‖value 2 v‖)) →
    ∀ (u : Wkp mu Omega p 2) (f : Lp ℝ p (mu.restrict Omega)),
      (∀ ψ : F → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
        ∃ v : W1p0 mu Omega p,
          W1p.value (v : W1p mu Omega p) =ᵐ[mu.restrict Omega] fun x => ψ x * value 2 u x) →
      (∀ᵐ x ∂mu.restrict ((Omega : Set F) ∩ U),
        traceCLM ℝ F (A x ∘L iteratedGradient 1 u x) +
          ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c₀ x * value 2 u x = f x) →
      lpNorm (iteratedGradient 1 u) p (mu.restrict ((Omega : Set F) ∩ K)) ≤
        C * (‖f‖ + ‖iteratedGradient 0 (lowerOrder 1 u)‖ + ‖value 2 u‖) := by
  -- Restrict the chart to the flat side `Ω' = S ∩ U'` and the curved side `D = Ω ∩ U`.
  obtain ⟨hΦ', hΨ'⟩ := hΦ.inf_of_image_eq hΨ hΨΦ himage
  have hΦM' : LipschitzOnWith M (fderiv ℝ Φ) (S ⊓ U' : Opens F) := hΦM.mono fun x hx => hx.2
  have hΨM' : LipschitzOnWith M' (fderiv ℝ Ψ) (Omega ⊓ U : Opens F) := hΨM.mono fun y hy => hy.2
  have hΦΩ : MapsTo Φ (S ⊓ U' : Opens F) Omega := fun x hx => (hΦ'.mapsTo hx).1
  -- `DΨ(Φ x)` is a right inverse of `DΦ(x)`, by the chain rule for `Φ ∘ Ψ = id` at `Φ x`.
  have hN : ∀ x ∈ ((S ⊓ U' : Opens F) : Set F),
      fderiv ℝ Φ x ∘L fderiv ℝ Ψ (Φ x) = ContinuousLinearMap.id ℝ F := fun x hx => by
    simpa [hΨΦ hx.2] using hΨ.fderiv_comp_fderiv_eq_id hΦ hΦΨ hΨΦ (hΦ.mapsTo hx.2)
  have hκ : 0 ≤ c⁻¹ ^ (1 / p).toReal := Real.rpow_nonneg (inv_nonneg.2 hΦ.pos.le) _
  have hκ' : 0 ≤ c'⁻¹ ^ (1 / p).toReal := Real.rpow_nonneg (inv_nonneg.2 hΨ.pos.le) _
  refine ⟨(L' ^ 2 * c'⁻¹ ^ (1 / p).toReal * max C₀ 0 + M' * c'⁻¹ ^ (1 / p).toReal) *
    (c⁻¹ ^ (1 / p).toReal * (1 + L)), fun {A b c₀} hC₀ u f hu0 heq => ?_⟩
  set v := compOfLipschitzFDerivL hΦ' hΦM' hp_top (restrictL inf_le_left 2 u)
  -- The right-hand side `f ∘ Φ` on the flat side, and the estimate there.
  have hfΦ : MemLp (fun x => f (Φ x)) p (mu.restrict ((S ⊓ U' : Opens F) : Set F)) :=
    hΦ'.memLp_comp (S ⊓ U').isOpen.measurableSet subset_rfl hΦΩ (Lp.memLp f)
  have hv : value 2 v =ᵐ[mu.restrict ((S ⊓ U' : Opens F) : Set F)]
      fun x => value 2 u (Φ x) := by
    filter_upwards [value_compOfLipschitzFDerivL_ae hΦ' hΦM' hp_top (restrictL inf_le_left 2 u),
      hΦ'.ae_comp (value_restrictL_ae inf_le_left 2 u)] with x h1 h2
    rw [h1, h2]
  have hest := hC₀ v (hfΦ.toLp _)
    (hΦ'.exists_w1p0_value_ae_eq_mul_value_of_ae_eq hp_top hΦ.differentiableOn.continuousOn
      hΦ.mapsTo (hΨ.differentiableOn.continuousOn.mono fun y hy => hy.2) hΨ'.mapsTo
      (hΨΦ.mono fun x hx => hx.2) hu0 hv)
    (by
      filter_upwards [ae_traceCLM_comp_iteratedGradient_compOfLipschitzFDerivL_restrictL_eq e hΦ'
        hΦM' hN hp_top heq, hfΦ.coeFn_toLp] with x h1 h2
      rwa [h2])
  -- The three terms on the right of the flat estimate, in terms of `u` and `f`.
  have hF : ‖hfΦ.toLp _‖ ≤ c⁻¹ ^ (1 / p).toReal * ‖f‖ := by
    rw [Lp.norm_toLp, toReal_eLpNorm, Lp.norm_def, toReal_eLpNorm]
    exact hΦ'.lpNorm_comp_le (S ⊓ U').isOpen.measurableSet subset_rfl hΦΩ (Lp.memLp f)
  -- The lower-order terms of `u ∘ Φ`, bounded on `Ω ∩ U` and then on `Ω`.
  obtain ⟨hG, hV⟩ := norm_lowerOrder_compOfLipschitzFDerivL_restrictL_le hΦ' hΦM' hp_top hL u
  -- Back to `Ω`, along `Ψ`.
  have hlhs := lpNorm_iteratedGradient_inter_le hΨ' hΨM' hp_top hK hKU u _
    (compOfLipschitzFDerivL_compOfLipschitzFDerivL_of_rightInvOn hΦ' hΦM' hΨ' hΨM'
      (hΦΨ.mono fun y hy => hy.2) hp_top _)
  exact le_mul_add_add_of_le_add hκ hκ' hL M'.coe_nonneg (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hest hF hG hV hlhs

/-- **The coefficients along a straightening chart.** Let `Φ` and `Ψ` be mutually inverse changes
of variables of order one between `U'` and `U`, with `‖DΨ‖ ≤ L'` on `U` and `DΦ` Lipschitz with
constant `M` on `U'`, such that `Φ` maps the part of `U'` in an open set `S` onto `Ω ∩ U`. Let `A`,
`b` and `c₀` be measurable on `Ω ∩ U`, with `‖A‖ ≤ Λ`, `‖b‖ ≤ β` and `|c₀| ≤ γ` almost everywhere
there. Then on `S ∩ U'` the composition `A ∘ Φ` is measurable, the first-order coefficient of the
equation of
`TauCeti.ae_traceCLM_comp_iteratedGradient_compOfLipschitzFDerivL_restrictL_eq` for `u ∘ Φ` is
measurable and bounded by `L' (β + n M L'² Λ)` almost everywhere, with `n` the size of the basis
`e`, and `c₀ ∘ Φ` is measurable and bounded by `γ` almost everywhere. -/
theorem aestronglyMeasurable_comp_and_ae_norm_apply_sub_sum_le {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ F) {S : Opens F} (hΦ : IsChangeOfVariables 1 U' U Φ L c)
    (hΦM : LipschitzOnWith M (fderiv ℝ Φ) U') (hΨ : IsChangeOfVariables 1 U U' Ψ L' c')
    (hΨΦ : LeftInvOn Ψ Φ U') (himage : Φ '' ((S : Set F) ∩ U') = (Omega : Set F) ∩ U)
    {A : F → F →L[ℝ] F} (hA : AEStronglyMeasurable A (mu.restrict ((Omega : Set F) ∩ U))) {Λ : ℝ}
    (hAΛ : ∀ᵐ x ∂mu.restrict ((Omega : Set F) ∩ U), ‖A x‖ ≤ Λ) {b : F → F} {β : ℝ}
    (hb : AEStronglyMeasurable b (mu.restrict ((Omega : Set F) ∩ U)))
    (hbβ : ∀ᵐ x ∂mu.restrict ((Omega : Set F) ∩ U), ‖b x‖ ≤ β) {c₀ : F → ℝ} {γ : ℝ}
    (hc : AEStronglyMeasurable c₀ (mu.restrict ((Omega : Set F) ∩ U)))
    (hcγ : ∀ᵐ x ∂mu.restrict ((Omega : Set F) ∩ U), |c₀ x| ≤ γ) :
    AEStronglyMeasurable (fun x => A (Φ x)) (mu.restrict (S ⊓ U' : Opens F)) ∧
      AEStronglyMeasurable (fun x => fderiv ℝ Ψ (Φ x) (b (Φ x) - ∑ i, fderiv ℝ (fderiv ℝ Φ) x
        (e i) (fderiv ℝ Ψ (Φ x) ((A (Φ x)).adjoint ((fderiv ℝ Ψ (Φ x)).adjoint (e i))))))
        (mu.restrict (S ⊓ U' : Opens F)) ∧
      (∀ᵐ x ∂mu.restrict (S ⊓ U' : Opens F),
        ‖fderiv ℝ Ψ (Φ x) (b (Φ x) - ∑ i, fderiv ℝ (fderiv ℝ Φ) x (e i)
          (fderiv ℝ Ψ (Φ x) ((A (Φ x)).adjoint ((fderiv ℝ Ψ (Φ x)).adjoint (e i)))))‖ ≤
          L' * (β + Fintype.card ι * (M * (L' ^ 2 * Λ)))) ∧
      AEStronglyMeasurable (fun x => c₀ (Φ x)) (mu.restrict (S ⊓ U' : Opens F)) ∧
      ∀ᵐ x ∂mu.restrict (S ⊓ U' : Opens F), |c₀ (Φ x)| ≤ γ := by
  have hΦ' := (hΦ.inf_of_image_eq hΨ hΨΦ himage).1
  have hΩ'm : MeasurableSet ((S ⊓ U' : Opens F) : Set F) := (S ⊓ U').isOpen.measurableSet
  rw [← Opens.coe_inf] at hA hAΛ hb hbβ hc hcγ
  -- Composition with `Φ` preserves almost-everywhere properties and measurability.
  have hac : (mu.restrict ((S ⊓ U' : Opens F) : Set F)).map Φ ≪
      mu.restrict ((Omega ⊓ U : Opens F) : Set F) :=
    Measure.absolutelyContinuous_of_le_smul (hΦ'.map_restrict_le mu)
  have hAΦ := (hA.mono_ac hac).comp_aemeasurable hΦ'.aemeasurable
  have hΦU : MapsTo Φ (S ⊓ U' : Opens F) U := fun x hx => (hΦ'.mapsTo hx).2
  -- The right inverse `DΨ ∘ Φ` of `DΦ` is continuous on `S ∩ U'`, hence measurable there.
  have hN : AEStronglyMeasurable (fun x => fderiv ℝ Ψ (Φ x)) (mu.restrict (S ⊓ U' : Opens F)) :=
    ((hΨ.contDiffOn.continuousOn_fderiv_of_isOpen U.isOpen le_rfl).comp
      (hΦ.differentiableOn.continuousOn.mono fun x (hx : x ∈ ((S ⊓ U' : Opens F) : Set F)) =>
        hx.2) hΦU).aestronglyMeasurable hΩ'm
  refine ⟨hAΦ, e.aestronglyMeasurable_apply_sub_sum hN hAΦ
    ((hb.mono_ac hac).comp_aemeasurable hΦ'.aemeasurable), ?_,
    (hc.mono_ac hac).comp_aemeasurable hΦ'.aemeasurable,
    hΦ'.ae_comp hcγ⟩
  filter_upwards [hΦ'.ae_comp hAΛ, hΦ'.ae_comp hbβ, ae_restrict_mem hΩ'm] with x hxA hx hxΩ'
  exact e.norm_apply_sub_sum_le (hΨ.norm_fderiv_le _ (hΦU hxΩ'))
    (norm_fderiv_le_of_lipschitzOn ℝ (U'.isOpen.mem_nhds hxΩ'.2) hΦM) hxA hx

end Transport

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The flat estimate for the pulled-back equation.** In the setting of
`TauCeti.exists_lpNorm_iteratedGradient_le_of_continuousWithinAt_of_lipschitzOnWith_fderiv`, with
`A` bounded by `Λ` on `Ω ∩ U`, the coefficients of the equation for `u ∘ Φ` on `H ∩ U'`, written
with the right inverses `DΨ(Φ x)` of `DΦ(x)`, satisfy the hypotheses of the flat estimate on the
compact set `Ψ(K)`. -/
private theorem exists_lpNorm_iteratedGradient_le_of_pullback (hp : 1 < p) (hp_top : p ≠ ⊤)
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ (WithLp 2 (ℝ × E))) (a : ℝ)
    {Omega U U' : Opens (WithLp 2 (ℝ × E))} {Φ Ψ : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)}
    {L L' c c' : ℝ} {M : ℝ≥0} (hΦ : IsChangeOfVariables 1 U' U Φ L c)
    (hΦM : LipschitzOnWith M (fderiv ℝ Φ) U') (hΨ : IsChangeOfVariables 1 U U' Ψ L' c')
    (hΨΦ : LeftInvOn Ψ Φ U') (hΦΨ : RightInvOn Ψ Φ U)
    (himage : Φ '' ((normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))) ∩ U') =
      (Omega : Set (WithLp 2 (ℝ × E))) ∩ U)
    {K : Set (WithLp 2 (ℝ × E))} (hK : IsCompact K) (hKU : K ⊆ U)
    {A : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)}
    (hA : AEStronglyMeasurable A (volume.restrict ((Omega : Set (WithLp 2 (ℝ × E))) ∩ U))) {Λ : ℝ}
    (hAΛ : ∀ y ∈ (Omega : Set (WithLp 2 (ℝ × E))) ∩ U, ‖A y‖ ≤ Λ)
    (hcont : ∀ x ∈ K, ContinuousWithinAt A Omega x)
    (hell : ∀ x ∈ K, x ∈ closure (Omega : Set (WithLp 2 (ℝ × E))) →
      ∃ lam : ℝ, 0 < lam ∧ ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫_ℝ)
    {b : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} {β : ℝ}
    (hb : AEStronglyMeasurable b (volume.restrict ((Omega : Set (WithLp 2 (ℝ × E))) ∩ U)))
    (hbβ : ∀ᵐ x ∂volume.restrict ((Omega : Set (WithLp 2 (ℝ × E))) ∩ U), ‖b x‖ ≤ β)
    {c₀ : WithLp 2 (ℝ × E) → ℝ} {γ : ℝ}
    (hc : AEStronglyMeasurable c₀ (volume.restrict ((Omega : Set (WithLp 2 (ℝ × E))) ∩ U)))
    (hcγ : ∀ᵐ x ∂volume.restrict ((Omega : Set (WithLp 2 (ℝ × E))) ∩ U), |c₀ x| ≤ γ) :
    ∃ C : ℝ, ∀ (v : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace a ⊓ U') p 2)
      (f : Lp ℝ p ((volume : Measure (WithLp 2 (ℝ × E))).restrict
        (normalHalfSpace (E := E) a ⊓ U' : Opens (WithLp 2 (ℝ × E))))),
      (∀ ψ : WithLp 2 (ℝ × E) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U' →
        ∃ w : W1p0 (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace a ⊓ U') p,
          W1p.value (w : W1p volume (normalHalfSpace a ⊓ U') p) =ᵐ[volume.restrict
            (normalHalfSpace (E := E) a ⊓ U' : Opens (WithLp 2 (ℝ × E)))]
            fun x => ψ x * Wkp.value 2 v x) →
      (∀ᵐ x ∂volume.restrict (normalHalfSpace (E := E) a ⊓ U' : Opens (WithLp 2 (ℝ × E))),
        traceCLM ℝ (WithLp 2 (ℝ × E))
            ((fderiv ℝ Ψ (Φ x) ∘L A (Φ x) ∘L (fderiv ℝ Ψ (Φ x)).adjoint) ∘L
              iteratedGradient 1 v x) +
          ⟪fderiv ℝ Ψ (Φ x) (b (Φ x) - ∑ i, fderiv ℝ (fderiv ℝ Φ) x (e i)
              (fderiv ℝ Ψ (Φ x) ((A (Φ x)).adjoint ((fderiv ℝ Ψ (Φ x)).adjoint (e i))))),
            iteratedGradient 0 (lowerOrder 1 v) x⟫_ℝ + c₀ (Φ x) * value 2 v x = f x) →
      lpNorm (iteratedGradient 1 v) p (volume.restrict
          ((normalHalfSpace (E := E) a ⊓ U' : Opens (WithLp 2 (ℝ × E))) ∩ Ψ '' K)) ≤
        C * (‖f‖ + ‖iteratedGradient 0 (lowerOrder 1 v)‖ + ‖value 2 v‖) := by
  set Ω' : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) a ⊓ U'
  have hΩ'm : MeasurableSet (Ω' : Set (WithLp 2 (ℝ × E))) := Ω'.isOpen.measurableSet
  have hΦmaps := (hΦ.inf_of_image_eq hΨ hΨΦ himage).1.mapsTo
  have hΦc : ContinuousOn Φ U' := hΦ.differentiableOn.continuousOn
  obtain ⟨hAΦ, hb', hbβ', hc', hcγ'⟩ := aestronglyMeasurable_comp_and_ae_norm_apply_sub_sum_le e
    hΦ hΦM hΨ hΨΦ himage hA
    (ae_restrict_of_forall_mem (Omega.isOpen.inter U.isOpen).measurableSet hAΛ) hb hbβ hc hcγ
  have hA' := PDE.aestronglyMeasurable_comp_comp_adjoint hΨ hΩ'm (hΦc.mono fun x hx => hx.2)
    (fun x hx => (hΦmaps hx).2) hAΦ
  have hsub : volume.restrict ((Ω' : Set (WithLp 2 (ℝ × E))) ∩ U') ≤
      volume.restrict (Ω' : Set (WithLp 2 (ℝ × E))) :=
    Measure.restrict_mono inter_subset_left le_rfl
  refine (exists_lpNorm_iteratedGradient_le_of_continuousWithinAt_of_normalHalfSpace hp hp_top a
    (Omega := Ω') (U := U') (by simp [Ω'])
    (hK.image_of_continuousOn (hΨ.differentiableOn.continuousOn.mono hKU))
    ((hΨ.mapsTo.mono_left hKU).image_subset) (hA'.mono_measure hsub) ?_ ?_ (hb'.mono_measure hsub)
    (ae_mono hsub hbβ') (hc'.mono_measure hsub) (ae_mono hsub hcγ')).elim fun C hC =>
      ⟨C, fun v f hv0 heq =>
        (hC v ((Lp.memLp f).mono_measure hsub) hv0 (ae_mono hsub heq)).trans ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    have hyx : Φ (Ψ y) = y := hΦΨ (hKU hy)
    exact PDE.continuousWithinAt_comp_comp_adjoint hΨ
      (hΦc.continuousAt (U'.isOpen.mem_nhds (hΨ.mapsTo (hKU hy)))).continuousWithinAt
      (by rw [hyx]; exact hKU hy) (fun x hx => (hΦmaps hx).1) (by rw [hyx]; exact hcont y hy)
  · rintro _ ⟨y, hy, rfl⟩ hcl
    have hyx : Φ (Ψ y) = y := hΦΨ (hKU hy)
    have hyΩ : y ∈ closure (Omega : Set (WithLp 2 (ℝ × E))) := by
      have h := ((hΦc.continuousAt (U'.isOpen.mem_nhds (hΨ.mapsTo (hKU hy)))).continuousWithinAt
        (s := Ω')).mem_closure_image hcl
      rw [hyx] at h
      exact closure_mono (hΦmaps.image_subset.trans fun y hy => hy.1) h
    obtain ⟨lam, hlam, hA₀⟩ := hell y hy hyΩ
    have h := PDE.nondivPullbackPrincipal_elliptic (A := A) hΦ hΨ hΨΦ hΦΨ (hΨ.mapsTo (hKU hy))
      hlam (by rw [hyx]; exact hA₀)
    simp only [PDE.nondivPullbackPrincipal_apply] at h
    exact ⟨_, h⟩
  · gcongr <;> exact lpNorm_le_norm_of_ae_eq_of_le hsub .rfl

/-- **The estimate for bounded principal coefficients.** The statement of
`TauCeti.exists_lpNorm_iteratedGradient_le_of_continuousWithinAt_of_lipschitzOnWith_fderiv`, under
the additional hypotheses that `A` is bounded on `Ω ∩ U` and that the constant `L` is
nonnegative. -/
private theorem exists_lpNorm_iteratedGradient_le_of_norm_le (hp : 1 < p) (hp_top : p ≠ ⊤)
    (a : ℝ) {Omega U U' : Opens (WithLp 2 (ℝ × E))}
    {Φ Ψ : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} {L L' c c' : ℝ} {M M' : ℝ≥0} (hL : 0 ≤ L)
    (hΦ : IsChangeOfVariables 1 U' U Φ L c)
    (hΦM : LipschitzOnWith M (fderiv ℝ Φ) U') (hΨ : IsChangeOfVariables 1 U U' Ψ L' c')
    (hΨM : LipschitzOnWith M' (fderiv ℝ Ψ) U) (hΨΦ : LeftInvOn Ψ Φ U') (hΦΨ : RightInvOn Ψ Φ U)
    (himage : Φ '' ((normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))) ∩ U') =
      (Omega : Set (WithLp 2 (ℝ × E))) ∩ U)
    {K : Set (WithLp 2 (ℝ × E))} (hK : IsCompact K) (hKU : K ⊆ U)
    {A : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)}
    (hA : AEStronglyMeasurable A (volume.restrict ((Omega : Set (WithLp 2 (ℝ × E))) ∩ U))) {Λ : ℝ}
    (hAΛ : ∀ y ∈ (Omega : Set (WithLp 2 (ℝ × E))) ∩ U, ‖A y‖ ≤ Λ)
    (hcont : ∀ x ∈ K, ContinuousWithinAt A Omega x)
    (hell : ∀ x ∈ K, x ∈ closure (Omega : Set (WithLp 2 (ℝ × E))) →
      ∃ lam : ℝ, 0 < lam ∧ ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫_ℝ)
    {b : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} {β : ℝ}
    (hb : AEStronglyMeasurable b (volume.restrict ((Omega : Set (WithLp 2 (ℝ × E))) ∩ U)))
    (hbβ : ∀ᵐ x ∂volume.restrict ((Omega : Set (WithLp 2 (ℝ × E))) ∩ U), ‖b x‖ ≤ β)
    {c₀ : WithLp 2 (ℝ × E) → ℝ} {γ : ℝ}
    (hc : AEStronglyMeasurable c₀ (volume.restrict ((Omega : Set (WithLp 2 (ℝ × E))) ∩ U)))
    (hcγ : ∀ᵐ x ∂volume.restrict ((Omega : Set (WithLp 2 (ℝ × E))) ∩ U), |c₀ x| ≤ γ) :
    ∃ C : ℝ, ∀ (u : Wkp (volume : Measure (WithLp 2 (ℝ × E))) Omega p 2)
      (f : Lp ℝ p ((volume : Measure (WithLp 2 (ℝ × E))).restrict Omega)),
      (∀ ψ : WithLp 2 (ℝ × E) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
        ∃ v : W1p0 (volume : Measure (WithLp 2 (ℝ × E))) Omega p,
          W1p.value (v : W1p volume Omega p) =ᵐ[volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))]
            fun x => ψ x * Wkp.value 2 u x) →
      (∀ᵐ x ∂volume.restrict ((Omega : Set (WithLp 2 (ℝ × E))) ∩ U),
        traceCLM ℝ (WithLp 2 (ℝ × E)) (A x ∘L Wkp.iteratedGradient 1 u x) +
          ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ + c₀ x * Wkp.value 2 u x = f x) →
      lpNorm (Wkp.iteratedGradient 1 u) p
          (volume.restrict ((Omega : Set (WithLp 2 (ℝ × E))) ∩ K)) ≤
        C * (‖f‖ + ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ + ‖Wkp.value 2 u‖) := by
  obtain ⟨C₀, hC₀⟩ := exists_lpNorm_iteratedGradient_le_of_pullback hp hp_top
    (stdOrthonormalBasis ℝ (WithLp 2 (ℝ × E))) a hΦ hΦM hΨ hΨΦ hΦΨ himage hK hKU hA hAΛ hcont hell
    hb hbβ hc hcγ
  obtain ⟨C, hC⟩ := exists_lpNorm_iteratedGradient_le_of_forall_lpNorm_iteratedGradient_le
    (mu := volume) (stdOrthonormalBasis ℝ (WithLp 2 (ℝ × E))) hp_top hL hΦ hΦM hΨ hΨM hΨΦ hΦΨ
    himage hK hKU C₀
  exact ⟨C, hC hC₀⟩

/-- **The Calderón–Zygmund estimate near a boundary portion straightened by a `C^{1,1}` chart.** Let
`1 < p < ∞`, let `Ω, U, U' ⊆ ℝ × E` be open, and let `Φ` and `Ψ` be mutually inverse changes of
variables of order one between `U'` and `U`, with Lipschitz derivatives, such that `Φ` maps the part
of `U'` in the half-space `H = {a < x.fst}` onto `Ω ∩ U`. Let `K ⊆ U` be compact, let `A` be a
field of endomorphisms of `ℝ × E`, measurable on `Ω ∩ U`, continuous within `Ω` at every point of
`K` and elliptic at every point of `K` in the closure of `Ω`, and let `b` and `c` be measurable on
`Ω ∩ U` with `‖b‖ ≤ β` and `|c| ≤ γ` almost everywhere there. Then there is a constant `C` such that
every `u ∈ W^{2,p}(Ω)` with `ψ u ∈ W^{1,p}_0(Ω)` for every smooth `ψ` compactly supported in `U`
(zero boundary values on `∂Ω ∩ U`) and solving

`tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = f ∈ Lᵖ(Ω)` almost everywhere on `Ω ∩ U`

satisfies `‖D²u‖_{Lᵖ(Ω ∩ K)} ≤ C (‖f‖_{Lᵖ(Ω)} + ‖∇u‖_{Lᵖ(Ω)} + ‖u‖_{Lᵖ(Ω)})`. The set `K` may meet
`∂Ω`, and nothing is assumed about `∂Ω` outside `U`. Such charts flatten the boundary of a domain
of class `C^{1,1}`. -/
theorem exists_lpNorm_iteratedGradient_le_of_continuousWithinAt_of_lipschitzOnWith_fderiv
    (hp : 1 < p) (hp_top : p ≠ ⊤) (a : ℝ) {Omega U U' : Opens (WithLp 2 (ℝ × E))}
    {Φ Ψ : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} {L L' c c' : ℝ} {M M' : ℝ≥0}
    (hΦ : IsChangeOfVariables 1 U' U Φ L c) (hΦM : LipschitzOnWith M (fderiv ℝ Φ) U')
    (hΨ : IsChangeOfVariables 1 U U' Ψ L' c') (hΨM : LipschitzOnWith M' (fderiv ℝ Ψ) U)
    (hΨΦ : LeftInvOn Ψ Φ U') (hΦΨ : RightInvOn Ψ Φ U)
    (himage : Φ '' ((normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))) ∩ U') =
      (Omega : Set (WithLp 2 (ℝ × E))) ∩ U)
    {K : Set (WithLp 2 (ℝ × E))} (hK : IsCompact K) (hKU : K ⊆ U)
    {A : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)}
    (hA : AEStronglyMeasurable A (volume.restrict ((Omega : Set (WithLp 2 (ℝ × E))) ∩ U)))
    (hcont : ∀ x ∈ K, ContinuousWithinAt A Omega x)
    (hell : ∀ x ∈ K, x ∈ closure (Omega : Set (WithLp 2 (ℝ × E))) →
      ∃ lam : ℝ, 0 < lam ∧ ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫_ℝ)
    {b : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} {β : ℝ}
    (hb : AEStronglyMeasurable b (volume.restrict ((Omega : Set (WithLp 2 (ℝ × E))) ∩ U)))
    (hbβ : ∀ᵐ x ∂volume.restrict ((Omega : Set (WithLp 2 (ℝ × E))) ∩ U), ‖b x‖ ≤ β)
    {c₀ : WithLp 2 (ℝ × E) → ℝ} {γ : ℝ}
    (hc : AEStronglyMeasurable c₀ (volume.restrict ((Omega : Set (WithLp 2 (ℝ × E))) ∩ U)))
    (hcγ : ∀ᵐ x ∂volume.restrict ((Omega : Set (WithLp 2 (ℝ × E))) ∩ U), |c₀ x| ≤ γ) :
    ∃ C : ℝ, ∀ (u : Wkp (volume : Measure (WithLp 2 (ℝ × E))) Omega p 2)
      (f : Lp ℝ p ((volume : Measure (WithLp 2 (ℝ × E))).restrict Omega)),
      (∀ ψ : WithLp 2 (ℝ × E) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
        ∃ v : W1p0 (volume : Measure (WithLp 2 (ℝ × E))) Omega p,
          W1p.value (v : W1p volume Omega p) =ᵐ[volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))]
            fun x => ψ x * Wkp.value 2 u x) →
      (∀ᵐ x ∂volume.restrict ((Omega : Set (WithLp 2 (ℝ × E))) ∩ U),
        traceCLM ℝ (WithLp 2 (ℝ × E)) (A x ∘L Wkp.iteratedGradient 1 u x) +
          ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ + c₀ x * Wkp.value 2 u x = f x) →
      lpNorm (Wkp.iteratedGradient 1 u) p
          (volume.restrict ((Omega : Set (WithLp 2 (ℝ × E))) ∩ K)) ≤
        C * (‖f‖ + ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ + ‖Wkp.value 2 u‖) := by
  -- `A` is bounded on `Ω ∩ W` for an open `W ⊇ K`: near each point of `K` by continuity within
  -- `Ω`, and then on a finite subcover.
  have hloc (x : WithLp 2 (ℝ × E)) (hx : x ∈ K) : ∃ t : Set (WithLp 2 (ℝ × E)), IsOpen t ∧
      x ∈ t ∧ ∀ y ∈ t, y ∈ (Omega : Set (WithLp 2 (ℝ × E))) → ‖A y‖ ≤ ‖A x‖ + 1 := by
    have h := ContinuousWithinAt.norm (f := A) (hcont x hx)
    obtain ⟨t, ht, htO, hxt⟩ := _root_.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1
      (h.tendsto.eventually_lt_const (lt_add_one ‖A x‖)))
    exact ⟨t, htO, hxt, fun y hy hyΩ => (ht y hy hyΩ).le⟩
  choose! t ht hxt hAt using hloc
  obtain ⟨I, hIK, hKI⟩ := hK.elim_nhds_subcover t fun x hx => (ht x hx).mem_nhds (hxt x hx)
  let W : Opens (WithLp 2 (ℝ × E)) := ⟨⋃ x ∈ I, t x, isOpen_biUnion fun x hx => ht x (hIK x hx)⟩
  have hAW : ∀ y ∈ (Omega : Set (WithLp 2 (ℝ × E))) ∩ (U ⊓ W : Opens (WithLp 2 (ℝ × E))),
      ‖A y‖ ≤ ∑ x ∈ I, (‖A x‖ + 1) := fun y hy => by
    obtain ⟨x, hxI, hyx⟩ := mem_iUnion₂.1 hy.2.2
    exact (hAt x (hIK x hxI) y hyx hy.1).trans
      (Finset.single_le_sum (f := fun x => ‖A x‖ + 1) (fun x _ => by positivity) hxI)
  -- Restrict the chart to `U ∩ W`, with `L ≥ 0`. The restricted flat side lies in
  -- `U'`, since it is the image of `U ∩ W` under `Ψ`.
  obtain ⟨U'₁, hΦ₁, hΨ₁, hΨΦ₁, hΦΨ₁, himage₁⟩ :=
    hΦ.exists_inf_of_image_eq hΨ hΨΦ hΦΨ himage W
  have hU'₁ : (U'₁ : Set (WithLp 2 (ℝ × E))) ⊆ U' := fun x hx =>
    hΨΦ₁ hx ▸ hΨ.mapsTo (hΦ₁.mapsTo hx).1
  have hD : volume.restrict ((Omega : Set (WithLp 2 (ℝ × E))) ∩
      (U ⊓ W : Opens (WithLp 2 (ℝ × E)))) ≤
      volume.restrict ((Omega : Set (WithLp 2 (ℝ × E))) ∩ U) :=
    Measure.restrict_mono (inter_subset_inter_right _ inter_subset_left) le_rfl
  obtain ⟨C, hC⟩ := exists_lpNorm_iteratedGradient_le_of_norm_le hp hp_top a (le_max_right L 0)
    (hΦ₁.mono_const (le_max_left L 0) hΦ₁.pos le_rfl) (hΦM.mono hU'₁) hΨ₁
    (hΨM.mono fun y hy => hy.1) hΨΦ₁ hΦΨ₁ himage₁ hK (fun x hx => ⟨hKU hx, hKI hx⟩)
    (hA.mono_measure hD) hAW hcont hell (hb.mono_measure hD) (ae_mono hD hbβ) (hc.mono_measure hD)
    (ae_mono hD hcγ)
  exact ⟨C, fun u f hu0 heq => hC u f (fun ψ hψ hψc hψs => hu0 ψ hψ hψc fun x hx => (hψs hx).1)
    (ae_mono hD heq)⟩

/-- **The Calderón–Zygmund estimate near a straightened boundary portion.** Let `1 < p < ∞`, let
`Ω, U, U' ⊆ ℝ × E` be open, and let `Φ` and `Ψ` be mutually inverse changes of variables of order
two between `U'` and `U` such that `Φ` maps the part of `U'` in the half-space `H = {a < x.fst}`
onto `Ω ∩ U`. Let `K ⊆ U` be compact, let `A` be a field of endomorphisms of `ℝ × E`, measurable on
`Ω ∩ U`, continuous within `Ω` at every point of `K` and elliptic at every point of `K` in the
closure of `Ω`, and let `b` and `c` be measurable on `Ω ∩ U` with `‖b‖ ≤ β` and `|c| ≤ γ` almost
everywhere there. Then there is a constant `C` such that every `u ∈ W^{2,p}(Ω)` with
`ψ u ∈ W^{1,p}_0(Ω)` for every smooth `ψ` compactly supported in `U` (zero boundary values on
`∂Ω ∩ U`) and solving

`tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = f ∈ Lᵖ(Ω)` almost everywhere on `Ω ∩ U`

satisfies `‖D²u‖_{Lᵖ(Ω ∩ K)} ≤ C (‖f‖_{Lᵖ(Ω)} + ‖∇u‖_{Lᵖ(Ω)} + ‖u‖_{Lᵖ(Ω)})`. The set `K` may meet
`∂Ω`, and nothing is assumed about `∂Ω` outside `U`. -/
theorem exists_lpNorm_iteratedGradient_le_of_continuousWithinAt_of_isChangeOfVariables
    (hp : 1 < p) (hp_top : p ≠ ⊤) (a : ℝ) {Omega U U' : Opens (WithLp 2 (ℝ × E))}
    {Φ Ψ : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} {L L' c c' : ℝ}
    (hΦ : IsChangeOfVariables 2 U' U Φ L c) (hΨ : IsChangeOfVariables 2 U U' Ψ L' c')
    (hΨΦ : LeftInvOn Ψ Φ U') (hΦΨ : RightInvOn Ψ Φ U)
    (himage : Φ '' ((normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))) ∩ U') =
      (Omega : Set (WithLp 2 (ℝ × E))) ∩ U)
    {K : Set (WithLp 2 (ℝ × E))} (hK : IsCompact K) (hKU : K ⊆ U)
    {A : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)}
    (hA : AEStronglyMeasurable A (volume.restrict ((Omega : Set (WithLp 2 (ℝ × E))) ∩ U)))
    (hcont : ∀ x ∈ K, ContinuousWithinAt A Omega x)
    (hell : ∀ x ∈ K, x ∈ closure (Omega : Set (WithLp 2 (ℝ × E))) →
      ∃ lam : ℝ, 0 < lam ∧ ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫_ℝ)
    {b : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} {β : ℝ}
    (hb : AEStronglyMeasurable b (volume.restrict ((Omega : Set (WithLp 2 (ℝ × E))) ∩ U)))
    (hbβ : ∀ᵐ x ∂volume.restrict ((Omega : Set (WithLp 2 (ℝ × E))) ∩ U), ‖b x‖ ≤ β)
    {c₀ : WithLp 2 (ℝ × E) → ℝ} {γ : ℝ}
    (hc : AEStronglyMeasurable c₀ (volume.restrict ((Omega : Set (WithLp 2 (ℝ × E))) ∩ U)))
    (hcγ : ∀ᵐ x ∂volume.restrict ((Omega : Set (WithLp 2 (ℝ × E))) ∩ U), |c₀ x| ≤ γ) :
    ∃ C : ℝ, ∀ (u : Wkp (volume : Measure (WithLp 2 (ℝ × E))) Omega p 2)
      (f : Lp ℝ p ((volume : Measure (WithLp 2 (ℝ × E))).restrict Omega)),
      (∀ ψ : WithLp 2 (ℝ × E) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
        ∃ v : W1p0 (volume : Measure (WithLp 2 (ℝ × E))) Omega p,
          W1p.value (v : W1p volume Omega p) =ᵐ[volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))]
            fun x => ψ x * Wkp.value 2 u x) →
      (∀ᵐ x ∂volume.restrict ((Omega : Set (WithLp 2 (ℝ × E))) ∩ U),
        traceCLM ℝ (WithLp 2 (ℝ × E)) (A x ∘L Wkp.iteratedGradient 1 u x) +
          ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ + c₀ x * Wkp.value 2 u x = f x) →
      lpNorm (Wkp.iteratedGradient 1 u) p
          (volume.restrict ((Omega : Set (WithLp 2 (ℝ × E))) ∩ K)) ≤
        C * (‖f‖ + ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ + ‖Wkp.value 2 u‖) := by
  -- Restrict the chart to `U ∩ W` for an open `W ⊇ K` with compact closure in `U`. The derivatives
  -- of the charts are `C¹`, hence Lipschitz on the compact sets `closure W ⊆ U` and
  -- `Ψ (closure W) ⊆ U'`, which contain the two sides of the restricted chart.
  obtain ⟨W, hWo, hKW, hWU, hWc⟩ :=
    exists_open_between_and_isCompact_closure hK U.isOpen hKU
  obtain ⟨U'₁, hΦ₁, hΨ₁, hΨΦ₁, hΦΨ₁, himage₁⟩ :=
    hΦ.exists_inf_of_image_eq hΨ hΨΦ hΦΨ himage ⟨W, hWo⟩
  have hΨc : ContinuousOn Ψ U := hΨ.differentiableOn.continuousOn
  have hΨWc : IsCompact (Ψ '' closure W) := hWc.image_of_continuousOn (hΨc.mono hWU)
  obtain ⟨M, hΦM⟩ := ((hΦ.contDiffOn_fderiv.locallyLipschitzOn_of_isOpen U'.isOpen).mono
    (hΨ.mapsTo.mono_left hWU).image_subset).exists_lipschitzOnWith_of_compact hΨWc
  obtain ⟨M', hΨM⟩ := ((hΨ.contDiffOn_fderiv.locallyLipschitzOn_of_isOpen U.isOpen).mono
    hWU).exists_lipschitzOnWith_of_compact hWc
  have hU'₁ : (U'₁ : Set (WithLp 2 (ℝ × E))) ⊆ Ψ '' closure W := fun x hx =>
    ⟨Φ x, subset_closure (hΦ₁.mapsTo hx).2, hΨΦ₁ hx⟩
  have hD : volume.restrict ((Omega : Set (WithLp 2 (ℝ × E))) ∩
      (U ⊓ ⟨W, hWo⟩ : Opens (WithLp 2 (ℝ × E)))) ≤
      volume.restrict ((Omega : Set (WithLp 2 (ℝ × E))) ∩ U) :=
    Measure.restrict_mono (inter_subset_inter_right _ inter_subset_left) le_rfl
  obtain ⟨C, hC⟩ :=
    exists_lpNorm_iteratedGradient_le_of_continuousWithinAt_of_lipschitzOnWith_fderiv hp hp_top a
      (hΦ₁.mono one_le_two) (hΦM.mono hU'₁) (hΨ₁.mono one_le_two)
      (hΨM.mono fun y hy => subset_closure hy.2) hΨΦ₁ hΦΨ₁ himage₁ hK
      (fun x hx => ⟨hKU hx, hKW hx⟩) (hA.mono_measure hD) hcont hell (hb.mono_measure hD)
      (ae_mono hD hbβ) (hc.mono_measure hD) (ae_mono hD hcγ)
  exact ⟨C, fun u f hu0 heq => hC u f (fun ψ hψ hψc hψs => hu0 ψ hψ hψc fun x hx => (hψs hx).1)
    (ae_mono hD heq)⟩

/-- **The Calderón–Zygmund estimate near a `C^{1,1}` boundary graph.** Let `1 < p < ∞` and let
`Ω ⊆ ℝ × E` be open. Suppose that inside the normal cylinder of half-height `h₀` and radius `r₀`,
in rigid coordinates `e` centred at `e⁻¹ 0`, `Ω` is the region `{φ(y) < t}` above the graph of a
differentiable function `φ : E → ℝ` with locally Lipschitz derivative and `φ 0 = 0`, so that
`e⁻¹ 0` is a boundary point. Let `W` be an open neighbourhood of `e⁻¹ 0`, let `A` be a field of
endomorphisms of `ℝ × E`, measurable on `Ω ∩ W`, continuous within `Ω` at every point of `W` and
elliptic at every point of `W` in the closure of `Ω`, and let `b` and `c` be measurable on `Ω ∩ W`
with `‖b‖ ≤ β` and `|c| ≤ γ` almost everywhere there. Then there are an open neighbourhood `V` of
`e⁻¹ 0` and a constant `C` such that every `u ∈ W^{2,p}(Ω)` with `ψ u ∈ W^{1,p}_0(Ω)` for every
smooth `ψ` compactly supported in `W` (zero boundary values on `∂Ω ∩ W`) and solving

`tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = f ∈ Lᵖ(Ω)` almost everywhere on `Ω ∩ W`

satisfies `‖D²u‖_{Lᵖ(Ω ∩ V)} ≤ C (‖f‖_{Lᵖ(Ω)} + ‖∇u‖_{Lᵖ(Ω)} + ‖u‖_{Lᵖ(Ω)})`. -/
theorem exists_lpNorm_iteratedGradient_le_of_continuousWithinAt_of_locallyLipschitz_fderiv_graph
    (hp : 1 < p) (hp_top : p ≠ ⊤) {Omega W : Opens (WithLp 2 (ℝ × E))}
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ}
    {h₀ r₀ : ℝ} (hh₀ : 0 < h₀) (hr₀ : 0 < r₀) (hφ0 : φ 0 = 0) (hφ : Differentiable ℝ φ)
    (hDφ : LocallyLipschitz (fderiv ℝ φ))
    (hgraph : ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Omega ↔ φ z.snd < z.fst))
    (hW : e.symm 0 ∈ W)
    {A : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)}
    (hA : AEStronglyMeasurable A (volume.restrict ((Omega : Set (WithLp 2 (ℝ × E))) ∩ W)))
    (hcont : ∀ x ∈ W, ContinuousWithinAt A Omega x)
    (hell : ∀ x ∈ W, x ∈ closure (Omega : Set (WithLp 2 (ℝ × E))) →
      ∃ lam : ℝ, 0 < lam ∧ ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫_ℝ)
    {b : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} {β : ℝ}
    (hb : AEStronglyMeasurable b (volume.restrict ((Omega : Set (WithLp 2 (ℝ × E))) ∩ W)))
    (hbβ : ∀ᵐ x ∂volume.restrict ((Omega : Set (WithLp 2 (ℝ × E))) ∩ W), ‖b x‖ ≤ β)
    {c₀ : WithLp 2 (ℝ × E) → ℝ} {γ : ℝ}
    (hc : AEStronglyMeasurable c₀ (volume.restrict ((Omega : Set (WithLp 2 (ℝ × E))) ∩ W)))
    (hcγ : ∀ᵐ x ∂volume.restrict ((Omega : Set (WithLp 2 (ℝ × E))) ∩ W), |c₀ x| ≤ γ) :
    ∃ V : Opens (WithLp 2 (ℝ × E)), e.symm 0 ∈ V ∧ ∃ C : ℝ,
      ∀ (u : Wkp (volume : Measure (WithLp 2 (ℝ × E))) Omega p 2)
        (f : Lp ℝ p ((volume : Measure (WithLp 2 (ℝ × E))).restrict Omega)),
        (∀ ψ : WithLp 2 (ℝ × E) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ W →
          ∃ v : W1p0 (volume : Measure (WithLp 2 (ℝ × E))) Omega p,
            W1p.value (v : W1p volume Omega p) =ᵐ[volume.restrict
              (Omega : Set (WithLp 2 (ℝ × E)))] fun x => ψ x * Wkp.value 2 u x) →
        (∀ᵐ x ∂volume.restrict ((Omega : Set (WithLp 2 (ℝ × E))) ∩ W),
          traceCLM ℝ (WithLp 2 (ℝ × E)) (A x ∘L Wkp.iteratedGradient 1 u x) +
            ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ + c₀ x * Wkp.value 2 u x =
              f x) →
        lpNorm (Wkp.iteratedGradient 1 u) p
            (volume.restrict ((Omega : Set (WithLp 2 (ℝ × E))) ∩ V)) ≤
          C * (‖f‖ + ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ + ‖Wkp.value 2 u‖) := by
  -- Flatten the boundary by `Φ = e⁻¹ ∘ G⁻¹`, `G` graph flattening by `φ`, with inverse `G ∘ e`;
  -- both are of class `C^{1,1}`.
  obtain ⟨U', U, L, M, h0, -, hΦ, hΨ, hΦM, hΨM, himage⟩ :=
    exists_isChangeOfVariables_normalHalfSpace_of_locallyLipschitz_fderiv hh₀ hr₀ hφ0 hφ hDφ
      hgraph
  set G := graphFlattening φ hφ.continuous
  have hΦ0 : (e.symm ∘ G.symm) 0 = e.symm 0 := by simp [G, hφ0]
  -- Restrict the chart to `U ∩ W` and take a closed ball about `e⁻¹ 0` inside it.
  obtain ⟨U'₂, hΦ₂, hΨ₂, hΨΦ₂, hΦΨ₂, himage₂⟩ :=
    hΦ.exists_inf_of_image_eq hΨ (fun x _ => by simp) (fun y _ => by simp) himage W
  have hU'₂ : (U'₂ : Set (WithLp 2 (ℝ × E))) ⊆ U' := fun x hx =>
    hΨΦ₂ hx ▸ hΨ.mapsTo (hΦ₂.mapsTo hx).1
  obtain ⟨ρ, hρ, hρU⟩ := nhds_basis_closedBall.mem_iff.1
    ((U ⊓ W).isOpen.mem_nhds ⟨hΦ0 ▸ hΦ.mapsTo h0, hW⟩)
  have hD : volume.restrict ((Omega : Set (WithLp 2 (ℝ × E))) ∩
      (U ⊓ W : Opens (WithLp 2 (ℝ × E)))) ≤
      volume.restrict ((Omega : Set (WithLp 2 (ℝ × E))) ∩ W) :=
    Measure.restrict_mono (inter_subset_inter_right _ inter_subset_right) le_rfl
  obtain ⟨C, hC⟩ :=
    exists_lpNorm_iteratedGradient_le_of_continuousWithinAt_of_lipschitzOnWith_fderiv hp hp_top 0
      hΦ₂ (hΦM.mono hU'₂) hΨ₂ (hΨM.mono fun y hy => hy.1) hΨΦ₂ hΦΨ₂ himage₂
      (isCompact_closedBall _ ρ) hρU (hA.mono_measure hD)
      (fun x hx => hcont x (hρU hx).2) (fun x hx => hell x (hρU hx).2) (hb.mono_measure hD)
      (ae_mono hD hbβ) (hc.mono_measure hD) (ae_mono hD hcγ)
  refine ⟨⟨ball (e.symm 0) ρ, isOpen_ball⟩, mem_ball_self hρ, C, fun u f hu0 heq => ?_⟩
  refine (lpNorm_mono_measure ((Lp.memLp _).mono_measure
    (Measure.restrict_mono inter_subset_left le_rfl))
    (Measure.restrict_mono (inter_subset_inter_right _ ball_subset_closedBall) le_rfl)).trans
    (hC u f (fun ψ hψ hψc hψs => hu0 ψ hψ hψc fun x hx => (hψs hx).2) (ae_mono hD heq))

/-- **The estimate near an interior point.** For `x ∈ Ω`, the `W^{2,p}` estimate holds on `Ω ∩ V`
for a ball `V` about `x`. This is the half-space estimate on a ball inside `Ω` and inside a
half-space, where no boundary condition is needed. -/
private theorem exists_lpNorm_iteratedGradient_le_of_mem (hp : 1 < p) (hp_top : p ≠ ⊤)
    {Omega : Opens (WithLp 2 (ℝ × E))} {x : WithLp 2 (ℝ × E)}
    (hx : x ∈ (Omega : Set (WithLp 2 (ℝ × E))))
    {A : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)}
    (hA : AEStronglyMeasurable A (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))))
    (hcont : ∀ y, ContinuousWithinAt A Omega y)
    (hell : ∀ y ∈ closure (Omega : Set (WithLp 2 (ℝ × E))),
      ∃ lam : ℝ, 0 < lam ∧ ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ)
    {b : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} {β : ℝ}
    (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))), ‖b x‖ ≤ β)
    {c : WithLp 2 (ℝ × E) → ℝ} {γ : ℝ}
    (hc : AEStronglyMeasurable c (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))))
    (hcγ : ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))), |c x| ≤ γ) :
    ∃ V : Opens (WithLp 2 (ℝ × E)), x ∈ V ∧ ∃ C : ℝ,
      ∀ (u : Wkp (volume : Measure (WithLp 2 (ℝ × E))) Omega p 2)
        (f : Lp ℝ p ((volume : Measure (WithLp 2 (ℝ × E))).restrict Omega)),
        (∀ ψ : WithLp 2 (ℝ × E) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
          ∃ v : W1p0 (volume : Measure (WithLp 2 (ℝ × E))) Omega p,
            W1p.value (v : W1p volume Omega p) =ᵐ[volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))]
              fun x => ψ x * value 2 u x) →
        (∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))),
          traceCLM ℝ (WithLp 2 (ℝ × E)) (A x ∘L iteratedGradient 1 u x) +
            ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c x * value 2 u x = f x) →
        lpNorm (iteratedGradient 1 u) p
            (volume.restrict ((Omega : Set (WithLp 2 (ℝ × E))) ∩ V)) ≤
          C * (‖f‖ + ‖iteratedGradient 0 (lowerOrder 1 u)‖ + ‖value 2 u‖) := by
  obtain ⟨ρ, hρ, hρΩ⟩ := Metric.isOpen_iff.1 Omega.isOpen x hx
  -- Inside `B(x, ρ) ⊆ Ω`, the domain agrees with the half-space `{x.fst - ρ < y.fst}`.
  let B : Opens (WithLp 2 (ℝ × E)) := ⟨ball x ρ, isOpen_ball⟩
  have hBH : (B : Set (WithLp 2 (ℝ × E))) ⊆ normalHalfSpace (E := E) (x.fst - ρ) := fun y hy => by
    have h := (WithLp.norm_fst_le _ (y - x)).trans_lt (mem_ball_iff_norm.1 hy)
    rw [Real.norm_eq_abs, WithLp.sub_fst] at h
    rw [SetLike.mem_coe, mem_normalHalfSpace]
    linarith [abs_lt.1 h]
  have hΩB : (Omega : Set (WithLp 2 (ℝ × E))) ∩ B =
      (normalHalfSpace (E := E) (x.fst - ρ) : Set (WithLp 2 (ℝ × E))) ∩ B := by
    have hBΩ : (B : Set (WithLp 2 (ℝ × E))) ⊆ Omega := hρΩ
    rw [inter_eq_right.2 hBΩ, inter_eq_right.2 hBH]
  have hsub : volume.restrict ((Omega : Set (WithLp 2 (ℝ × E))) ∩ B) ≤
      volume.restrict (Omega : Set (WithLp 2 (ℝ × E))) :=
    Measure.restrict_mono inter_subset_left le_rfl
  obtain ⟨C, hC⟩ := exists_lpNorm_iteratedGradient_le_of_continuousWithinAt_of_normalHalfSpace hp
    hp_top (x.fst - ρ) hΩB (isCompact_closedBall x (ρ / 2))
    (closedBall_subset_ball (half_lt_self hρ)) (hA.mono_measure hsub) (fun y _ => hcont y)
    (fun y _ hy => hell y hy) (hb.mono_measure hsub) (ae_mono hsub hbβ) (hc.mono_measure hsub)
    (ae_mono hsub hcγ)
  refine ⟨⟨ball x (ρ / 2), isOpen_ball⟩, mem_ball_self (half_pos hρ), C, fun u f hu0 heq => ?_⟩
  have hmem : MemLp (iteratedGradient 1 u) p
      (volume.restrict ((Omega : Set (WithLp 2 (ℝ × E))) ∩ closedBall x (ρ / 2))) :=
    (Lp.memLp _).mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
  refine (lpNorm_mono_measure hmem
    (Measure.restrict_mono (inter_subset_inter_right _ ball_subset_closedBall) le_rfl)).trans
      ((hC u ((Lp.memLp f).mono_measure hsub) (fun ψ hψ hψc _ => hu0 ψ hψ hψc)
        (ae_mono hsub heq)).trans ?_)
  gcongr <;> exact lpNorm_le_norm_of_ae_eq_of_le hsub .rfl

/-- **The estimate near a point of the closure.** Under the hypotheses of
`TauCeti.exists_norm_iteratedGradient_le_of_continuousWithinAt_of_locallyLipschitz_fderiv_graph`,
with `A` continuous within `Ω` everywhere, every point `x` of the closure of `Ω` has an open
neighbourhood `V` on whose part in `Ω` the `W^{2,p}` estimate holds for solutions in
`W^{1,p}_0(Ω)`: by the interior estimate at points of `Ω`, by flattening the boundary at points of
`∂Ω`. -/
private theorem exists_lpNorm_iteratedGradient_le_of_mem_closure (hp : 1 < p) (hp_top : p ≠ ⊤)
    {Omega : Opens (WithLp 2 (ℝ × E))}
    (hbdry : ∀ x ∈ frontier (Omega : Set (WithLp 2 (ℝ × E))),
      ∃ (e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (φ : E → ℝ) (h₀ r₀ : ℝ),
        e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ φ 0 = 0 ∧ Differentiable ℝ φ ∧
          LocallyLipschitz (fderiv ℝ φ) ∧
          ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Omega ↔ φ z.snd < z.fst))
    {A : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)}
    (hA : AEStronglyMeasurable A (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))))
    (hcont' : ∀ x, ContinuousWithinAt A Omega x)
    (hell : ∀ x ∈ closure (Omega : Set (WithLp 2 (ℝ × E))),
      ∃ lam : ℝ, 0 < lam ∧ ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫_ℝ)
    {b : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} {β : ℝ}
    (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))), ‖b x‖ ≤ β)
    {c : WithLp 2 (ℝ × E) → ℝ} {γ : ℝ}
    (hc : AEStronglyMeasurable c (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))))
    (hcγ : ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))), |c x| ≤ γ)
    {x : WithLp 2 (ℝ × E)} (hx : x ∈ closure (Omega : Set (WithLp 2 (ℝ × E)))) :
    ∃ V : Opens (WithLp 2 (ℝ × E)), x ∈ V ∧ ∃ C : ℝ,
      ∀ (u : Wkp (volume : Measure (WithLp 2 (ℝ × E))) Omega p 2)
        (f : Lp ℝ p ((volume : Measure (WithLp 2 (ℝ × E))).restrict Omega)),
        firstOrder 1 u ∈ w1p0Submodule volume Omega p →
        (∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))),
          traceCLM ℝ (WithLp 2 (ℝ × E)) (A x ∘L iteratedGradient 1 u x) +
            ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c x * value 2 u x = f x) →
        lpNorm (iteratedGradient 1 u) p
            (volume.restrict ((Omega : Set (WithLp 2 (ℝ × E))) ∩ V)) ≤
          C * (‖f‖ + ‖iteratedGradient 0 (lowerOrder 1 u)‖ + ‖value 2 u‖) := by
  -- Zero boundary values give `ψ u ∈ W^{1,p}_0(Ω)` for every smooth compactly supported `ψ`.
  have hu0 : ∀ (u : Wkp (volume : Measure (WithLp 2 (ℝ × E))) Omega p 2),
      firstOrder 1 u ∈ w1p0Submodule volume Omega p → ∀ ψ : WithLp 2 (ℝ × E) → ℝ,
        ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        ∃ v : W1p0 (volume : Measure (WithLp 2 (ℝ × E))) Omega p,
          W1p.value (v : W1p volume Omega p) =ᵐ[volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))]
            fun x => ψ x * value 2 u x := fun u hu ψ hψ hψc => by
    simpa only [value_firstOrder] using
      W1p.exists_w1p0_value_ae_eq_mul_of_mem_w1p0Submodule hψ hψc hu
  by_cases hxΩ : x ∈ (Omega : Set (WithLp 2 (ℝ × E)))
  · obtain ⟨V, hV, C, hC⟩ := exists_lpNorm_iteratedGradient_le_of_mem hp hp_top hxΩ hA hcont'
      hell hb hbβ hc hcγ
    exact ⟨V, hV, C, fun u f hu heq => hC u f (hu0 u hu) heq⟩
  · obtain ⟨e, φ, h₀, r₀, hex, hh₀, hr₀, hφ0, hφ, hDφ, hgraph⟩ :=
      hbdry x ⟨hx, by rwa [Omega.isOpen.interior_eq]⟩
    have hx₀ : e.symm 0 = x := by rw [← hex, e.symm_apply_apply]
    have hD : volume.restrict ((Omega : Set (WithLp 2 (ℝ × E))) ∩ (⊤ : Opens (WithLp 2 (ℝ × E)))) ≤
        volume.restrict (Omega : Set (WithLp 2 (ℝ × E))) :=
      Measure.restrict_mono inter_subset_left le_rfl
    obtain ⟨V, hV, C, hC⟩ :=
      exists_lpNorm_iteratedGradient_le_of_continuousWithinAt_of_locallyLipschitz_fderiv_graph hp
        hp_top (W := ⊤) hh₀ hr₀ hφ0 hφ hDφ hgraph trivial (hA.mono_measure hD)
        (fun y _ => hcont' y) (fun y _ hy => hell y hy) (hb.mono_measure hD) (ae_mono hD hbβ)
        (hc.mono_measure hD) (ae_mono hD hcγ)
    exact ⟨V, hx₀ ▸ hV, C, fun u f hu heq =>
      hC u f (fun ψ hψ hψc _ => hu0 u hu ψ hψ hψc) (ae_mono hD heq)⟩

/-- **The global Calderón–Zygmund estimate on a bounded `C^{1,1}` domain for continuous
coefficients.** Let `1 < p < ∞` and let `Ω ⊆ ℝ × E` be a bounded open set with `C^{1,1}` boundary:
at every boundary point `x`, in rigid coordinates `e` with `e x = 0`, inside a normal cylinder, `Ω`
is the region above the graph of a differentiable function `φ` with locally Lipschitz derivative and
`φ 0 = 0`. A `C²` height function is one. Let `A` be a field of endomorphisms of
`ℝ × E`, measurable on `Ω` and continuous within `Ω` at every point of the closure of `Ω`, with
`A x` elliptic at every such point: `λₓ ‖ξ‖² ≤ ⟪A x ξ, ξ⟫` for some `λₓ > 0`. Let `b` and `c` be
measurable with `‖b x‖ ≤ β` and `|c x| ≤ γ` for almost every `x ∈ Ω`. Then there is a constant `C`,
independent of `u` and `f`, such that every `u ∈ W^{2,p}(Ω)` with `u ∈ W^{1,p}_0(Ω)` solving
`tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = f ∈ Lᵖ(Ω)` almost everywhere on `Ω` satisfies

`‖D²u‖_{Lᵖ(Ω)} ≤ C (‖f‖_{Lᵖ(Ω)} + ‖∇u‖_{Lᵖ(Ω)} + ‖u‖_{Lᵖ(Ω)})`.

This is Gilbarg–Trudinger's Theorem 9.13 with the gradient term still on the right; an
interpolation inequality removes it. -/
theorem exists_norm_iteratedGradient_le_of_continuousWithinAt_of_locallyLipschitz_fderiv_graph
    (hp : 1 < p) (hp_top : p ≠ ⊤) {Omega : Opens (WithLp 2 (ℝ × E))}
    (hΩ : Bornology.IsBounded (Omega : Set (WithLp 2 (ℝ × E))))
    (hbdry : ∀ x ∈ frontier (Omega : Set (WithLp 2 (ℝ × E))),
      ∃ (e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (φ : E → ℝ) (h₀ r₀ : ℝ),
        e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ φ 0 = 0 ∧ Differentiable ℝ φ ∧
          LocallyLipschitz (fderiv ℝ φ) ∧
          ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Omega ↔ φ z.snd < z.fst))
    {A : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)}
    (hA : AEStronglyMeasurable A (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))))
    (hcont : ∀ x ∈ closure (Omega : Set (WithLp 2 (ℝ × E))), ContinuousWithinAt A Omega x)
    (hell : ∀ x ∈ closure (Omega : Set (WithLp 2 (ℝ × E))),
      ∃ lam : ℝ, 0 < lam ∧ ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫_ℝ)
    {b : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} {β : ℝ}
    (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))), ‖b x‖ ≤ β)
    {c : WithLp 2 (ℝ × E) → ℝ} {γ : ℝ}
    (hc : AEStronglyMeasurable c (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))))
    (hcγ : ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))), |c x| ≤ γ) :
    ∃ C : ℝ, ∀ (u : Wkp (volume : Measure (WithLp 2 (ℝ × E))) Omega p 2)
      (f : Lp ℝ p ((volume : Measure (WithLp 2 (ℝ × E))).restrict Omega)),
      firstOrder 1 u ∈ w1p0Submodule volume Omega p →
      (∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))),
        traceCLM ℝ (WithLp 2 (ℝ × E)) (A x ∘L iteratedGradient 1 u x) +
          ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c x * value 2 u x = f x) →
      ‖iteratedGradient 1 u‖ ≤ C * (‖f‖ + ‖iteratedGradient 0 (lowerOrder 1 u)‖ + ‖value 2 u‖) := by
  -- Continuity within `Ω` is automatic away from the closure of `Ω`.
  have hcont' : ∀ x, ContinuousWithinAt A Omega x := fun x => by
    by_cases hx : x ∈ closure (Omega : Set (WithLp 2 (ℝ × E)))
    · exact hcont x hx
    · exact continuousWithinAt_of_notMem_closure hx
  -- Every point of the closure of `Ω` has a neighbourhood `V` on whose part in `Ω` the estimate
  -- holds.
  have hloc := fun x hx => exists_lpNorm_iteratedGradient_le_of_mem_closure hp hp_top hbdry hA
    hcont' hell hb hbβ hc hcγ (x := x) hx
  -- Finitely many such neighbourhoods cover the compact closure of `Ω`; sum the estimates.
  choose! V hxV C hC using hloc
  obtain ⟨C', hC'⟩ := Wkp.exists_norm_iteratedGradient_le_of_forall_mem_closure (mu := volume)
    (p := p) (k := 1) hΩ (fun x hx => (V x).isOpen.mem_nhds (hxV x hx)) C
  exact ⟨C', fun u f hu heq => hC' u _ fun x hx => hC x hx u f hu heq⟩

end TauCeti
