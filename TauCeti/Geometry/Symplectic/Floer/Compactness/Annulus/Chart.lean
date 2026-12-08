/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Annulus
public import TauCeti.Geometry.Symplectic.Floer.Compactness.Manifold
import TauCeti.Geometry.Symplectic.PolarCompatible
import TauCeti.MeasureTheory.Integral.EnergyConcentration
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Topology.MetricSpace.Annulus

/-!
# No energy is lost in the necks of Floer solutions in a chart of a manifold

Let `ω` be a nondegenerate two-form on a manifold `M`, such as a closed symplectic manifold, and
let `u` solve the Floer equation `(du - X_K)^{0,1} = 0` for a perturbation `K = K_s ds + K_t dt` and
almost complex structures `J(z, x)` on the tangent spaces of `M`, tamed by `ω`. In the bubbling
analysis of Gromov–Floer compactness a sphere bubble is joined to the limit of a sequence of such
solutions through necks, annuli `a ≤ |w - w₀| ≤ b` of the domain whose moduli `b / a` may tend to
infinity, and the energy of the solutions must not get lost in them. For solutions of the Floer
equation in local coordinates of the target this is
`TauCeti.Geometry.Symplectic.Floer.Compactness.Annulus`. This file proves the same estimates for
solutions in a manifold whose necks are mapped into one chart, with the intrinsic Floer energy
density `e(u) = ω(∂ₛu - X_{K_s}, ∂ₜu - X_{K_t})`.

Annuli are read in the complex coordinate `w` of the domain `ℝ × ℝ` (`Complex.equivRealProdCLM`).
Let `J` and the Hamiltonian vector fields of `K_s` and `K_t`, read in the chart at `α`, be `C²` on
an open set `W` of pairs `(z, y)` of a domain point and a chart coordinate, on which `J` is tamed by
`ω`, and let `(z₀, y₀) ∈ W`. There is a radius `r > 0` such that the following hold for solutions
on annuli which lie within `r` of `z₀` and are mapped to chart coordinates within `r` of `y₀`. Each
statement remains true for every smaller radius, so the three may be used with a common one.

* **Collar control**
  (`IsNondegenerate.exists_pos_exists_pos_exists_forall_setIntegral_annulus_le_inChartAt` in the
  namespace `TauCeti.SmoothTwoForm`). There are `δ > 0` and `C` such that, if the collars
  `a / 2 ≤ |w - w₀| ≤ 3a / 2` and `b / 2 ≤ |w - w₀| ≤ 3b / 2` of the neck `a ≤ |w - w₀| ≤ b`
  have energies `E_a`, `E_b` less than `δ`, and `b² < δ`, then the energy of the neck is
  nonnegative and at most `C (E_a + E_b + b²)`, whatever the modulus `b / a`.
* **No energy is lost in the necks**
  (`IsNondegenerate.exists_pos_forall_tendsto_setIntegral_annulus_inChartAt`). Along a filter, if
  the energies of the collars and the outer radii tend to `0`, so do the energies of the necks.
* **The middles shrink**
  (`IsNondegenerate.exists_pos_forall_eventually_norm_sub_lt_annulus_inChartAt`). Under the same
  hypotheses, with `0 < a`, the images of the middles `2a ≤ |w - w₀| ≤ 2b / 3` of the necks have
  chart coordinates at distances tending to `0`.
* **Small image of the whole neck**
  (`IsNondegenerate.exists_pos_forall_exists_pos_forall_norm_sub_lt_annulus_inChartAt`). For every
  `ε > 0` there is `δ > 0` such that, on an annulus `a ≤ |w - w₀| ≤ b`, `0 < a`, of energy less than
  `δ`, with `b < δ` and `|w - w₀|² e(u)(w) < δ`, any two points have chart coordinates within `ε`
  of each other, up to the boundary circles of the annulus and whatever its modulus.

The proof writes the chart coordinates in linear coordinates `T` on a Euclidean space in which
`J(z₀, y₀)` is an orthogonal complex structure `J_c`. Near `(z₀, y₀)` the structure `J` read in
these coordinates is tamed with constant `1 / 2` by the constant form `⟪J_c ·, ·⟫`
(`TauCeti.AlmostComplexStructure.exists_eventually_half_mul_norm_sq_le_symplecticForm`), and
the coordinate expression `T ∘ φ ∘ u` of a solution, for the chart `φ` at `α`, solves the
coordinate Floer equation. So the neck estimates in coordinates
(`TauCeti.Floer.exists_pos_exists_forall_integral_norm_fderiv_one_sq_annulus_le`,
`TauCeti.Floer.tendsto_integral_norm_fderiv_one_sq_annulus_of_tendsto`,
`TauCeti.Floer.eventually_forall_norm_sub_lt_annulus_of_tendsto`) apply to it. On a compact
window of the chart the energy density `e(u)` and the coordinate density `‖∂ₛ(T ∘ φ ∘ u)‖²` bound
each other up to an additive constant
(`IsNondegenerate.exists_forall_norm_fderiv_extChartAt_comp_sq_le`,
`exists_forall_floerEnergyDensity_le_norm_fderiv_extChartAt_comp_sq`), so the energies over a part
of the annulus bound each other up to its area, which is at most a multiple of `b²`.

The estimates concern necks mapped into one chart. For Floer solutions in a closed manifold,
`TauCeti.Geometry.Symplectic.Floer.Compactness.Annulus.Closed` shows by an induction on the outer
radius, through the small image of the whole neck, that a neck of small energy and small size is
mapped into one chart, and then applies the collar control in that chart; for pseudoholomorphic
maps the same is done in `TauCeti.Geometry.Symplectic.Floer.Compactness.Neck`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 4.7 (long cylinders of small energy in the proof
  that bubbles connect) and Section 8.1 (the inhomogeneous Cauchy–Riemann equation).
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Metric Real Set Topology
open scoped Manifold RealInnerProductSpace

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {Ks Kt : ℝ × ℝ → M → ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- The thresholds of the neck estimate: if the energy `x` of a collar and the square `y` of the
outer radius are below `δ' / (K (3π + 1) + 1)`, then `K (9π y / 4 + x) < δ'`. -/
private theorem mul_add_lt_of_lt_div {K δ' x y : ℝ} (hK : 0 ≤ K) (hδ' : 0 < δ')
    (hx : x < δ' / (K * (3 * π + 1) + 1)) (hy : y < δ' / (K * (3 * π + 1) + 1)) (hy0 : 0 ≤ y) :
    K * (9 / 4 * π * y + x) < δ' := by
  have hκ : 0 < K * (3 * π + 1) + 1 := by positivity
  set q := δ' / (K * (3 * π + 1) + 1)
  have hq : (K * (3 * π + 1) + 1) * q = δ' := mul_div_cancel₀ δ' hκ.ne'
  have hq0 : 0 < q := by positivity
  have h1 : 9 / 4 * π * y + x ≤ (3 * π + 1) * q := by nlinarith [pi_pos]
  calc K * (9 / 4 * π * y + x) ≤ K * ((3 * π + 1) * q) := mul_le_mul_of_nonneg_left h1 hK
    _ < (K * (3 * π + 1) + 1) * q := by nlinarith [hq0]
    _ = δ' := hq

/-- The arithmetic closing the collar control: from the coordinate neck estimate
`E' ≤ C (E'_a + E'_b + b²)` and the comparisons `E ≤ K₂ (V + E')`, `E'_a ≤ K₁ (V_a + E_a)`,
`E'_b ≤ K₁ (V_b + E_b)` of the energies over parts of area at most `9π b² / 4`. -/
private theorem le_mul_add_add_of_le {K₁ K₂ C VN EN EN' Va Ea Ea' Vb Eb Eb' b : ℝ} (hK₁ : 0 ≤ K₁)
    (hK₂ : 0 ≤ K₂) (hC : 0 ≤ C) (hEa : 0 ≤ Ea) (hEb : 0 ≤ Eb) (hVN : VN ≤ 9 / 4 * π * b ^ 2)
    (hVa : Va ≤ 9 / 4 * π * b ^ 2) (hVb : Vb ≤ 9 / 4 * π * b ^ 2) (hN : EN ≤ K₂ * (VN + EN'))
    (hneck : EN' ≤ C * (Ea' + Eb' + b ^ 2)) (ha : Ea' ≤ K₁ * (Va + Ea))
    (hb : Eb' ≤ K₁ * (Vb + Eb)) :
    EN ≤ K₂ * (C * (5 * π * K₁ + 1) + 3 * π) * (Ea + Eb + b ^ 2) := by
  have hb2 : 0 ≤ b ^ 2 := sq_nonneg b
  calc EN ≤ K₂ * (VN + EN') := hN
    _ ≤ K₂ * (9 / 4 * π * b ^ 2 +
        C * (K₁ * (9 / 4 * π * b ^ 2 + Ea) + K₁ * (9 / 4 * π * b ^ 2 + Eb) + b ^ 2)) := by
      gcongr
      refine hneck.trans (mul_le_mul_of_nonneg_left (add_le_add_three ?_ ?_ le_rfl) hC)
      · exact ha.trans (mul_le_mul_of_nonneg_left (by linarith) hK₁)
      · exact hb.trans (mul_le_mul_of_nonneg_left (by linarith) hK₁)
    _ ≤ K₂ * ((C * (5 * π * K₁ + 1) + 3 * π) * (Ea + Eb + b ^ 2)) := by
      gcongr
      have h5 : 0 ≤ 5 * π - 1 := by linarith [two_le_pi]
      nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hC hK₁) hEa) h5,
        mul_nonneg (mul_nonneg (mul_nonneg hC hK₁) hEb) h5,
        mul_nonneg (mul_nonneg (mul_nonneg hC hK₁) hb2) pi_pos.le, mul_nonneg hC hEa,
        mul_nonneg hC hEb, mul_nonneg pi_pos.le hEa, mul_nonneg pi_pos.le hEb,
        mul_nonneg pi_pos.le hb2]
    _ = K₂ * (C * (5 * π * K₁ + 1) + 3 * π) * (Ea + Eb + b ^ 2) := by ring

/-- **Linear coordinates in which `J` is tamed by a constant form near a point.** Let `J`, read
in the chart at `α`, be continuous on an open set `W` of pairs `(z, y)` of a domain point and a
chart coordinate, and let `(z₀, y₀) ∈ W` with `y₀` in the chart target. There are linear
coordinates `T` of the chart on a Euclidean space, in which `J(z₀, y₀)` is an orthogonal complex
structure `J_c`, and a radius `r > 0` such that for `z` within `r` of `z₀` and `y` within `r` of
`y₀` the pair `(z, y)` lies in `W`, `y` lies in the chart target, and `J(z, y)` written in the
coordinates `T` is tamed with constant `1 / 2` by the constant form `⟪J_c ·, ·⟫`. -/
private theorem exists_pos_forall_half_mul_norm_sq_le_symplecticForm [I.Boundaryless] (α : M)
    {W : Set ((ℝ × ℝ) × E)} (hW : IsOpen W)
    (hJ : ContinuousOn (Floer.almostComplexInChartAt I α J) W) {z₀ : ℝ × ℝ} {y₀ : E}
    (hp₀ : (z₀, y₀) ∈ W) (hy₀ : y₀ ∈ (extChartAt I α).target) :
    ∃ r > 0, ∃ (Jc : AlmostComplexStructure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
      (hJc : ∀ v w, ⟪Jc v, Jc w⟫ = ⟪v, w⟫)
      (T : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E))),
      (∀ z ∈ closedBall z₀ r, ∀ y ∈ closedBall y₀ r, (z, y) ∈ W ∧ y ∈ (extChartAt I α).target) ∧
      ∀ z ∈ closedBall z₀ r, ∀ y ∈ closedBall y₀ r, ∀ v, 1 / 2 * ‖v‖ ^ 2 ≤
        Jc.symplecticForm hJc v (T (Floer.almostComplexInChartAt I α J (z, y) (T.symm v))) := by
  -- Near `(z₀, y₀)` the structure in suitable coordinates `T` is tamed by a constant form.
  obtain ⟨Jc, hJc, T, hev⟩ :=
    AlmostComplexStructure.exists_eventually_half_mul_norm_sq_le_symplecticForm
      (hJ.continuousAt (hW.mem_nhds hp₀)) (Floer.almostComplexInChartAt_apply_apply hy₀ z₀)
  have hW₁ : IsOpen (W ∩ univ ×ˢ (extChartAt I α).target) :=
    hW.inter (isOpen_univ.prod (isOpen_extChartAt_target α))
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (Filter.Eventually.and (hW₁.mem_nhds ⟨hp₀, mem_univ _, hy₀⟩) hev)
  rw [← closedBall_prod_same] at hsub
  refine ⟨r, hr, Jc, hJc, T, fun z hz y hy ↦ ?_, fun z hz y hy ↦ (hsub (mk_mem_prod hz hy)).2.2⟩
  have h := hsub (mk_mem_prod hz hy)
  exact ⟨h.1.1, h.1.2.2⟩

/-- **A Floer solution read in a chart and in linear coordinates.** Let `u` be `C³` and solve the
Floer equation for `J(z, u)` on an open set `U`, and let `w ∈ ℂ` have real coordinates
`z = equivRealProdCLM w` in `U`, with `u z` in the source of the chart `φ` at `α`. For linear
coordinates `T` of the chart, the coordinate expression `v = T ∘ φ ∘ u ∘ equivRealProdCLM` is `C³`
at `w`, its derivative in the direction `1` is `T ∂ₛ(φ ∘ u)(z)`, and it solves
`∂ₜv - X(w, v) i = J(w, v) (∂ₛv - X(w, v) 1)` at `w`, for the structure and the Hamiltonian
one-form read in the chart and written in the coordinates `T` and `w`. -/
private theorem contDiffAt_and_fderiv_I_sub_eq_comp_extChartAt {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (T : E ≃L[ℝ] V) {u : ℝ × ℝ → M} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u U)
    (hfl : ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (ω.perturbedMFDeriv Ks Kt u z).toLinearMap) {w : ℂ} (hwU : equivRealProdCLM w ∈ U)
    (hws : u (equivRealProdCLM w) ∈ (extChartAt I α).source) :
    ContDiffAt ℝ 3 (fun w ↦ T (extChartAt I α (u (equivRealProdCLM w)))) w ∧
    fderiv ℝ (fun w ↦ T (extChartAt I α (u (equivRealProdCLM w)))) w 1 =
      T (fderiv ℝ (extChartAt I α ∘ u) (equivRealProdCLM w) stdComplexLineReal) ∧
    fderiv ℝ (fun w ↦ T (extChartAt I α (u (equivRealProdCLM w)))) w Complex.I -
        (((T : E →L[ℝ] V) ∘L ω.hamiltonianOneFormInChartAt α Ks Kt (equivRealProdCLM w,
          T.symm (T (extChartAt I α (u (equivRealProdCLM w)))))) ∘L
            (equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)) Complex.I =
      ((T : E →L[ℝ] V) ∘L Floer.almostComplexInChartAt I α J (equivRealProdCLM w,
          T.symm (T (extChartAt I α (u (equivRealProdCLM w))))) ∘L (T.symm : V →L[ℝ] E))
        (fderiv ℝ (fun w ↦ T (extChartAt I α (u (equivRealProdCLM w)))) w 1 -
          (((T : E →L[ℝ] V) ∘L ω.hamiltonianOneFormInChartAt α Ks Kt (equivRealProdCLM w,
            T.symm (T (extChartAt I α (u (equivRealProdCLM w)))))) ∘L
              (equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)) 1) := by
  set e := extChartAt I α
  set L' : ℂ ≃L[ℝ] ℝ × ℝ := equivRealProdCLM
  have hU' : IsOpen (U ∩ u ⁻¹' e.source) :=
    hu.continuousOn.isOpen_inter_preimage hU (isOpen_extChartAt_source α)
  obtain ⟨hcd, hcfl⟩ := ω.contDiffOn_extChartAt_comp_and_fderiv_stdComplexLineImag_sub hU'
    (hu.mono inter_subset_left) (by norm_num) (fun _ h ↦ h.2) fun z' h ↦ hfl z' h.1
  have hzU' : L' w ∈ U ∩ u ⁻¹' e.source := ⟨hwU, hws⟩
  have hvc : ContDiffAt ℝ 3 ((e ∘ u) ∘ L') w :=
    (hcd.contDiffAt (hU'.mem_nhds hzU')).comp w L'.contDiff.contDiffAt
  -- The coordinate expression is `(T ∘ (φ ∘ u)) ∘ L'`.
  have hv : (fun w ↦ T (e (u (L' w)))) = (T ∘ (e ∘ u)) ∘ L' := rfl
  refine ⟨T.contDiff.contDiffAt.comp w hvc, ?_, ?_⟩
  · rw [hv, fderiv_comp_equivRealProdCLM_one, T.comp_fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, L']
  · rw [hv]
    refine (Floer.fderiv_comp_equivRealProdCLM_I_sub_iff_fderiv_stdComplexLineImag_sub
      (J := fun p ↦ (T : E →L[ℝ] V) ∘L Floer.almostComplexInChartAt I α J (p.1, T.symm p.2) ∘L
        (T.symm : V →L[ℝ] E))
      (X := fun p ↦ (T : E →L[ℝ] V) ∘L ω.hamiltonianOneFormInChartAt α Ks Kt (p.1, T.symm p.2))
      (u := T ∘ (e ∘ u)) (y := w)).2 ?_
    rw [T.comp_fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, Function.comp_apply,
      T.symm_apply_apply, ← map_sub]
    exact congrArg T (hcfl _ hzU')

omit [FiniteDimensional ℝ E] in
/-- The pointwise comparison of the energy density `ρ` of a solution and the coordinate density
`‖T g‖²`, from the comparison of `ρ` with `‖g‖²` and the norms of `T` and `T⁻¹`. -/
private theorem sq_norm_le_and_le_sq_norm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : E ≃L[ℝ] V) {g : E} {ρ A B A' B' : ℝ} (hρ : 0 ≤ ρ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hA' : 0 ≤ A') (hB' : 0 ≤ B') (h₁ : ‖g‖ ^ 2 ≤ A * ρ + B) (h₂ : ρ ≤ A' * ‖g‖ ^ 2 + B') :
    ‖T g‖ ^ 2 ≤ ‖(T : E →L[ℝ] V)‖ ^ 2 * (A + B) * ρ + ‖(T : E →L[ℝ] V)‖ ^ 2 * (A + B) ∧
    ρ ≤ (A' * ‖(T.symm : V →L[ℝ] E)‖ ^ 2 + B') * ‖T g‖ ^ 2 +
      (A' * ‖(T.symm : V →L[ℝ] E)‖ ^ 2 + B') := by
  set nT := ‖(T : E →L[ℝ] V)‖
  set nS := ‖(T.symm : V →L[ℝ] E)‖
  have hgT : ‖T g‖ ^ 2 ≤ nT ^ 2 * ‖g‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((T : E →L[ℝ] V).le_opNorm g) 2
  have hgS : ‖g‖ ^ 2 ≤ nS ^ 2 * ‖T g‖ ^ 2 := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    simpa using (T.symm : V →L[ℝ] E).le_opNorm (T g)
  constructor
  · calc ‖T g‖ ^ 2 ≤ nT ^ 2 * (A * ρ + B) := hgT.trans (by gcongr)
      _ ≤ nT ^ 2 * (A + B) * ρ + nT ^ 2 * (A + B) := by
        nlinarith [mul_nonneg (sq_nonneg nT) (mul_nonneg hB hρ), mul_nonneg (sq_nonneg nT) hA]
  · calc ρ ≤ A' * (nS ^ 2 * ‖T g‖ ^ 2) + B' := h₂.trans (by gcongr)
      _ ≤ (A' * nS ^ 2 + B') * ‖T g‖ ^ 2 + (A' * nS ^ 2 + B') := by
        nlinarith [mul_nonneg hB' (sq_nonneg ‖T g‖), mul_nonneg hA' (sq_nonneg nS)]

/-- **The energy density and the chart derivative on a window.** If `J` and the Hamiltonian
vector field of `K_s`, read in the chart at `α`, are continuous on the window
`closedBall z₀ r × closedBall y₀ r` of chart coordinates, which lies in the chart target, and `J`
is tamed by `ω` there, then a solution `u` at a point `z` of the window, with chart coordinate in
the window, satisfies `‖∂ₛ(φ ∘ u)(z)‖² ≤ A e(u)(z) + B` and `e(u)(z) ≤ A' ‖∂ₛ(φ ∘ u)(z)‖² + B'`, for
constants `A, B, A', B' ≥ 0` depending only on the window. -/
private theorem IsNondegenerate.exists_forall_norm_fderiv_sq_le_and_le_closedBall
    (hω : ω.IsNondegenerate) (α : M) {z₀ : ℝ × ℝ} {y₀ : E} {r : ℝ}
    (hKα : closedBall y₀ r ⊆ (extChartAt I α).target)
    (hJ : ContinuousOn (Floer.almostComplexInChartAt I α J) (closedBall z₀ r ×ˢ closedBall y₀ r))
    (hXs : ContinuousOn (ω.hamiltonianVectorFieldInChartAt α Ks)
      (closedBall z₀ r ×ˢ closedBall y₀ r))
    (hJt : ∀ z ∈ closedBall z₀ r, ∀ y ∈ closedBall y₀ r,
      (hω.symplecticFormAt ((extChartAt I α).symm y)).Tames (J z ((extChartAt I α).symm y))) :
    ∃ A ≥ 0, ∃ B ≥ 0, ∃ A' ≥ 0, ∃ B' ≥ 0, ∀ ⦃u : ℝ × ℝ → M⦄ ⦃z : ℝ × ℝ⦄, z ∈ closedBall z₀ r →
      u z ∈ (extChartAt I α).source → extChartAt I α (u z) ∈ closedBall y₀ r →
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u z →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedMFDeriv Ks Kt u z).toLinearMap →
      ‖fderiv ℝ (extChartAt I α ∘ u) z stdComplexLineReal‖ ^ 2 ≤
          A * ω.floerEnergyDensity Ks Kt u z + B ∧
        ω.floerEnergyDensity Ks Kt u z ≤
          A' * ‖fderiv ℝ (extChartAt I α ∘ u) z stdComplexLineReal‖ ^ 2 + B' := by
  -- The comparisons over a compact parameter window, for the one-point parameter space `Unit`.
  have hπ : MapsTo (fun q : (Unit × (ℝ × ℝ)) × E ↦ (q.1.2, q.2))
      ((univ ×ˢ closedBall z₀ r) ×ˢ closedBall y₀ r) (closedBall z₀ r ×ˢ closedBall y₀ r) :=
    fun q hq ↦ ⟨hq.1.2, hq.2⟩
  have hJcU := Floer.continuousOn_almostComplexInChartAt_uncurry_const hJ hπ
  have hXcU := continuousOn_hamiltonianVectorFieldInChartAt_uncurry_const hXs hπ
  obtain ⟨A, hA, B, hB, hpt⟩ := hω.exists_forall_norm_fderiv_extChartAt_comp_sq_le
    (J := fun _ : Unit ↦ J) (Ks := fun _ ↦ Ks) (Kt := fun _ ↦ Kt) α isCompact_univ
    (isCompact_closedBall z₀ r) (isCompact_closedBall y₀ r) hKα hJcU hXcU fun _ _ ↦ hJt
  obtain ⟨A', hA', B', hB', hrev⟩ :=
    ω.exists_forall_floerEnergyDensity_le_norm_fderiv_extChartAt_comp_sq
      (J := fun _ : Unit ↦ J) (Ks := fun _ ↦ Ks) (Kt := fun _ ↦ Kt) α isCompact_univ
      (isCompact_closedBall z₀ r) (isCompact_closedBall y₀ r) hKα hJcU hXcU
  exact ⟨A, hA, B, hB, A', hA', B', hB', fun u z hz hs hy hmd hfl ↦
    ⟨hpt (p := ()) (mem_univ _) hz hs hy hmd hfl, hrev (p := ()) (mem_univ _) hz hs hy hmd hfl⟩⟩

/-- **Floer solutions in a chart, in coordinates tamed by a constant form.** Under the hypotheses
of the neck estimates in a chart, there are a radius `r > 0`, linear coordinates `T` of the chart
on a Euclidean space `V`, a constant symplectic form `ω₀` compatible with an orthogonal complex
structure `J₀` on `V`, and coordinate data `J'`, `X'` on `ℂ × V`, `C²` on an open set `W'`
containing `D' × K'` with `D'` the points `w` with `equivRealProdCLM w` within `r` of `z₀` and `K'`
the image under `T` of the ball of radius `r` about `y₀`, such that `J'` squares to `-1` and is
tamed by `ω₀` with constant `1 / 2` on `D' × K'`. Moreover, at every point `w` of `D'` where a
solution `u` is defined and has chart coordinate within `r` of `y₀`, its coordinate expression
`v = T ∘ φ ∘ u ∘ equivRealProdCLM` is `C³`, solves `∂ₜv - X'(w, v) i = J'(w, v) (∂ₛv - X'(w, v) 1)`,
and the energy density `e(u)` and `‖∂ₛv‖²` bound each other up to constants. -/
private theorem IsNondegenerate.exists_coordinates [I.Boundaryless] (hω : ω.IsNondegenerate) (α : M)
    {W : Set ((ℝ × ℝ) × E)} (hW : IsOpen W)
    (hJ : ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J) W)
    (hXs : ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks) W)
    (hXt : ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt) W)
    (hJt : ∀ p ∈ W, (hω.symplecticFormAt ((extChartAt I α).symm p.2)).Tames
      (J p.1 ((extChartAt I α).symm p.2)))
    {z₀ : ℝ × ℝ} {y₀ : E} (hp₀ : (z₀, y₀) ∈ W) (hy₀ : y₀ ∈ (extChartAt I α).target) :
    ∃ r > 0, ∃ (T : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (ω₀ : SymplecticForm (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
      (J₀ : AlmostComplexStructure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
      (J' : ℂ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →
        EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ]
          EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (X' : ℂ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →
        ℂ →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (W' : Set (ℂ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) (A₁ A₂ : ℝ),
      0 ≤ A₁ ∧ 0 ≤ A₂ ∧ (∀ v w, ω₀ v (J₀ w) = ⟪v, w⟫) ∧ IsOpen W' ∧ ContDiffOn ℝ 2 J' W' ∧
      ContDiffOn ℝ 2 X' W' ∧
      (equivRealProdCLM ⁻¹' closedBall z₀ r) ×ˢ (T '' closedBall y₀ r) ⊆ W' ∧
      (∀ w ∈ equivRealProdCLM ⁻¹' closedBall z₀ r, ∀ x ∈ T '' closedBall y₀ r, ∀ v,
        J' (w, x) (J' (w, x) v) = -v) ∧
      (∀ w ∈ equivRealProdCLM ⁻¹' closedBall z₀ r, ∀ x ∈ T '' closedBall y₀ r, ∀ v,
        1 / 2 * ‖v‖ ^ 2 ≤ ω₀ v (J' (w, x) v)) ∧
      ∀ ⦃u : ℝ × ℝ → M⦄ ⦃U : Set (ℝ × ℝ)⦄, IsOpen U → ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u U →
        (∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
          (ω.perturbedMFDeriv Ks Kt u z).toLinearMap) →
        ∀ ⦃w : ℂ⦄, equivRealProdCLM w ∈ U → equivRealProdCLM w ∈ closedBall z₀ r →
          u (equivRealProdCLM w) ∈ (extChartAt I α).source →
          extChartAt I α (u (equivRealProdCLM w)) ∈ closedBall y₀ r →
          ContDiffAt ℝ 3 (fun w ↦ T (extChartAt I α (u (equivRealProdCLM w)))) w ∧
          fderiv ℝ (fun w ↦ T (extChartAt I α (u (equivRealProdCLM w)))) w Complex.I -
              X' (w, T (extChartAt I α (u (equivRealProdCLM w)))) Complex.I =
            J' (w, T (extChartAt I α (u (equivRealProdCLM w))))
              (fderiv ℝ (fun w ↦ T (extChartAt I α (u (equivRealProdCLM w)))) w 1 -
                X' (w, T (extChartAt I α (u (equivRealProdCLM w)))) 1) ∧
          0 ≤ ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w) ∧
          ‖fderiv ℝ (fun w ↦ T (extChartAt I α (u (equivRealProdCLM w)))) w 1‖ ^ 2 ≤
            A₁ * ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w) + A₁ ∧
          ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w) ≤
            A₂ * ‖fderiv ℝ (fun w ↦ T (extChartAt I α (u (equivRealProdCLM w)))) w 1‖ ^ 2 +
              A₂ := by
  obtain ⟨r, hr, Jc, hJc, T, hDK, htame⟩ :=
    exists_pos_forall_half_mul_norm_sq_le_symplecticForm α hW hJ.continuousOn hp₀ hy₀
  set V := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  set Φ : ℂ × V → (ℝ × ℝ) × E := fun p ↦ (equivRealProdCLM p.1, T.symm p.2)
  have hΦ : ContDiff ℝ 2 Φ :=
    (equivRealProdCLM.contDiff.comp contDiff_fst).prodMk (T.symm.contDiff.comp contDiff_snd)
  have hDKW : closedBall z₀ r ×ˢ closedBall y₀ r ⊆ W := fun p hp ↦ (hDK _ hp.1 _ hp.2).1
  set W₁ := W ∩ univ ×ˢ (extChartAt I α).target
  have hW₁ : IsOpen W₁ := hW.inter (isOpen_univ.prod (isOpen_extChartAt_target α))
  have hKα : closedBall y₀ r ⊆ (extChartAt I α).target :=
    fun y hy ↦ (hDK _ (mem_closedBall_self hr.le) y hy).2
  have hJt' (z : ℝ × ℝ) (hz : z ∈ closedBall z₀ r) (y : E) (hy : y ∈ closedBall y₀ r) :=
    hJt (z, y) (hDKW ⟨hz, hy⟩)
  obtain ⟨A, hA, B, hB, A', hA', B', hB', hcmp⟩ :=
    hω.exists_forall_norm_fderiv_sq_le_and_le_closedBall α hKα (hJ.continuousOn.mono hDKW)
      (hXs.continuousOn.mono hDKW) hJt'
  refine ⟨r, hr, T, Jc.symplecticForm hJc, Jc,
    fun p ↦ (T : E →L[ℝ] V) ∘L Floer.almostComplexInChartAt I α J (Φ p) ∘L (T.symm : V →L[ℝ] E),
    fun p ↦ ((T : E →L[ℝ] V) ∘L ω.hamiltonianOneFormInChartAt α Ks Kt (Φ p)) ∘L
      (equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ),
    Φ ⁻¹' W₁, ‖(T : E →L[ℝ] V)‖ ^ 2 * (A + B), A' * ‖(T.symm : V →L[ℝ] E)‖ ^ 2 + B', by positivity,
    by positivity, fun v w ↦ by simp [hJc],
    hW₁.preimage hΦ.continuous,
    contDiffOn_const.clm_comp ((hJ.comp (hΦ.contDiffOn (s := Φ ⁻¹' W₁)) fun _ hp ↦ hp.1).clm_comp
      contDiffOn_const),
    (contDiffOn_const.clm_comp ((contDiffOn_hamiltonianOneFormInChartAt hXs hXt).comp
      (hΦ.contDiffOn (s := Φ ⁻¹' W₁)) fun _ hp ↦ hp.1)).clm_comp contDiffOn_const, ?_, ?_, ?_, ?_⟩
  · rintro ⟨w, x⟩ ⟨hw, y, hy, rfl⟩
    have h := hDK _ hw y hy
    simp only [Φ, mem_preimage, T.symm_apply_apply]
    exact ⟨h.1, mem_univ _, h.2⟩
  · rintro w - x ⟨y, hy, rfl⟩ v
    simp only [Φ, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      T.symm_apply_apply]
    rw [Floer.almostComplexInChartAt_apply_apply (hKα hy), map_neg, T.apply_symm_apply]
  · rintro w hw x ⟨y, hy, rfl⟩ v
    simpa only [Φ, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      T.symm_apply_apply] using htame _ hw y hy v
  · intro u U hU hu hfl w hwU hwD hws hwK
    obtain ⟨hvc, hdv, hCR⟩ := contDiffAt_and_fderiv_I_sub_eq_comp_extChartAt T hU hu hfl hwU hws
    have hmd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (equivRealProdCLM w) :=
      (hu.mdifferentiableOn (by norm_num)).mdifferentiableAt (hU.mem_nhds hwU)
    have hρ0 :=
      hω.floerEnergyDensity_nonneg_of_tames_inChartAt hJt' hwD hws hwK (hfl _ hwU)
    have h := hcmp hwD hws hwK hmd (hfl _ hwU)
    rw [hdv]
    exact ⟨hvc, hdv ▸ hCR, hρ0, sq_norm_le_and_le_sq_norm T hρ0 hA hB hA' hB' h.1 h.2⟩

/-- **Energy comparison on the parts of an annulus.** Let `v` be `C³` on the annulus
`a / 2 ≤ |w - w₀| ≤ 3b / 2`, and let `ρ` be integrable and nonnegative there, with
`‖∂ₛv‖² ≤ A₁ ρ + A₁` and `ρ ≤ A₂ ‖∂ₛv‖² + A₂`. Then over every part `r₁ ≤ |w - w₀| ≤ r₂` of the
annulus the two energies are nonnegative and bound each other up to the area of the part. -/
private theorem setIntegral_le_mul_add_setIntegral_annulus {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {v : ℂ → V} {ρ : ℂ → ℝ} {w₀ : ℂ} {a b A₁ A₂ : ℝ} (hA₁ : 0 ≤ A₁)
    (hA₂ : 0 ≤ A₂)
    (hv : ∀ w ∈ {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * b / 2}, ContDiffAt ℝ 3 v w)
    (hρ0 : ∀ w ∈ {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * b / 2}, 0 ≤ ρ w)
    (h₁ : ∀ w ∈ {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * b / 2},
      ‖fderiv ℝ v w 1‖ ^ 2 ≤ A₁ * ρ w + A₁)
    (h₂ : ∀ w ∈ {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * b / 2},
      ρ w ≤ A₂ * ‖fderiv ℝ v w 1‖ ^ 2 + A₂)
    (hint : IntegrableOn ρ {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * b / 2}) {r₁ r₂ : ℝ}
    (hsub : {w : ℂ | r₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ r₂} ⊆
      {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * b / 2}) :
    0 ≤ ∫ w in {w : ℂ | r₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ r₂}, ρ w ∧
    0 ≤ ∫ w in {w : ℂ | r₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ r₂}, ‖fderiv ℝ v w 1‖ ^ 2 ∧
    ∫ w in {w : ℂ | r₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ r₂}, ‖fderiv ℝ v w 1‖ ^ 2 ≤
      (A₁ + A₁ + 1) * (volume.real {w : ℂ | r₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ r₂} +
        ∫ w in {w : ℂ | r₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ r₂}, ρ w) ∧
    ∫ w in {w : ℂ | r₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ r₂}, ρ w ≤
      (A₂ + A₂ + 1) * (volume.real {w : ℂ | r₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ r₂} +
        ∫ w in {w : ℂ | r₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ r₂}, ‖fderiv ℝ v w 1‖ ^ 2) := by
  have hK := isCompact_setOf_le_norm_sub_le w₀ r₁ r₂
  have hvint : IntegrableOn (fun w ↦ ‖fderiv ℝ v w 1‖ ^ 2)
      {w : ℂ | r₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ r₂} :=
    ContinuousOn.integrableOn_compact hK fun w hw ↦
      ((((hv w (hsub hw)).fderiv_right (m := 2) (by norm_num)).continuousAt.clm_apply
        continuousAt_const).norm.pow 2).continuousWithinAt
  have hρint := hint.mono_set hsub
  exact ⟨setIntegral_nonneg hK.isClosed.measurableSet fun w hw ↦ hρ0 w (hsub hw),
    setIntegral_nonneg hK.isClosed.measurableSet fun _ _ ↦ sq_nonneg _,
    setIntegral_le_mul_measureReal_add_setIntegral_of_le hK.isClosed.measurableSet
      hK.measure_lt_top.ne hA₁ hA₁ hvint hρint (fun w hw ↦ hρ0 w (hsub hw))
      fun w hw ↦ h₁ w (hsub hw),
    setIntegral_le_mul_measureReal_add_setIntegral_of_le hK.isClosed.measurableSet
      hK.measure_lt_top.ne hA₂ hA₂ hρint hvint (fun _ _ ↦ sq_nonneg _) fun w hw ↦ h₂ w (hsub hw)⟩

/-- Along a filter, quantities `f i` with `0 ≤ f i ≤ K (π (3 |b i| / 2)² + g i)` tend to `0` when
`g i` and `b i` do. -/
private theorem tendsto_zero_of_le_mul_add {ι : Type*} {l : Filter ι} {f g b : ι → ℝ} {K : ℝ}
    (h0 : ∀ᶠ i in l, 0 ≤ f i) (hle : ∀ᶠ i in l, f i ≤ K * (π * (3 * |b i| / 2) ^ 2 + g i))
    (hg : Tendsto g l (𝓝 0)) (hb : Tendsto b l (𝓝 0)) : Tendsto f l (𝓝 0) := by
  have hlim : Tendsto (fun i ↦ K * (π * (3 * |b i| / 2) ^ 2 + g i)) l (𝓝 0) := by
    simpa using ((((hb.abs.const_mul 3).div_const 2).pow 2).const_mul π |>.add hg).const_mul K
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim h0 hle

omit [FiniteDimensional ℝ E] in
/-- Points whose images under a linear equivalence `T` are within `ε / (‖T⁻¹‖ + 1)` of each other
are within `ε` of each other. -/
private theorem norm_sub_lt_of_norm_sub_lt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : E ≃L[ℝ] V) {x y : E} {ε : ℝ} (hε : 0 < ε)
    (h : ‖T x - T y‖ < ε / (‖(T.symm : V →L[ℝ] E)‖ + 1)) : ‖x - y‖ < ε := by
  set nS := ‖(T.symm : V →L[ℝ] E)‖
  have hxy : ‖x - y‖ ≤ nS * ‖T x - T y‖ := by
    simpa using (T.symm : V →L[ℝ] E).le_opNorm (T x - T y)
  calc ‖x - y‖ ≤ nS * (ε / (nS + 1)) := hxy.trans (by gcongr)
    _ < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg (T.symm : V →L[ℝ] E)]

variable [I.Boundaryless]

/-- **The energy of a neck of a Floer solution in a chart is controlled by its collars.** Let `ω`
be a nondegenerate two-form on `M`, and let the structures `J(z, x)` and the Hamiltonian vector
fields of `K_s` and `K_t`, read in the chart at `α`, be `C²` on an open set `W` of pairs `(z, y)` of
a domain point and a chart coordinate, with `J(z, x)` tamed by `ω` at the points of `W`. For every
`(z₀, y₀) ∈ W` with `y₀` in the chart target there are `r > 0`, `δ > 0` and `C` with the following
property. Let `u` be `C³` and solve the Floer equation `(du - X_K)^{0,1} = 0` for `J(z, u)` on an
open set `U`, which contains the annulus `a / 2 ≤ |w - w₀| ≤ 3b / 2`, `a ≤ b`, read in the complex
coordinate of `ℝ × ℝ`, within `r` of `z₀`. Let `u` map the annulus into the chart source, with chart
coordinates within `r` of `y₀`, and let the energy density
`e(u) = ω(∂ₛu - X_{K_s}, ∂ₜu - X_{K_t})` be integrable on it. If the energies `E_a`, `E_b` of the
collars `a / 2 ≤ |w - w₀| ≤ 3a / 2` and `b / 2 ≤ |w - w₀| ≤ 3b / 2` are less than `δ`, and
`b² < δ`, then the energy of the neck `a ≤ |w - w₀| ≤ b` is nonnegative and at most
`C (E_a + E_b + b²)`.

No bound on the modulus `b / a` of the neck or on its own energy is assumed, and the statement
remains true for every smaller radius. -/
theorem IsNondegenerate.exists_pos_exists_pos_exists_forall_setIntegral_annulus_le_inChartAt
    (hω : ω.IsNondegenerate) (α : M) {W : Set ((ℝ × ℝ) × E)} (hW : IsOpen W)
    (hJ : ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J) W)
    (hXs : ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks) W)
    (hXt : ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt) W)
    (hJt : ∀ p ∈ W, (hω.symplecticFormAt ((extChartAt I α).symm p.2)).Tames
      (J p.1 ((extChartAt I α).symm p.2)))
    {z₀ : ℝ × ℝ} {y₀ : E} (hp₀ : (z₀, y₀) ∈ W) (hy₀ : y₀ ∈ (extChartAt I α).target) :
    ∃ r > 0, ∃ δ > 0, ∃ C, ∀ ⦃u : ℝ × ℝ → M⦄ ⦃U : Set (ℝ × ℝ)⦄ ⦃w₀ : ℂ⦄ ⦃a b : ℝ⦄, a ≤ b →
      IsOpen U → ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u U →
      (∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedMFDeriv Ks Kt u z).toLinearMap) →
      (∀ w ∈ {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * b / 2},
        equivRealProdCLM w ∈ U ∩ closedBall z₀ r) →
      MapsTo (fun w ↦ u (equivRealProdCLM w)) {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * b / 2}
        ((extChartAt I α).source ∩ extChartAt I α ⁻¹' closedBall y₀ r) →
      IntegrableOn (fun w ↦ ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w))
        {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * b / 2} →
      ∫ w in {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * a / 2},
        ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w) < δ →
      ∫ w in {w : ℂ | b / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * b / 2},
        ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w) < δ →
      b ^ 2 < δ →
      0 ≤ ∫ w in {w : ℂ | a ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ b},
          ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w) ∧
      ∫ w in {w : ℂ | a ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ b},
          ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w) ≤
        C * ((∫ w in {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * a / 2},
            ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w)) +
          (∫ w in {w : ℂ | b / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * b / 2},
            ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w)) + b ^ 2) := by
  obtain ⟨r, hr, T, ω₀, J₀, J', X', W', A₁, A₂, hA₁, hA₂, hg, hW', hJ', hX', hDKW', hJsq',
    htame', hsol⟩ := hω.exists_coordinates α hW hJ hXs hXt hJt hp₀ hy₀
  have hD' : IsCompact (equivRealProdCLM ⁻¹' closedBall z₀ r) :=
    equivRealProdCLM.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall z₀ r)
  obtain ⟨δ', hδ', C', hneck⟩ :=
    Floer.exists_pos_exists_forall_integral_norm_fderiv_one_sq_annulus_le one_half_pos hg hW' hJ'
      hX' hD' ((isCompact_closedBall y₀ r).image T.continuous) hDKW' hJsq' htame'
  set K₁ := A₁ + A₁ + 1
  have hK₁ : 0 ≤ K₁ := by positivity
  have hκ : 1 ≤ K₁ * (3 * π + 1) + 1 := by have := pi_pos; nlinarith
  refine ⟨r, hr, δ' / (K₁ * (3 * π + 1) + 1), by positivity,
    (A₂ + A₂ + 1) * (max C' 0 * (5 * π * K₁ + 1) + 3 * π),
    fun u U w₀ a b hab hU hu hfl hAU hAK hint hEa hEb hb ↦ ?_⟩
  have hsolA (w : ℂ) (hw : w ∈ {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * b / 2}) :=
    hsol hU hu hfl (hAU w hw).1 (hAU w hw).2 (hAK hw).1 (hAK hw).2
  simp only [forall₂_and] at hsolA
  obtain ⟨hvc, hCR, hρ0, h₁, h₂⟩ := hsolA
  have hcmp {r₁ r₂ : ℝ} (hsub : {w : ℂ | r₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ r₂} ⊆
      {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * b / 2}) :=
    setIntegral_le_mul_add_setIntegral_annulus hA₁ hA₂ hvc hρ0 h₁ h₂ hint hsub
  obtain ⟨hEa0, hEva0, hEva, -⟩ := hcmp (r₁ := a / 2) (r₂ := 3 * a / 2)
    (setOf_le_norm_sub_le_subset le_rfl (by linarith))
  obtain ⟨hEb0, hEvb0, hEvb, -⟩ := hcmp (r₁ := b / 2) (r₂ := 3 * b / 2)
    (setOf_le_norm_sub_le_subset (by linarith) le_rfl)
  obtain ⟨hEN0, -, -, hEN⟩ :=
    hcmp (r₁ := a) (r₂ := b) (setOf_le_norm_sub_le_subset_half_three_halves w₀ a b)
  have hb0 : 0 ≤ b ^ 2 := sq_nonneg b
  -- The parts of the annulus have area at most `9π b² / 4`.
  have hV {r₁ r₂ : ℝ} (h : r₂ ≤ 3 * |b| / 2) :
      volume.real {w : ℂ | r₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ r₂} ≤ 9 / 4 * π * b ^ 2 :=
    (Complex.volume_real_setOf_le_norm_sub_le_le w₀ h).trans_eq
      (by rw [div_pow, mul_pow, sq_abs]; ring)
  have hVa := hV (r₁ := a / 2) (by linarith [le_abs_self b] : 3 * a / 2 ≤ 3 * |b| / 2)
  have hVb := hV (r₁ := b / 2) (by linarith [le_abs_self b] : 3 * b / 2 ≤ 3 * |b| / 2)
  have hVN := hV (r₁ := a) (by linarith [le_abs_self b, abs_nonneg b] : b ≤ 3 * |b| / 2)
  -- The coordinate energies of the collars are below the threshold of the coordinate estimate.
  have hδ'a := mul_add_lt_of_lt_div hK₁ hδ' hEa hb hb0
  have hδ'b := mul_add_lt_of_lt_div hK₁ hδ' hEb hb hb0
  have hneck' := hneck (u := fun w ↦ T (extChartAt I α (u (equivRealProdCLM w)))) (z₀ := w₀) hab
    (fun w hw ↦ (hAU w hw).2) hvc hCR (fun w hw ↦ ⟨_, (hAK hw).2, rfl⟩)
    (hEva.trans_lt ((mul_le_mul_of_nonneg_left (by linarith) hK₁).trans_lt hδ'a))
    (hEvb.trans_lt ((mul_le_mul_of_nonneg_left (by linarith) hK₁).trans_lt hδ'b))
    (hb.trans_le (div_le_self hδ'.le hκ))
  refine ⟨hEN0, le_mul_add_add_of_le hK₁ (by positivity) (le_max_right _ _) hEa0 hEb0 hVN hVa
    hVb hEN (hneck'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_)) hEva hEvb⟩
  linarith [hEva0, hEvb0]

/-- **No energy is lost in the necks of Floer solutions in a chart.** Under the hypotheses on `ω`,
`J`, `K_s`, `K_t` and `(z₀, y₀) ∈ W` of
`IsNondegenerate.exists_pos_exists_pos_exists_forall_setIntegral_annulus_le_inChartAt` in the
namespace `TauCeti.SmoothTwoForm`, there is `r > 0` with the following property. Along a filter
`l`, let `u i` be `C³` solutions of the Floer equation on open sets `U i` which contain the annuli
`a i / 2 ≤ |w - w₀ i| ≤ 3 b i / 2`, `a i ≤ b i`, within `r` of `z₀`, and let `u i` map these annuli
into the chart source with chart coordinates within `r` of `y₀`, with integrable energy densities.
If the energies of the collars `a i / 2 ≤ |w - w₀ i| ≤ 3 a i / 2` and
`b i / 2 ≤ |w - w₀ i| ≤ 3 b i / 2` tend to `0` and the outer radii `b i` tend to `0`, then the
energies of the necks `a i ≤ |w - w₀ i| ≤ b i` tend to `0`, whatever their moduli.

The statement remains true for every smaller radius. -/
theorem IsNondegenerate.exists_pos_forall_tendsto_setIntegral_annulus_inChartAt
    (hω : ω.IsNondegenerate) (α : M) {W : Set ((ℝ × ℝ) × E)} (hW : IsOpen W)
    (hJ : ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J) W)
    (hXs : ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks) W)
    (hXt : ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt) W)
    (hJt : ∀ p ∈ W, (hω.symplecticFormAt ((extChartAt I α).symm p.2)).Tames
      (J p.1 ((extChartAt I α).symm p.2)))
    {z₀ : ℝ × ℝ} {y₀ : E} (hp₀ : (z₀, y₀) ∈ W) (hy₀ : y₀ ∈ (extChartAt I α).target) :
    ∃ r > 0, ∀ {ι : Type*} {l : Filter ι} {u : ι → ℝ × ℝ → M} {U : ι → Set (ℝ × ℝ)}
      {w₀ : ι → ℂ} {a b : ι → ℝ}, (∀ᶠ i in l, a i ≤ b i) → (∀ᶠ i in l, IsOpen (U i)) →
      (∀ᶠ i in l, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u i) (U i)) →
      (∀ᶠ i in l, ∀ z ∈ U i, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J z (u i z)) (ω.perturbedMFDeriv Ks Kt (u i) z).toLinearMap) →
      (∀ᶠ i in l, ∀ w ∈ {w : ℂ | a i / 2 ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ 3 * b i / 2},
        equivRealProdCLM w ∈ U i ∩ closedBall z₀ r) →
      (∀ᶠ i in l, MapsTo (fun w ↦ u i (equivRealProdCLM w))
        {w : ℂ | a i / 2 ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ 3 * b i / 2}
        ((extChartAt I α).source ∩ extChartAt I α ⁻¹' closedBall y₀ r)) →
      (∀ᶠ i in l, IntegrableOn (fun w ↦ ω.floerEnergyDensity Ks Kt (u i) (equivRealProdCLM w))
        {w : ℂ | a i / 2 ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ 3 * b i / 2}) →
      Tendsto (fun i ↦ ∫ w in {w : ℂ | a i / 2 ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ 3 * a i / 2},
        ω.floerEnergyDensity Ks Kt (u i) (equivRealProdCLM w)) l (𝓝 0) →
      Tendsto (fun i ↦ ∫ w in {w : ℂ | b i / 2 ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ 3 * b i / 2},
        ω.floerEnergyDensity Ks Kt (u i) (equivRealProdCLM w)) l (𝓝 0) →
      Tendsto b l (𝓝 0) →
      Tendsto (fun i ↦ ∫ w in {w : ℂ | a i ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ b i},
        ω.floerEnergyDensity Ks Kt (u i) (equivRealProdCLM w)) l (𝓝 0) := by
  obtain ⟨r, hr, δ, hδ, C, hneck⟩ :=
    hω.exists_pos_exists_pos_exists_forall_setIntegral_annulus_le_inChartAt α hW hJ hXs hXt hJt
      hp₀ hy₀
  refine ⟨r, hr, fun {ι} l u U w₀ a b hab hU hu hfl hAU hAK hint hEa hEb hb ↦ ?_⟩
  have hb2 : Tendsto (fun i ↦ b i ^ 2) l (𝓝 0) := by simpa using hb.pow 2
  have hsum := ((hEa.add hEb).add hb2).const_mul C
  rw [add_zero, add_zero, mul_zero] at hsum
  -- The collar estimate bounds the neck energies from both sides eventually.
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum ?_ ?_ <;>
    filter_upwards [hab, hU, hu, hfl, hAU, hAK, hint, hEa.eventually (gt_mem_nhds hδ),
      hEb.eventually (gt_mem_nhds hδ), hb2.eventually (gt_mem_nhds hδ)]
      with i hab hU hu hfl hAU hAK hint hEa hEb hb2
  · exact (hneck hab hU hu hfl hAU hAK hint hEa hEb hb2).1
  · exact (hneck hab hU hu hfl hAU hAK hint hEa hEb hb2).2

/-- **The middles of the necks of Floer solutions in a chart shrink to points.** Under the
hypotheses on `ω`, `J`, `K_s`, `K_t` and `(z₀, y₀) ∈ W` of
`IsNondegenerate.exists_pos_exists_pos_exists_forall_setIntegral_annulus_le_inChartAt` in the
namespace `TauCeti.SmoothTwoForm`, there is `r > 0` with the following property. Under the
hypotheses of `IsNondegenerate.exists_pos_forall_tendsto_setIntegral_annulus_inChartAt` for this
radius, with moreover `0 < a i`, the images of the middles `2 a i ≤ |w - w₀ i| ≤ 2 b i / 3` of the
necks have chart coordinates at distances tending to `0`: for every `ε > 0`, eventually any two of
their points have chart coordinates within `ε` of each other.

In the bubbling analysis of Gromov–Floer compactness this is the step showing that the bubble is
attached to the limit map at the bubbling point. The statement remains true for every smaller
radius. -/
theorem IsNondegenerate.exists_pos_forall_eventually_norm_sub_lt_annulus_inChartAt
    (hω : ω.IsNondegenerate) (α : M) {W : Set ((ℝ × ℝ) × E)} (hW : IsOpen W)
    (hJ : ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J) W)
    (hXs : ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks) W)
    (hXt : ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt) W)
    (hJt : ∀ p ∈ W, (hω.symplecticFormAt ((extChartAt I α).symm p.2)).Tames
      (J p.1 ((extChartAt I α).symm p.2)))
    {z₀ : ℝ × ℝ} {y₀ : E} (hp₀ : (z₀, y₀) ∈ W) (hy₀ : y₀ ∈ (extChartAt I α).target) :
    ∃ r > 0, ∀ {ι : Type*} {l : Filter ι} {u : ι → ℝ × ℝ → M} {U : ι → Set (ℝ × ℝ)}
      {w₀ : ι → ℂ} {a b : ι → ℝ}, (∀ᶠ i in l, 0 < a i) → (∀ᶠ i in l, a i ≤ b i) →
      (∀ᶠ i in l, IsOpen (U i)) → (∀ᶠ i in l, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u i) (U i)) →
      (∀ᶠ i in l, ∀ z ∈ U i, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J z (u i z)) (ω.perturbedMFDeriv Ks Kt (u i) z).toLinearMap) →
      (∀ᶠ i in l, ∀ w ∈ {w : ℂ | a i / 2 ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ 3 * b i / 2},
        equivRealProdCLM w ∈ U i ∩ closedBall z₀ r) →
      (∀ᶠ i in l, MapsTo (fun w ↦ u i (equivRealProdCLM w))
        {w : ℂ | a i / 2 ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ 3 * b i / 2}
        ((extChartAt I α).source ∩ extChartAt I α ⁻¹' closedBall y₀ r)) →
      (∀ᶠ i in l, IntegrableOn (fun w ↦ ω.floerEnergyDensity Ks Kt (u i) (equivRealProdCLM w))
        {w : ℂ | a i / 2 ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ 3 * b i / 2}) →
      Tendsto (fun i ↦ ∫ w in {w : ℂ | a i / 2 ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ 3 * a i / 2},
        ω.floerEnergyDensity Ks Kt (u i) (equivRealProdCLM w)) l (𝓝 0) →
      Tendsto (fun i ↦ ∫ w in {w : ℂ | b i / 2 ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ 3 * b i / 2},
        ω.floerEnergyDensity Ks Kt (u i) (equivRealProdCLM w)) l (𝓝 0) →
      Tendsto b l (𝓝 0) → ∀ ε > 0, ∀ᶠ i in l,
        ∀ w₁ ∈ {w : ℂ | 2 * a i ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ 2 * b i / 3},
        ∀ w₂ ∈ {w : ℂ | 2 * a i ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ 2 * b i / 3},
          ‖extChartAt I α (u i (equivRealProdCLM w₁)) -
            extChartAt I α (u i (equivRealProdCLM w₂))‖ < ε := by
  obtain ⟨r, hr, T, ω₀, J₀, J', X', W', A₁, A₂, hA₁, hA₂, hg, hW', hJ', hX', hDKW', hJsq',
    htame', hsol⟩ := hω.exists_coordinates α hW hJ hXs hXt hJt hp₀ hy₀
  have hD' : IsCompact (equivRealProdCLM ⁻¹' closedBall z₀ r) :=
    equivRealProdCLM.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall z₀ r)
  refine ⟨r, hr, fun {ι} l u U w₀ a b ha hab hU hu hfl hAU hAK hint hEa hEb hb ε hε ↦ ?_⟩
  set v : ι → ℂ → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    fun i w ↦ T (extChartAt I α (u i (equivRealProdCLM w)))
  -- On the annuli, the coordinate expressions satisfy the hypotheses of the neck estimates.
  have hS := hAK.mp <| hAU.mp <| hfl.mp <| hu.mp <| hU.mono fun i hU hu hfl hAU hAK w hw ↦
    hsol hU hu hfl (hAU w hw).1 (hAU w hw).2 (hAK hw).1 (hAK hw).2
  simp only [forall₂_and, eventually_and] at hS
  obtain ⟨hvc, hCR, hρ0, h₁, h₂⟩ := hS
  have hcmp : ∀ᶠ i in l, ∀ r₁ r₂ : ℝ,
      {w : ℂ | r₁ ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ r₂} ⊆
        {w : ℂ | a i / 2 ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ 3 * b i / 2} →
      0 ≤ ∫ w in {w : ℂ | r₁ ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ r₂}, ‖fderiv ℝ (v i) w 1‖ ^ 2 ∧
      ∫ w in {w : ℂ | r₁ ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ r₂}, ‖fderiv ℝ (v i) w 1‖ ^ 2 ≤
        (A₁ + A₁ + 1) * (volume.real {w : ℂ | r₁ ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ r₂} +
          ∫ w in {w : ℂ | r₁ ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ r₂},
            ω.floerEnergyDensity Ks Kt (u i) (equivRealProdCLM w)) := by
    filter_upwards [hvc, hρ0, h₁, h₂, hint] with i hvc hρ0 h₁ h₂ hint r₁ r₂ hsub
    obtain ⟨-, hv0, hv, -⟩ :=
      setIntegral_le_mul_add_setIntegral_annulus hA₁ hA₂ hvc hρ0 h₁ h₂ hint hsub
    exact ⟨hv0, hv⟩
  -- The coordinate energies of the collars tend to `0`.
  have hcollar {r₁ r₂ : ι → ℝ}
      (hsub : ∀ᶠ i in l, {w : ℂ | r₁ i ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ r₂ i} ⊆
        {w : ℂ | a i / 2 ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ 3 * b i / 2})
      (hr₂ : ∀ᶠ i in l, r₂ i ≤ 3 * |b i| / 2)
      (hE : Tendsto (fun i ↦ ∫ w in {w : ℂ | r₁ i ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ r₂ i},
        ω.floerEnergyDensity Ks Kt (u i) (equivRealProdCLM w)) l (𝓝 0)) :
      Tendsto (fun i ↦ ∫ w in {w : ℂ | r₁ i ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ r₂ i},
        ‖fderiv ℝ (v i) w 1‖ ^ 2) l (𝓝 0) :=
    tendsto_zero_of_le_mul_add (hsub.mp <| hcmp.mono fun i hcmp hsub ↦ (hcmp _ _ hsub).1)
      (hr₂.mp <| hsub.mp <| hcmp.mono fun i hcmp hsub hr₂ ↦ (hcmp _ _ hsub).2.trans
        (mul_le_mul_of_nonneg_left (by
          gcongr; exact Complex.volume_real_setOf_le_norm_sub_le_le (w₀ i) hr₂) (by linarith)))
      hE hb
  have hEa' := hcollar (r₁ := fun i ↦ a i / 2) (r₂ := fun i ↦ 3 * a i / 2)
    (hab.mono fun i hab ↦ setOf_le_norm_sub_le_subset le_rfl (by linarith))
    (hab.mono fun i hab ↦ by linarith [le_abs_self (b i)]) hEa
  have hEb' := hcollar (r₁ := fun i ↦ b i / 2) (r₂ := fun i ↦ 3 * b i / 2)
    (hab.mono fun i hab ↦ setOf_le_norm_sub_le_subset (by linarith) le_rfl)
    (Eventually.of_forall fun i ↦ by linarith [le_abs_self (b i)]) hEb
  -- The neck estimate in coordinates, with the tolerance scaled by `‖T⁻¹‖`.
  have hmid := Floer.eventually_forall_norm_sub_lt_annulus_of_tendsto one_half_pos hg hW' hJ' hX'
    hD' ((isCompact_closedBall y₀ r).image T.continuous) hDKW' hJsq' htame' (u := v) (z₀ := w₀)
    (a := a) (b := b) ha hab (hAU.mono fun i h w hw ↦ (h w hw).2)
    hvc hCR
    (hAK.mono fun i h w hw ↦ ⟨_, (h hw).2, rfl⟩) hEa' hEb' hb
    (by positivity : 0 < ε / (‖(T.symm : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E)‖ + 1))
  filter_upwards [hmid] with i hmid w₁ hw₁ w₂ hw₂
  exact norm_sub_lt_of_norm_sub_lt T hε (hmid w₁ hw₁ w₂ hw₂)

/-- **A neck of a Floer solution in a chart, of small energy and small scaled energy density, has
small image.** Under the hypotheses on `ω`, `J`, `K_s`, `K_t` and `(z₀, y₀) ∈ W` of
`IsNondegenerate.exists_pos_exists_pos_exists_forall_setIntegral_annulus_le_inChartAt` in the
namespace `TauCeti.SmoothTwoForm`, there is `r > 0` such that for every `ε > 0` there is `δ > 0`
with the following property. Let `u` be `C³` and solve the Floer equation on an open set `U` which
contains the annulus `a ≤ |w - w₀| ≤ b`, `0 < a`, within `r` of `z₀`, and let `u` map the annulus
into the chart source with chart coordinates within `r` of `y₀`, with integrable energy density
`e(u)` there. If the energy of the annulus is less than `δ`, `b < δ`, and `|w - w₀|² e(u)(w) < δ`
on the annulus, then any two points of the whole annulus have chart coordinates within `ε` of each
other, whatever the modulus `b / a`.

The radius does not depend on `ε`, and the statement remains true for every smaller radius. -/
theorem IsNondegenerate.exists_pos_forall_exists_pos_forall_norm_sub_lt_annulus_inChartAt
    (hω : ω.IsNondegenerate) (α : M) {W : Set ((ℝ × ℝ) × E)} (hW : IsOpen W)
    (hJ : ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J) W)
    (hXs : ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks) W)
    (hXt : ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt) W)
    (hJt : ∀ p ∈ W, (hω.symplecticFormAt ((extChartAt I α).symm p.2)).Tames
      (J p.1 ((extChartAt I α).symm p.2)))
    {z₀ : ℝ × ℝ} {y₀ : E} (hp₀ : (z₀, y₀) ∈ W) (hy₀ : y₀ ∈ (extChartAt I α).target) :
    ∃ r > 0, ∀ ε > 0, ∃ δ > 0, ∀ ⦃u : ℝ × ℝ → M⦄ ⦃U : Set (ℝ × ℝ)⦄ ⦃w₀ : ℂ⦄ ⦃a b : ℝ⦄, 0 < a →
      IsOpen U → ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u U →
      (∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedMFDeriv Ks Kt u z).toLinearMap) →
      (∀ w ∈ {w : ℂ | a ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ b}, equivRealProdCLM w ∈ U ∩ closedBall z₀ r) →
      MapsTo (fun w ↦ u (equivRealProdCLM w)) {w : ℂ | a ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ b}
        ((extChartAt I α).source ∩ extChartAt I α ⁻¹' closedBall y₀ r) →
      IntegrableOn (fun w ↦ ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w))
        {w : ℂ | a ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ b} →
      ∫ w in {w : ℂ | a ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ b},
        ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w) < δ → b < δ →
      (∀ w ∈ {w : ℂ | a ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ b},
        ‖w - w₀‖ ^ 2 * ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w) < δ) →
      ∀ w₁ ∈ {w : ℂ | a ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ b}, ∀ w₂ ∈ {w : ℂ | a ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ b},
        ‖extChartAt I α (u (equivRealProdCLM w₁)) - extChartAt I α (u (equivRealProdCLM w₂))‖ <
          ε := by
  obtain ⟨r, hr, T, ω₀, J₀, J', X', W', A₁, _, hA₁, -, hg, hW', hJ', hX', hDKW', hJsq',
    htame', hsol⟩ := hω.exists_coordinates α hW hJ hXs hXt hJt hp₀ hy₀
  have hD' : IsCompact (equivRealProdCLM ⁻¹' closedBall z₀ r) :=
    equivRealProdCLM.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall z₀ r)
  refine ⟨r, hr, fun ε hε ↦ ?_⟩
  -- The neck estimate in coordinates, with the tolerance scaled by `‖T⁻¹‖`.
  obtain ⟨δA, hδA, hneck⟩ := Floer.exists_pos_forall_norm_sub_lt_annulus one_half_pos hg hW' hJ'
    hX' hD' ((isCompact_closedBall y₀ r).image T.continuous) hDKW' hJsq' htame'
    (by positivity : 0 < ε / (‖(T.symm : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E)‖ + 1))
  /- Small bounds on `e(u)` give small bounds on the coordinate density `‖∂ₛv‖² ≤ A₁ e(u) + A₁`;
  the thresholds are continuous in `x` and vanish at `0`. -/
  obtain ⟨δ, hδ, hδb, hδE, hδd⟩ :=
    ((show ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x from self_mem_nhdsWithin).and
      ((show ∀ᶠ x in 𝓝[>] (0 : ℝ), x < δA from nhdsWithin_le_nhds (gt_mem_nhds hδA)).and
      ((((show Continuous fun x ↦ (A₁ + A₁ + 1) * (π * x ^ 2 + x) by fun_prop).tendsto' 0 0
        (by simp)).mono_left nhdsWithin_le_nhds).eventually_lt_const hδA |>.and
      ((((show Continuous fun x ↦ A₁ * x + A₁ * x ^ 2 by fun_prop).tendsto' 0 0
        (by simp)).mono_left nhdsWithin_le_nhds).eventually_lt_const
          (by positivity : 0 < δA ^ 2))))).exists
  refine ⟨δ, hδ, fun u U w₀ a b ha hU hu hfl hAU hAK hint hE hb hd w₁ hw₁ w₂ hw₂ ↦ ?_⟩
  set A := {w : ℂ | a ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ b}
  set v : ℂ → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    fun w ↦ T (extChartAt I α (u (equivRealProdCLM w)))
  have hsolA (w : ℂ) (hw : w ∈ A) :=
    hsol hU hu hfl (hAU w hw).1 (hAU w hw).2 (hAK hw).1 (hAK hw).2
  have hAc := isCompact_setOf_le_norm_sub_le w₀ a b
  -- The energy of the coordinate expression is at most `(2 A₁ + 1) (π b² + ∫ e(u))`.
  have hEv : ∫ w in A, ‖fderiv ℝ v w 1‖ ^ 2 < δA := by
    have hvint : IntegrableOn (fun w ↦ ‖fderiv ℝ v w 1‖ ^ 2) A :=
      ContinuousOn.integrableOn_compact hAc fun w hw ↦
        (((((hsolA w hw).1).fderiv_right (m := 2) (by norm_num)).continuousAt.clm_apply
          continuousAt_const).norm.pow 2).continuousWithinAt
    have h := setIntegral_le_mul_measureReal_add_setIntegral_of_le hAc.isClosed.measurableSet
      hAc.measure_lt_top.ne hA₁ hA₁ hvint hint (fun w hw ↦ (hsolA w hw).2.2.1)
      fun w hw ↦ (hsolA w hw).2.2.2.1
    have hV : volume.real A ≤ π * δ ^ 2 :=
      (Complex.volume_real_setOf_le_norm_sub_le_le w₀ (hb.le)).trans_eq rfl
    exact h.trans_lt ((mul_lt_mul_of_pos_left (add_lt_add_of_le_of_lt hV hE)
      (by positivity)).trans hδE)
  -- The scaled derivative of the coordinate expression is less than `δA`.
  have hdv (w : ℂ) (hw : w ∈ A) : ‖w - w₀‖ * ‖fderiv ℝ v w 1‖ < δA := by
    refine (pow_lt_pow_iff_left₀ (by positivity) hδA.le two_ne_zero).1 ?_
    have hw2 : ‖w - w₀‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hw.2.trans hb.le) 2
    have h1 := (hsolA w hw).2.2.2.1
    have hd' := (hd w hw).le
    rw [mul_pow]
    calc ‖w - w₀‖ ^ 2 * ‖fderiv ℝ v w 1‖ ^ 2
        ≤ ‖w - w₀‖ ^ 2 * (A₁ * ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w) + A₁) := by
          gcongr
      _ = A₁ * (‖w - w₀‖ ^ 2 * ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w)) +
          A₁ * ‖w - w₀‖ ^ 2 := by ring
      _ ≤ A₁ * δ + A₁ * δ ^ 2 := by gcongr
      _ < δA ^ 2 := hδd
  exact norm_sub_lt_of_norm_sub_lt T hε (hneck ha (fun w hw ↦ (hAU w hw).2)
    (fun w hw ↦ (hsolA w hw).1) (fun w hw ↦ (hsolA w hw).2.1)
    (fun w hw ↦ ⟨_, (hAK hw).2, rfl⟩) hEv (hb.trans hδb) hdv w₁ hw₁ w₂ hw₂)

end TauCeti.SmoothTwoForm
