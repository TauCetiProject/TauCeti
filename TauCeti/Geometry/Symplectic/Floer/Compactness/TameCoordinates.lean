/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Chart
import TauCeti.Geometry.Symplectic.Floer.Compactness.Manifold
import TauCeti.Geometry.Symplectic.PolarCompatible

/-!
# Floer solutions in chart coordinates tamed by a constant form

Let `ω` be a nondegenerate two-form on a manifold `M` without boundary, and let `u` solve the Floer
equation `(du - X_K)^{0,1} = 0` for a perturbation `K = K_s ds + K_t dt` and almost complex
structures `J(z, x)` on the tangent spaces of `M`, tamed by `ω`. The local theory of the Floer
equation in a symplectic vector space, such as the neck estimates and the removal of punctures, asks
for a constant symplectic form `ω₀` compatible with a constant complex structure `J₀`, and for a
structure `J'(w, x)` tamed by `ω₀`. This file reads the equation near a domain point `z₀` and a
point of `M` in coordinates of that kind
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_tame_coordinates`).

The chart `φ` of `M` at `α` is followed by linear coordinates `T` on a Euclidean space, in which
`J(z₀, y₀)` is an orthogonal complex structure `J₀`, and `ω₀ = ⟪J₀ ·, ·⟫`. By continuity `J` read
in these coordinates is tamed by `ω₀` with constant `1 / 2` near `(z₀, y₀)`
(`TauCeti.AlmostComplexStructure.exists_eventually_half_mul_norm_sq_le_symplecticForm`). The domain
is read in the complex coordinate `w` of `ℝ × ℝ` (`Complex.equivRealProdCLM`). The coordinate
expression `v = T ∘ φ ∘ u` of a solution solves the coordinate Floer equation, and on a compact
window of the chart the energy density `e(u) = ω(∂ₛu - X_{K_s}, ∂ₜu - X_{K_t})` and `‖∂ₛv‖²` bound
each other up to multiplicative and additive constants
(`IsNondegenerate.exists_forall_norm_fderiv_extChartAt_comp_sq_le`,
`exists_forall_floerEnergyDensity_le_norm_fderiv_extChartAt_comp_sq` in the namespace
`TauCeti.SmoothTwoForm`).

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 8.1 (the inhomogeneous Cauchy–Riemann equation).
-/

public section

noncomputable section

open Complex Filter Function Metric Set Topology
open scoped Manifold RealInnerProductSpace

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {Ks Kt : ℝ × ℝ → M → ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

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

/-- **Floer solutions in a chart, in coordinates tamed by a constant form.** Let `ω` be a
nondegenerate two-form on `M`, let the structures `J(z, x)` and the Hamiltonian vector fields of
`K_s` and `K_t`, read in the chart `φ` at `α`, be `C²` on an open set `W` of pairs `(z, y)` of a
domain point and a chart coordinate, on which `J` is tamed by `ω`, and let `(z₀, y₀) ∈ W`, with `y₀`
in the chart target. There are a radius `r > 0`, linear coordinates `T` of the chart
on a Euclidean space `V`, a constant symplectic form `ω₀` compatible with an orthogonal complex
structure `J₀` on `V`, and coordinate data `J'`, `X'` on `ℂ × V`, `C²` on an open set `W'`
containing `D' × K'` with `D'` the points `w` with `equivRealProdCLM w ∈ closedBall z₀ r` and
`K'` the image under `T` of the closed ball of radius `r` about `y₀`, such that `J'` squares to
`-1` and is tamed by `ω₀` with constant `1 / 2` on `D' × K'`. Moreover, at every point `w` of
`D'` where a `C³` solution `u` of the Floer equation on an open set is defined and has chart
coordinate within `r` of `y₀`, its coordinate expression `v = T ∘ φ ∘ u ∘ equivRealProdCLM` is
`C³`, solves `∂ₜv - X'(w, v) i = J'(w, v) (∂ₛv - X'(w, v) 1)`, and the energy density `e(u)`
and `‖∂ₛv‖²` bound each other up to constants. -/
theorem IsNondegenerate.exists_tame_coordinates [I.Boundaryless] (hω : ω.IsNondegenerate) (α : M)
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

end TauCeti.SmoothTwoForm
