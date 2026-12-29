/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.PeriodicOrbitLimit
public import TauCeti.Geometry.Symplectic.Floer.AsymptoticOperator
import TauCeti.Analysis.Normed.Operator.Prod
import TauCeti.Geometry.Symplectic.Floer.AsymptoticOperator.Estimate
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp
import TauCeti.Topology.UniformSpace.UniformConvergence.Bounded

/-!
# The linearized Floer operator on a cylindrical end

Let `(V, ω)` be a symplectic vector space, `H_t` a time-dependent Hamiltonian and `J_t(y)` a
family of almost complex structures. On a cylindrical end of a punctured Floer domain the
perturbation is `K = H_t dt`, and the linearized Floer operator along a map `u` is

`D_u ξ = ∂s ξ + J_t(u) (∂t ξ - dX_{H_t}(u) ξ) + (dJ_t(u) ξ) (∂t u - X_{H_t}(u))`

(`TauCeti.SymplecticForm.floerLinearization` with `Ks = 0`, `Kt = H_t`). At the stationary cylinder
over an orbit `x` this is the translation-invariant operator
`D_x ξ = ∂s ξ + J_t(x) (∂t ξ - dX_{H_t}(x) ξ)`, which is `∂s + A` for the asymptotic operator `A`
(`TauCeti.Floer.stationaryCylinderOperator`). This file shows that along a map `u` whose loops
converge to a loop `x` while the slice defect `∂t u - X_{H_t}(u)` tends to zero, `D_u` converges to
`D_x`, with coefficients converging uniformly in `t` on compact sets: for every `ε > 0`, eventually
along the end

`‖D_u ξ (s, t) - D_x ξ (s, t)‖ ≤ ε (‖∂t ξ (s, t)‖ + ‖ξ (s, t)‖)`

for every `ξ`
(`TauCeti.SymplecticForm.eventually_norm_floerLinearization_sub_stationaryCylinderOperator_le`).
Thus on a far enough end, `D_u` is `D_x` plus an operator that is small relative to the `W^{1,p}`
norm. The same holds for the weighted operators: on maps `e^{-δ s} ξ` the operator `D_u` acts as
`D_u - δ` (`TauCeti.SymplecticForm.floerLinearization_exp_smul`), and `D_u - δ` converges in the
same sense to `∂s + A - δ`, the stationary cylinder operator of `dX_{H_t}(x) - δ J_t(x)`
(`SymplecticForm.eventually_norm_floerLinearization_sub_smul_sub_stationaryCylinderOperator_le`).
This is the form in which the Fredholm theory of operators `∂s + A(s)` with invertible limits
applies to the linearized operator at a Floer solution asymptotic to nondegenerate orbits.

The comparison is pointwise
(`TauCeti.SymplecticForm.norm_floerLinearization_sub_stationaryCylinderOperator_le`): the
difference is bounded by the change of `J`, the change of `J dX_H`, and the term `dJ` applied to
the slice defect. No differentiability of `u` or `x`, and no periodicity, is needed. The
convergence of the coefficients uses only continuity of `J`, `dJ` and `dX_H` in `(t, y)`, uniformly
over the compact set of values of `(t, x(t))`.

For a solution of the Floer equation `∂s u + J_t(u)(∂t u - X_{H_t}(u)) = 0` the slice defect is
`J_t(u) ∂s u`, so it tends to zero uniformly whenever `∂s u` does
(`TauCeti.SymplecticForm.tendstoUniformlyOn_sliceDefect_of_floerOperator_eq_zero`). If the loops
of `u` converge to an orbit `x` of two Hamiltonians `H` and `H'`, the slice defects for `H` and for
`H'` tend to zero together, since `X_H` and `X_{H'}` agree along `x`
(`TauCeti.SymplecticForm.tendstoUniformlyOn_sliceDefect_hamiltonianVectorField_of_hasDerivAt`).

At a nondegenerate orbit `x` this gives the `L²` estimate of `D_u` on the far part of the end
(`TauCeti.SymplecticForm.exists_mem_forall_setIntegral_le_mul_setIntegral_floerLinearization`):
there is a set `U` of slices, a neighbourhood of the end, and a constant `C` such that every `C²`
map `ξ` of period one in `t` vanishing on two slices `s = a`, `s = b` with `[a, b] ⊆ U` satisfies

`∫ (|∂s ξ|² + |∂t ξ - S ξ|² + |ξ|²) ≤ C ∫ |D_u ξ|²`

over `[a, b] × [0, 1]`, in the norms `g_t = ω(·, J_t(x(t)) ·)`, uniformly in `a`, `b` and `ξ`. It
follows from the estimate of the stationary cylinder operator
(`TauCeti.SymplecticForm.exists_forall_setIntegral_le_mul_setIntegral_stationaryCylinderOperator`),
which survives perturbations that are small relative to `‖∂t ξ‖ + ‖ξ‖`. Since the `g_t` are
uniformly equivalent to the norm of `V` and `‖∂t ξ‖² ≤ 2 ‖∂t ξ - S ξ‖² + 2 ‖S‖² ‖ξ‖²`, the same
estimate holds for `∫ (‖∂s ξ‖² + ‖∂t ξ‖² + ‖ξ‖²) ≤ C ∫ ‖D_u ξ‖²` in the norm of `V`
(`SymplecticForm.exists_mem_forall_setIntegral_le_mul_setIntegral_norm_floerLinearization_sq`).
Together with an interior estimate on the compact part of the domain, this is the estimate on the
ends behind the Fredholm property of `D_u`; the Sobolev completion and the Fredholm property
itself are not treated here.

The same holds in the `L²` norms with exponential weight `e^{δ s}`, for every `δ` close enough to
`0`. The weighted stationary operator `∂s + A - δ` is the stationary cylinder operator of
`S_t - δ J_t`, which stays nondegenerate for small `δ`, so its finite-strip estimate
(`eventually_exists_forall_setIntegral_le_mul_setIntegral_stationaryCylinderOperator_sub_smul`)
again survives the passage to `D_u - δ`
(`eventually_exists_mem_forall_setIntegral_le_mul_setIntegral_floerLinearization_sub_smul`; the
unweighted estimate is its case `δ = 0`). More generally the estimate of `D_u - δ` holds at every
fixed weight `δ` for which `S_t - δ J_t` has a nondegenerate return map, however large `δ` is;
for one-periodic data this says that `δ` is not an eigenvalue of the asymptotic operator
(`exists_mem_forall_setIntegral_le_mul_setIntegral_floerLinearization_sub_smul`, and
`exists_mem_forall_setIntegral_le_mul_setIntegral_norm_floerLinearization_sub_smul_sq` in the norm
of `V`). Undoing the conjugation by `e^{δ s}`
(`TauCeti.Floer.setIntegral_exp_mul_associatedBilinForm_le`) gives the weighted estimate

`∫ e^{2 δ s} (|∂s η|² + |∂t η - S η|² + |η|²) ≤ C ∫ e^{2 δ s} |D_u η|²`

on the far part of the end, uniformly in the window `[a, b]`, at every such fixed weight
(`exists_mem_forall_setIntegral_exp_mul_le_mul_setIntegral_floerLinearization`), and so for every
`δ` close enough to `0` at a nondegenerate orbit
(`eventually_exists_mem_forall_setIntegral_exp_mul_le_mul_setIntegral_floerLinearization`).
For `δ > 0` on a positive end, or `δ < 0` on a negative end, the weight penalizes maps that do not
decay like `e^{-|δ s|}` along the end; these weighted norms are the ones in which the Fredholm and
gluing theory of the linearized operator at a Floer solution between nondegenerate orbits is set.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on the linearized operator `∂s + J ∂t + S(s, t)` with
  `S(s, t) → S^±(t)` along a Floer trajectory.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, Section 3.1 on the
  linearized operator, and the chapter on Floer homology.
-/

public section

open Filter MeasureTheory Set Topology ContinuousLinearMap
open scoped Manifold NNReal

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Pointwise comparison with the stationary cylinder operator.** At a point `z = (s, t)`, the
linearized Floer operator along `u` for the cylindrical datum `K = H_t dt` differs from the
stationary cylinder operator of a loop `x` by at most

`‖J_t(u) - J_t(x)‖ ‖∂t ξ‖ + (‖J_t(u) dX_{H_t}(u) - J_t(x) dX_{H_t}(x)‖ + ‖dJ_t(u)‖ ‖δ‖) ‖ξ‖`,

where all coefficients are evaluated at `u(z)` and `x(t)`, and `δ = ∂t u - X_{H_t}(u)` is the slice
defect of `u` at `z`. -/
theorem norm_floerLinearization_sub_stationaryCylinderOperator_le (ω : SymplecticForm V)
    (J : ℝ → V → AlmostComplexStructure V) (H : ℝ → V → ℝ) (u ξ : ℝ × ℝ → V) (x : ℝ → V)
    (z : ℝ × ℝ) :
    ‖ω.floerLinearization (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) (fun w ↦ H w.2) u ξ z -
        Floer.stationaryCylinderOperator (fun t ↦ J t (x t))
          (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) ξ z‖ ≤
      ‖(J z.2 (u z)).toLinearMap.toContinuousLinearMap -
          (J z.2 (x z.2)).toLinearMap.toContinuousLinearMap‖ *
          ‖fderiv ℝ ξ z stdComplexLineImag‖ +
        (‖(J z.2 (u z)).toLinearMap.toContinuousLinearMap ∘L
              fderiv ℝ (ω.hamiltonianVectorField (H z.2)) (u z) -
            (J z.2 (x z.2)).toLinearMap.toContinuousLinearMap ∘L
              fderiv ℝ (ω.hamiltonianVectorField (H z.2)) (x z.2)‖ +
          ‖fderiv ℝ (fun y ↦ (J z.2 y).toLinearMap.toContinuousLinearMap) (u z)‖ *
            ‖sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u z‖) * ‖ξ z‖ := by
  set Ju := (J z.2 (u z)).toLinearMap.toContinuousLinearMap
  set Jx := (J z.2 (x z.2)).toLinearMap.toContinuousLinearMap
  set Su := fderiv ℝ (ω.hamiltonianVectorField (H z.2)) (u z)
  set Sx := fderiv ℝ (ω.hamiltonianVectorField (H z.2)) (x z.2)
  set dJ := fderiv ℝ (fun y ↦ (J z.2 y).toLinearMap.toContinuousLinearMap) (u z)
  set δ := sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u z
  set b := fderiv ℝ ξ z stdComplexLineImag
  -- The difference splits into a first-order term, a zeroth-order term and the defect term.
  have hdiff : ω.floerLinearization (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun w ↦ H w.2) u ξ z -
      Floer.stationaryCylinderOperator (fun t ↦ J t (x t))
        (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) ξ z =
      (Ju - Jx) b - (Ju ∘L Su - Jx ∘L Sx) (ξ z) + dJ (ξ z) δ := by
    simp only [Ju, Jx, Su, Sx, dJ, δ, b, floerLinearization_def,
      Floer.stationaryCylinderOperator_def, sliceDefect_def, hamiltonianVectorField_const,
      fderiv_zero, Pi.zero_apply, zero_apply, sub_zero, ← stdComplexLineImag_eq, sub_apply,
      comp_apply, map_sub, LinearMap.coe_toContinuousLinearMap']
    abel
  rw [hdiff]
  calc ‖(Ju - Jx) b - (Ju ∘L Su - Jx ∘L Sx) (ξ z) + dJ (ξ z) δ‖
      ≤ ‖(Ju - Jx) b‖ + ‖(Ju ∘L Su - Jx ∘L Sx) (ξ z)‖ + ‖dJ (ξ z) δ‖ :=
        (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
    _ ≤ ‖Ju - Jx‖ * ‖b‖ + ‖Ju ∘L Su - Jx ∘L Sx‖ * ‖ξ z‖ + ‖dJ‖ * ‖ξ z‖ * ‖δ‖ := by
        gcongr
        · exact le_opNorm _ _
        · exact le_opNorm _ _
        · exact le_opNorm₂ _ _ _
    _ = _ := by ring

/-- **The linearized Floer operator on an end converges to the stationary cylinder operator.**
Let `J_t(y)` be a `C¹` family of almost complex structures and `H_t(y)` a `C²` Hamiltonian, and let
`u` be a map whose loops `u(s, ·)` converge uniformly on a compact set `T` of times, along a filter
`l` of `s` such as `atTop` for a positive end, to a loop `x` continuous on `T`, while the slice
defect `∂t u - X_{H_t}(u)` converges uniformly to zero on `T`. Then for every `ε > 0`, eventually
along `l`, at every `t ∈ T` and for every `ξ`, the linearized Floer operator along `u` for the
datum `K = H_t dt` differs from the stationary cylinder operator `∂s + J_t(x) (∂t - dX_{H_t}(x))` by
at most `ε (‖∂t ξ‖ + ‖ξ‖)`. -/
theorem eventually_norm_floerLinearization_sub_stationaryCylinderOperator_le
    (ω : SymplecticForm V) {J : ℝ → V → AlmostComplexStructure V} {H : ℝ → V → ℝ}
    (hJ : ContDiff ℝ 1 fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hH : ContDiff ℝ 2 (Function.uncurry H)) {T : Set ℝ} (hT : IsCompact T) {x : ℝ → V}
    (hx : ContinuousOn x T) {l : Filter ℝ} {u : ℝ × ℝ → V}
    (hu : TendstoUniformlyOn (fun s t ↦ u (s, t)) x l T)
    (hδ : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u (s, t)) 0 l T)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in l, ∀ t ∈ T, ∀ ξ : ℝ × ℝ → V,
      ‖ω.floerLinearization (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) (fun w ↦ H w.2) u ξ (s, t) -
          Floer.stationaryCylinderOperator (fun t ↦ J t (x t))
            (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) ξ (s, t)‖ ≤
        ε * (‖fderiv ℝ ξ (s, t) stdComplexLineImag‖ + ‖ξ (s, t)‖) := by
  set Jc : ℝ × V → V →L[ℝ] V := fun p ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap
  -- The three coefficient fields `J`, `J dX_H` and `dJ` are continuous in `(t, y)`.
  have hdJ := continuous_fderiv_slice_right (f := fun t y ↦ Jc (t, y)) hJ
  have hdX := continuous_fderiv_slice_right (f := fun t ↦ ω.hamiltonianVectorField (H t))
    (ω.contDiff_hamiltonianVectorField_uncurry (n := 1) hH)
  -- The coefficients along `u` converge uniformly on `T` to those along `x`.
  have hK := hT.image_of_continuousOn ((continuousOn_id' T).prodMk hx)
  have hpair := hu.graph
  have h₁ := Metric.tendstoUniformlyOn_iff.1
    (hK.comp_tendstoUniformlyOn (fun _ _ ↦ hJ.continuous.continuousAt) hpair) ε hε
  have h₂ := Metric.tendstoUniformlyOn_iff.1
    (hK.comp_tendstoUniformlyOn (fun _ _ ↦ (hJ.continuous.clm_comp hdX).continuousAt) hpair)
    (ε / 2) (half_pos hε)
  -- `dJ` is eventually bounded along `u`.
  obtain ⟨C, hC⟩ := hT.exists_eventually_forall_norm_le_of_tendstoUniformlyOn hx hdJ hu
  have h₄ := Metric.tendstoUniformlyOn_iff.1 hδ (ε / 2 / (|C| + 1)) (by positivity)
  filter_upwards [h₁, h₂, hC, h₄] with s hs₁ hs₂ hsC hs₄ t ht ξ
  refine (norm_floerLinearization_sub_stationaryCylinderOperator_le ω J H u ξ x (s, t)).trans ?_
  have e₁ := hs₁ t ht
  have e₂ := hs₂ t ht
  have e₄ := hs₄ t ht
  simp only [dist_eq_norm', Pi.zero_apply, sub_zero, Jc] at e₁ e₂ e₄
  have hdJu : ‖fderiv ℝ (fun y ↦ (J t y).toLinearMap.toContinuousLinearMap) (u (s, t))‖ ≤
      |C| + 1 :=
    (hsC t ht).trans (by linarith [le_abs_self C])
  have hdef : ‖fderiv ℝ (fun y ↦ (J t y).toLinearMap.toContinuousLinearMap) (u (s, t))‖ *
      ‖sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u (s, t)‖ ≤ ε / 2 := by
    calc _ ≤ (|C| + 1) * (ε / 2 / (|C| + 1)) := by gcongr
      _ = ε / 2 := by field_simp
  nlinarith [norm_nonneg (fderiv ℝ ξ (s, t) stdComplexLineImag), norm_nonneg (ξ (s, t))]

/-- **The weighted linearized operator on an end.** Under the hypotheses of
`eventually_norm_floerLinearization_sub_stationaryCylinderOperator_le`, the operator
`D_u - δ`, which is `D_u` conjugated by the weight `e^{δ s}` (`floerLinearization_exp_smul`),
differs eventually by at most `ε (‖∂t ξ‖ + ‖ξ‖)` from the stationary cylinder operator
`∂s + A - δ` of the linearized field `dX_{H_t}(x) - δ J_t(x)`. -/
theorem eventually_norm_floerLinearization_sub_smul_sub_stationaryCylinderOperator_le
    (ω : SymplecticForm V) {J : ℝ → V → AlmostComplexStructure V} {H : ℝ → V → ℝ}
    (hJ : ContDiff ℝ 1 fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hH : ContDiff ℝ 2 (Function.uncurry H)) {T : Set ℝ} (hT : IsCompact T) {x : ℝ → V}
    (hx : ContinuousOn x T) {l : Filter ℝ} {u : ℝ × ℝ → V}
    (hu : TendstoUniformlyOn (fun s t ↦ u (s, t)) x l T)
    (hδ : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u (s, t)) 0 l T)
    (δ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in l, ∀ t ∈ T, ∀ ξ : ℝ × ℝ → V,
      ‖ω.floerLinearization (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) (fun w ↦ H w.2) u ξ (s, t) - δ • ξ (s, t) -
          Floer.stationaryCylinderOperator (fun t ↦ J t (x t))
            (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t) -
              δ • (J t (x t)).toLinearMap.toContinuousLinearMap) ξ (s, t)‖ ≤
        ε * (‖fderiv ℝ ξ (s, t) stdComplexLineImag‖ + ‖ξ (s, t)‖) := by
  filter_upwards [eventually_norm_floerLinearization_sub_stationaryCylinderOperator_le ω hJ hH
    hT hx hu hδ hε] with s hs t ht ξ
  rw [Floer.stationaryCylinderOperator_sub_smul, sub_sub_sub_cancel_right]
  exact hs t ht ξ

/-- **The slice defect of a Floer solution.** On a cylindrical end with datum `K = H_t dt`, a
solution of `∂s u + J_t(u) (∂t u - X_{H_t}(u)) = 0` has slice defect
`∂t u - X_{H_t}(u) = J_t(u) ∂s u`. Hence, if its loops converge uniformly on a compact set `T` of
times to a loop continuous on `T`, and `∂s u` converges uniformly to zero on `T`, then so does the
slice defect. -/
theorem tendstoUniformlyOn_sliceDefect_of_floerOperator_eq_zero (ω : SymplecticForm V)
    {J : ℝ → V → AlmostComplexStructure V} {H : ℝ → V → ℝ}
    (hJ : Continuous fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    {T : Set ℝ} (hT : IsCompact T) {x : ℝ → V} (hx : ContinuousOn x T) {l : Filter ℝ}
    {u : ℝ × ℝ → V} (hu : TendstoUniformlyOn (fun s t ↦ u (s, t)) x l T)
    (hF : ∀ᶠ s in l, ∀ t ∈ T,
      ω.floerOperator (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun w ↦ H w.2) u (s, t) = 0)
    (hs : TendstoUniformlyOn (fun s t ↦ fderiv ℝ u (s, t) stdComplexLineReal) 0 l T) :
    TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u (s, t)) 0 l T := by
  obtain ⟨C, hC⟩ := hT.exists_eventually_forall_norm_le_of_tendstoUniformlyOn hx hJ hu
  have hM : 0 < |C| + 1 := by positivity
  rw [Metric.tendstoUniformlyOn_iff] at hs ⊢
  intro ε hε
  filter_upwards [hF, hC, hs (ε / (|C| + 1)) (by positivity)] with s hsF hsC hs₂ t ht
  have e₂ := hs₂ t ht
  simp only [dist_eq_norm', Pi.zero_apply, sub_zero] at e₂ ⊢
  have hJu : ‖(J t (u (s, t))).toLinearMap.toContinuousLinearMap‖ ≤ |C| + 1 :=
    (hsC t ht).trans (by linarith [le_abs_self C])
  -- Applying `J` to the equation `∂s u + J δ = 0` gives `δ = J ∂s u`.
  have hδ : sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u (s, t) =
      (J t (u (s, t))).toLinearMap.toContinuousLinearMap
        (fderiv ℝ u (s, t) stdComplexLineReal) := by
    have h := congrArg (J t (u (s, t))) (hsF t ht)
    simp only [floerOperator_def, hamiltonianVectorField_const, Pi.zero_apply, sub_zero,
      LinearMap.coe_toContinuousLinearMap', AlmostComplexStructure.apply_add,
      AlmostComplexStructure.apply_apply, AlmostComplexStructure.apply_zero] at h
    simp only [sliceDefect_def, ← stdComplexLineImag_eq, LinearMap.coe_toContinuousLinearMap']
    exact (add_neg_eq_zero.mp h).symm
  rw [hδ]
  calc _ ≤ ‖(J t (u (s, t))).toLinearMap.toContinuousLinearMap‖ *
        ‖fderiv ℝ u (s, t) stdComplexLineReal‖ := le_opNorm _ _
    _ ≤ (|C| + 1) * ‖fderiv ℝ u (s, t) stdComplexLineReal‖ := by gcongr
    _ < (|C| + 1) * (ε / (|C| + 1)) := by gcongr
    _ = ε := by field_simp

/-- **The structures along a cylindrical end are bounded in `C¹`.** Let `v` be a map which beyond a
height `R` is differentiable and solves the Floer equation of `(J_t, 0, H_t)`, for a `C¹` family of
structures and a jointly `C¹` Hamiltonian, with loops converging uniformly on `[0, 1]` and slice
defects tending uniformly to zero. If `w(s, t) = J_t(v(s, t))` beyond the height `R`, then far out,
over the band `t ∈ [0, 1]`, `w` is bounded with bounded derivative. -/
theorem exists_eventually_norm_le_and_norm_fderiv_le_of_floerOperator_eq_zero
    (ω : SymplecticForm V) {H : ℝ → V → ℝ} (hH : ContDiff ℝ 1 (Function.uncurry H))
    {J : ℝ → V → AlmostComplexStructure V}
    (hJ : ContDiff ℝ 1 fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    {v : ℝ × ℝ → V} {x : ℝ → V} {R : ℝ}
    (hv : ∀ ζ : ℝ × ℝ, R < ζ.1 → DifferentiableAt ℝ v ζ ∧
      ω.floerOperator (fun p y ↦ (J p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ H p.2) v ζ = 0)
    (hvx : TendstoUniformlyOn (fun s t ↦ v (s, t)) x atTop (Icc 0 1))
    (hδ : TendstoUniformlyOn (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) v
      (s, t)) 0 atTop (Icc 0 1))
    {w : ℝ × ℝ → V →L[ℝ] V}
    (hw : ∀ ζ : ℝ × ℝ, R < ζ.1 → w ζ = (J ζ.2 (v ζ)).toLinearMap.toContinuousLinearMap) :
    ∃ B, ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖w (s, t)‖ ≤ B ∧ ‖fderiv ℝ w (s, t)‖ ≤ B := by
  set j : ℝ × V → V →L[ℝ] V := fun p ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap
  have hX := (ω.contDiff_hamiltonianVectorField_uncurry (n := 0) (by simpa using hH)).continuous
  -- The limit loop is continuous, as a uniform limit of the loops of `v`.
  have hx : ContinuousOn x (Icc 0 1) := hvx.continuousOn ((eventually_gt_atTop R).frequently.mono
    fun s hs t _ ↦ ((hv (s, t) hs).1.continuousAt.comp
      (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt)
  -- Far out, everything that enters the chain rule is bounded.
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_eventually_forall_norm_le_of_tendstoUniformlyOn hx
    hJ.continuous hvx
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_eventually_forall_norm_le_of_tendstoUniformlyOn hx
    (hJ.continuous_fderiv one_ne_zero) hvx
  obtain ⟨BX, hBX⟩ := isCompact_Icc.exists_eventually_forall_norm_le_of_tendstoUniformlyOn hx
    hX hvx
  obtain ⟨Bδ, hBδ⟩ := isCompact_Icc.exists_eventually_forall_norm_le_of_tendstoUniformlyOn
    continuousOn_const (g := Prod.snd) continuous_snd hδ
  refine ⟨max B₀ (B₁ * max 1 (B₀ * Bδ + (Bδ + BX))), ?_⟩
  filter_upwards [hB₀, hB₁, hBX, hBδ, eventually_gt_atTop R] with s h₀ h₁ hX' hδ' hs t ht
  obtain ⟨hvd, hfl⟩ := hv (s, t) hs
  have hj : ‖j (t, v (s, t))‖ ≤ B₀ := h₀ t ht
  have hδt := hδ' t ht
  simp only [sliceDefect_def] at hδt
  rw [hw (s, t) hs]
  refine ⟨hj.trans (le_max_left _ _), le_trans ?_ (le_max_right _ _)⟩
  -- `∂t v` is the slice defect plus the Hamiltonian vector field, and `∂s v` is `-J` applied to
  -- the slice defect.
  have hdt : ‖fderiv ℝ v (s, t) (0, 1)‖ ≤ Bδ + BX := by
    rw [← sub_add_cancel (fderiv ℝ v (s, t) (0, 1)) (ω.hamiltonianVectorField (H t) (v (s, t)))]
    exact norm_add_le_of_le hδt (hX' t ht)
  have hds : ‖fderiv ℝ v (s, t) (1, 0)‖ ≤ B₀ * Bδ := by
    rw [floerOperator_def, stdComplexLineReal_eq, stdComplexLineImag_eq,
      hamiltonianVectorField_const, Pi.zero_apply, sub_zero] at hfl
    rw [eq_neg_of_add_eq_zero_left hfl, norm_neg]
    exact ((j (t, v (s, t))).le_opNorm _).trans
      (mul_le_mul hj hδt (norm_nonneg _) ((norm_nonneg _).trans hj))
  have hD : ‖fderiv ℝ v (s, t)‖ ≤ B₀ * Bδ + (Bδ + BX) :=
    (ContinuousLinearMap.opNorm_le_norm_apply_one_zero_add_norm_apply_zero_one _).trans
      (add_le_add hds hdt)
  have hcomp : HasFDerivAt (j ∘ fun ζ : ℝ × ℝ ↦ (ζ.2, v ζ))
      ((fderiv ℝ j (t, v (s, t))).comp ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (fderiv ℝ v (s, t))))
      (s, t) :=
    ((hJ.differentiable one_ne_zero) (t, v (s, t))).hasFDerivAt.comp (s, t)
      (hasFDerivAt_snd.prodMk hvd.hasFDerivAt)
  have hwj : w =ᶠ[𝓝 (s, t)] j ∘ fun ζ : ℝ × ℝ ↦ (ζ.2, v ζ) := by
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hs] with ζ hζ
    exact hw ζ hζ
  rw [hwj.fderiv_eq, hcomp.fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (h₁ t ht) ?_ (norm_nonneg _)
    ((norm_nonneg _).trans (h₁ t ht)))
  exact (ContinuousLinearMap.opNorm_prod _ _).trans_le
    (max_le_max (ContinuousLinearMap.norm_snd_le ..) hD)

/-- If a loop `x` is an orbit of two time-dependent Hamiltonians `H` and `H'` with jointly `C¹`
Hamiltonians, the loops of `u` converge uniformly to `x` and the slice defect
`∂t u - X_{H_t}(u)` tends uniformly to zero, then so does the slice defect `∂t u - X_{H'_t}(u)`:
the vector fields `X_H` and `X_{H'}` agree along `x`. -/
theorem tendstoUniformlyOn_sliceDefect_hamiltonianVectorField_of_hasDerivAt
    (ω : SymplecticForm V) {H H' : ℝ → V → ℝ} (hH : ContDiff ℝ 1 (Function.uncurry H))
    (hH' : ContDiff ℝ 1 (Function.uncurry H')) {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hx' : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H' t) (x t)) t) {u : ℝ × ℝ → V}
    {l : Filter ℝ} (hux : TendstoUniformlyOn (fun s t ↦ u (s, t)) x l (Icc 0 1))
    (hδ : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u (s, t)) 0 l (Icc 0 1)) :
    TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H' t)) u (s, t)) 0 l
        (Icc 0 1) :=
  tendstoUniformlyOn_sliceDefect_of_apply_eq
    (ω.contDiff_hamiltonianVectorField_uncurry (n := 0) (by simpa using hH)).continuous
    (ω.contDiff_hamiltonianVectorField_uncurry (n := 0) (by simpa using hH')).continuous
    (continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt)
    (fun t ↦ (hx' t).unique (hx t)) hux hδ

/-- The linearized Hamiltonian vector field `S_t = dX_{H_t}(x(t))` along a continuous loop `x`,
shifted by a weight to `S_t - δ J_t(x(t))`, is continuous in `t`. -/
private theorem continuous_fderiv_hamiltonianVectorField_sub_smul (ω : SymplecticForm V)
    {H : ℝ → V → ℝ} (hH : ContDiff ℝ 2 (Function.uncurry H)) {x : ℝ → V} (hxc : Continuous x)
    {J : ℝ → V → AlmostComplexStructure V}
    (hJ : ContDiff ℝ 1 fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (δ : ℝ) :
    Continuous fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t) -
      δ • (J t (x t)).toLinearMap.toContinuousLinearMap :=
  (ω.continuous_fderiv_hamiltonianVectorField_comp hH hxc).sub
    ((hJ.continuous.comp (continuous_id.prodMk hxc)).const_smul δ)

/-- The weighted linearized operator `D_u ξ - δ ξ` of the datum `K = H_t dt` is continuous at `z`
when `u` is `C¹` at `z` and `ξ` is `C²`. -/
private theorem continuousAt_floerLinearization_sub_smul (ω : SymplecticForm V) {H : ℝ → V → ℝ}
    (hH : ContDiff ℝ 2 (Function.uncurry H)) {J : ℝ → V → AlmostComplexStructure V}
    (hJ : ContDiff ℝ 1 fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    {u ξ : ℝ × ℝ → V} {z : ℝ × ℝ} (hu : ContDiffAt ℝ 1 u z) (hξ : ContDiff ℝ 2 ξ) (δ : ℝ) :
    ContinuousAt (fun z ↦ ω.floerLinearization
      (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2) u ξ z -
        δ • ξ z) z :=
  (ω.continuousAt_floerLinearization
    (J := fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (Ks := fun _ _ ↦ 0)
    (Kt := fun w ↦ H w.2) (hJ.comp (contDiff_fst.snd.prodMk contDiff_snd)).contDiffAt
    contDiffAt_const (hH.comp (contDiff_fst.snd.prodMk contDiff_snd)).contDiffAt
    hu (hξ.contDiffAt.of_le one_le_two)).sub (hξ.continuous.continuousAt.const_smul δ)

/-- **The weighted `L²` estimate of the linearized operator on an end, at a fixed weight.** Let `x`
be a continuous loop, `H` a jointly `C²` Hamiltonian and `J_t(y)` a `C¹` family of almost complex
structures that are `ω`-compatible along `x`, and let `δ` be a weight for which the shifted field
`S_δ = dX_{H_t}(x(t)) - δ J_t(x(t))` has a nondegenerate return map: `ζ' = S_δ ζ` has no nonzero
solution with `ζ(1) = ζ(0)`. Let `u` be a map that is `C¹` on the slices `s` eventually along a
filter `l`, whose loops converge uniformly to `x` along `l` while its slice defect
`∂t u - X_{H_t}(u)` tends uniformly to zero. Then there are a constant `C ≥ 0` and a set
`U ∈ l` of slices such that every `C²` map `ξ` of period one in `t`, vanishing on the slices
`s = a` and `s = b` with `[a, b] ⊆ U`, satisfies

`∫ (g(∂s ξ, ∂s ξ) + g(∂t ξ - S_δ ξ, ∂t ξ - S_δ ξ) + g(ξ, ξ)) ≤ C ∫ g(D_u ξ - δ ξ, D_u ξ - δ ξ)`

over `[a, b] × [0, 1]`, for the linearized Floer operator `D_u` of the datum `K = H_t dt` and
`g_t = ω(·, J_t(x(t)) ·)`. The weight need not be small. When `H`, `J` and `x` are one-periodic
in `t`, the hypothesis says that `δ` is not an eigenvalue of the asymptotic operator
`TauCeti.Floer.asymptoticOperator` at `x`
(`TauCeti.Floer.exists_ne_zero_asymptoticOperator_eq_zero_iff_det_eq_zero`). -/
theorem exists_mem_forall_setIntegral_le_mul_setIntegral_floerLinearization_sub_smul
    (ω : SymplecticForm V) {H : ℝ → V → ℝ} (hH : ContDiff ℝ 2 (Function.uncurry H)) {x : ℝ → V}
    (hxc : Continuous x) {J : ℝ → V → AlmostComplexStructure V}
    (hJ : ContDiff ℝ 1 fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJx : ∀ t, ω.Compatible (J t (x t))) {δ : ℝ}
    (hdet : LinearMap.det ((1 - dysonSeriesLeft (fun t ↦
      fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t) -
        δ • (J t (x t)).toLinearMap.toContinuousLinearMap) 1 : V →L[ℝ] V) : V →ₗ[ℝ] V) ≠ 0)
    {l : Filter ℝ} {u : ℝ × ℝ → V} (hu : ∀ᶠ s in l, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 u (s, t))
    (hux : TendstoUniformlyOn (fun s t ↦ u (s, t)) x l (Icc 0 1))
    (hδ : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u (s, t)) 0 l (Icc 0 1)) :
    ∃ C, 0 ≤ C ∧ ∃ U ∈ l, ∀ ⦃ξ : ℝ × ℝ → V⦄, ContDiff ℝ 2 ξ →
      (∀ s t, ξ (s, t + 1) = ξ (s, t)) → ∀ ⦃a b : ℝ⦄, a ≤ b → Icc a b ⊆ U →
      (∀ t, ξ (a, t) = 0) → (∀ t, ξ (b, t) = 0) →
        ∫ z in Icc a b ×ˢ Icc 0 1,
            ((ω.associatedBilinForm (J z.2 (x z.2)) (fderiv ℝ ξ z stdComplexLineReal)
                (fderiv ℝ ξ z stdComplexLineReal) +
              ω.associatedBilinForm (J z.2 (x z.2)) (fderiv ℝ ξ z stdComplexLineImag -
                  (fderiv ℝ (ω.hamiltonianVectorField (H z.2)) (x z.2) -
                    δ • (J z.2 (x z.2)).toLinearMap.toContinuousLinearMap) (ξ z))
                (fderiv ℝ ξ z stdComplexLineImag -
                  (fderiv ℝ (ω.hamiltonianVectorField (H z.2)) (x z.2) -
                    δ • (J z.2 (x z.2)).toLinearMap.toContinuousLinearMap) (ξ z))) +
              ω.associatedBilinForm (J z.2 (x z.2)) (ξ z) (ξ z)) ≤
          C * ∫ z in Icc a b ×ˢ Icc 0 1, ω.associatedBilinForm (J z.2 (x z.2))
            (ω.floerLinearization (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap)
              (fun _ _ ↦ 0) (fun w ↦ H w.2) u ξ z - δ • ξ z)
            (ω.floerLinearization (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap)
              (fun _ _ ↦ 0) (fun w ↦ H w.2) u ξ z - δ • ξ z) := by
  have hJxc : Continuous fun p : ℝ × V ↦ J p.1 (x p.1) p.2 :=
    ((hJ.continuous.comp (continuous_id.prodMk hxc)).comp continuous_fst).clm_apply continuous_snd
  have hSδc := ω.continuous_fderiv_hamiltonianVectorField_sub_smul hH hxc hJ δ
  -- The stationary estimate for the field `S_δ`, and its stability under small perturbations.
  obtain ⟨C₀, hC₀, hest⟩ :=
    Floer.exists_forall_setIntegral_le_mul_setIntegral_stationaryCylinderOperator hJx hJxc
      (fun t ↦ Floer.sub_smul_apply_add_apply_eq_zero (hJx t).invariant
        (ω.apply_fderiv_hamiltonianVectorField_add
          (hH.comp (contDiff_prodMk_right t)).contDiffAt) δ) hSδc hdet
  obtain ⟨ε, hε, C, hC, hpert⟩ :=
    Floer.exists_pos_forall_setIntegral_le_mul_setIntegral_of_norm_sub_le
      (fun t ↦ (hJx t).tames) hJxc hSδc hC₀
  -- Eventually along the end, `D_u - δ` is within `ε (‖∂t ξ‖ + ‖ξ‖)` of `∂s + A - δ`.
  refine ⟨C, hC, _,
    (eventually_norm_floerLinearization_sub_smul_sub_stationaryCylinderOperator_le ω hJ hH
      isCompact_Icc hxc.continuousOn hux hδ δ hε).and hu,
    fun ξ hξ hper a b hab hU ha hb ↦ hpert (hξ.of_le one_le_two) (hest hξ hper hab ha hb)
      (fun z hz ↦ ?_) fun z hz ↦ (hU hz.1).1 z.2 hz.2 ξ⟩
  -- `D_u ξ - δ ξ` is continuous where `u` is `C¹`.
  exact (ω.continuousAt_floerLinearization_sub_smul hH hJ ((hU hz.1).2 z.2 hz.2) hξ
    δ).continuousWithinAt

/-- **The weighted `L²` estimate of the linearized operator on an end, conjugated form.** Let `x`
be an orbit of a jointly `C²` Hamiltonian `H` whose suspended vector field is globally Lipschitz,
with `x(0)` a nondegenerate fixed point of the time-one map, as for a nondegenerate one-periodic
orbit of a one-periodic Hamiltonian; let `J_t(y)` be a `C¹` family of almost complex structures
that are `ω`-compatible along `x`, and let `u` be a map that is `C¹` on the slices `s` eventually
along a filter `l`, whose loops converge uniformly to `x` along `l` while its slice defect
`∂t u - X_{H_t}(u)` tends uniformly to zero, as for a Floer solution on a positive end
(`l = atTop`) or a negative end (`l = atBot`) asymptotic to `x`. Then for every weight `δ` close
enough to `0` there are a constant `C ≥ 0` and a set `U ∈ l` of slices such that every `C²` map
`ξ` of period one in `t`, vanishing on the slices `s = a` and `s = b` with `[a, b] ⊆ U`, satisfies

`∫ (g(∂s ξ, ∂s ξ) + g(∂t ξ - S_δ ξ, ∂t ξ - S_δ ξ) + g(ξ, ξ)) ≤ C ∫ g(D_u ξ - δ ξ, D_u ξ - δ ξ)`

over `[a, b] × [0, 1]`, for the linearized Floer operator `D_u` of the datum `K = H_t dt`,
`S_δ = dX_{H_t}(x(t)) - δ J_t(x(t))` and `g_t = ω(·, J_t(x(t)) ·)`. By
`floerLinearization_exp_smul`, `D_u - δ` is `D_u` conjugated by the weight `e^{δ s}`. The constant
does not depend on `a`, `b` or `ξ`. -/
theorem eventually_exists_mem_forall_setIntegral_le_mul_setIntegral_floerLinearization_sub_smul
    (ω : SymplecticForm V) {H : ℝ → V → ℝ} {K : ℝ≥0}
    (hX : LipschitzWith K (ω.timeDependentHamiltonianSuspension H))
    (hH : ContDiff ℝ 2 (Function.uncurry H)) {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hnd : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hX 0 1) (x 0))
    {J : ℝ → V → AlmostComplexStructure V}
    (hJ : ContDiff ℝ 1 fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJx : ∀ t, ω.Compatible (J t (x t))) {l : Filter ℝ}
    {u : ℝ × ℝ → V} (hu : ∀ᶠ s in l, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 u (s, t))
    (hux : TendstoUniformlyOn (fun s t ↦ u (s, t)) x l (Icc 0 1))
    (hδ : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u (s, t)) 0 l (Icc 0 1)) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), ∃ C, 0 ≤ C ∧ ∃ U ∈ l, ∀ ⦃ξ : ℝ × ℝ → V⦄, ContDiff ℝ 2 ξ →
      (∀ s t, ξ (s, t + 1) = ξ (s, t)) → ∀ ⦃a b : ℝ⦄, a ≤ b → Icc a b ⊆ U →
      (∀ t, ξ (a, t) = 0) → (∀ t, ξ (b, t) = 0) →
        ∫ z in Icc a b ×ˢ Icc 0 1,
            ((ω.associatedBilinForm (J z.2 (x z.2)) (fderiv ℝ ξ z stdComplexLineReal)
                (fderiv ℝ ξ z stdComplexLineReal) +
              ω.associatedBilinForm (J z.2 (x z.2)) (fderiv ℝ ξ z stdComplexLineImag -
                  (fderiv ℝ (ω.hamiltonianVectorField (H z.2)) (x z.2) -
                    δ • (J z.2 (x z.2)).toLinearMap.toContinuousLinearMap) (ξ z))
                (fderiv ℝ ξ z stdComplexLineImag -
                  (fderiv ℝ (ω.hamiltonianVectorField (H z.2)) (x z.2) -
                    δ • (J z.2 (x z.2)).toLinearMap.toContinuousLinearMap) (ξ z))) +
              ω.associatedBilinForm (J z.2 (x z.2)) (ξ z) (ξ z)) ≤
          C * ∫ z in Icc a b ×ˢ Icc 0 1, ω.associatedBilinForm (J z.2 (x z.2))
            (ω.floerLinearization (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap)
              (fun _ _ ↦ 0) (fun w ↦ H w.2) u ξ z - δ • ξ z)
            (ω.floerLinearization (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap)
              (fun _ _ ↦ 0) (fun w ↦ H w.2) u ξ z - δ • ξ z) := by
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt
  -- The return map of `S_t - δ J_t` stays nondegenerate for `δ` close to `0`.
  filter_upwards
    [ω.eventually_det_one_sub_dysonSeriesLeft_sub_smul_ne_zero_of_isNondegenerateFixedPt hX hH hx
      hnd (AlmostComplexStructure.continuous_iff.2 (hJ.continuous.comp (continuous_id.prodMk hxc)))]
    with δ hdet
  exact ω.exists_mem_forall_setIntegral_le_mul_setIntegral_floerLinearization_sub_smul hH hxc hJ hJx
    hdet hu hux hδ

/-- **The `L²` estimate of the linearized operator on an end.** Under the hypotheses of
`eventually_exists_mem_forall_setIntegral_le_mul_setIntegral_floerLinearization_sub_smul`, as for
a Floer solution on an end asymptotic to a nondegenerate orbit `x`, there are a constant `C ≥ 0`
and a set `U ∈ l` of slices such that every `C²` map `ξ` of period one in `t`, vanishing on the
slices `s = a` and `s = b` with `[a, b] ⊆ U`, satisfies

`∫ (g(∂s ξ, ∂s ξ) + g(∂t ξ - S ξ, ∂t ξ - S ξ) + g(ξ, ξ)) ≤ C ∫ g(D_u ξ, D_u ξ)`

over `[a, b] × [0, 1]`, for the linearized Floer operator `D_u` of the datum `K = H_t dt`,
`S_t = dX_{H_t}(x(t))` and `g_t = ω(·, J_t(x(t)) ·)`. The constant does not depend on `a`, `b`
or `ξ`. This is the case `δ = 0` of the weighted estimate. -/
theorem exists_mem_forall_setIntegral_le_mul_setIntegral_floerLinearization
    (ω : SymplecticForm V) {H : ℝ → V → ℝ} {K : ℝ≥0}
    (hX : LipschitzWith K (ω.timeDependentHamiltonianSuspension H))
    (hH : ContDiff ℝ 2 (Function.uncurry H)) {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hnd : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hX 0 1) (x 0))
    {J : ℝ → V → AlmostComplexStructure V}
    (hJ : ContDiff ℝ 1 fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJx : ∀ t, ω.Compatible (J t (x t))) {l : Filter ℝ} {u : ℝ × ℝ → V}
    (hu : ∀ᶠ s in l, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 u (s, t))
    (hux : TendstoUniformlyOn (fun s t ↦ u (s, t)) x l (Icc 0 1))
    (hδ : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u (s, t)) 0 l (Icc 0 1)) :
    ∃ C, 0 ≤ C ∧ ∃ U ∈ l, ∀ ⦃ξ : ℝ × ℝ → V⦄, ContDiff ℝ 2 ξ →
      (∀ s t, ξ (s, t + 1) = ξ (s, t)) → ∀ ⦃a b : ℝ⦄, a ≤ b → Icc a b ⊆ U →
      (∀ t, ξ (a, t) = 0) → (∀ t, ξ (b, t) = 0) →
        ∫ z in Icc a b ×ˢ Icc 0 1,
            ((ω.associatedBilinForm (J z.2 (x z.2)) (fderiv ℝ ξ z stdComplexLineReal)
                (fderiv ℝ ξ z stdComplexLineReal) +
              ω.associatedBilinForm (J z.2 (x z.2)) (fderiv ℝ ξ z stdComplexLineImag -
                  fderiv ℝ (ω.hamiltonianVectorField (H z.2)) (x z.2) (ξ z))
                (fderiv ℝ ξ z stdComplexLineImag -
                  fderiv ℝ (ω.hamiltonianVectorField (H z.2)) (x z.2) (ξ z))) +
              ω.associatedBilinForm (J z.2 (x z.2)) (ξ z) (ξ z)) ≤
          C * ∫ z in Icc a b ×ˢ Icc 0 1, ω.associatedBilinForm (J z.2 (x z.2))
            (ω.floerLinearization (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap)
              (fun _ _ ↦ 0) (fun w ↦ H w.2) u ξ z)
            (ω.floerLinearization (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap)
              (fun _ _ ↦ 0) (fun w ↦ H w.2) u ξ z) := by
  simpa only [zero_smul, sub_zero] using
    (eventually_exists_mem_forall_setIntegral_le_mul_setIntegral_floerLinearization_sub_smul ω hX hH
      hx hnd hJ hJx hu hux hδ).self_of_nhds

/-- **The weighted `L²` estimate of the linearized operator on an end, at a fixed weight.** Under
the hypotheses of `exists_mem_forall_setIntegral_le_mul_setIntegral_floerLinearization_sub_smul`
(a continuous loop `x`, `J_t` compatible along `x`, and a weight `δ` for which
`S_δ = dX_{H_t}(x(t)) - δ J_t(x(t))` has a nondegenerate return map), there are a constant `C ≥ 0`
and a set `U ∈ l` of slices such that every `C²` map `η` of period one in `t`, vanishing on the
slices `s = a` and `s = b` with `[a, b] ⊆ U`, satisfies

`∫ e^{2 δ s} (g(∂s η, ∂s η) + g(∂t η - S η, ∂t η - S η) + g(η, η)) ≤ C ∫ e^{2 δ s} g(D_u η, D_u η)`

over `[a, b] × [0, 1]`, for the linearized Floer operator `D_u` of the datum `K = H_t dt`,
`S_t = dX_{H_t}(x(t))` and `g_t = ω(·, J_t(x(t)) ·)`. This is the estimate of `D_u` in the
`L²` norm with weight `e^{δ s}`; the weight need not be small. For `δ > 0` on a positive end
(`l = atTop`), or `δ < 0` on a negative end (`l = atBot`), the weight forces exponential decay.
The constant does not depend on `a`, `b` or `η`. -/
theorem exists_mem_forall_setIntegral_exp_mul_le_mul_setIntegral_floerLinearization
    (ω : SymplecticForm V) {H : ℝ → V → ℝ} (hH : ContDiff ℝ 2 (Function.uncurry H)) {x : ℝ → V}
    (hxc : Continuous x) {J : ℝ → V → AlmostComplexStructure V}
    (hJ : ContDiff ℝ 1 fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJx : ∀ t, ω.Compatible (J t (x t))) {δ : ℝ}
    (hdet : LinearMap.det ((1 - dysonSeriesLeft (fun t ↦
      fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t) -
        δ • (J t (x t)).toLinearMap.toContinuousLinearMap) 1 : V →L[ℝ] V) : V →ₗ[ℝ] V) ≠ 0)
    {l : Filter ℝ} {u : ℝ × ℝ → V} (hu : ∀ᶠ s in l, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 u (s, t))
    (hux : TendstoUniformlyOn (fun s t ↦ u (s, t)) x l (Icc 0 1))
    (hδ : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u (s, t)) 0 l (Icc 0 1)) :
    ∃ C, 0 ≤ C ∧ ∃ U ∈ l, ∀ ⦃η : ℝ × ℝ → V⦄, ContDiff ℝ 2 η →
      (∀ s t, η (s, t + 1) = η (s, t)) → ∀ ⦃a b : ℝ⦄, a ≤ b → Icc a b ⊆ U →
      (∀ t, η (a, t) = 0) → (∀ t, η (b, t) = 0) →
        ∫ z in Icc a b ×ˢ Icc 0 1, Real.exp (2 * δ * z.1) *
            ((ω.associatedBilinForm (J z.2 (x z.2)) (fderiv ℝ η z stdComplexLineReal)
                (fderiv ℝ η z stdComplexLineReal) +
              ω.associatedBilinForm (J z.2 (x z.2)) (fderiv ℝ η z stdComplexLineImag -
                  fderiv ℝ (ω.hamiltonianVectorField (H z.2)) (x z.2) (η z))
                (fderiv ℝ η z stdComplexLineImag -
                  fderiv ℝ (ω.hamiltonianVectorField (H z.2)) (x z.2) (η z))) +
              ω.associatedBilinForm (J z.2 (x z.2)) (η z) (η z)) ≤
          C * ∫ z in Icc a b ×ˢ Icc 0 1, Real.exp (2 * δ * z.1) *
            ω.associatedBilinForm (J z.2 (x z.2))
              (ω.floerLinearization (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap)
                (fun _ _ ↦ 0) (fun w ↦ H w.2) u η z)
              (ω.floerLinearization (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap)
                (fun _ _ ↦ 0) (fun w ↦ H w.2) u η z) := by
  obtain ⟨C, hC, U, hU, hest⟩ :=
    ω.exists_mem_forall_setIntegral_le_mul_setIntegral_floerLinearization_sub_smul hH hxc hJ hJx
      hdet hu hux hδ
  refine ⟨(2 + 4 * δ ^ 2) * C, by positivity, U, hU, fun η hη hper a b hab hUab ha hb ↦ ?_⟩
  -- Apply the conjugated estimate to `ξ = e^{δ s} η`.
  set ξ : ℝ × ℝ → V := fun w ↦ Real.exp (δ * w.1) • η w
  have hξ : ContDiff ℝ 2 ξ :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)).smul hη
  have h := hest hξ (fun s t ↦ by simp only [ξ, hper]) hab hUab (fun t ↦ by simp [ξ, ha])
    (fun t ↦ by simp [ξ, hb])
  set D : (ℝ × ℝ → V) → ℝ × ℝ → V :=
    ω.floerLinearization (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun w ↦ H w.2) u with hDdef
  -- `D_u ξ - δ ξ = e^{δ s} D_u η`, by conjugating `D_u` with the weight.
  have hη' : (fun w ↦ Real.exp (-(δ * w.1)) • ξ w) = η := funext fun w ↦ by
    simp only [ξ, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
  have hD (z : ℝ × ℝ) : D ξ z - δ • ξ z = Real.exp (δ * z.1) • D η z := by
    have hc := ω.floerLinearization_exp_smul
      (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2) u ξ
      δ (hξ.differentiable two_ne_zero z)
    rw [hη', ← hDdef] at hc
    simp only [hc, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  have hR : IsCompact (Icc a b ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  -- `g(D_u ξ - δ ξ, D_u ξ - δ ξ) = e^{2 δ s} g(D_u η, D_u η)`.
  have hRHS : ∫ z in Icc a b ×ˢ Icc 0 1, ω.associatedBilinForm (J z.2 (x z.2))
      (D ξ z - δ • ξ z) (D ξ z - δ • ξ z) = ∫ z in Icc a b ×ˢ Icc 0 1,
        Real.exp (2 * δ * z.1) * ω.associatedBilinForm (J z.2 (x z.2)) (D η z) (D η z) := by
    refine setIntegral_congr_fun hR.measurableSet fun z _ ↦ ?_
    have hexp : Real.exp (2 * δ * z.1) = Real.exp (δ * z.1) * Real.exp (δ * z.1) := by
      rw [← Real.exp_add]
      ring_nf
    simp only [hD z, map_smul, LinearMap.smul_apply, smul_eq_mul, hexp]
    ring
  -- The weighted energy of `η` is controlled by the energy of `ξ`.
  have hJxc : Continuous fun p : ℝ × V ↦ J p.1 (x p.1) p.2 :=
    ((hJ.continuous.comp (continuous_id.prodMk hxc)).comp continuous_fst).clm_apply continuous_snd
  calc _ ≤ _ := Floer.setIntegral_exp_mul_associatedBilinForm_le hJx hJxc
        (ω.continuous_fderiv_hamiltonianVectorField_comp hH hxc) δ (hη.of_le one_le_two) hR
    _ ≤ (2 + 4 * δ ^ 2) * (C * ∫ z in Icc a b ×ˢ Icc 0 1, ω.associatedBilinForm (J z.2 (x z.2))
        (D ξ z - δ • ξ z) (D ξ z - δ • ξ z)) := by gcongr
    _ = _ := by rw [hRHS, mul_assoc]

/-- **The weighted `L²` estimate of the linearized operator on an end.** Under the hypotheses of
`eventually_exists_mem_forall_setIntegral_le_mul_setIntegral_floerLinearization_sub_smul`, for
every weight `δ` close enough to `0` there are a constant `C ≥ 0` and a
set `U ∈ l` of slices such that every `C²` map `η` of period one in `t`, vanishing on the slices
`s = a` and `s = b` with `[a, b] ⊆ U`, satisfies

`∫ e^{2 δ s} (g(∂s η, ∂s η) + g(∂t η - S η, ∂t η - S η) + g(η, η)) ≤ C ∫ e^{2 δ s} g(D_u η, D_u η)`

over `[a, b] × [0, 1]`, for the linearized Floer operator `D_u` of the datum `K = H_t dt`,
`S_t = dX_{H_t}(x(t))` and `g_t = ω(·, J_t(x(t)) ·)`. This is the estimate of `D_u` in the
`L²` norm with weight `e^{δ s}`; for `δ > 0` on a positive end (`l = atTop`), or `δ < 0` on a
negative end (`l = atBot`), the weight forces exponential decay. The constant does not depend on
`a`, `b` or `η`. This is
`exists_mem_forall_setIntegral_exp_mul_le_mul_setIntegral_floerLinearization` at the weights `δ`
near `0`, where the return map of `S_t - δ J_t` stays nondegenerate. -/
theorem eventually_exists_mem_forall_setIntegral_exp_mul_le_mul_setIntegral_floerLinearization
    (ω : SymplecticForm V) {H : ℝ → V → ℝ} {K : ℝ≥0}
    (hX : LipschitzWith K (ω.timeDependentHamiltonianSuspension H))
    (hH : ContDiff ℝ 2 (Function.uncurry H)) {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hnd : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hX 0 1) (x 0))
    {J : ℝ → V → AlmostComplexStructure V}
    (hJ : ContDiff ℝ 1 fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJx : ∀ t, ω.Compatible (J t (x t))) {l : Filter ℝ}
    {u : ℝ × ℝ → V} (hu : ∀ᶠ s in l, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 u (s, t))
    (hux : TendstoUniformlyOn (fun s t ↦ u (s, t)) x l (Icc 0 1))
    (hδ : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u (s, t)) 0 l (Icc 0 1)) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), ∃ C, 0 ≤ C ∧ ∃ U ∈ l, ∀ ⦃η : ℝ × ℝ → V⦄, ContDiff ℝ 2 η →
      (∀ s t, η (s, t + 1) = η (s, t)) → ∀ ⦃a b : ℝ⦄, a ≤ b → Icc a b ⊆ U →
      (∀ t, η (a, t) = 0) → (∀ t, η (b, t) = 0) →
        ∫ z in Icc a b ×ˢ Icc 0 1, Real.exp (2 * δ * z.1) *
            ((ω.associatedBilinForm (J z.2 (x z.2)) (fderiv ℝ η z stdComplexLineReal)
                (fderiv ℝ η z stdComplexLineReal) +
              ω.associatedBilinForm (J z.2 (x z.2)) (fderiv ℝ η z stdComplexLineImag -
                  fderiv ℝ (ω.hamiltonianVectorField (H z.2)) (x z.2) (η z))
                (fderiv ℝ η z stdComplexLineImag -
                  fderiv ℝ (ω.hamiltonianVectorField (H z.2)) (x z.2) (η z))) +
              ω.associatedBilinForm (J z.2 (x z.2)) (η z) (η z)) ≤
          C * ∫ z in Icc a b ×ˢ Icc 0 1, Real.exp (2 * δ * z.1) *
            ω.associatedBilinForm (J z.2 (x z.2))
              (ω.floerLinearization (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap)
                (fun _ _ ↦ 0) (fun w ↦ H w.2) u η z)
              (ω.floerLinearization (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap)
                (fun _ _ ↦ 0) (fun w ↦ H w.2) u η z) := by
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt
  -- The return map of `S_t - δ J_t` stays nondegenerate for `δ` close to `0`.
  filter_upwards
    [ω.eventually_det_one_sub_dysonSeriesLeft_sub_smul_ne_zero_of_isNondegenerateFixedPt hX hH hx
      hnd (AlmostComplexStructure.continuous_iff.2 (hJ.continuous.comp (continuous_id.prodMk hxc)))]
    with δ hdet
  exact ω.exists_mem_forall_setIntegral_exp_mul_le_mul_setIntegral_floerLinearization hH hxc hJ hJx
    hdet hu hux hδ

open MeasureTheory in
/-- **The weighted end estimate in the norm of `V`.** Under the hypotheses of
`exists_mem_forall_setIntegral_le_mul_setIntegral_floerLinearization_sub_smul` (a continuous loop
`x`, `J_t` compatible along `x`, and a weight `δ` for which `S_δ = dX_{H_t}(x(t)) - δ J_t(x(t))`
has a nondegenerate return map), there are a constant `C ≥ 0` and a set `U ∈ l` of slices such
that every `C²` map `ξ` of period one in `t`, vanishing on the slices `s = a` and `s = b` with
`[a, b] ⊆ U`, satisfies

`∫ (‖∂s ξ‖² + ‖∂t ξ‖² + ‖ξ‖²) ≤ C ∫ ‖D_u ξ - δ ξ‖²`

over `[a, b] × [0, 1]`, for the linearized Floer operator `D_u` of the datum `K = H_t dt`. -/
theorem exists_mem_forall_setIntegral_le_mul_setIntegral_norm_floerLinearization_sub_smul_sq
    (ω : SymplecticForm V) {H : ℝ → V → ℝ} (hH : ContDiff ℝ 2 (Function.uncurry H)) {x : ℝ → V}
    (hxc : Continuous x) {J : ℝ → V → AlmostComplexStructure V}
    (hJ : ContDiff ℝ 1 fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJx : ∀ t, ω.Compatible (J t (x t))) {δ : ℝ}
    (hdet : LinearMap.det ((1 - dysonSeriesLeft (fun t ↦
      fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t) -
        δ • (J t (x t)).toLinearMap.toContinuousLinearMap) 1 : V →L[ℝ] V) : V →ₗ[ℝ] V) ≠ 0)
    {l : Filter ℝ} {u : ℝ × ℝ → V} (hu : ∀ᶠ s in l, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 u (s, t))
    (hux : TendstoUniformlyOn (fun s t ↦ u (s, t)) x l (Icc 0 1))
    (hδ : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u (s, t)) 0 l (Icc 0 1)) :
    ∃ C, 0 ≤ C ∧ ∃ U ∈ l, ∀ ⦃ξ : ℝ × ℝ → V⦄, ContDiff ℝ 2 ξ →
      (∀ s t, ξ (s, t + 1) = ξ (s, t)) → ∀ ⦃a b : ℝ⦄, a ≤ b → Icc a b ⊆ U →
      (∀ t, ξ (a, t) = 0) → (∀ t, ξ (b, t) = 0) →
        ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, (‖fderiv ℝ ξ z stdComplexLineReal‖ ^ 2 +
            ‖fderiv ℝ ξ z stdComplexLineImag‖ ^ 2 + ‖ξ z‖ ^ 2) ≤
          C * ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, ‖ω.floerLinearization
            (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (fun w ↦ H w.2) u ξ z - δ • ξ z‖ ^ 2 := by
  obtain ⟨C₁, hC₁, U, hU, hest⟩ :=
    ω.exists_mem_forall_setIntegral_le_mul_setIntegral_floerLinearization_sub_smul hH hxc hJ hJx
      hdet hu hux hδ
  -- The estimate `hest` is in the inner products `g_t = ω(·, J_t(x(t)) ·)`.
  obtain ⟨k, hk, hconv⟩ := ω.exists_forall_setIntegral_le_mul_mul_setIntegral_norm_sq_of_le
    (J₀ := fun t ↦ J t (x t)) (fun t ↦ (hJx t).tames)
    (hJ.continuous.comp (continuous_id.prodMk hxc))
    (ω.continuous_fderiv_hamiltonianVectorField_sub_smul hH hxc hJ δ)
  refine ⟨k * C₁, by positivity, U ∩ {s | ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 u (s, t)},
    inter_mem hU hu, fun ξ hξ hper a b hab hUab ha hb ↦ ?_⟩
  -- `D_u ξ - δ ξ` is continuous on the rectangle, where `u` is `C¹`.
  have hD : ContinuousOn (fun z ↦ ω.floerLinearization
      (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2) u ξ z -
        δ • ξ z) (Icc a b ×ˢ Icc (0 : ℝ) 1) := fun z hz ↦
    (ω.continuousAt_floerLinearization_sub_smul hH hJ ((hUab hz.1).2 z.2 hz.2) hξ
      δ).continuousWithinAt
  exact hconv (hξ.of_le one_le_two) hD hC₁ (hest hξ hper hab (fun s hs ↦ (hUab hs).1) ha hb)

/-- **The end estimate in the norm of `V`.** Let `x` be an orbit of a jointly `C²` Hamiltonian
`H` whose suspended vector field is globally Lipschitz, with `x(0)` a nondegenerate fixed point of
the time-one map, as for a nondegenerate one-periodic orbit of a one-periodic Hamiltonian; let
`J_t(y)` be a `C¹` family of almost complex structures that are `ω`-compatible along `x`, and let
`u` be a map that is `C¹` on the slices `s` eventually along a filter `l`, whose loops
converge uniformly to `x` along `l` while its slice defect `∂t u - X_{H_t}(u)` tends uniformly to
zero. Then there are a constant `C ≥ 0` and a set `U ∈ l` of slices such that every `C²` map `ξ`
of period one in `t`, vanishing on the slices `s = a` and `s = b` with `[a, b] ⊆ U`, satisfies

`∫ (‖∂s ξ‖² + ‖∂t ξ‖² + ‖ξ‖²) ≤ C ∫ ‖D_u ξ‖²`

over `[a, b] × [0, 1]`, for the linearized Floer operator `D_u` of the datum `K = H_t dt`. This is
the case `δ = 0` of
`exists_mem_forall_setIntegral_le_mul_setIntegral_norm_floerLinearization_sub_smul_sq`. -/
theorem exists_mem_forall_setIntegral_le_mul_setIntegral_norm_floerLinearization_sq
    (ω : SymplecticForm V) {H : ℝ → V → ℝ} {K : ℝ≥0}
    (hX : LipschitzWith K (ω.timeDependentHamiltonianSuspension H))
    (hH : ContDiff ℝ 2 (Function.uncurry H)) {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hnd : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hX 0 1) (x 0))
    {J : ℝ → V → AlmostComplexStructure V}
    (hJ : ContDiff ℝ 1 fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJx : ∀ t, ω.Compatible (J t (x t))) {l : Filter ℝ} {u : ℝ × ℝ → V}
    (hu : ∀ᶠ s in l, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 u (s, t))
    (hux : TendstoUniformlyOn (fun s t ↦ u (s, t)) x l (Icc 0 1))
    (hδ : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u (s, t)) 0 l (Icc 0 1)) :
    ∃ C, 0 ≤ C ∧ ∃ U ∈ l, ∀ ⦃ξ : ℝ × ℝ → V⦄, ContDiff ℝ 2 ξ →
      (∀ s t, ξ (s, t + 1) = ξ (s, t)) → ∀ ⦃a b : ℝ⦄, a ≤ b → Icc a b ⊆ U →
      (∀ t, ξ (a, t) = 0) → (∀ t, ξ (b, t) = 0) →
        ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, (‖fderiv ℝ ξ z stdComplexLineReal‖ ^ 2 +
            ‖fderiv ℝ ξ z stdComplexLineImag‖ ^ 2 + ‖ξ z‖ ^ 2) ≤
          C * ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, ‖ω.floerLinearization
            (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (fun w ↦ H w.2) u ξ z‖ ^ 2 := by
  simpa only [zero_smul, sub_zero] using
    ω.exists_mem_forall_setIntegral_le_mul_setIntegral_norm_floerLinearization_sub_smul_sq hH
      (δ := 0) (continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt) hJ hJx
      (ω.det_one_sub_dysonSeriesLeft_sub_zero_smul_ne_zero_of_isNondegenerateFixedPt hX hH hx hnd _)
      hu hux hδ

end TauCeti.SymplecticForm
