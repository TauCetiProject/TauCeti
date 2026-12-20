/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Strip.Glued.GluingMap
public import TauCeti.Geometry.Symplectic.Floer.Pregluing
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Realization
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Stationary
public import TauCeti.Geometry.Symplectic.Floer.Splicing
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.Normed.Operator.Prod
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Coprod
import TauCeti.Topology.UniformSpace.HeineCantor
import TauCeti.Topology.UniformSpace.UniformConvergence.Periodic

/-!
# The linearized Floer operator along a pre-glued map

Let `(V, ω)` be a symplectic vector space, `H_t` a Hamiltonian and `J_t(y)` a family of
endomorphisms, both of period one in `t`, and let `x` be a one-periodic orbit of `X_{H_t}`. Let `u`
be a map converging to `x` in `C¹` as `s → +∞` and `v` a map converging to `x` in `C¹` as
`s → -∞`, uniformly in `t`. The pre-glued map `w_R` (`TauCeti.Floer.preglue`) is `u(s + R, t)` for
`s ≤ -1` and `v(s - R, t)` for `s ≥ 1`, and interpolates between them through `x` on the neck. This
file compares the linearized Floer operator `D_{w_R} ξ = ∂s ξ + J_t(w_R) ∂t ξ + C_{w_R} ξ` of the
cylindrical datum `K = H_t dt` (`TauCeti.SymplecticForm.floerLinearization`, with zeroth-order part
`C = TauCeti.SymplecticForm.floerLinearizationCoeff`) with the operators along the two translates
`u_R = u(· + R, ·)` and `v_R = v(· - R, ·)`.

* **Closeness of the coefficients.** For every `ε > 0` and every large `R`, the coefficients
  `J_t(w_R)` and `C_{w_R}` of `D_{w_R}` are within `ε` of those of `D_{u_R}` on the half-cylinder
  `s ≤ R / 2`, and within `ε` of those of `D_{v_R}` on `s ≥ -R / 2`
  (`TauCeti.SymplecticForm.eventually_norm_floerLinearizationCoeff_preglue_sub_le`). Away from the
  neck `w_R` is a translate, so the coefficients agree. On the rest of the half-cylinder both maps
  are `C¹`-close to the stationary cylinder over `x`. The coefficients are continuous functions of
  the time `t`, the value and the slice velocity `∂t w`, so they are close too. Periodicity in `t`
  makes the continuity uniform over all times, since the times then range over the compact
  interval `[0, 1]`. The argument runs at the times of any set on which this continuity is
  uniform; for strips, with no periodicity, these are the times `t ∈ [0, 1]` of the strip.
* **Convergence of the coefficients.** Along a map converging to `x` in `C¹` at an end, the
  coefficients converge uniformly to those `J_t(x t)` and `-J_t(x t) dX_{H_t}(x t)` of the
  stationary cylinder over `x` (`TauCeti.SymplecticForm.tendstoUniformly_floerLinearizationCoeff`),
  so the coefficient field on jets converges uniformly to that of the stationary cylinder operator
  (`TauCeti.SymplecticForm.tendstoUniformly_floerJetCoeff_stationaryJetCoeff`). Convergence at the
  times `t ∈ [0, 1]` alone gives the convergence of the coefficient fields there
  (`TauCeti.SymplecticForm.tendstoUniformlyOn_curry_floerJetCoeff`), the form in which the linear
  gluing estimates consume it, for cylinders and strips alike. For maps of period one in `t`,
  exponential bounds on `t ∈ [0, 1]` give this convergence
  (`TauCeti.SymplecticForm.tendstoUniformly_atTop_and_atBot_of_exp_bounds`). Coefficient fields
  followed by a rotation of `J_t` by a unit vector are compared through the unrotated ones
  (`TauCeti.SymplecticForm.norm_sub_le_of_rotation_comp_floerJetCoeff`).
* **The uniform estimate.** These are the closeness hypotheses of the splicing estimate
  `TauCeti.SymplecticForm.setIntegral_sobolev_le_mul_setIntegral_floerLinearization_of_splice`,
  on the half-cylinders `s ≤ T` and `s ≥ -T` for the neck length `T = R / 2`, which grows with
  `R`. Hence if `D_u` and `D_v` satisfy the injectivity estimate `‖ξ‖²_{W^{1,2}} ≤ C ‖D ξ‖²_{L²}`
  on `C²` maps of period one in `t` vanishing outside a strip, then for every large `R` so does
  `D_{w_R}`, with the constant `64 C`, independent of `R`
  (`eventually_setIntegral_sobolev_le_mul_setIntegral_floerLinearization_preglue`).
* **Comparison with the glued operator.** Gluing the positive end of the coefficient field on jets
  of `D_u` to the negative end of that of `D_v` along a neck of length `2 R` gives the glued
  coefficient field `TauCeti.gluedCoeff`, equal to that of `D_u` at `(s + R, t)` for `s < 0` and to
  that of `D_v` at `(s - R, t)` for `s ≥ 0`. For every `ε > 0` and every large `R`, the
  coefficient field of `D_{w_R}` is within `ε` of it at every point of the cylinder
  (`eventually_forall_norm_floerJetCoeff_preglue_sub_le`). For strips broken at a chord, converging
  uniformly in `t ∈ [0, 1]` and with no periodicity, the same holds at every point of the strip
  `ℝ × [0, 1]` (`eventually_forall_mem_norm_floerJetCoeff_preglue_sub_le`), which
  `TauCeti.Geometry.Symplectic.Floer.Gluing.Strip` turns into the linear and nonlinear gluing of
  strips. Hence, when the coefficients of `D_u`
  and `D_v` are essentially bounded, so are those of `D_{w_R}`
  (`eventually_memLp_floerJetCoeff_preglue`), and on the Sobolev completions
  `W^{1,q}(ℝ × S¹, V) → L^q(ℝ × S¹, V)` (`TauCeti.SymplecticForm.floerSobolevOperator q`), for
  every exponent `1 ≤ q`, the operator `D_{w_R}` is within `ε` in operator norm of the operator of
  the glued coefficient field (`eventually_norm_floerSobolevOperator_preglue_sub_le`). In
  particular the operators `D_{w_R}` are bounded uniformly in `R`
  (`eventually_norm_floerSobolevOperator_preglue_le`).
* **The pre-gluing error beyond the neck.** Read in an end chart, the pre-glued map is translated
  by `R`. If its Floer operator is exponentially small in `R` on the end and `v` solves the Floer
  equation, then for every large `R` that operator times `(1 + ‖J_t‖)² ‖dJ_t‖` is uniformly small
  at every `s ≥ R - 1`
  (`eventually_forall_mul_norm_floerOperator_preglue_comp_sub_le`).
* **Domain-dependent data.** The comparison holds more generally along `u` and `v` with
  domain-dependent data `(J', K_s, K_t)` that are the cylindrical data `(J_t, 0, H_t)` near the
  glued ends, with data along `w_R` that are those of `u` translated by `R` on `s < 0` and those of
  `v` translated by `-R` on `s ≥ 0`: where the data are cylindrical the differences of the
  coefficients are those of the cylindrical datum, and elsewhere `w_R` is a translate and they
  vanish (`eventually_forall_norm_floerJetCoeff_preglue_sub_le_of_eventually_eq`,
  `eventually_memLp_floerJetCoeff_preglue_of_eventually_eq`,
  `eventually_norm_floerSobolevOperator_preglue_sub_le_of_eventually_eq`,
  `eventually_norm_floerSobolevOperator_preglue_le_of_eventually_eq`). The statements for the
  datum `K = H_t dt` are the case of constant data. From this comparison,
  `TauCeti.Geometry.Symplectic.Floer.Pregluing.DomainDependent.Basic` deduces right inverses of
  `D_{w_R}` bounded independently of `R`, the additivity of the Fredholm index, and the
  identification of the kernel of `D_{w_R}` with the product of the kernels of `D_u` and `D_v`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on the linearized operator along a pre-glued curve and its uniformly bounded right inverse.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), on gluing Floer trajectories.
-/

public section

open Filter Set Function ContinuousLinearMap

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : ℝ → V → V →L[ℝ] V} {H : ℝ → V → ℝ} {x : ℝ → V}
  {u v : ℝ × ℝ → V}

/-- The zeroth-order coefficient of the linearized Floer operator for the cylindrical datum
`K = H_t dt`, as a function of the time `t`, the value `y` and the slice velocity `η`. -/
private noncomputable def cylCoeff (ω : SymplecticForm V) (J : ℝ → V → V →L[ℝ] V)
    (H : ℝ → V → ℝ) (t : ℝ) (y η : V) : V →L[ℝ] V :=
  (fderiv ℝ (J t) y).flip (η - ω.hamiltonianVectorField (H t) y) -
    (J t y).comp (fderiv ℝ (ω.hamiltonianVectorField (H t)) y)

/-- The zeroth-order coefficient of the linearized operator along `w` at `z`, for the datum
`K = H_t dt`, depends only on the time `z.2`, the value `w z` and the slice velocity `∂t w z`. -/
private theorem floerLinearizationCoeff_eq_cylCoeff (ω : SymplecticForm V)
    (J : ℝ → V → V →L[ℝ] V) (H : ℝ → V → ℝ) (w : ℝ × ℝ → V) (z : ℝ × ℝ) :
    ω.floerLinearizationCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) w z =
      cylCoeff ω J H z.2 (w z) (fderiv ℝ w z stdComplexLineImag) := by
  ext y
  simp [floerLinearizationCoeff_apply, cylCoeff]

/-- **The coefficients near a curve.** For a map `x` continuous on a compact set `T` of times, the
coefficients `J_t(y)` and `C(t, y, η)` of the linearized operator are uniformly close to their
values at the jet `(x t, X_{H_t}(x t))` of `x`, at every jet `(y, η)` close enough to it. -/
private theorem exists_pos_forall_cylCoeff_sub_lt_of_mem (ω : SymplecticForm V)
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) {T : Set ℝ}
    (hT : IsCompact T) (hx : ContinuousOn x T) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ T, ∀ y η, ‖y - x t‖ < δ → ‖η - ω.hamiltonianVectorField (H t) (x t)‖ < δ →
      ‖J t y - J t (x t)‖ < ε ∧
        ‖cylCoeff ω J H t y η -
          cylCoeff ω J H t (x t) (ω.hamiltonianVectorField (H t) (x t))‖ < ε := by
  -- The coefficient fields `X_H`, `dJ` and `J dX_H` are continuous in `(t, y)`.
  have hX := ω.contDiff_hamiltonianVectorField_uncurry (n := 1) hH
  have hdJ := continuous_fderiv_slice_right (f := fun t y ↦ J t y) hJ
  have hJS := hJ.continuous.clm_comp
    (continuous_fderiv_slice_right (f := fun t ↦ ω.hamiltonianVectorField (H t)) hX)
  -- `dJ` is bounded along the orbit, by `M`, and hence by `M' = |M| + 1` near it.
  obtain ⟨M, hM⟩ := (hT.image_of_continuousOn
    ((continuousOn_id' _).prodMk hx)).exists_bound_of_continuousOn hdJ.continuousOn
  set M' := |M| + 1
  have hM'0 : 0 < M' := by positivity
  set ε' := ε / (4 * M')
  obtain ⟨δ₁, hδ₁, h₁⟩ := hT.exists_pos_forall_dist_lt hx (fun _ _ ↦ hJ.continuous.continuousAt) hε
  obtain ⟨δ₂, hδ₂, h₂⟩ := hT.exists_pos_forall_dist_lt hx (fun _ _ ↦ hJS.continuousAt)
    (half_pos hε)
  obtain ⟨δ₃, hδ₃, h₃⟩ := hT.exists_pos_forall_dist_lt hx (fun _ _ ↦ hX.continuous.continuousAt)
    (by positivity : 0 < ε')
  obtain ⟨δ₄, hδ₄, h₄⟩ := hT.exists_pos_forall_dist_lt hx (fun _ _ ↦ hdJ.continuousAt) one_pos
  simp only [dist_eq_norm] at h₁ h₂ h₃ h₄
  refine ⟨min (min δ₁ δ₂) (min (min δ₃ δ₄) ε'), by positivity, fun t ht y η hy hη ↦ ?_⟩
  simp only [lt_min_iff] at hy hη
  obtain ⟨e₂, e₃, e₄, hMt⟩ := And.intro (h₂ t ht y hy.1.2) <| And.intro (h₃ t ht y hy.2.1.1) <|
    And.intro (h₄ t ht y hy.2.1.2) (hM _ (mem_image_of_mem _ ht))
  simp only [uncurry_apply_pair] at e₂ e₃ e₄ hMt
  refine ⟨h₁ t ht y hy.1.1, ?_⟩
  -- The term `dJ(y) (η - X(y))` is at most `M' ‖η - X(y)‖ ≤ ε / 2`, and the term `J(y) dX(y)` is
  -- within `ε / 2` of its value along `x`.
  have hdJy : ‖fderiv ℝ (J t) y‖ ≤ M' := by
    linarith [norm_le_insert' (fderiv ℝ (J t) y) (fderiv ℝ (J t) (x t)), le_abs_self M]
  have hd : ‖η - ω.hamiltonianVectorField (H t) y‖ ≤ 2 * ε' := by
    linarith [norm_sub_le_norm_sub_add_norm_sub η (ω.hamiltonianVectorField (H t) (x t))
      (ω.hamiltonianVectorField (H t) y), norm_sub_rev (ω.hamiltonianVectorField (H t) (x t))
      (ω.hamiltonianVectorField (H t) y)]
  have hF : ‖(fderiv ℝ (J t) y).flip (η - ω.hamiltonianVectorField (H t) y)‖ ≤ ε / 2 := by
    calc _ ≤ ‖(fderiv ℝ (J t) y).flip‖ * ‖η - ω.hamiltonianVectorField (H t) y‖ := le_opNorm _ _
      _ ≤ M' * (2 * ε') := by
          rw [opNorm_flip]
          exact mul_le_mul hdJy hd (norm_nonneg _) hM'0.le
      _ = ε / 2 := by simp only [ε']; field_simp; ring
  have hc : cylCoeff ω J H t y η - cylCoeff ω J H t (x t) (ω.hamiltonianVectorField (H t) (x t)) =
      (fderiv ℝ (J t) y).flip (η - ω.hamiltonianVectorField (H t) y) -
        ((J t y).comp (fderiv ℝ (ω.hamiltonianVectorField (H t)) y) -
          (J t (x t)).comp (fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t))) := by
    simp only [cylCoeff, sub_self, map_zero]
    abel
  rw [hc]
  exact (norm_sub_le _ _).trans_lt (by linarith)

/-- **Closeness of the coefficients near a curve, at two jets.** For a map `x` continuous on a
compact set `T` of times, the coefficients `J_t(y)` and `C(t, y, η)` of the linearized operator are
uniformly close at any two jets `(y, η)`, `(y', η')` close enough to the jet `(x t, X_{H_t}(x t))`
of `x`, at every time `t ∈ T`. -/
private theorem exists_pos_forall_mem_cylCoeff_sub_lt (ω : SymplecticForm V)
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) {T : Set ℝ}
    (hT : IsCompact T) (hx : ContinuousOn x T) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ T, ∀ y y' η η', ‖y - x t‖ < δ → ‖y' - x t‖ < δ →
      ‖η - ω.hamiltonianVectorField (H t) (x t)‖ < δ →
      ‖η' - ω.hamiltonianVectorField (H t) (x t)‖ < δ →
      ‖J t y - J t y'‖ < ε ∧ ‖cylCoeff ω J H t y η - cylCoeff ω J H t y' η'‖ < ε := by
  obtain ⟨δ, hδ, h⟩ := exists_pos_forall_cylCoeff_sub_lt_of_mem ω hJ hH hT hx (half_pos hε)
  refine ⟨δ, hδ, fun t ht y y' η η' hy hy' hη hη' ↦ ?_⟩
  -- Both jets are compared with the jet of `x` at `t`.
  obtain ⟨e₁, e₂⟩ := h t ht y η hy hη
  obtain ⟨e₁', e₂'⟩ := h t ht y' η' hy' hη'
  refine ⟨(norm_sub_le_norm_sub_add_norm_sub _ (J t (x t)) _).trans_lt ?_,
    (norm_sub_le_norm_sub_add_norm_sub _
      (cylCoeff ω J H t (x t) (ω.hamiltonianVectorField (H t) (x t))) _).trans_lt ?_⟩
  · rw [norm_sub_rev (J t (x t))]
    linarith
  · rw [norm_sub_rev (cylCoeff ω J H t (x t) _)]
    linarith

/-- **Closeness of the coefficients near a periodic orbit.** For `J` and `H` of period one in `t`
and a continuous loop `x` of period one, the coefficients `J_t(y)` and `C(t, y, η)` of the
linearized operator are uniformly close at any two jets `(y, η)`, `(y', η')` close enough to the jet
`(x t, X_{H_t}(x t))` of `x`, at every time `t`. -/
private theorem exists_pos_forall_cylCoeff_sub_lt (ω : SymplecticForm V)
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) (hJp : Periodic J 1)
    (hHp : Periodic H 1) (hx : Continuous x) (hxp : Periodic x 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ (univ : Set ℝ), ∀ y y' η η', ‖y - x t‖ < δ → ‖y' - x t‖ < δ →
      ‖η - ω.hamiltonianVectorField (H t) (x t)‖ < δ →
      ‖η' - ω.hamiltonianVectorField (H t) (x t)‖ < δ →
      ‖J t y - J t y'‖ < ε ∧ ‖cylCoeff ω J H t y η - cylCoeff ω J H t y' η'‖ < ε := by
  obtain ⟨δ, hδ, h⟩ := exists_pos_forall_mem_cylCoeff_sub_lt ω hJ hH
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)) hx.continuousOn hε
  refine ⟨δ, hδ, fun t _ y y' η η' hy hy' hη hη' ↦ ?_⟩
  -- Reduce to a time `t' ∈ [0, 1)`, where `J`, `H` and `x` take the same values.
  obtain ⟨t', ht', he⟩ := (show Periodic (fun t ↦ (J t, H t, x t)) 1 from fun t ↦ by
    simp only [hJp t, hHp t, hxp t]).exists_mem_Ico₀ one_pos t
  simp only [Prod.mk.injEq] at he
  obtain ⟨hJt, hHt, hxt⟩ := he
  have hc (y η : V) : cylCoeff ω J H t y η = cylCoeff ω J H t' y η := by
    simp only [cylCoeff, hJt, hHt]
  rw [hJt, hc, hc]
  simp only [hxt, hHt] at hy hy' hη hη'
  exact h t' (Ico_subset_Icc_self ht') y y' η η' hy hy' hη hη'

/-- **The coefficients along a map converging to an orbit.** Let `J` be a `C¹` family and `H` a
`C²` Hamiltonian, both of period one in `t`, and let `x` be a continuous loop of period one. If
`u(s, ·)` converges to `x` in `C¹` along a filter `l`, uniformly in `t`, with slice velocity
tending to `X_{H_t}(x t)`, then the coefficients `J_t(u)` and `C_u` of the linearized operator of
the datum `K = H_t dt` along `u` converge uniformly to those of the stationary cylinder over `x`,
`J_t(x t)` and `-J_t(x t) dX_{H_t}(x t)`. -/
theorem tendstoUniformly_floerLinearizationCoeff (ω : SymplecticForm V)
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) (hJp : Periodic J 1)
    (hHp : Periodic H 1) (hx : Continuous x) (hxp : Periodic x 1) {l : Filter ℝ}
    (hux : TendstoUniformly (fun s t ↦ u (s, t)) x l)
    (hdux : TendstoUniformly (fun s t ↦ fderiv ℝ u (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) l) :
    TendstoUniformly (fun s t ↦ J t (u (s, t))) (fun t ↦ J t (x t)) l ∧
      TendstoUniformly
        (fun s t ↦ ω.floerLinearizationCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u (s, t))
        (fun t ↦ -(J t (x t)).comp (fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t))) l := by
  set X : ℝ → V := fun t ↦ ω.hamiltonianVectorField (H t) (x t)
  have key (ε : ℝ) (hε : 0 < ε) : ∀ᶠ s in l, ∀ t, ‖J t (u (s, t)) - J t (x t)‖ < ε ∧
      ‖ω.floerLinearizationCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u (s, t) -
        -(J t (x t)).comp (fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t))‖ < ε := by
    obtain ⟨δ, hδ, h⟩ := exists_pos_forall_cylCoeff_sub_lt ω hJ hH hJp hHp hx hxp hε
    filter_upwards [Metric.tendstoUniformly_iff.1 hux δ hδ,
      Metric.tendstoUniformly_iff.1 hdux δ hδ] with s hs hds t
    have hst := hs t
    have hdst := hds t
    rw [dist_comm, dist_eq_norm] at hst hdst
    have h₀ (y : V) : ‖y - y‖ < δ := by rwa [sub_self, norm_zero]
    obtain ⟨h₁, h₂⟩ := h t (mem_univ _) _ _ _ _ hst (h₀ (x t))
      ((ContinuousLinearMap.norm_apply_stdComplexLineImag_sub_le _ _).trans_lt hdst) (h₀ (X t))
    -- Along the stationary cylinder the term in the derivative of `J` vanishes.
    have hc : cylCoeff ω J H t (x t) (X t) =
        -(J t (x t)).comp (fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) := by
      simp [cylCoeff, X]
    rw [floerLinearizationCoeff_eq_cylCoeff, ← hc]
    exact ⟨h₁, h₂⟩
  refine ⟨Metric.tendstoUniformly_iff.2 fun ε hε ↦ (key ε hε).mono fun s hs t ↦ ?_,
    Metric.tendstoUniformly_iff.2 fun ε hε ↦ (key ε hε).mono fun s hs t ↦ ?_⟩
  · rw [dist_comm, dist_eq_norm]
    exact (hs t).1
  · rw [dist_comm, dist_eq_norm]
    exact (hs t).2

/-- **The coefficient field along a map converging to an orbit.** For a `C¹` loop `J_t` of
almost complex structures and a `C²` Hamiltonian `H_t`, both of period one, if `u(s, ·)` converges
in `C¹` to an orbit `x` of `X_{H_t}` along `l`, uniformly in `t`, then the coefficient field on jets
of the linearized operator along `u` of the datum `H_t dt` converges uniformly to that of the
stationary cylinder operator `∂s + J_t(x) (∂t - dX_{H_t}(x))`. -/
theorem tendstoUniformly_floerJetCoeff_stationaryJetCoeff (ω : SymplecticForm V)
    {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJqp : Periodic Jq 1) (hH : ContDiff ℝ 2 (uncurry H)) (hHp : Periodic H 1)
    (hx : Continuous x) (hxp : Periodic x 1) {l : Filter ℝ}
    (hux : TendstoUniformly (fun s t ↦ u (s, t)) x l)
    (hdux : TendstoUniformly (fun s t ↦ fderiv ℝ u (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) l) :
    TendstoUniformly
      (fun s t ↦ ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun p ↦ H p.2) u (s, t))
      (fun t ↦ stationaryJetCoeff (fun t ↦ Jq t (x t))
        (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) (0, t)) l := by
  obtain ⟨h₁, h₂⟩ := ω.tendstoUniformly_floerLinearizationCoeff
    (J := fun t y ↦ (Jq t y).toLinearMap.toContinuousLinearMap) hJq hH
    (fun t ↦ funext fun y ↦ by simp only [hJqp t]) hHp hx hxp hux hdux
  refine Metric.tendstoUniformly_iff.2 fun ε hε ↦ ?_
  filter_upwards [Metric.tendstoUniformly_iff.1 h₁ (ε / 2) (half_pos hε),
    Metric.tendstoUniformly_iff.1 h₂ (ε / 2) (half_pos hε)] with s hs₁ hs₂ t
  have e₁ := hs₁ t
  have e₂ := hs₂ t
  rw [dist_comm, dist_eq_norm] at e₁ e₂ ⊢
  rw [floerJetCoeff_def, stationaryJetCoeff_eq_firstOrderJetCoeff]
  exact (norm_firstOrderJetCoeff_sub_le _ _ _ _).trans_lt (by linarith)

/-- The stationary cylinder operator of a continuous loop `x`, for a jointly `C²` Hamiltonian `H_t`
and a continuous family `J_t` of almost complex structures, is bounded on `[0, 1]`. -/
theorem exists_forall_mem_Icc_norm_stationaryJetCoeff_le (ω : SymplecticForm V)
    (hHs : ContDiff ℝ 2 (uncurry H)) {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : Continuous fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hxc : Continuous x) :
    ∃ Bst, ∀ t ∈ Icc (0 : ℝ) 1, ‖stationaryJetCoeff (fun t ↦ Jq t (x t))
      (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) (0, t)‖ ≤ Bst := by
  have hS : Continuous fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t) :=
    (continuous_fderiv_slice_right (f := fun t ↦ ω.hamiltonianVectorField (H t))
      (ω.contDiff_hamiltonianVectorField_uncurry (n := 1) hHs)).comp (continuous_id.prodMk hxc)
  obtain ⟨Bst, hBst⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((continuous_stationaryJetCoeff (hJq.comp (continuous_id.prodMk hxc)) hS).comp
      (continuous_const.prodMk continuous_id) (f := fun t : ℝ ↦ ((0 : ℝ), t))).continuousOn
  exact ⟨Bst, fun t ht ↦ by simpa only [Function.comp_apply, id_eq] using hBst t ht⟩

/-- **The rotated coefficient field along a map converging to an orbit.** Let `c_t` be unit
vectors. If `u(s, ·)` converges in `C¹` to an orbit `x` of `X_{H_t}` along `l`, uniformly in `t`,
then the coefficient field on jets of the datum `H_t dt` along `u`, followed by the rotation
`c_t.1 + c_t.2 J_t(u)` (`TauCeti.AlmostComplexStructure.rotation`), converges uniformly on `[0, 1]`
to the stationary cylinder operator of `x` followed by the rotation of `J_t(x(t))` by `c_t`. -/
theorem tendstoUniformlyOn_rotation_comp_floerJetCoeff (ω : SymplecticForm V)
    (hH : Periodic H 1) (hHs : ContDiff ℝ 2 (uncurry H)) {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJqp : Periodic Jq 1) (hxc : Continuous x) (hxp : Periodic x 1) {c : ℝ → ℝ × ℝ}
    (hc : ∀ t, (c t).1 ^ 2 + (c t).2 ^ 2 = 1) {l : Filter ℝ}
    (hux : TendstoUniformly (fun s t ↦ u (s, t)) x l)
    (hdux : TendstoUniformly (fun s t ↦ fderiv ℝ u (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) l) :
    TendstoUniformlyOn
      (fun s t ↦ ((Jq t (u (s, t))).rotation (c t)).comp
        (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun p ↦ H p.2) u (s, t)))
      (fun t ↦ ((Jq t (x t)).rotation (c t)).comp (stationaryJetCoeff (fun t ↦ Jq t (x t))
        (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) (0, t))) l (Icc 0 1) := by
  have hst := tendstoUniformly_floerJetCoeff_stationaryJetCoeff ω hJq hJqp hHs hH hxc hxp hux hdux
  obtain ⟨Bst, hBst⟩ := exists_forall_mem_Icc_norm_stationaryJetCoeff_le ω hHs hJq.continuous hxc
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
  set η := min 1 (ε / (2 * (|Bst| + 2)))
  have hη : 0 < η := lt_min one_pos (by positivity)
  have hη₁ : η ≤ 1 := min_le_left _ _
  have hηε : (2 * |Bst| + 2) * η < ε := by
    calc (2 * |Bst| + 2) * η ≤ (2 * |Bst| + 2) * (ε / (2 * (|Bst| + 2))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith [abs_nonneg Bst]
  filter_upwards [Metric.tendstoUniformly_iff.1 hst η hη] with s hs t ht
  have hδ := hs t
  rw [dist_comm, dist_eq_norm] at hδ
  rw [dist_comm, dist_eq_norm]
  have hF : ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) u (s, t) =
      firstOrderJetCoeff (Jq t (u (s, t))).toLinearMap.toContinuousLinearMap
        (ω.floerLinearizationCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) (fun p ↦ H p.2) u (s, t)) :=
    ω.floerJetCoeff_def _ _ _ _ _
  have hSt : stationaryJetCoeff (fun t ↦ Jq t (x t))
      (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) (0, t) =
      firstOrderJetCoeff (Jq t (x t)).toLinearMap.toContinuousLinearMap
        (-(Jq t (x t)).toLinearMap.toContinuousLinearMap.comp
          (fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t))) :=
    stationaryJetCoeff_eq_firstOrderJetCoeff _ _ _
  have h := norm_sub_le_of_comp_firstOrderJetCoeff hF hSt
    ((Jq t (u (s, t))).norm_rotation_comp_sub_comp_le (Jq t (x t)) (hc t) _ _)
    (by rw [sub_self, norm_zero]) (by rw [sub_self, norm_zero]) hδ.le hη₁
    ((hBst t ht).trans (le_abs_self Bst))
  linarith

/-- At a point `ζ` where the coefficient field on jets of the datum `Hv(s, t) dt` along a map `v`
is bounded by `B_v`, for any Hamiltonian field `Hv`, the structure `J_t(v(ζ))` is bounded by
`B_v`: it is the leading coefficient. -/
theorem norm_toContinuousLinearMap_le_of_norm_floerJetCoeff_le (ω : SymplecticForm V)
    {Jq : ℝ → V → AlmostComplexStructure V} {Hv : ℝ × ℝ → V → ℝ} {Bv : ℝ} {ζ : ℝ × ℝ}
    (hvB : ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv) :
    ‖(Jq ζ.2 (v ζ)).toLinearMap.toContinuousLinearMap‖ ≤ Bv :=
  (norm_le_norm_firstOrderJetCoeff_left _ _).trans (ω.floerJetCoeff_def _ _ _ v ζ ▸ hvB)

/-- At a point `ζ` where the coefficient field on jets of the datum `Hv(s, t) dt` along a map `v`
is bounded by `B_v`, for any Hamiltonian field `Hv`, its composite with the rotation of
`J_t(v(ζ))` by a unit vector `c` (`TauCeti.AlmostComplexStructure.rotation`) is bounded by
`(1 + B_v) B_v`. -/
theorem norm_rotation_comp_floerJetCoeff_le (ω : SymplecticForm V)
    {Jq : ℝ → V → AlmostComplexStructure V} {Hv : ℝ × ℝ → V → ℝ} {Bv : ℝ} {ζ c : ℝ × ℝ}
    (hc : c.1 ^ 2 + c.2 ^ 2 = 1)
    (hvB : ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv) :
    ‖((Jq ζ.2 (v ζ)).rotation c).comp
      (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) Hv v ζ)‖ ≤ (1 + Bv) * Bv := by
  have hBv : 0 ≤ Bv := (norm_nonneg _).trans hvB
  have hJb := ω.norm_toContinuousLinearMap_le_of_norm_floerJetCoeff_le hvB
  exact (opNorm_comp_le _ _).trans (mul_le_mul (((Jq ζ.2 (v ζ)).norm_rotation_le hc).trans
    (by linarith)) hvB (norm_nonneg _) (by positivity))

/-- **Exponential bounds on `[0, 1]` give uniform convergence.** If maps `U` and `v` of period one
in `t` converge in `C¹` to an orbit `x` of a Hamiltonian `H` of period one, at the exponential rate
`κ > 0` on `t ∈ [0, 1]`, as `s → ∞` and `s → -∞` respectively, then they and their derivatives
converge uniformly in `t ∈ ℝ`. Typically `U` is a map read in an end chart, such as `u ∘ φ'_q`. -/
theorem tendstoUniformly_atTop_and_atBot_of_exp_bounds (ω : SymplecticForm V)
    {H : ℝ → V → ℝ} (hH : Periodic H 1) {x : ℝ → V} (hxp : Periodic x 1) {U v : ℝ × ℝ → V}
    (hUp : ∀ s, Periodic (fun t ↦ U (s, t)) 1) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    {C κ : ℝ} (hκ : 0 < κ)
    (hUx' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖U (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdUx' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ U (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (κ * s)) :
    TendstoUniformly (fun s t ↦ U (s, t)) x atTop ∧
      TendstoUniformly (fun s t ↦ fderiv ℝ U (s, t))
        (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atTop ∧
      TendstoUniformly (fun s t ↦ v (s, t)) x atBot ∧
      TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t))
        (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atBot := by
  have hgp : Periodic (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) 1 :=
    fun t ↦ by simp only [hH t, hxp t]
  have hctop := Real.tendsto_const_mul_exp_neg_mul_atTop C hκ
  have hcbot := Real.tendsto_const_mul_exp_mul_atBot C hκ
  exact ⟨Periodic.tendstoUniformly_of_forall_mem_Icc_norm_sub_le one_pos hUp hxp hctop hUx',
    Periodic.tendstoUniformly_of_forall_mem_Icc_norm_sub_le one_pos
      (fderiv_add_snd_of_periodic_snd hUp) hgp hctop hdUx',
    Periodic.tendstoUniformly_of_forall_mem_Icc_norm_sub_le one_pos hvp hxp hcbot hvx',
    Periodic.tendstoUniformly_of_forall_mem_Icc_norm_sub_le one_pos
      (fderiv_add_snd_of_periodic_snd hvp) hgp hcbot hdvx'⟩

/-- **Comparing rotated coefficient fields of the end datum.** Let `X` be within `e` of the
coefficient field on jets of the datum `H_t dt` with the structures `J_t` along `w` at `ζ`,
followed by the rotation of `J_t` along `w` by a unit vector `τ`
(`TauCeti.AlmostComplexStructure.rotation`), and let `Y` be within `e'` of the same for `w'` at a
point `ζ'` with the same angular coordinate. If the two coefficient fields are within
`η ≤ 1` of each other and the second is bounded by `B`, then `X` and `Y` are within
`e + e' + (2 B + 2) η`. -/
theorem norm_sub_le_of_rotation_comp_floerJetCoeff (ω : SymplecticForm V)
    {Ji : ℝ → V → AlmostComplexStructure V} {H : ℝ → V → ℝ} {w w' : ℝ × ℝ → V} {ζ ζ' : ℝ × ℝ}
    (ht : ζ.2 = ζ'.2) {τ : ℝ × ℝ} (hτ : τ.1 ^ 2 + τ.2 ^ 2 = 1) {X Y : V × V × V →L[ℝ] V}
    {e e' η B : ℝ}
    (hX : ‖X - ((Ji ζ.2 (w ζ)).rotation τ).comp
      (ω.floerJetCoeff (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ H p.2) w ζ)‖ ≤ e)
    (hY : ‖((Ji ζ'.2 (w' ζ')).rotation τ).comp
      (ω.floerJetCoeff (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ H p.2) w' ζ') - Y‖ ≤ e')
    (hδ : ‖ω.floerJetCoeff (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ H p.2) w ζ -
      ω.floerJetCoeff (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ H p.2) w' ζ'‖ ≤ η) (hη : η ≤ 1)
    (hB : ‖ω.floerJetCoeff (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ H p.2) w' ζ'‖ ≤ B) :
    ‖X - Y‖ ≤ e + e' + (2 * B + 2) * η :=
  norm_sub_le_of_comp_firstOrderJetCoeff (ω.floerJetCoeff_def _ _ _ _ _)
    (ω.floerJetCoeff_def _ _ _ _ _) (by
      rw [← ht]
      exact (Ji ζ.2 (w ζ)).norm_rotation_comp_sub_comp_le (Ji ζ.2 (w' ζ')) hτ _ _) hX hY hδ hη hB

/-- **Bounded coefficients along a map converging to an orbit.** If `u(s, ·)` converges in `C¹` to
an orbit `x` of `X_{H_t}` along `l`, uniformly in `t`, then the coefficient field on jets of the
datum `H_t dt` along `u` is eventually bounded along `l`, uniformly in `t ∈ [0, 1]`. -/
theorem exists_eventually_forall_norm_floerJetCoeff_le (ω : SymplecticForm V)
    (hH : Periodic H 1) (hHs : ContDiff ℝ 2 (uncurry H)) {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJqp : Periodic Jq 1) (hxc : Continuous x) (hxp : Periodic x 1) {l : Filter ℝ}
    (hux : TendstoUniformly (fun s t ↦ u (s, t)) x l)
    (hdux : TendstoUniformly (fun s t ↦ fderiv ℝ u (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) l) :
    ∃ B, ∀ᶠ s in l, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ H p.2) u (s, t)‖ ≤ B := by
  obtain ⟨Bst, hBst⟩ := exists_forall_mem_Icc_norm_stationaryJetCoeff_le ω hHs hJq.continuous hxc
  refine ⟨Bst + 1, ?_⟩
  filter_upwards [Metric.tendstoUniformly_iff.1
    (tendstoUniformly_floerJetCoeff_stationaryJetCoeff ω hJq hJqp hHs hH hxc hxp hux hdux) 1
      one_pos] with s hs t ht
  have h := hs t
  rw [dist_comm, dist_eq_norm] at h
  have hb := hBst t ht
  linarith [norm_le_norm_add_norm_sub' (ω.floerJetCoeff
    (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun p ↦ H p.2) u
      (s, t)) (stationaryJetCoeff (fun t ↦ Jq t (x t))
        (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) (0, t))]

omit [FiniteDimensional ℝ V] in
/-- **The jet of the pre-glued map on the neck.** If the map `u` is within `δ` of the loop `x` at
`(s + R, t)`, and `v` at `(s - R, t)`, both in value and in derivative measured against the
derivative `(σ, τ) ↦ τ x'` of the stationary cylinder, then at `z = (s, t)` the value and the slice
velocity of the pre-glued map at `z` are within `2 (B + 1) δ` of `x t` and `x'`, where `B` bounds
the derivative of the cutoff, and so are those of the translates `u(· + R, ·)` and `v(· - R, ·)`. -/
private theorem norm_preglue_sub_lt_and_norm_fderiv_preglue_sub_lt {R δ B : ℝ} {z : ℝ × ℝ}
    {x' : V} (hB : ∀ s, |deriv pregluingCutoff s| ≤ B) (hB0 : 0 ≤ B) (hx : HasDerivAt x x' z.2)
    (hud : DifferentiableAt ℝ u (z.1 + R, z.2)) (hvd : DifferentiableAt ℝ v (z.1 - R, z.2))
    (ha : dist (x z.2) (u (z.1 + R, z.2)) < δ)
    (hb : dist ((snd ℝ ℝ ℝ).smulRight x') (fderiv ℝ u (z.1 + R, z.2)) < δ)
    (hc : dist (x z.2) (v (z.1 - R, z.2)) < δ)
    (hd : dist ((snd ℝ ℝ ℝ).smulRight x') (fderiv ℝ v (z.1 - R, z.2)) < δ) :
    (‖preglue x u v R z - x z.2‖ < 2 * (B + 1) * δ ∧
      ‖fderiv ℝ (preglue x u v R) z stdComplexLineImag - x'‖ < 2 * (B + 1) * δ) ∧
    (‖u (z + (R, 0)) - x z.2‖ < 2 * (B + 1) * δ ∧
      ‖fderiv ℝ (fun p ↦ u (p + (R, 0))) z stdComplexLineImag - x'‖ < 2 * (B + 1) * δ) ∧
    (‖v (z - (R, 0)) - x z.2‖ < 2 * (B + 1) * δ ∧
      ‖fderiv ℝ (fun p ↦ v (p - (R, 0))) z stdComplexLineImag - x'‖ < 2 * (B + 1) * δ) := by
  have hzu : (z.1 + R, z.2) = z + (R, 0) := by ext <;> simp
  have hzv : (z.1 - R, z.2) = z - (R, 0) := by ext <;> simp
  rw [hzu] at hud ha hb
  rw [hzv] at hvd hc hd
  rw [dist_comm, dist_eq_norm] at ha hb hc hd
  have hδ : 0 < δ := (norm_nonneg _).trans_lt ha
  have hδB : δ ≤ 2 * (B + 1) * δ := by nlinarith
  rw [fderiv_comp_add_right, fderiv_comp_sub]
  refine ⟨⟨norm_preglue_sub_le.trans_lt (by nlinarith), ?_⟩,
    ⟨ha.trans_le hδB, (ContinuousLinearMap.norm_apply_stdComplexLineImag_sub_le _ _).trans_lt
      (hb.trans_le hδB)⟩,
    ⟨hc.trans_le hδB, (ContinuousLinearMap.norm_apply_stdComplexLineImag_sub_le _ _).trans_lt
      (hd.trans_le hδB)⟩⟩
  refine (ContinuousLinearMap.norm_apply_stdComplexLineImag_sub_le _ _).trans_lt
    ((norm_fderiv_preglue_sub_le hx hud hvd).trans_lt ?_)
  have h₁ := mul_le_mul (hB z.1) ha.le (norm_nonneg _) hB0
  have h₂ := mul_le_mul (hB (-z.1)) hc.le (norm_nonneg _) hB0
  nlinarith

/-- **The coefficients along the pre-glued map, at a set of times.** Let `T` be a set of times at
which the coefficients `J_t(y)` and `C(t, y, η)` are uniformly close at any two jets close enough
to the jet `(x t, X_{H_t}(x t))` of the orbit `x`. Let `u` be differentiable on a positive end,
converging to `x` in `C¹` as `s → +∞`, and `v` differentiable on a negative end, converging to `x`
in `C¹` as `s → -∞`, both uniformly in `t ∈ T`. Then for every `ε > 0` and every large `R`, at the
points `z` with `z.2 ∈ T`, the coefficients `J_t(w_R)` and `C_{w_R}` of the linearized operator
along the pre-glued map `w_R` are within `ε` of those along the translate `u(· + R, ·)` for
`s ≤ R / 2`, and within `ε` of those along the translate `v(· - R, ·)` for `s ≥ -R / 2`. -/
private theorem eventually_norm_floerLinearizationCoeff_preglue_sub_le_of_forall_mem
    (ω : SymplecticForm V) {T : Set ℝ} {ε : ℝ} (hε : 0 < ε)
    (hjet : ∃ δ > 0, ∀ t ∈ T, ∀ y y' η η', ‖y - x t‖ < δ → ‖y' - x t‖ < δ →
      ‖η - ω.hamiltonianVectorField (H t) (x t)‖ < δ →
      ‖η' - ω.hamiltonianVectorField (H t) (x t)‖ < δ →
      ‖J t y - J t y'‖ < ε ∧ ‖cylCoeff ω J H t y η - cylCoeff ω J H t y' η'‖ < ε)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hud : ∀ᶠ s in atTop, ∀ t ∈ T, DifferentiableAt ℝ u (s, t))
    (hux : TendstoUniformlyOn (fun s t ↦ u (s, t)) x atTop T)
    (hdux : TendstoUniformlyOn (fun s t ↦ fderiv ℝ u (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atTop T)
    (hvd : ∀ᶠ s in atBot, ∀ t ∈ T, DifferentiableAt ℝ v (s, t))
    (hvx : TendstoUniformlyOn (fun s t ↦ v (s, t)) x atBot T)
    (hdvx : TendstoUniformlyOn (fun s t ↦ fderiv ℝ v (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atBot T) :
    ∀ᶠ R in atTop,
      (∀ z : ℝ × ℝ, z.2 ∈ T → z.1 ≤ R / 2 →
        ‖J z.2 (preglue x u v R z) - J z.2 (u (z + (R, 0)))‖ ≤ ε ∧
        ‖ω.floerLinearizationCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
            (preglue x u v R) z -
          ω.floerLinearizationCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
            (fun p ↦ u (p + (R, 0))) z‖ ≤ ε) ∧
      (∀ z : ℝ × ℝ, z.2 ∈ T → -(R / 2) ≤ z.1 →
        ‖J z.2 (preglue x u v R z) - J z.2 (v (z - (R, 0)))‖ ≤ ε ∧
        ‖ω.floerLinearizationCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
            (preglue x u v R) z -
          ω.floerLinearizationCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
            (fun p ↦ v (p - (R, 0))) z‖ ≤ ε) := by
  set X : ℝ → V := fun t ↦ ω.hamiltonianVectorField (H t) (x t)
  obtain ⟨δ, hδ, hjet⟩ := hjet
  obtain ⟨B, hB⟩ := exists_abs_deriv_pregluingCutoff_le
  set B' := max B 0
  have hB' (s : ℝ) : |deriv pregluingCutoff s| ≤ B' := (hB s).trans (le_max_left _ _)
  have hB'0 : 0 ≤ B' := le_max_right _ _
  -- On the far ends, `u` and `v` are `δ'`-close to `x` in `C¹` at the times of `T`.
  set δ' := δ / (2 * (B' + 1))
  have hδ' : 0 < δ' := by positivity
  have hδδ' : 2 * (B' + 1) * δ' = δ := by simp only [δ']; field_simp
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 (hud.and ((Metric.tendstoUniformlyOn_iff.1 hux δ' hδ').and
    (Metric.tendstoUniformlyOn_iff.1 hdux δ' hδ')))
  obtain ⟨s₂, hs₂⟩ := eventually_atBot.1 (hvd.and ((Metric.tendstoUniformlyOn_iff.1 hvx δ' hδ').and
    (Metric.tendstoUniformlyOn_iff.1 hdvx δ' hδ')))
  filter_upwards [eventually_ge_atTop (2 * s₁), eventually_ge_atTop (-(2 * s₂)),
    eventually_ge_atTop 2] with R hR₁ hR₂ hR₃
  -- On the neck `|s| ≤ R / 2`, the jets of `w_R`, `u(· + R, ·)` and `v(· - R, ·)` are `δ`-close to
  -- the jet of `x`.
  have hneck (z : ℝ × ℝ) (hzT : z.2 ∈ T) (hz₁ : -(R / 2) ≤ z.1) (hz₂ : z.1 ≤ R / 2) :
      (‖preglue x u v R z - x z.2‖ < δ ∧
        ‖fderiv ℝ (preglue x u v R) z stdComplexLineImag - X z.2‖ < δ) ∧
      (‖u (z + (R, 0)) - x z.2‖ < δ ∧
        ‖fderiv ℝ (fun p ↦ u (p + (R, 0))) z stdComplexLineImag - X z.2‖ < δ) ∧
      (‖v (z - (R, 0)) - x z.2‖ < δ ∧
        ‖fderiv ℝ (fun p ↦ v (p - (R, 0))) z stdComplexLineImag - X z.2‖ < δ) := by
    obtain ⟨hud', hu', hdu'⟩ := hs₁ (z.1 + R) (by linarith)
    obtain ⟨hvd', hv', hdv'⟩ := hs₂ (z.1 - R) (by linarith)
    rw [← hδδ']
    exact norm_preglue_sub_lt_and_norm_fderiv_preglue_sub_lt hB' hB'0 (hx z.2) (hud' z.2 hzT)
      (hvd' z.2 hzT) (hu' z.2 hzT) (hdu' z.2 hzT) (hv' z.2 hzT) (hdv' z.2 hzT)
  refine ⟨fun z hzT hz ↦ ?_, fun z hzT hz ↦ ?_⟩
  · simp only [floerLinearizationCoeff_eq_cylCoeff]
    by_cases hz₁ : z.1 < -1
    · -- Off the neck, `w_R` is the translate of `u`.
      rw [preglue_of_le_neg_one hz₁.le, fderiv_preglue_of_lt_neg_one hz₁, fderiv_comp_add_right]
      simp [hε.le]
    · obtain ⟨⟨hw, hdw⟩, ⟨hu, hdu⟩, -⟩ := hneck z hzT (by linarith) hz
      exact (hjet z.2 hzT _ _ _ _ hw hu hdw hdu).imp le_of_lt le_of_lt
  · simp only [floerLinearizationCoeff_eq_cylCoeff]
    by_cases hz₁ : 1 < z.1
    · -- Off the neck, `w_R` is the translate of `v`.
      rw [preglue_of_one_le hz₁.le, fderiv_preglue_of_one_lt hz₁, fderiv_comp_sub]
      simp [hε.le]
    · obtain ⟨⟨hw, hdw⟩, -, ⟨hv, hdv⟩⟩ := hneck z hzT hz (by linarith)
      exact (hjet z.2 hzT _ _ _ _ hw hv hdw hdv).imp le_of_lt le_of_lt

/-- **The coefficients along the pre-glued map.** Let `J` be a `C¹` family and `H` a `C²`
Hamiltonian, both of period one in `t`, and let `x` be an orbit of `X_{H_t}` of period one. Let
`u` be differentiable on a positive end, converging to `x` in `C¹` as `s → +∞`, and `v`
differentiable on a negative end, converging to `x` in `C¹` as `s → -∞`, both uniformly in `t`.
Then for every `ε > 0` and every large `R`, the coefficients `J_t(w_R)` and `C_{w_R}` of the
linearized operator along the pre-glued map `w_R`, for the datum `K = H_t dt`, are within `ε`
of those along the translate `u(· + R, ·)` on the half-cylinder `s ≤ R / 2`, and within `ε` of
those along the translate `v(· - R, ·)` on `s ≥ -R / 2`. -/
theorem eventually_norm_floerLinearizationCoeff_preglue_sub_le (ω : SymplecticForm V)
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) (hJp : Periodic J 1)
    (hHp : Periodic H 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) (hud : ∀ᶠ s in atTop, ∀ t, DifferentiableAt ℝ u (s, t))
    (hux : TendstoUniformly (fun s t ↦ u (s, t)) x atTop)
    (hdux : TendstoUniformly (fun s t ↦ fderiv ℝ u (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atTop)
    (hvd : ∀ᶠ s in atBot, ∀ t, DifferentiableAt ℝ v (s, t))
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atBot)
    (hdvx : TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atBot)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in atTop,
      (∀ z : ℝ × ℝ, z.1 ≤ R / 2 →
        ‖J z.2 (preglue x u v R z) - J z.2 (u (z + (R, 0)))‖ ≤ ε ∧
        ‖ω.floerLinearizationCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
            (preglue x u v R) z -
          ω.floerLinearizationCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
            (fun p ↦ u (p + (R, 0))) z‖ ≤ ε) ∧
      (∀ z : ℝ × ℝ, -(R / 2) ≤ z.1 →
        ‖J z.2 (preglue x u v R z) - J z.2 (v (z - (R, 0)))‖ ≤ ε ∧
        ‖ω.floerLinearizationCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
            (preglue x u v R) z -
          ω.floerLinearizationCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
            (fun p ↦ v (p - (R, 0))) z‖ ≤ ε) := by
  -- Periodicity makes the closeness of the coefficients uniform over all times.
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt
  filter_upwards [ω.eventually_norm_floerLinearizationCoeff_preglue_sub_le_of_forall_mem hε
    (exists_pos_forall_cylCoeff_sub_lt ω hJ hH hJp hHp hxc hxp hε) hx
    (hud.mono fun _ h t _ ↦ h t) hux.tendstoUniformlyOn hdux.tendstoUniformlyOn
    (hvd.mono fun _ h t _ ↦ h t) hvx.tendstoUniformlyOn hdvx.tendstoUniformlyOn] with R ⟨h₁, h₂⟩
  exact ⟨fun z ↦ h₁ z (mem_univ _), fun z ↦ h₂ z (mem_univ _)⟩

/-- **The uniform estimate along the pre-glued map.** Under the hypotheses of
`TauCeti.SymplecticForm.eventually_norm_floerLinearizationCoeff_preglue_sub_le`, with `u` and `v`
of class `C¹`, suppose that the linearized operators `D_u` and `D_v` of the datum `K = H_t dt`
satisfy the injectivity estimate `‖ξ‖²_{W^{1,2}} ≤ C ‖D ξ‖²_{L²}` on `C²` maps of period one in `t`
vanishing outside a strip `(a, b) × ℝ`, the norms being over `[a, b] × [0, 1]`. Then for every large
gluing parameter `R`, the linearized operator along the pre-glued map `w_R` satisfies the
injectivity estimate with the constant `64 C`, independent of `R`. -/
theorem eventually_setIntegral_sobolev_le_mul_setIntegral_floerLinearization_preglue
    (ω : SymplecticForm V) (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H))
    (hJp : Periodic J 1) (hHp : Periodic H 1)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hxp : Periodic x 1)
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hux : TendstoUniformly (fun s t ↦ u (s, t)) x atTop)
    (hdux : TendstoUniformly (fun s t ↦ fderiv ℝ u (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atTop)
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atBot)
    (hdvx : TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atBot)
    {C : ℝ} (hC : 0 ≤ C)
    (hestu : ∀ ⦃ξ : ℝ × ℝ → V⦄, ContDiff ℝ 2 ξ → (∀ s t, ξ (s, t + 1) = ξ (s, t)) →
      ∀ ⦃a b : ℝ⦄, a ≤ b → (∀ s t, s ∉ Ioo a b → ξ (s, t) = 0) →
        ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, (‖fderiv ℝ ξ z stdComplexLineReal‖ ^ 2 +
            ‖fderiv ℝ ξ z stdComplexLineImag‖ ^ 2 + ‖ξ z‖ ^ 2) ≤
          C * ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1,
            ‖ω.floerLinearization (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u ξ z‖ ^ 2)
    (hestv : ∀ ⦃ξ : ℝ × ℝ → V⦄, ContDiff ℝ 2 ξ → (∀ s t, ξ (s, t + 1) = ξ (s, t)) →
      ∀ ⦃a b : ℝ⦄, a ≤ b → (∀ s t, s ∉ Ioo a b → ξ (s, t) = 0) →
        ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, (‖fderiv ℝ ξ z stdComplexLineReal‖ ^ 2 +
            ‖fderiv ℝ ξ z stdComplexLineImag‖ ^ 2 + ‖ξ z‖ ^ 2) ≤
          C * ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1,
            ‖ω.floerLinearization (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v ξ z‖ ^ 2) :
    ∀ᶠ R in atTop, ∀ ⦃ξ : ℝ × ℝ → V⦄, ContDiff ℝ 2 ξ → (∀ s t, ξ (s, t + 1) = ξ (s, t)) →
      ∀ ⦃a b : ℝ⦄, a ≤ b → (∀ s t, s ∉ Ioo a b → ξ (s, t) = 0) →
        ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, (‖fderiv ℝ ξ z stdComplexLineReal‖ ^ 2 +
            ‖fderiv ℝ ξ z stdComplexLineImag‖ ^ 2 + ‖ξ z‖ ^ 2) ≤
          64 * C * ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1,
            ‖ω.floerLinearization (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
              (preglue x u v R) ξ z‖ ^ 2 := by
  -- The comparison constant `ε` with `8 C ε² ≤ 1`.
  set ε := 1 / (8 * (C + 1))
  have hε : 0 < ε := by positivity
  have h8 : 8 * C * ε ^ 2 ≤ 1 := by
    simp only [ε]
    rw [div_pow, one_pow, mul_one_div, div_le_one (by positivity)]
    nlinarith
  have hcl := ω.eventually_norm_floerLinearizationCoeff_preglue_sub_le hJ hH hJp hHp hx hxp
    (Eventually.of_forall fun _ _ ↦ hu.differentiable one_ne_zero _) hux hdux
    (Eventually.of_forall fun _ _ ↦ hv.differentiable one_ne_zero _) hvx hdvx hε
  -- Regularity of the data and of the three maps.
  have hx₁ : ContDiff ℝ 1 x :=
    ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField (hH.of_le one_le_two) hx
  have hJ' : ContDiff ℝ 1 (uncurry fun (p : ℝ × ℝ) ↦ J p.2) :=
    hJ.comp (contDiff_fst.snd.prodMk contDiff_snd)
  have hKs : ContDiff ℝ 2 (uncurry fun (_ : ℝ × ℝ) (_ : V) ↦ (0 : ℝ)) := contDiff_const
  have hKt : ContDiff ℝ 2 (uncurry fun (p : ℝ × ℝ) ↦ H p.2) :=
    hH.comp (contDiff_fst.snd.prodMk contDiff_snd)
  filter_upwards [hcl, eventually_ge_atTop (16 * (C + 1))] with R ⟨h₁, h₂⟩ hR
  intro ξ hξ hper a b hab hξ₀
  have hT : 0 < R / 2 := by linarith
  have hCT : 64 * C ≤ (R / 2) ^ 2 := by nlinarith
  -- The injectivity estimates of the two translates.
  have hest₁ := fun ⦃ξ : ℝ × ℝ → V⦄ (hξ : ContDiff ℝ 2 ξ) hper ⦃a b : ℝ⦄ (hab : a ≤ b) hξ₀ ↦
    ω.setIntegral_sobolev_le_mul_setIntegral_floerLinearization_comp_add_right R hestu hξ hper
      hab hξ₀
  have hest₂ := fun ⦃ξ : ℝ × ℝ → V⦄ (hξ : ContDiff ℝ 2 ξ) hper ⦃a b : ℝ⦄ (hab : a ≤ b) hξ₀ ↦
    ω.setIntegral_sobolev_le_mul_setIntegral_floerLinearization_comp_add_right (-R) hestv hξ hper
      hab hξ₀
  have hvR : (fun w : ℝ × ℝ ↦ v (w + (-R, 0))) = fun p ↦ v (p - (R, 0)) :=
    funext fun p ↦ by rw [sub_eq_add_neg, Prod.neg_mk, neg_zero]
  simp only [Prod.snd_add, add_zero] at hest₁ hest₂
  rw [hvR] at hest₂
  exact ω.setIntegral_sobolev_le_mul_setIntegral_floerLinearization_of_splice
    (u₁ := fun p ↦ u (p + (R, 0))) (u₂ := fun p ↦ v (p - (R, 0)))
    (fun _ ↦ hJ'.contDiffAt) (fun _ ↦ hKs.contDiffAt) (fun _ ↦ hKt.contDiffAt)
    (contDiff_preglue hx₁ hu hv) (fun _ ↦ hJ'.contDiffAt) (fun _ ↦ hKs.contDiffAt)
    (fun _ ↦ hKt.contDiffAt) (hu.comp (contDiff_id.add contDiff_const)) (fun _ ↦ hJ'.contDiffAt)
    (fun _ ↦ hKs.contDiffAt) (fun _ ↦ hKt.contDiffAt) (hv.comp (contDiff_id.sub contDiff_const))
    hC hT hCT h8 (fun z hz _ ↦ (h₁ z hz).1) (fun z hz _ ↦ (h₁ z hz).2) (fun z hz _ ↦ (h₂ z hz).1)
    (fun z hz _ ↦ (h₂ z hz).2) hest₁ hest₂ hξ hper hab hξ₀

/-! ### Uniformly bounded right inverses along the pre-glued map -/

section RightInverse

open MeasureTheory CylinderSobolev
open StripSobolev (stripMeasure memLp_uncurry_gluedCoeff aestronglyMeasurable_uncurry_gluedCoeff
  uncurry_gluedCoeff_of_neg uncurry_gluedCoeff_of_nonneg gluedStabilizer)
open scoped ENNReal Topology

variable {Ju Jv : ℝ × ℝ → V → V →L[ℝ] V} {Ksu Ktu Ksv Ktv : ℝ × ℝ → V → ℝ}
  {Jg : ℝ → ℝ × ℝ → V → V →L[ℝ] V} {Ksg Ktg : ℝ → ℝ × ℝ → V → ℝ}

/-- The coefficient field on jets of the linearized operator of the datum `K = H_t dt` along `w`,
through the time, the value and the slice velocity of `w`. -/
private theorem floerJetCoeff_eq_cylCoeff (ω : SymplecticForm V) (J : ℝ → V → V →L[ℝ] V)
    (H : ℝ → V → ℝ) (w : ℝ × ℝ → V) (z : ℝ × ℝ) :
    ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) w z =
      firstOrderJetCoeff (J z.2 (w z))
        (cylCoeff ω J H z.2 (w z) (fderiv ℝ w z stdComplexLineImag)) := by
  simp only [floerJetCoeff_def, floerLinearizationCoeff_eq_cylCoeff]

/-- For the datum `K = H_t dt`, the coefficient field along the translate `w(· + R, ·)` at `(s, t)`
is that along `w` at `(s + R, t)`. -/
private theorem floerJetCoeff_comp_add_eq (ω : SymplecticForm V) (J : ℝ → V → V →L[ℝ] V)
    (H : ℝ → V → ℝ) (w : ℝ × ℝ → V) (R s t : ℝ) :
    ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) (fun p ↦ w (p + (R, 0)))
        (s, t) =
      ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) w (s + R, t) := by
  simpa using ω.floerJetCoeff_comp_add_right (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) w
    (R, 0) (s, t)

/-- **The coefficient field of a translate in `s`.** For structures `J_t` and the datum
`K = H_{(s - a, t)} dt`, the coefficient field on jets along the translate `w(· - a, ·)` at `ζ` is
that of the datum `H_{(s, t)} dt` along `w` at `(ζ.1 - a, ζ.2)`. -/
theorem floerJetCoeff_translate_comp_sub (ω : SymplecticForm V) (J : ℝ → V → V →L[ℝ] V)
    (H : ℝ × ℝ → V → ℝ) (w : ℝ × ℝ → V) (a : ℝ) (ζ : ℝ × ℝ) :
    ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H (p.1 - a, p.2))
        (fun p ↦ w (p - (a, 0))) ζ =
      ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) H w (ζ.1 - a, ζ.2) := by
  have hsh (p : ℝ × ℝ) : p - (a, 0) = p + (-a, 0) := by
    rw [sub_eq_add_neg, Prod.neg_mk, neg_zero]
  have hH (p : ℝ × ℝ) : (p.1 - a, p.2) = p + (-a, 0) := by
    ext <;> simp [sub_eq_add_neg]
  simp only [hsh, hH]
  simpa only [Prod.snd_add, add_zero] using
    ω.floerJetCoeff_comp_add_right (fun p ↦ J p.2) (fun _ _ ↦ 0) H w (-a, 0) ζ

/-- For the datum `K = H_t dt`, the coefficient field along the translate `w(· - R, ·)` at `(s, t)`
is that along `w` at `(s - R, t)`. -/
theorem floerJetCoeff_comp_sub_eq (ω : SymplecticForm V) (J : ℝ → V → V →L[ℝ] V)
    (H : ℝ → V → ℝ) (w : ℝ × ℝ → V) (R s t : ℝ) :
    ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) (fun p ↦ w (p - (R, 0)))
        (s, t) =
      ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) w (s - R, t) :=
  ω.floerJetCoeff_translate_comp_sub J (fun p ↦ H p.2) w R (s, t)

/-- **The coefficients on an end converge to those along the orbit.** If `u` converges in `C¹` to
the stationary cylinder `(s, t) ↦ x t` over the orbit `x` along a filter `l` of `s`, uniformly in
`t ∈ [0, 1]`, then the coefficient field on jets of the linearized operator of the datum
`K = H_t dt` along `u` at `(s, t)` converges along `l`, uniformly in `t ∈ [0, 1]`, to that along the
stationary cylinder at `(0, t)`. Neither periodicity in `t` nor convergence at other times is
needed, so this applies to strips as well as to cylinders. -/
theorem tendstoUniformlyOn_curry_floerJetCoeff (ω : SymplecticForm V)
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) {l : Filter ℝ}
    (hux : TendstoUniformlyOn (fun s t ↦ u (s, t)) x l (Icc 0 1))
    (hdux : TendstoUniformlyOn (fun s t ↦ fderiv ℝ u (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) l (Icc 0 1)) :
    TendstoUniformlyOn
      (Function.curry (ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u))
      (fun t ↦ ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) (fun p ↦ x p.2)
        (0, t)) l (Icc 0 1) := by
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hjet⟩ := exists_pos_forall_cylCoeff_sub_lt_of_mem ω hJ hH isCompact_Icc
    hxc.continuousOn (half_pos hε)
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hux δ hδ,
    Metric.tendstoUniformlyOn_iff.1 hdux δ hδ] with s hu hdu t ht
  have hy : ‖u (s, t) - x t‖ < δ := by
    rw [← dist_eq_norm, dist_comm]
    exact hu t ht
  have hη : ‖fderiv ℝ u (s, t) stdComplexLineImag - ω.hamiltonianVectorField (H t) (x t)‖ < δ :=
    (ContinuousLinearMap.norm_apply_stdComplexLineImag_sub_le _ _).trans_lt (by
      rw [← dist_eq_norm, dist_comm]
      exact hdu t ht)
  obtain ⟨hJt, hC⟩ := hjet t ht (u (s, t)) _ hy hη
  rw [dist_eq_norm, Function.curry_apply, floerJetCoeff_eq_cylCoeff, floerJetCoeff_eq_cylCoeff,
    fderiv_stationary_stdComplexLineImag ω hx, norm_sub_rev]
  dsimp only
  exact (norm_firstOrderJetCoeff_sub_le _ _ _ _).trans_lt (by linarith)

/-- **The coefficients along the pre-glued map are close to the glued ones, at a set of times.**
Under the hypotheses of
`eventually_norm_floerLinearizationCoeff_preglue_sub_le_of_forall_mem`, with the closeness of the
coefficients at the times of `T` for every tolerance, for every `ε > 0` and every large `R`, at
every point `z` with `z.2 ∈ T`, the coefficient field on jets of the
linearized operator along the pre-glued map `w_R` is within `ε` of the glued coefficient field
`TauCeti.gluedCoeff` of the linearized operators along `u` and `v`. -/
private theorem eventually_forall_norm_floerJetCoeff_preglue_sub_le_of_forall_mem
    (ω : SymplecticForm V) {T : Set ℝ}
    (hjet : ∀ ε > 0, ∃ δ > 0, ∀ t ∈ T, ∀ y y' η η', ‖y - x t‖ < δ → ‖y' - x t‖ < δ →
      ‖η - ω.hamiltonianVectorField (H t) (x t)‖ < δ →
      ‖η' - ω.hamiltonianVectorField (H t) (x t)‖ < δ →
      ‖J t y - J t y'‖ < ε ∧ ‖cylCoeff ω J H t y η - cylCoeff ω J H t y' η'‖ < ε)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hud : ∀ᶠ s in atTop, ∀ t ∈ T, DifferentiableAt ℝ u (s, t))
    (hux : TendstoUniformlyOn (fun s t ↦ u (s, t)) x atTop T)
    (hdux : TendstoUniformlyOn (fun s t ↦ fderiv ℝ u (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atTop T)
    (hvd : ∀ᶠ s in atBot, ∀ t ∈ T, DifferentiableAt ℝ v (s, t))
    (hvx : TendstoUniformlyOn (fun s t ↦ v (s, t)) x atBot T)
    (hdvx : TendstoUniformlyOn (fun s t ↦ fderiv ℝ v (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atBot T)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, z.2 ∈ T →
      ‖ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) (preglue x u v R) z -
        Function.uncurry (gluedCoeff
          (Function.curry (ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u))
          (Function.curry (ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v))
          R) z‖ ≤ ε := by
  filter_upwards [ω.eventually_norm_floerLinearizationCoeff_preglue_sub_le_of_forall_mem
    (half_pos hε) (hjet _ (half_pos hε)) hx hud hux hdux hvd hvx hdvx, eventually_ge_atTop 0]
    with R ⟨h₁, h₂⟩ hR ⟨s, t⟩ ht
  rw [Function.uncurry_apply_pair]
  rcases lt_or_ge s 0 with hs | hs
  · -- For `s < 0` the glued coefficient is that along the translate `u(· + R, ·)`.
    obtain ⟨hJt, hC⟩ := h₁ (s, t) ht (by dsimp only; linarith)
    rw [gluedCoeff_of_neg _ _ _ hs, Function.curry_apply, ← floerJetCoeff_comp_add_eq,
      floerJetCoeff_def, floerJetCoeff_def]
    exact (norm_firstOrderJetCoeff_sub_le _ _ _ _).trans (by linarith)
  · -- For `s ≥ 0` the glued coefficient is that along the translate `v(· - R, ·)`.
    obtain ⟨hJt, hC⟩ := h₂ (s, t) ht (by dsimp only; linarith)
    rw [gluedCoeff_of_nonneg _ _ _ hs, Function.curry_apply, ← floerJetCoeff_comp_sub_eq,
      floerJetCoeff_def, floerJetCoeff_def]
    exact (norm_firstOrderJetCoeff_sub_le _ _ _ _).trans (by linarith)

/-- **The coefficients along the pre-glued map are close to the glued ones.** Under the hypotheses
of `TauCeti.SymplecticForm.eventually_norm_floerLinearizationCoeff_preglue_sub_le`, for every
`ε > 0` and every large `R`, at every point of the cylinder, the coefficient field on jets of the
linearized operator along the pre-glued map `w_R`, for the datum `K = H_t dt`, is within `ε` of the
glued coefficient field `TauCeti.gluedCoeff` of the linearized operators along `u` and `v`: that
along `u` at `(s + R, t)` for `s < 0`, and that along `v` at `(s - R, t)` for `s ≥ 0`. -/
theorem eventually_forall_norm_floerJetCoeff_preglue_sub_le (ω : SymplecticForm V)
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) (hJp : Periodic J 1)
    (hHp : Periodic H 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) (hud : ∀ᶠ s in atTop, ∀ t, DifferentiableAt ℝ u (s, t))
    (hux : TendstoUniformly (fun s t ↦ u (s, t)) x atTop)
    (hdux : TendstoUniformly (fun s t ↦ fderiv ℝ u (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atTop)
    (hvd : ∀ᶠ s in atBot, ∀ t, DifferentiableAt ℝ v (s, t))
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atBot)
    (hdvx : TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atBot)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in atTop, ∀ z : ℝ × ℝ,
      ‖ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) (preglue x u v R) z -
        Function.uncurry (gluedCoeff
          (Function.curry (ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u))
          (Function.curry (ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v))
          R) z‖ ≤ ε := by
  -- Periodicity makes the closeness of the coefficients uniform over all times.
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt
  filter_upwards [ω.eventually_forall_norm_floerJetCoeff_preglue_sub_le_of_forall_mem
    (fun _ hε' ↦ exists_pos_forall_cylCoeff_sub_lt ω hJ hH hJp hHp hxc hxp hε') hx
    (hud.mono fun _ h t _ ↦ h t) hux.tendstoUniformlyOn hdux.tendstoUniformlyOn
    (hvd.mono fun _ h t _ ↦ h t) hvx.tendstoUniformlyOn hdvx.tendstoUniformlyOn hε] with R hR z
  exact hR z (mem_univ _)

/-- **The coefficients along the pre-glued strip are close to the glued ones.** Let `J` be a `C¹`
family of endomorphisms, `H` a `C²` Hamiltonian and `x` an orbit of `X_{H_t}`, with no periodicity
in `t`. Let `u` be differentiable on a positive end, converging to `x` in `C¹` as `s → +∞`, and
`v` differentiable on a negative end, converging to `x` in `C¹` as `s → -∞`, both uniformly in
`t ∈ [0, 1]`, as Floer strips converging to a chord `x` do. Then for every `ε > 0` and every large
`R`, at every point of the strip `ℝ × [0, 1]`, the coefficient field on jets of the linearized
operator along the pre-glued map `w_R`, for the datum `K = H_t dt`, is within `ε` of the glued
coefficient field `TauCeti.gluedCoeff` of the linearized operators along `u` and `v`. -/
theorem eventually_forall_mem_norm_floerJetCoeff_preglue_sub_le (ω : SymplecticForm V)
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hud : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ u (s, t))
    (hux : TendstoUniformlyOn (fun s t ↦ u (s, t)) x atTop (Icc 0 1))
    (hdux : TendstoUniformlyOn (fun s t ↦ fderiv ℝ u (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atTop (Icc 0 1))
    (hvd : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ v (s, t))
    (hvx : TendstoUniformlyOn (fun s t ↦ v (s, t)) x atBot (Icc 0 1))
    (hdvx : TendstoUniformlyOn (fun s t ↦ fderiv ℝ v (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atBot (Icc 0 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in atTop, ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ‖ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) (preglue x u v R) z -
        Function.uncurry (gluedCoeff
          (Function.curry (ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u))
          (Function.curry (ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v))
          R) z‖ ≤ ε := by
  -- The times of the strip form the compact interval `[0, 1]`, so the closeness is uniform there.
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt
  filter_upwards [ω.eventually_forall_norm_floerJetCoeff_preglue_sub_le_of_forall_mem
    (fun _ hε' ↦ exists_pos_forall_mem_cylCoeff_sub_lt ω hJ hH isCompact_Icc hxc.continuousOn hε')
    hx hud hux hdux hvd hvx hdvx hε] with R hR z hz
  exact hR z hz.2

/-- **The weighted pre-gluing error beyond the neck.** Let `J_t(y)` be a `C¹` family of
endomorphisms and `x` a continuous loop, let `u` converge to `x` as `s → ∞` and `v` converge to `x`
as `s → -∞`, uniformly in `t`, and let `v` solve the Floer equation of the datum `K = H_t dt`. Let
`W_R(s, t) = w_R(s - R, t)` be the pre-glued map `w_R` translated by `R`, as the pre-glued map
reads in an end chart, and suppose that for every large `R` its Floer operator is at most
`C' e^{-κ R}` on `(T, ∞) × [0, 1]`. Then for every `ε > 0` and every large `R`, at every point
`(s, t)` with `s ≥ R - 1` and `t ∈ [0, 1]`, the Floer operator of `W_R` times
`(1 + ‖J_t‖)² ‖dJ_t‖` at `W_R(s, t)` is at most `ε`: on the neck `W_R` is close to the orbit,
where `J_t` and `dJ_t` are bounded, and beyond the neck it is the translate of `v`, which solves
the Floer equation. -/
theorem eventually_forall_mul_norm_floerOperator_preglue_comp_sub_le (ω : SymplecticForm V)
    (hJ : ContDiff ℝ 1 (uncurry J)) (hxc : Continuous x)
    (hvF : ∀ z, ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
    (hux : TendstoUniformly (fun s t ↦ u (s, t)) x atTop)
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atBot) {C' κ T : ℝ} (hκ : 0 < κ)
    (hC' : ∀ᶠ R in atTop, ∀ z ∈ Ioi T ×ˢ Icc (0 : ℝ) 1,
      ‖ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
          (fun y ↦ preglue x u v R (y - (R, 0))) z‖ ≤ C' * Real.exp (-(κ * R)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in atTop, ∀ s t : ℝ, R - 1 ≤ s → t ∈ Icc (0 : ℝ) 1 →
      (1 + ‖J t (preglue x u v R (s - R, t))‖) ^ 2 *
        ‖fderiv ℝ (J t) (preglue x u v R (s - R, t))‖ *
        ‖ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
          (fun y ↦ preglue x u v R (y - (R, 0))) (s, t)‖ ≤ ε := by
  have hdJc : Continuous fun p : ℝ × V ↦ fderiv ℝ (fun y ↦ J p.1 y) p.2 :=
    continuous_fderiv_slice_right (f := J) hJ
  -- Bounds for `J_t` and its target derivative near the orbit.
  obtain ⟨Bx, hBx⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hxc.continuousOn
  have hKc : IsCompact (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : V) (Bx + 1)) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨BJ, hBJ⟩ := hKc.exists_bound_of_continuousOn hJ.continuous.continuousOn
  obtain ⟨BdJ, hBdJ⟩ := hKc.exists_bound_of_continuousOn
    (f := fun p : ℝ × V ↦ fderiv ℝ (fun y ↦ J p.1 y) p.2) hdJc.continuousOn
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 (Metric.tendstoUniformly_iff.1 hux (1 / 2)
    (by norm_num))
  obtain ⟨s₂, hs₂⟩ := eventually_atBot.1 (Metric.tendstoUniformly_iff.1 hvx (1 / 2)
    (by norm_num))
  have hexp : ∀ᶠ R in atTop, (1 + |BJ|) ^ 2 * |BdJ| * (|C'| * Real.exp (-(κ * R))) < ε := by
    have h : Tendsto (fun R ↦ (1 + |BJ|) ^ 2 * |BdJ| * (|C'| * Real.exp (-(κ * R)))) atTop
        (nhds 0) := by
      simpa using (Real.tendsto_const_mul_exp_neg_mul_atTop |C'| hκ).const_mul
        ((1 + |BJ|) ^ 2 * |BdJ|)
    exact (tendsto_order.1 h).2 _ hε
  filter_upwards [hC', hexp, eventually_ge_atTop (max (T + 2) (max (s₁ + 1) (2 - s₂)))] with
    R hRC hRexp hRbig s t hs ht
  have hR₀ := le_max_left (T + 2) (max (s₁ + 1) (2 - s₂))
  have hR₁ := le_max_left (s₁ + 1) (2 - s₂)
  have hR₂ := le_max_right (s₁ + 1) (2 - s₂)
  have hR₃ := le_max_right (T + 2) (max (s₁ + 1) (2 - s₂))
  rcases le_or_gt s (R + 1) with hsN | hsN
  · -- On the neck `W_R` is close to the orbit, where `J_t` and `dJ_t` are bounded.
    have hclose : ‖preglue x u v R (s - R, t) - x t‖ ≤ 1 := by
      have h := norm_preglue_sub_le (x := x) (u := u) (v := v) (R := R) (z := (s - R, t))
      simp only [Prod.mk_add_mk, sub_add_cancel, add_zero, Prod.mk_sub_mk, sub_zero] at h
      have h₁ := hs₁ s (by linarith) t
      have h₂ := hs₂ (s - R - R) (by linarith) t
      rw [dist_comm, dist_eq_norm] at h₁ h₂
      linarith
    have hmem : (t, preglue x u v R (s - R, t)) ∈
        Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : V) (Bx + 1) := by
      refine ⟨ht, mem_closedBall_zero_iff.2 ?_⟩
      linarith [norm_le_norm_add_norm_sub' (preglue x u v R (s - R, t)) (x t), hBx t ht]
    have hJb : ‖J t (preglue x u v R (s - R, t))‖ ≤ |BJ| :=
      (hBJ _ hmem).trans (le_abs_self BJ)
    have hdJb : ‖fderiv ℝ (J t) (preglue x u v R (s - R, t))‖ ≤ |BdJ| :=
      (hBdJ _ hmem).trans (le_abs_self BdJ)
    refine le_trans ?_ hRexp.le
    gcongr
    exact (hRC (s, t) ⟨mem_Ioi.2 (by linarith), ht⟩).trans (by gcongr; exact le_abs_self C')
  · -- Beyond the neck `W_R` is the translate of `v`, which solves the Floer equation.
    rw [floerOperator_comp_sub ω J H, ω.floerOperator_preglue_of_one_lt J H x u v R
      (by simp only [Prod.fst_sub]; linarith), hvF, norm_zero, mul_zero]
    exact hε.le

/-- The coefficient field on jets of the linearized operator of the datum `K = H_t dt` along a `C¹`
map is continuous. -/
theorem continuous_floerJetCoeff_snd (ω : SymplecticForm V)
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) {w : ℝ × ℝ → V}
    (hw : ContDiff ℝ 1 w) :
    Continuous (ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) w) :=
  ω.continuous_floerJetCoeff
    (fun _ ↦ (hJ.comp (contDiff_fst.snd.prodMk contDiff_snd)).contDiffAt)
    (fun _ ↦ contDiff_const.contDiffAt)
    (fun _ ↦ (hH.comp (contDiff_fst.snd.prodMk contDiff_snd)).contDiffAt) hw

/-- **The rotated coefficient field is essentially bounded.** Let `c` be a continuous field of unit
vectors on the cylinder and `Hv` a `C²` Hamiltonian field on it. Along a `C¹` map `v` along which
the coefficient field `D_v` on jets of the datum `Hv(s, t) dt` is bounded, the rotations of
`J_t(v)` and of `-J_t(v)` by `c` (`TauCeti.AlmostComplexStructure.rotation`), inverse to each
other, and the coefficient field of `D_v` are essentially bounded on the cylinder. -/
theorem memLp_rotation_and_floerJetCoeff (ω : SymplecticForm V) {Hv : ℝ × ℝ → V → ℝ}
    (hHv : ContDiff ℝ 2 (uncurry Hv)) {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hv : ContDiff ℝ 1 v) {c : ℝ × ℝ → ℝ × ℝ} (hcc : Continuous c)
    (hc : ∀ ζ, (c ζ).1 ^ 2 + (c ζ).2 ^ 2 = 1) {Bv : ℝ}
    (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv) :
    MemLp (fun ζ ↦ (Jq ζ.2 (v ζ)).rotation (c ζ)) ∞ stripMeasure ∧
      MemLp (fun ζ ↦ (-Jq ζ.2 (v ζ)).rotation (c ζ)) ∞ stripMeasure ∧
      MemLp (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) Hv v) ∞ stripMeasure := by
  have hJv : Continuous fun ζ : ℝ × ℝ ↦ (Jq ζ.2 (v ζ)).toLinearMap.toContinuousLinearMap :=
    hJq.continuous.comp (continuous_snd.prodMk hv.continuous)
  have hJb ζ := ω.norm_toContinuousLinearMap_le_of_norm_floerJetCoeff_le (hvB ζ)
  have hR {K : ℝ × ℝ → AlmostComplexStructure V}
      (hK : Continuous fun ζ ↦ (K ζ).toLinearMap.toContinuousLinearMap)
      (hKb : ∀ ζ, ‖(K ζ).toLinearMap.toContinuousLinearMap‖ ≤ Bv) :
      MemLp (fun ζ ↦ (K ζ).rotation (c ζ)) ∞ stripMeasure := by
    refine memLp_top_of_bound ?_ (1 + Bv)
      (.of_forall fun ζ ↦ ((K ζ).norm_rotation_le (hc ζ)).trans (by linarith [hKb ζ]))
    exact (AlmostComplexStructure.continuous_rotation hK hcc).aestronglyMeasurable
  have hFc : Continuous (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v) :=
    ω.continuous_floerJetCoeff
      (fun _ ↦ (hJq.comp (contDiff_fst.snd.prodMk contDiff_snd)).contDiffAt)
      (fun _ ↦ contDiffAt_const) (fun _ ↦ hHv.contDiffAt) hv
  refine ⟨hR hJv hJb, hR ?_ ?_, memLp_top_of_bound hFc.aestronglyMeasurable Bv
    (.of_forall hvB)⟩ <;>
    simp only [AlmostComplexStructure.neg_toLinearMap, map_neg, norm_neg]
  exacts [hJv.neg, hJb]

/-- **The rotated cylinder operator has the kernel of `D_v`.** Under the hypotheses of
`TauCeti.SymplecticForm.memLp_rotation_and_floerJetCoeff`, the operator on `W^{1,2}` of the
coefficient field of `D_v` followed by the rotation of `J_t(v)` by the unit vectors `c`, which is
invertible, has the kernel of `D_v`. -/
theorem ker_jetOperator_rotation_comp_floerJetCoeff (ω : SymplecticForm V) {Hv : ℝ × ℝ → V → ℝ}
    (hHv : ContDiff ℝ 2 (uncurry Hv)) {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hv : ContDiff ℝ 1 v) {c : ℝ × ℝ → ℝ × ℝ} (hcc : Continuous c)
    (hc : ∀ ζ, (c ζ).1 ^ 2 + (c ζ).2 ^ 2 = 1) {Bv : ℝ}
    (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv) :
    ((jetOperator 2 stripMeasure fun ζ ↦ ((Jq ζ.2 (v ζ)).rotation (c ζ)).comp
        (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ)).comp (H1 V).subtypeL).ker =
      (ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) Hv v).ker := by
  obtain ⟨hRot, -, hFv⟩ := ω.memLp_rotation_and_floerJetCoeff hHv hJq hv hcc hc hvB
  rw [floerSobolevOperator_def]
  exact ker_jetOperator_comp_comp hRot hFv (.of_forall fun ζ ↦ Function.LeftInverse.injective
    (DFunLike.congr_fun ((Jq ζ.2 (v ζ)).rotation_neg_comp_rotation (hc ζ)))) _

/-- If `D_v` has a finite-dimensional kernel, so has the rotated cylinder operator by `c`. -/
theorem finiteDimensional_ker_jetOperator_rotation_comp_floerJetCoeff (ω : SymplecticForm V)
    {Hv : ℝ × ℝ → V → ℝ} (hHv : ContDiff ℝ 2 (uncurry Hv)) {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hv : ContDiff ℝ 1 v) {c : ℝ × ℝ → ℝ × ℝ} (hcc : Continuous c)
    (hc : ∀ ζ, (c ζ).1 ^ 2 + (c ζ).2 ^ 2 = 1) {Bv : ℝ}
    (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv) [FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v).ker] :
    FiniteDimensional ℝ ((jetOperator 2 stripMeasure fun ζ ↦ ((Jq ζ.2 (v ζ)).rotation (c ζ)).comp
        (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ)).comp (H1 V).subtypeL).ker :=
  (ω.ker_jetOperator_rotation_comp_floerJetCoeff hHv hJq hv hcc hc hvB).symm ▸ inferInstance

/-! ### Domain-dependent data that are cylindrical near the glued ends -/

/-- Translation by `(R, 0)` moves only the first coordinate. -/
private theorem add_mk_zero_eq (z : ℝ × ℝ) (R : ℝ) : z + (R, 0) = (z.1 + R, z.2) := by
  ext <;> simp

/-- Translation by `-(R, 0)` moves only the first coordinate. -/
private theorem sub_mk_zero_eq (z : ℝ × ℝ) (R : ℝ) : z - (R, 0) = (z.1 - R, z.2) := by
  ext <;> simp

/-- Translation by `(-R, 0)` is translation by `-(R, 0)`. -/
private theorem add_neg_mk_zero_eq (z : ℝ × ℝ) (R : ℝ) : z + (-R, 0) = z - (R, 0) := by
  rw [sub_eq_add_neg, Prod.neg_mk, neg_zero]

omit [FiniteDimensional ℝ V] in
/-- **The cylindrical data are their own translates.** For every `R`, the cylindrical data
`(J_t, 0, H_t)` are their translates by `R` on `s < 0` and by `-R` on `s ≥ 0`, as the
domain-dependent gluing theorems require of the data along the pre-glued map. -/
theorem eventually_cylindricalData_translate (J : ℝ → V → V →L[ℝ] V) (H : ℝ → V → ℝ) :
    (∀ᶠ R in atTop, ∀ z : ℝ × ℝ, z.1 < 0 →
      J z.2 = J (z + (R, 0)).2 ∧ (0 : V → ℝ) = 0 ∧ H z.2 = H (z + (R, 0)).2) ∧
    ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, 0 ≤ z.1 →
      J z.2 = J (z - (R, 0)).2 ∧ (0 : V → ℝ) = 0 ∧ H z.2 = H (z - (R, 0)).2 :=
  ⟨.of_forall fun _ _ _ ↦ by simp, .of_forall fun _ _ _ ↦ by simp⟩

/-- If `w` agrees near `z` with the translate `w'(· + a)`, then its coefficient field at `z`, for
data agreeing at `z` with the data of `w'` translated by `a`, is that along `w'` at `z + a`. -/
private theorem floerJetCoeff_eq_of_eventuallyEq_comp_add {J' : ℝ × ℝ → V → V →L[ℝ] V}
    {Ks Kt : ℝ × ℝ → V → ℝ} {w w' : ℝ × ℝ → V} {a z : ℝ × ℝ}
    (hw : w =ᶠ[𝓝 z] fun p ↦ w' (p + a))
    (h : J' z = Ju (z + a) ∧ Ks z = Ksu (z + a) ∧ Kt z = Ktu (z + a)) :
    ω.floerJetCoeff J' Ks Kt w z = ω.floerJetCoeff Ju Ksu Ktu w' (z + a) := by
  have hw' : ω.floerJetCoeff J' Ks Kt w z = ω.floerJetCoeff J' Ks Kt (fun p ↦ w' (p + a)) z := by
    rw [floerJetCoeff_def, floerJetCoeff_def, hw.eq_of_nhds,
      ω.floerLinearizationCoeff_congr_of_eventuallyEq J' Ks Kt hw]
  rw [hw', ← ω.floerJetCoeff_comp_add_right]
  exact ω.floerJetCoeff_congr_data _ h.1 h.2.1 h.2.2

/-- For `s < -1`, where the pre-glued map is the translate of `u`, its coefficient field for data
agreeing at `z` with the data of `u` translated by `R` is that along `u` at `z + (R, 0)`. -/
private theorem floerJetCoeff_preglue_of_lt_neg_one {J' : ℝ × ℝ → V → V →L[ℝ] V}
    {Ks Kt : ℝ × ℝ → V → ℝ} {R : ℝ} {z : ℝ × ℝ} (hz : z.1 < -1)
    (h : J' z = Ju (z + (R, 0)) ∧ Ks z = Ksu (z + (R, 0)) ∧ Kt z = Ktu (z + (R, 0))) :
    ω.floerJetCoeff J' Ks Kt (preglue x u v R) z = ω.floerJetCoeff Ju Ksu Ktu u (z + (R, 0)) :=
  floerJetCoeff_eq_of_eventuallyEq_comp_add (preglue_eventuallyEq_of_lt_neg_one hz) h

/-- For `s > 1`, where the pre-glued map is the translate of `v`, its coefficient field for data
agreeing at `z` with the data of `v` translated by `-R` is that along `v` at `z - (R, 0)`. -/
private theorem floerJetCoeff_preglue_of_one_lt {J' : ℝ × ℝ → V → V →L[ℝ] V}
    {Ks Kt : ℝ × ℝ → V → ℝ} {R : ℝ} {z : ℝ × ℝ} (hz : 1 < z.1)
    (h : J' z = Jv (z - (R, 0)) ∧ Ks z = Ksv (z - (R, 0)) ∧ Kt z = Ktv (z - (R, 0))) :
    ω.floerJetCoeff J' Ks Kt (preglue x u v R) z = ω.floerJetCoeff Jv Ksv Ktv v (z - (R, 0)) := by
  have hw := preglue_eventuallyEq_of_one_lt (x := x) (u := u) (v := v) (R := R) hz
  simp only [← add_neg_mk_zero_eq] at hw h ⊢
  exact floerJetCoeff_eq_of_eventuallyEq_comp_add hw h

/-- **The coefficients along the pre-glued map differ from the glued ones as in the cylindrical
case.** Suppose that the data of `u` are the cylindrical data `(J_t, 0, H_t)` for large `s`, those
of `v` for large `-s`, and that for every large `R` the data `(J_R, K_s^R, K_t^R)` are those of `u`
translated by `R` on `s < 0` and those of `v` translated by `-R` on `s ≥ 0`. Then for every large
`R`, at every point, the coefficient field along the pre-glued map `w_R` for the data
`(J_R, K_s^R, K_t^R)` minus the glued coefficient field of the operators along `u` and `v` is the
same difference for the cylindrical datum `K = H_t dt`. -/
private theorem eventually_floerJetCoeff_preglue_sub_eq
    (hdu : ∀ᶠ s in atTop, ∀ t, Ju (s, t) = J t ∧ Ksu (s, t) = 0 ∧ Ktu (s, t) = H t)
    (hdv : ∀ᶠ s in atBot, ∀ t, Jv (s, t) = J t ∧ Ksv (s, t) = 0 ∧ Ktv (s, t) = H t)
    (hgu : ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, z.1 < 0 →
      Jg R z = Ju (z + (R, 0)) ∧ Ksg R z = Ksu (z + (R, 0)) ∧ Ktg R z = Ktu (z + (R, 0)))
    (hgv : ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, 0 ≤ z.1 →
      Jg R z = Jv (z - (R, 0)) ∧ Ksg R z = Ksv (z - (R, 0)) ∧ Ktg R z = Ktv (z - (R, 0))) :
    ∀ᶠ R in atTop, ∀ z : ℝ × ℝ,
      ω.floerJetCoeff (Jg R) (Ksg R) (Ktg R) (preglue x u v R) z -
          uncurry (gluedCoeff (curry (ω.floerJetCoeff Ju Ksu Ktu u))
            (curry (ω.floerJetCoeff Jv Ksv Ktv v)) R) z =
        ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) (preglue x u v R) z -
          uncurry (gluedCoeff
            (curry (ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u))
            (curry (ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v)) R) z := by
  obtain ⟨Su, hSu⟩ := eventually_atTop.1 hdu
  obtain ⟨Sv, hSv⟩ := eventually_atBot.1 hdv
  filter_upwards [hgu, hgv, eventually_ge_atTop (Su + 1), eventually_ge_atTop (1 - Sv)]
    with R hRu hRv hR₁ hR₂ z
  rcases lt_or_ge z.1 0 with hs | hs
  · rw [uncurry_gluedCoeff_of_neg _ _ _ hs, uncurry_gluedCoeff_of_neg _ _ _ hs]
    by_cases hsu : Su ≤ z.1 + R
    · -- Near the neck the data of `u` at `z + (R, 0)`, and so those at `z`, are cylindrical.
      have hc := hSu _ hsu z.2
      obtain ⟨h₁, h₂, h₃⟩ := hRu z hs
      rw [add_mk_zero_eq] at h₁ h₂ h₃ ⊢
      congr 1
      · exact ω.floerJetCoeff_congr_data _ (h₁.trans hc.1) (h₂.trans hc.2.1) (h₃.trans hc.2.2)
      · exact ω.floerJetCoeff_congr_data u hc.1 hc.2.1 hc.2.2
    · -- Far from the neck `w_R` is the translate of `u`, and both differences vanish.
      have hz : z.1 < -1 := by linarith
      rw [floerJetCoeff_preglue_of_lt_neg_one hz (hRu z hs),
        floerJetCoeff_preglue_of_lt_neg_one (J' := fun p ↦ J p.2) (Ks := fun _ _ ↦ 0)
          (Kt := fun p ↦ H p.2) (Ju := fun p ↦ J p.2) (Ksu := fun _ _ ↦ 0)
          (Ktu := fun p ↦ H p.2) hz ⟨by simp, rfl, by simp⟩, sub_self, sub_self]
  · rw [uncurry_gluedCoeff_of_nonneg _ _ _ hs, uncurry_gluedCoeff_of_nonneg _ _ _ hs,
      add_neg_mk_zero_eq]
    by_cases hsv : z.1 - R ≤ Sv
    · -- Near the neck the data of `v` at `z - (R, 0)`, and so those at `z`, are cylindrical.
      have hc := hSv _ hsv z.2
      obtain ⟨h₁, h₂, h₃⟩ := hRv z hs
      rw [sub_mk_zero_eq] at h₁ h₂ h₃ ⊢
      congr 1
      · exact ω.floerJetCoeff_congr_data _ (h₁.trans hc.1) (h₂.trans hc.2.1) (h₃.trans hc.2.2)
      · exact ω.floerJetCoeff_congr_data v hc.1 hc.2.1 hc.2.2
    · -- Far from the neck `w_R` is the translate of `v`, and both differences vanish.
      have hz : 1 < z.1 := by linarith
      rw [floerJetCoeff_preglue_of_one_lt hz (hRv z hs),
        floerJetCoeff_preglue_of_one_lt (J' := fun p ↦ J p.2) (Ks := fun _ _ ↦ 0)
          (Kt := fun p ↦ H p.2) (Jv := fun p ↦ J p.2) (Ksv := fun _ _ ↦ 0)
          (Ktv := fun p ↦ H p.2) hz ⟨by simp, rfl, by simp⟩, sub_self, sub_self]

/-- **The coefficients along the pre-glued map are close to the glued ones.** Let `J` be a `C¹`
family of endomorphisms and `H` a `C²` Hamiltonian, both of period one in `t`, and let `x` be an
orbit of `X_{H_t}` of period one. Let `u` and `v` be `C¹` maps converging to `x` in `C¹`, uniformly
in `t`, as `s → +∞` and as `s → -∞` respectively. Let the data `(J_u, K_s^u, K_t^u)` of `u` be the
cylindrical data `(J_t, 0, H_t)` for large `s`, those `(J_v, K_s^v, K_t^v)` of `v` for large `-s`,
and for every large `R` let the data `(J_R, K_s^R, K_t^R)` be those of `u` translated by `R` on
`s < 0` and those of `v` translated by `-R` on `s ≥ 0`. Then for every `ε > 0` and every large `R`,
at every point of the cylinder, the coefficient field on jets of the linearized operator along the
pre-glued map `w_R` for the data `(J_R, K_s^R, K_t^R)` is within `ε` of the glued coefficient field
`TauCeti.gluedCoeff` of the linearized operators along `u` and `v` for their data. -/
theorem eventually_forall_norm_floerJetCoeff_preglue_sub_le_of_eventually_eq
    (ω : SymplecticForm V)
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) (hJp : Periodic J 1)
    (hHp : Periodic H 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hux : TendstoUniformly (fun s t ↦ u (s, t)) x atTop)
    (hdux : TendstoUniformly (fun s t ↦ fderiv ℝ u (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atTop)
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atBot)
    (hdvx : TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atBot)
    (hdu : ∀ᶠ s in atTop, ∀ t, Ju (s, t) = J t ∧ Ksu (s, t) = 0 ∧ Ktu (s, t) = H t)
    (hdv : ∀ᶠ s in atBot, ∀ t, Jv (s, t) = J t ∧ Ksv (s, t) = 0 ∧ Ktv (s, t) = H t)
    (hgu : ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, z.1 < 0 →
      Jg R z = Ju (z + (R, 0)) ∧ Ksg R z = Ksu (z + (R, 0)) ∧ Ktg R z = Ktu (z + (R, 0)))
    (hgv : ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, 0 ≤ z.1 →
      Jg R z = Jv (z - (R, 0)) ∧ Ksg R z = Ksv (z - (R, 0)) ∧ Ktg R z = Ktv (z - (R, 0)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in atTop, ∀ z : ℝ × ℝ,
      ‖ω.floerJetCoeff (Jg R) (Ksg R) (Ktg R) (preglue x u v R) z -
        uncurry (gluedCoeff (curry (ω.floerJetCoeff Ju Ksu Ktu u))
          (curry (ω.floerJetCoeff Jv Ksv Ktv v)) R) z‖ ≤ ε := by
  filter_upwards [eventually_floerJetCoeff_preglue_sub_eq (ω := ω) (x := x) hdu hdv hgu hgv,
    ω.eventually_forall_norm_floerJetCoeff_preglue_sub_le hJ hH hJp hHp hx hxp
      (Eventually.of_forall fun _ _ ↦ hu.differentiable one_ne_zero _) hux hdux
      (Eventually.of_forall fun _ _ ↦ hv.differentiable one_ne_zero _) hvx hdvx hε] with R hid hR z
  rw [hid z]
  exact hR z

/-- **The coefficients along the pre-glued map are bounded.** Under the hypotheses of
`TauCeti.SymplecticForm.eventually_forall_norm_floerJetCoeff_preglue_sub_le_of_eventually_eq`, if
the coefficients of the linearized operators along `u` and `v` for their data are essentially
bounded, then for every large `R` so are those along the pre-glued map `w_R` for the data
`(J_R, K_s^R, K_t^R)`. -/
theorem eventually_memLp_floerJetCoeff_preglue_of_eventually_eq (ω : SymplecticForm V)
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) (hJp : Periodic J 1)
    (hHp : Periodic H 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hux : TendstoUniformly (fun s t ↦ u (s, t)) x atTop)
    (hdux : TendstoUniformly (fun s t ↦ fderiv ℝ u (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atTop)
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atBot)
    (hdvx : TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atBot)
    (hdu : ∀ᶠ s in atTop, ∀ t, Ju (s, t) = J t ∧ Ksu (s, t) = 0 ∧ Ktu (s, t) = H t)
    (hdv : ∀ᶠ s in atBot, ∀ t, Jv (s, t) = J t ∧ Ksv (s, t) = 0 ∧ Ktv (s, t) = H t)
    (hgu : ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, z.1 < 0 →
      Jg R z = Ju (z + (R, 0)) ∧ Ksg R z = Ksu (z + (R, 0)) ∧ Ktg R z = Ktu (z + (R, 0)))
    (hgv : ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, 0 ≤ z.1 →
      Jg R z = Jv (z - (R, 0)) ∧ Ksg R z = Ksv (z - (R, 0)) ∧ Ktg R z = Ktv (z - (R, 0)))
    (hMu : MemLp (ω.floerJetCoeff Ju Ksu Ktu u) ∞ stripMeasure)
    (hMv : MemLp (ω.floerJetCoeff Jv Ksv Ktv v) ∞ stripMeasure) :
    ∀ᶠ R in atTop, MemLp (ω.floerJetCoeff (Jg R) (Ksg R) (Ktg R) (preglue x u v R)) ∞
      stripMeasure := by
  have hx₁ : ContDiff ℝ 1 x :=
    ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField (hH.of_le one_le_two) hx
  filter_upwards [eventually_floerJetCoeff_preglue_sub_eq (ω := ω) (x := x) hdu hdv hgu hgv,
    ω.eventually_forall_norm_floerJetCoeff_preglue_sub_le hJ hH hJp hHp hx hxp
      (Eventually.of_forall fun _ _ ↦ hu.differentiable one_ne_zero _) hux hdux
      (Eventually.of_forall fun _ _ ↦ hv.differentiable one_ne_zero _) hvx hdvx one_pos]
    with R hid hR
  -- The coefficient field is the glued one plus the difference of the cylindrical datum, which is
  -- continuous minus a glued field of continuous fields, and bounded by `1`.
  have hsplit : ω.floerJetCoeff (Jg R) (Ksg R) (Ktg R) (preglue x u v R) =
      uncurry (gluedCoeff (curry (ω.floerJetCoeff Ju Ksu Ktu u))
          (curry (ω.floerJetCoeff Jv Ksv Ktv v)) R) +
        (ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) (preglue x u v R) -
          uncurry (gluedCoeff
            (curry (ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u))
            (curry (ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v)) R)) :=
    funext fun z ↦ by rw [Pi.add_apply, Pi.sub_apply, ← hid z, add_sub_cancel]
  rw [hsplit]
  refine (memLp_uncurry_gluedCoeff hMu hMv R).1.add (memLp_top_of_bound ?_ 1
    (Eventually.of_forall hR))
  exact (continuous_floerJetCoeff_snd ω hJ hH
    (contDiff_preglue hx₁ hu hv)).aestronglyMeasurable.sub
    (aestronglyMeasurable_uncurry_gluedCoeff
      (continuous_floerJetCoeff_snd ω hJ hH hu).aestronglyMeasurable
      (continuous_floerJetCoeff_snd ω hJ hH hv).aestronglyMeasurable R)

/-- **The coefficients along the pre-glued map are bounded.** Let `J` be a `C¹` family and `H` a
`C²` Hamiltonian, both of period one in `t`, and let `x` be an orbit of `X_{H_t}` of period one.
Let `u` and `v` be `C¹` maps converging to `x` in `C¹`, uniformly in `t`, as `s → +∞` and as
`s → -∞` respectively, along which the coefficients of the linearized operators of the datum
`K = H_t dt` are essentially bounded. Then for every large `R` the coefficients of the linearized
operator along the pre-glued map `w_R` are essentially bounded. -/
theorem eventually_memLp_floerJetCoeff_preglue (ω : SymplecticForm V)
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) (hJp : Periodic J 1)
    (hHp : Periodic H 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hux : TendstoUniformly (fun s t ↦ u (s, t)) x atTop)
    (hdux : TendstoUniformly (fun s t ↦ fderiv ℝ u (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atTop)
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atBot)
    (hdvx : TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atBot)
    (hMu : MemLp (ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u) ∞
      stripMeasure)
    (hMv : MemLp (ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v) ∞
      stripMeasure) :
    ∀ᶠ R in atTop, MemLp
      (ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) (preglue x u v R)) ∞
        stripMeasure :=
  ω.eventually_memLp_floerJetCoeff_preglue_of_eventually_eq (Jg := fun _ p ↦ J p.2)
    (Ksg := fun _ _ _ ↦ 0) (Ktg := fun _ p ↦ H p.2) hJ hH hJp hHp hx hxp hu hv hux hdux hvx hdvx
    (.of_forall fun _ _ ↦ ⟨rfl, rfl, rfl⟩) (.of_forall fun _ _ ↦ ⟨rfl, rfl, rfl⟩)
    (eventually_cylindricalData_translate J H).1 (eventually_cylindricalData_translate J H).2
    hMu hMv

section Exponent

variable {q : ℝ≥0∞} [Fact (1 ≤ q)]

/-- **The linearized operator along the pre-glued map is close to the glued operator.** Under the
hypotheses of `TauCeti.SymplecticForm.eventually_memLp_floerJetCoeff_preglue_of_eventually_eq`,
for every `ε > 0` and every large `R`, the realization `W^{1,q}(ℝ × S¹, V) → L^q(ℝ × S¹, V)` of the
linearized operator along the pre-glued map `w_R` for the data `(J_R, K_s^R, K_t^R)`, for any
exponent `1 ≤ q`, is within `ε` in operator norm of the realization of the first-order operator of
the glued coefficient field of the linearized operators along `u` and `v` for their data. -/
theorem eventually_norm_floerSobolevOperator_preglue_sub_le_of_eventually_eq
    (ω : SymplecticForm V)
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) (hJp : Periodic J 1)
    (hHp : Periodic H 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hux : TendstoUniformly (fun s t ↦ u (s, t)) x atTop)
    (hdux : TendstoUniformly (fun s t ↦ fderiv ℝ u (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atTop)
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atBot)
    (hdvx : TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atBot)
    (hdu : ∀ᶠ s in atTop, ∀ t, Ju (s, t) = J t ∧ Ksu (s, t) = 0 ∧ Ktu (s, t) = H t)
    (hdv : ∀ᶠ s in atBot, ∀ t, Jv (s, t) = J t ∧ Ksv (s, t) = 0 ∧ Ktv (s, t) = H t)
    (hgu : ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, z.1 < 0 →
      Jg R z = Ju (z + (R, 0)) ∧ Ksg R z = Ksu (z + (R, 0)) ∧ Ktg R z = Ktu (z + (R, 0)))
    (hgv : ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, 0 ≤ z.1 →
      Jg R z = Jv (z - (R, 0)) ∧ Ksg R z = Ksv (z - (R, 0)) ∧ Ktg R z = Ktv (z - (R, 0)))
    (hMu : MemLp (ω.floerJetCoeff Ju Ksu Ktu u) ∞ stripMeasure)
    (hMv : MemLp (ω.floerJetCoeff Jv Ksv Ktv v) ∞ stripMeasure)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in atTop,
      ‖ω.floerSobolevOperator q (Jg R) (Ksg R) (Ktg R) (preglue x u v R) -
        (jetOperator q stripMeasure (uncurry (gluedCoeff
          (curry (ω.floerJetCoeff Ju Ksu Ktu u)) (curry (ω.floerJetCoeff Jv Ksv Ktv v))
          R))).comp (W1p V q).subtypeL‖ ≤ ε := by
  filter_upwards [ω.eventually_memLp_floerJetCoeff_preglue_of_eventually_eq
    hJ hH hJp hHp hx hxp hu hv hux hdux hvx hdvx hdu hdv hgu hgv hMu hMv,
    ω.eventually_forall_norm_floerJetCoeff_preglue_sub_le_of_eventually_eq
      hJ hH hJp hHp hx hxp hu hv hux hdux hvx hdvx hdu hdv hgu hgv hε]
    with R hM hR
  have hG := (memLp_uncurry_gluedCoeff hMu hMv R).1
  -- The operators differ by at most the essential supremum of the difference of the coefficients.
  have hsup : (eLpNorm (ω.floerJetCoeff (Jg R) (Ksg R) (Ktg R) (preglue x u v R) -
      uncurry (gluedCoeff (curry (ω.floerJetCoeff Ju Ksu Ktu u))
        (curry (ω.floerJetCoeff Jv Ksv Ktv v)) R)) ∞ stripMeasure).toReal ≤ ε := by
    rw [eLpNorm_exponent_top (hM.sub hG).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hε.le
      (eLpNormEssSup_le_of_ae_bound (Eventually.of_forall hR))
  rw [floerSobolevOperator_def, ← ContinuousLinearMap.sub_comp]
  refine (opNorm_comp_le _ _).trans ?_
  calc _ ≤ ε * 1 := mul_le_mul ((norm_jetOperator_sub_le hM hG).trans hsup)
          (Submodule.norm_subtypeL_le _) (by positivity) hε.le
    _ = ε := mul_one ε

/-- **The linearized operator along the pre-glued map is close to the glued operator.** Under the
hypotheses of `TauCeti.SymplecticForm.eventually_memLp_floerJetCoeff_preglue`, for every `ε > 0`
and every large `R`, the realization `W^{1,q}(ℝ × S¹, V) → L^q(ℝ × S¹, V)` of the linearized
operator along the pre-glued map `w_R`, for the datum `K = H_t dt` and any exponent `1 ≤ q`, is
within `ε` in operator norm
of the realization of the first-order operator of the glued coefficient field `TauCeti.gluedCoeff`
of the linearized operators along `u` and `v`. -/
theorem eventually_norm_floerSobolevOperator_preglue_sub_le (ω : SymplecticForm V)
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) (hJp : Periodic J 1)
    (hHp : Periodic H 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hux : TendstoUniformly (fun s t ↦ u (s, t)) x atTop)
    (hdux : TendstoUniformly (fun s t ↦ fderiv ℝ u (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atTop)
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atBot)
    (hdvx : TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atBot)
    (hMu : MemLp (ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u) ∞
      stripMeasure)
    (hMv : MemLp (ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v) ∞
      stripMeasure)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in atTop,
      ‖ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) (preglue x u v R) -
        (jetOperator q stripMeasure (Function.uncurry (gluedCoeff
          (Function.curry (ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u))
          (Function.curry (ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v))
          R))).comp (W1p V q).subtypeL‖ ≤ ε :=
  ω.eventually_norm_floerSobolevOperator_preglue_sub_le_of_eventually_eq (Jg := fun _ p ↦ J p.2)
    (Ksg := fun _ _ _ ↦ 0) (Ktg := fun _ p ↦ H p.2) hJ hH hJp hHp hx hxp hu hv hux hdux hvx hdvx
    (.of_forall fun _ _ ↦ ⟨rfl, rfl, rfl⟩) (.of_forall fun _ _ ↦ ⟨rfl, rfl, rfl⟩)
    (eventually_cylindricalData_translate J H).1 (eventually_cylindricalData_translate J H).2
    hMu hMv hε

/-- **The linearized operator along the pre-glued map is bounded uniformly in `R`.** Under the
hypotheses of
`TauCeti.SymplecticForm.eventually_norm_floerSobolevOperator_preglue_sub_le_of_eventually_eq`, for
every large `R` the realization `W^{1,q}(ℝ × S¹, V) → L^q(ℝ × S¹, V)` of the linearized operator
along the pre-glued map `w_R` for the data `(J_R, K_s^R, K_t^R)` has operator norm at most
`‖C_u‖_∞ + ‖C_v‖_∞ + 1`, where `C_u` and `C_v` are the coefficient fields of the linearized
operators along `u` and `v` for their data. -/
theorem eventually_norm_floerSobolevOperator_preglue_le_of_eventually_eq (ω : SymplecticForm V)
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) (hJp : Periodic J 1)
    (hHp : Periodic H 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hux : TendstoUniformly (fun s t ↦ u (s, t)) x atTop)
    (hdux : TendstoUniformly (fun s t ↦ fderiv ℝ u (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atTop)
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atBot)
    (hdvx : TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atBot)
    (hdu : ∀ᶠ s in atTop, ∀ t, Ju (s, t) = J t ∧ Ksu (s, t) = 0 ∧ Ktu (s, t) = H t)
    (hdv : ∀ᶠ s in atBot, ∀ t, Jv (s, t) = J t ∧ Ksv (s, t) = 0 ∧ Ktv (s, t) = H t)
    (hgu : ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, z.1 < 0 →
      Jg R z = Ju (z + (R, 0)) ∧ Ksg R z = Ksu (z + (R, 0)) ∧ Ktg R z = Ktu (z + (R, 0)))
    (hgv : ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, 0 ≤ z.1 →
      Jg R z = Jv (z - (R, 0)) ∧ Ksg R z = Ksv (z - (R, 0)) ∧ Ktg R z = Ktv (z - (R, 0)))
    (hMu : MemLp (ω.floerJetCoeff Ju Ksu Ktu u) ∞ stripMeasure)
    (hMv : MemLp (ω.floerJetCoeff Jv Ksv Ktv v) ∞ stripMeasure) :
    ∀ᶠ R in atTop,
      ‖ω.floerSobolevOperator q (Jg R) (Ksg R) (Ktg R) (preglue x u v R)‖ ≤
        lpNorm (ω.floerJetCoeff Ju Ksu Ktu u) ∞ stripMeasure +
          lpNorm (ω.floerJetCoeff Jv Ksv Ktv v) ∞ stripMeasure + 1 := by
  filter_upwards [ω.eventually_norm_floerSobolevOperator_preglue_sub_le_of_eventually_eq (q := q)
    hJ hH hJp hHp hx hxp hu hv hux hdux hvx hdvx hdu hdv hgu hgv hMu hMv one_pos] with R hR
  obtain ⟨hG, hGB⟩ := memLp_uncurry_gluedCoeff hMu hMv R
  set Cu := ω.floerJetCoeff Ju Ksu Ktu u
  set Cv := ω.floerJetCoeff Jv Ksv Ktv v
  set G := (jetOperator q stripMeasure (Function.uncurry (gluedCoeff (Function.curry Cu)
    (Function.curry Cv) R))).comp (W1p V q).subtypeL
  have hB : 0 ≤ lpNorm Cu ∞ stripMeasure + lpNorm Cv ∞ stripMeasure :=
    add_nonneg lpNorm_nonneg lpNorm_nonneg
  -- The operator of the glued coefficient field is bounded by the bound on its coefficients.
  have hGn : ‖G‖ ≤ lpNorm Cu ∞ stripMeasure + lpNorm Cv ∞ stripMeasure :=
    (opNorm_comp_le _ _).trans <| (mul_le_mul (opNorm_le_bound _ hB
      (norm_jetOperator_apply_le hG hGB)) (Submodule.norm_subtypeL_le _) (by positivity)
      hB).trans_eq (mul_one _)
  exact (norm_le_norm_add_norm_sub' _ G).trans (add_le_add hGn hR)

/-- **The linearized operator along the pre-glued map is bounded uniformly in `R`.** Under the
hypotheses of `TauCeti.SymplecticForm.eventually_norm_floerSobolevOperator_preglue_sub_le`, for
every large `R` the realization `W^{1,q}(ℝ × S¹, V) → L^q(ℝ × S¹, V)` of the linearized operator
along the pre-glued map `w_R` has operator norm at most `‖C_u‖_∞ + ‖C_v‖_∞ + 1`, where `C_u` and
`C_v` are the coefficient fields of the linearized operators along `u` and `v`. This is the case of
the data `(J_t, 0, H_t)` at every point of
`TauCeti.SymplecticForm.eventually_norm_floerSobolevOperator_preglue_le_of_eventually_eq`. -/
theorem eventually_norm_floerSobolevOperator_preglue_le (ω : SymplecticForm V)
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) (hJp : Periodic J 1)
    (hHp : Periodic H 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hux : TendstoUniformly (fun s t ↦ u (s, t)) x atTop)
    (hdux : TendstoUniformly (fun s t ↦ fderiv ℝ u (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atTop)
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atBot)
    (hdvx : TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atBot)
    (hMu : MemLp (ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u) ∞
      stripMeasure)
    (hMv : MemLp (ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v) ∞
      stripMeasure) :
    ∀ᶠ R in atTop,
      ‖ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) (preglue x u v R)‖ ≤
        lpNorm (ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u) ∞ stripMeasure +
          lpNorm (ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v) ∞
            stripMeasure + 1 :=
  ω.eventually_norm_floerSobolevOperator_preglue_le_of_eventually_eq (Jg := fun _ p ↦ J p.2)
    (Ksg := fun _ _ _ ↦ 0) (Ktg := fun _ p ↦ H p.2) hJ hH hJp hHp hx hxp hu hv hux hdux hvx hdvx
    (.of_forall fun _ _ ↦ ⟨rfl, rfl, rfl⟩) (.of_forall fun _ _ ↦ ⟨rfl, rfl, rfl⟩)
    (eventually_cylindricalData_translate J H).1 (eventually_cylindricalData_translate J H).2
    hMu hMv

end Exponent

end RightInverse

end TauCeti.SymplecticForm
