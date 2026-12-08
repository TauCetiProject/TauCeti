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
import TauCeti.Analysis.Fredholm.Criteria
import TauCeti.Analysis.Normed.Operator.Prod
import TauCeti.Analysis.Normed.Operator.Surjective
import TauCeti.Analysis.Sobolev.Strip.Glued.Index
import TauCeti.Analysis.Sobolev.Strip.Glued.Kernel
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Coprod
import TauCeti.Topology.UniformSpace.HeineCantor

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
  interval `[0, 1]`.
* **Convergence of the coefficients.** Along a map converging to `x` in `C¹` at an end, the
  coefficients converge uniformly to those `J_t(x t)` and `-J_t(x t) dX_{H_t}(x t)` of the
  stationary cylinder over `x` (`TauCeti.SymplecticForm.tendstoUniformly_floerLinearizationCoeff`),
  so the coefficient field on jets converges uniformly to that of the stationary cylinder operator
  (`TauCeti.SymplecticForm.tendstoUniformly_floerJetCoeff_stationaryJetCoeff`).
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
  (`eventually_forall_norm_floerJetCoeff_preglue_sub_le`). Hence, when the coefficients of `D_u`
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
* **Uniformly bounded right inverses.** On the ends, the coefficient fields of `D_u` and `D_v`
  converge uniformly to that of the linearized operator along the stationary cylinder over `x`.
  Stabilize `D_u` and `D_v` by maps `ιᵢ : Sᵢ → L^q` whose sections vanish for `s > T` and for
  `s < -T` respectively, so that `(ξ, σ) ↦ D_u ξ + ι₁ σ` and `(ξ, σ) ↦ D_v ξ + ι₂ σ` have
  bounded linear right inverses `Q₁` and `Q₂`. The linear gluing estimate
  `TauCeti.StripSobolev.exists_forall_ge_exists_rightInverse_coprod_jetOperator_gluedCoeff` gives
  the stabilized operators of the glued coefficient fields right inverses of norm at most
  `4 (‖Q₁‖ + ‖Q₂‖)`, and since the stabilized operator
  `A'_R (ξ, σ₁, σ₂) = D_{w_R} ξ + j_R (σ₁, σ₂)`, with the stabilizers translated to the two ends of
  the neck, is close to them in operator norm, a Neumann series turns these into right inverses of
  `A'_R` of norm at most `8 (‖Q₁‖ + ‖Q₂‖)`, for every large `R`
  (`eventually_exists_rightInverse_coprod_floerSobolevOperator_preglue`). With zero stabilizers,
  if `D_u` and `D_v` have bounded linear right inverses `Q_u` and `Q_v`, then `D_{w_R}` has right
  inverses of norm at most `8 (‖Q_u‖ + ‖Q_v‖)`
  (`eventually_exists_rightInverse_floerSobolevOperator_preglue`). In particular `D_{w_R}` is onto
  for every large `R` (`eventually_surjective_floerSobolevOperator_preglue`). This holds on
  `W^{1,q}` for every exponent `1 ≤ q`. A right inverse of the linearization along the approximate
  solution `w_R`, bounded independently of `R`, is the linear estimate on which the gluing of
  regular broken trajectories rests; the Newton iteration uses it for `q > 2`, where the elements of
  `W^{1,q}` are continuous (`TauCeti.CylinderSobolev.continuousValue`) and the quadratic estimate
  holds.
* **Additivity of the index.** On `W^{1,q}`, for every finite exponent `1 ≤ q`: if `D_u` and
  `D_v` are Fredholm, then for every large `R` so is `D_{w_R}`, and
  `ind D_{w_R} = ind D_u + ind D_v`
  (`eventually_isFredholm_and_index_floerSobolevOperator_preglue`). The operators of the glued
  coefficient fields have this index for long necks, and so does every operator within a fixed
  distance of them, independent of `R`
  (`exists_pos_exists_forall_ge_isFredholm_and_index_eq_of_norm_sub_jetOperator_gluedCoeff_le`, in
  the namespace `TauCeti.StripSobolev`); `D_{w_R}` is eventually that close. Here `D_u` and
  `D_v` need not be onto, and `u` and `v` need not solve the Floer equation. When `D_u` and `D_v`
  have bounded right inverses and finite-dimensional kernels, as along regular trajectories, then
  for every large `R` the operator `D_{w_R}` is onto and its kernel, the space the solutions glued
  near `w_R` are modelled on, has dimension `dim ker D_u + dim ker D_v`
  (`eventually_finiteDimensional_and_finrank_ker_floerSobolevOperator_preglue`). For `q > 2`
  this is the kernel over which the Newton iteration parametrizes the glued solutions.
* **The kernel along the pre-glued map.** On `W^{1,q}`, for every finite exponent `1 ≤ q`,
  suppose moreover that the stabilized
  operators of `D_u` and `D_v` have finite-dimensional kernels `E₁` and `E₂`; for regular
  trajectories the stabilizers can be the zero maps on the zero space (`Sᵢ = Unit`), and `Eᵢ` is
  then a copy of the kernel of `D_u` or `D_v`. For every large `R` the kernel of `A'_R` is a copy
  of `E₁ × E₂`: the gluing map
  `TauCeti.StripSobolev.gluingKerMap` of the glued coefficient field, followed by the
  projection `ξ ↦ ξ - Q' (A'_R ξ)` along the range of a right inverse `Q'` of `A'_R`, is a linear
  bijection from `E₁ × E₂` onto the kernel of `A'_R`, for all right inverses of norm at most a
  given bound (`eventually_forall_projKerOfRightInverse_gluingKerMap_bijective_preglue`). So the
  kernel directions along `w_R` are the pre-glued kernel directions of the two pieces, corrected
  twice along ranges of right inverses. The projection step is the comparison of the kernels of two
  nearby operators with bounded right inverses
  (`ContinuousLinearMap.projKerOfRightInverse_comp_ker_subtypeL_bijective`).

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

/-- **The coefficients near an orbit.** For a continuous loop `x` and a compact set `T` of times,
the coefficients `J_t(y)` and `C(t, y, η)` of the linearized operator are uniformly close to their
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

/-- **Closeness of the coefficients near a periodic orbit.** For `J` and `H` of period one in `t`
and a continuous loop `x` of period one, the coefficients `J_t(y)` and `C(t, y, η)` of the
linearized operator are uniformly close at any two jets `(y, η)`, `(y', η')` close enough to the jet
`(x t, X_{H_t}(x t))` of `x`, at every time `t`. -/
private theorem exists_pos_forall_cylCoeff_sub_lt (ω : SymplecticForm V)
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) (hJp : Periodic J 1)
    (hHp : Periodic H 1) (hx : Continuous x) (hxp : Periodic x 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t y y' η η', ‖y - x t‖ < δ → ‖y' - x t‖ < δ →
      ‖η - ω.hamiltonianVectorField (H t) (x t)‖ < δ →
      ‖η' - ω.hamiltonianVectorField (H t) (x t)‖ < δ →
      ‖J t y - J t y'‖ < ε ∧ ‖cylCoeff ω J H t y η - cylCoeff ω J H t y' η'‖ < ε := by
  obtain ⟨δ, hδ, h⟩ := exists_pos_forall_cylCoeff_sub_lt_of_mem ω hJ hH
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    hx.continuousOn (half_pos hε)
  refine ⟨δ, hδ, fun t y y' η η' hy hy' hη hη' ↦ ?_⟩
  -- Reduce to a time `t' ∈ [0, 1)`, where `J`, `H` and `x` take the same values.
  obtain ⟨t', ht', he⟩ := (show Periodic (fun t ↦ (J t, H t, x t)) 1 from fun t ↦ by
    simp only [hJp t, hHp t, hxp t]).exists_mem_Ico₀ one_pos t
  simp only [Prod.mk.injEq] at he
  obtain ⟨hJt, hHt, hxt⟩ := he
  have hc (y η : V) : cylCoeff ω J H t y η = cylCoeff ω J H t' y η := by
    simp only [cylCoeff, hJt, hHt]
  rw [hJt, hc, hc]
  simp only [hxt, hHt] at hy hy' hη hη'
  obtain ⟨e₁, e₂⟩ := h t' (Ico_subset_Icc_self ht') y η hy hη
  obtain ⟨e₁', e₂'⟩ := h t' (Ico_subset_Icc_self ht') y' η' hy' hη'
  refine ⟨(norm_sub_le_norm_sub_add_norm_sub _ (J t' (x t')) _).trans_lt ?_,
    (norm_sub_le_norm_sub_add_norm_sub _
      (cylCoeff ω J H t' (x t') (ω.hamiltonianVectorField (H t') (x t'))) _).trans_lt ?_⟩
  · rw [norm_sub_rev (J t' (x t'))]
    linarith
  · rw [norm_sub_rev (cylCoeff ω J H t' (x t') _)]
    linarith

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
    obtain ⟨h₁, h₂⟩ := h t _ _ _ _ hst (h₀ (x t))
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

/-- At a point `ζ` where the coefficient field on jets of the datum `H_t dt` along a map `v` is
bounded by `B_v`, the structure `J_t(v(ζ))` is bounded by `B_v`: it is the leading coefficient. -/
theorem norm_toContinuousLinearMap_le_of_norm_floerJetCoeff_le (ω : SymplecticForm V)
    {Jq : ℝ → V → AlmostComplexStructure V} {Bv : ℝ} {ζ : ℝ × ℝ}
    (hvB : ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v ζ‖ ≤ Bv) :
    ‖(Jq ζ.2 (v ζ)).toLinearMap.toContinuousLinearMap‖ ≤ Bv :=
  (norm_le_norm_firstOrderJetCoeff_left _ _).trans (ω.floerJetCoeff_def _ _ _ v ζ ▸ hvB)

/-- At a point `ζ` where the coefficient field on jets of the datum `H_t dt` along a map `v` is
bounded by `B_v`, its composite with the rotation of `J_t(v(ζ))` by a unit vector `c`
(`TauCeti.AlmostComplexStructure.rotation`) is bounded by `(1 + B_v) B_v`. -/
theorem norm_rotation_comp_floerJetCoeff_le (ω : SymplecticForm V)
    {Jq : ℝ → V → AlmostComplexStructure V} {Bv : ℝ} {ζ c : ℝ × ℝ} (hc : c.1 ^ 2 + c.2 ^ 2 = 1)
    (hvB : ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v ζ‖ ≤ Bv) :
    ‖((Jq ζ.2 (v ζ)).rotation c).comp
      (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun p ↦ H p.2) v ζ)‖ ≤ (1 + Bv) * Bv := by
  have hBv : 0 ≤ Bv := (norm_nonneg _).trans hvB
  have hJb := ω.norm_toContinuousLinearMap_le_of_norm_floerJetCoeff_le hvB
  exact (opNorm_comp_le _ _).trans (mul_le_mul (((Jq ζ.2 (v ζ)).norm_rotation_le hc).trans
    (by linarith)) hvB (norm_nonneg _) (by positivity))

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
  set X : ℝ → V := fun t ↦ ω.hamiltonianVectorField (H t) (x t)
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt
  obtain ⟨δ, hδ, hjet⟩ := exists_pos_forall_cylCoeff_sub_lt ω hJ hH hJp hHp hxc hxp hε
  obtain ⟨B, hB⟩ := exists_abs_deriv_pregluingCutoff_le
  set B' := max B 0
  have hB' (s : ℝ) : |deriv pregluingCutoff s| ≤ B' := (hB s).trans (le_max_left _ _)
  have hB'0 : 0 ≤ B' := le_max_right _ _
  -- On the far ends, `u` and `v` are `δ'`-close to `x` in `C¹`.
  set δ' := δ / (2 * (B' + 1))
  have hδ' : 0 < δ' := by positivity
  have hδδ' : 2 * (B' + 1) * δ' = δ := by simp only [δ']; field_simp
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 (hud.and ((Metric.tendstoUniformly_iff.1 hux δ' hδ').and
    (Metric.tendstoUniformly_iff.1 hdux δ' hδ')))
  obtain ⟨s₂, hs₂⟩ := eventually_atBot.1 (hvd.and ((Metric.tendstoUniformly_iff.1 hvx δ' hδ').and
    (Metric.tendstoUniformly_iff.1 hdvx δ' hδ')))
  filter_upwards [eventually_ge_atTop (2 * s₁), eventually_ge_atTop (-(2 * s₂)),
    eventually_ge_atTop 2] with R hR₁ hR₂ hR₃
  -- On the neck `|s| ≤ R / 2`, the jets of `w_R`, `u(· + R, ·)` and `v(· - R, ·)` are `δ`-close to
  -- the jet of `x`.
  have hneck (z : ℝ × ℝ) (hz₁ : -(R / 2) ≤ z.1) (hz₂ : z.1 ≤ R / 2) :
      (‖preglue x u v R z - x z.2‖ < δ ∧
        ‖fderiv ℝ (preglue x u v R) z stdComplexLineImag - X z.2‖ < δ) ∧
      (‖u (z + (R, 0)) - x z.2‖ < δ ∧
        ‖fderiv ℝ (fun p ↦ u (p + (R, 0))) z stdComplexLineImag - X z.2‖ < δ) ∧
      (‖v (z - (R, 0)) - x z.2‖ < δ ∧
        ‖fderiv ℝ (fun p ↦ v (p - (R, 0))) z stdComplexLineImag - X z.2‖ < δ) := by
    obtain ⟨hud', hu', hdu'⟩ := hs₁ (z.1 + R) (by linarith)
    obtain ⟨hvd', hv', hdv'⟩ := hs₂ (z.1 - R) (by linarith)
    rw [← hδδ']
    exact norm_preglue_sub_lt_and_norm_fderiv_preglue_sub_lt hB' hB'0 (hx z.2) (hud' z.2)
      (hvd' z.2) (hu' z.2) (hdu' z.2) (hv' z.2) (hdv' z.2)
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · simp only [floerLinearizationCoeff_eq_cylCoeff]
    by_cases hz₁ : z.1 < -1
    · -- Off the neck, `w_R` is the translate of `u`.
      rw [preglue_of_le_neg_one hz₁.le, fderiv_preglue_of_lt_neg_one hz₁, fderiv_comp_add_right]
      simp [hε.le]
    · obtain ⟨⟨hw, hdw⟩, ⟨hu, hdu⟩, -⟩ := hneck z (by linarith) hz
      exact (hjet z.2 _ _ _ _ hw hu hdw hdu).imp le_of_lt le_of_lt
  · simp only [floerLinearizationCoeff_eq_cylCoeff]
    by_cases hz₁ : 1 < z.1
    · -- Off the neck, `w_R` is the translate of `v`.
      rw [preglue_of_one_le hz₁.le, fderiv_preglue_of_one_lt hz₁, fderiv_comp_sub]
      simp [hε.le]
    · obtain ⟨⟨hw, hdw⟩, -, ⟨hv, hdv⟩⟩ := hneck z hz (by linarith)
      exact (hjet z.2 _ _ _ _ hw hv hdw hdv).imp le_of_lt le_of_lt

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
open StripSobolev (stripMeasure memLp_uncurry_gluedCoeff gluedStabilizer gluingKerMap
  exists_forall_ge_exists_rightInverse_coprod_jetOperator_gluedCoeff
  exists_pos_exists_forall_ge_isFredholm_and_index_eq_of_norm_sub_jetOperator_gluedCoeff_le
  exists_forall_ge_forall_gluingKerMap_bijective)
open scoped ENNReal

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

/-- For the datum `K = H_t dt`, the coefficient field along the translate `w(· - R, ·)` at `(s, t)`
is that along `w` at `(s - R, t)`. -/
theorem floerJetCoeff_comp_sub_eq (ω : SymplecticForm V) (J : ℝ → V → V →L[ℝ] V)
    (H : ℝ → V → ℝ) (w : ℝ × ℝ → V) (R s t : ℝ) :
    ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) (fun p ↦ w (p - (R, 0)))
        (s, t) =
      ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) w (s - R, t) := by
  have hw : (fun p ↦ w (p - (R, 0))) = fun p ↦ w (p + (-R, 0)) :=
    funext fun p ↦ by rw [sub_eq_add_neg, Prod.neg_mk, neg_zero]
  simpa [hw, ← sub_eq_add_neg] using ω.floerJetCoeff_comp_add_right (fun p ↦ J p.2)
    (fun _ _ ↦ 0) (fun p ↦ H p.2) w (-R, 0) (s, t)

/-- **The coefficients on an end converge to those along the orbit.** If `u` converges in `C¹` to
the stationary cylinder over the orbit `x` along a filter `l` of `s`, uniformly in `t`, then the
coefficient field on jets of the linearized operator along `u` at `(s, t)` converges along `l`,
uniformly in `t ∈ [0, 1]`, to that along the stationary cylinder. -/
private theorem tendstoUniformlyOn_curry_floerJetCoeff (ω : SymplecticForm V)
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) (hJp : Periodic J 1)
    (hHp : Periodic H 1) (hx : Continuous x) (hxp : Periodic x 1) {l : Filter ℝ}
    (hux : TendstoUniformly (fun s t ↦ u (s, t)) x l)
    (hdux : TendstoUniformly (fun s t ↦ fderiv ℝ u (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) l) :
    TendstoUniformlyOn
      (Function.curry (ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u))
      (fun t ↦ firstOrderJetCoeff (J t (x t))
        (cylCoeff ω J H t (x t) (ω.hamiltonianVectorField (H t) (x t)))) l (Icc 0 1) := by
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hjet⟩ := exists_pos_forall_cylCoeff_sub_lt ω hJ hH hJp hHp hx hxp (half_pos hε)
  filter_upwards [Metric.tendstoUniformly_iff.1 hux δ hδ,
    Metric.tendstoUniformly_iff.1 hdux δ hδ] with s hu hdu t _
  have hy : ‖u (s, t) - x t‖ < δ := by
    rw [← dist_eq_norm, dist_comm]
    exact hu t
  have hη : ‖fderiv ℝ u (s, t) stdComplexLineImag - ω.hamiltonianVectorField (H t) (x t)‖ < δ :=
    (ContinuousLinearMap.norm_apply_stdComplexLineImag_sub_le _ _).trans_lt (by
      rw [← dist_eq_norm, dist_comm]
      exact hdu t)
  obtain ⟨hJt, hC⟩ := hjet t (u (s, t)) (x t) _ (ω.hamiltonianVectorField (H t) (x t)) hy
    (by simpa using hδ) hη (by simpa using hδ)
  rw [dist_eq_norm, Function.curry_apply, floerJetCoeff_eq_cylCoeff, norm_sub_rev]
  dsimp only
  exact (norm_firstOrderJetCoeff_sub_le _ _ _ _).trans_lt (by linarith)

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
  filter_upwards [ω.eventually_norm_floerLinearizationCoeff_preglue_sub_le hJ hH hJp hHp hx hxp
    hud hux hdux hvd hvx hdvx (half_pos hε), eventually_ge_atTop 0] with R ⟨h₁, h₂⟩ hR ⟨s, t⟩
  rw [Function.uncurry_apply_pair]
  rcases lt_or_ge s 0 with hs | hs
  · -- For `s < 0` the glued coefficient is that along the translate `u(· + R, ·)`.
    obtain ⟨hJt, hC⟩ := h₁ (s, t) (by dsimp only; linarith)
    rw [gluedCoeff_of_neg _ _ _ hs, Function.curry_apply, ← floerJetCoeff_comp_add_eq,
      floerJetCoeff_def, floerJetCoeff_def]
    exact (norm_firstOrderJetCoeff_sub_le _ _ _ _).trans (by linarith)
  · -- For `s ≥ 0` the glued coefficient is that along the translate `v(· - R, ·)`.
    obtain ⟨hJt, hC⟩ := h₂ (s, t) (by dsimp only; linarith)
    rw [gluedCoeff_of_nonneg _ _ _ hs, Function.curry_apply, ← floerJetCoeff_comp_sub_eq,
      floerJetCoeff_def, floerJetCoeff_def]
    exact (norm_firstOrderJetCoeff_sub_le _ _ _ _).trans (by linarith)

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
private theorem continuous_floerJetCoeff_snd (ω : SymplecticForm V)
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) {w : ℝ × ℝ → V}
    (hw : ContDiff ℝ 1 w) :
    Continuous (ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) w) :=
  ω.continuous_floerJetCoeff
    (fun _ ↦ (hJ.comp (contDiff_fst.snd.prodMk contDiff_snd)).contDiffAt)
    (fun _ ↦ contDiff_const.contDiffAt)
    (fun _ ↦ (hH.comp (contDiff_fst.snd.prodMk contDiff_snd)).contDiffAt) hw

/-- **The rotated coefficient field is essentially bounded.** Let `c` be a continuous field of unit
vectors on the cylinder. Along a `C¹` map `v` along which the coefficient field `D_v` on jets of the
datum `H_t dt` is bounded, the rotations of `J_t(v)` and of `-J_t(v)` by `c`
(`TauCeti.AlmostComplexStructure.rotation`), inverse to each other, and the coefficient field of
`D_v` are essentially bounded on the cylinder. -/
theorem memLp_rotation_and_floerJetCoeff (ω : SymplecticForm V) (hHs : ContDiff ℝ 2 (uncurry H))
    {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hv : ContDiff ℝ 1 v) {c : ℝ × ℝ → ℝ × ℝ} (hcc : Continuous c)
    (hc : ∀ ζ, (c ζ).1 ^ 2 + (c ζ).2 ^ 2 = 1) {Bv : ℝ}
    (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v ζ‖ ≤ Bv) :
    MemLp (fun ζ ↦ (Jq ζ.2 (v ζ)).rotation (c ζ)) ∞ stripMeasure ∧
      MemLp (fun ζ ↦ (-Jq ζ.2 (v ζ)).rotation (c ζ)) ∞ stripMeasure ∧
      MemLp (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun p ↦ H p.2) v) ∞ stripMeasure := by
  have hJv : Continuous fun ζ : ℝ × ℝ ↦ (Jq ζ.2 (v ζ)).toLinearMap.toContinuousLinearMap :=
    hJq.continuous.comp (continuous_snd.prodMk hv.continuous)
  have hJb ζ := ω.norm_toContinuousLinearMap_le_of_norm_floerJetCoeff_le (hvB ζ)
  have hR {K : ℝ × ℝ → AlmostComplexStructure V}
      (hK : Continuous fun ζ ↦ (K ζ).toLinearMap.toContinuousLinearMap)
      (hKb : ∀ ζ, ‖(K ζ).toLinearMap.toContinuousLinearMap‖ ≤ Bv) :
      MemLp (fun ζ ↦ (K ζ).rotation (c ζ)) ∞ stripMeasure := by
    refine memLp_top_of_bound ?_ (1 + Bv)
      (.of_forall fun ζ ↦ ((K ζ).norm_rotation_le (hc ζ)).trans (by linarith [hKb ζ]))
    simp only [AlmostComplexStructure.rotation_def]
    exact ((hcc.fst.smul continuous_const).add (hcc.snd.smul hK)).aestronglyMeasurable
  refine ⟨hR hJv hJb, hR ?_ ?_, memLp_top_of_bound
    (continuous_floerJetCoeff_snd ω (J := fun t y ↦ (Jq t y).toLinearMap.toContinuousLinearMap)
      hJq hHs hv).aestronglyMeasurable Bv (.of_forall hvB)⟩ <;>
    simp only [AlmostComplexStructure.neg_toLinearMap, map_neg, norm_neg]
  exacts [hJv.neg, hJb]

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
        stripMeasure := by
  have hx₁ : ContDiff ℝ 1 x :=
    ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField (hH.of_le one_le_two) hx
  filter_upwards [ω.eventually_forall_norm_floerJetCoeff_preglue_sub_le hJ hH hJp hHp hx hxp
    (Eventually.of_forall fun _ _ ↦ hu.differentiable one_ne_zero _) hux hdux
    (Eventually.of_forall fun _ _ ↦ hv.differentiable one_ne_zero _) hvx hdvx one_pos] with R hR
  -- The coefficient field is continuous and within `1` of the bounded glued coefficient field.
  obtain ⟨-, hGB⟩ := memLp_uncurry_gluedCoeff hMu hMv R
  set B := lpNorm (ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u) ∞
    stripMeasure + lpNorm (ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v) ∞
      stripMeasure
  refine memLp_top_of_bound
    (continuous_floerJetCoeff_snd ω hJ hH (contDiff_preglue hx₁ hu hv)).aestronglyMeasurable
    (B + 1) (hGB.mono fun z hz ↦ ?_)
  exact (norm_le_norm_add_norm_sub' _ _).trans (by linarith [hR z])

section Exponent

variable {q : ℝ≥0∞} [Fact (1 ≤ q)]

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
          R))).comp (W1p V q).subtypeL‖ ≤ ε := by
  filter_upwards [ω.eventually_memLp_floerJetCoeff_preglue hJ hH hJp hHp hx hxp hu hv hux hdux
    hvx hdvx hMu hMv, ω.eventually_forall_norm_floerJetCoeff_preglue_sub_le hJ hH hJp hHp hx hxp
    (Eventually.of_forall fun _ _ ↦ hu.differentiable one_ne_zero _) hux hdux
    (Eventually.of_forall fun _ _ ↦ hv.differentiable one_ne_zero _) hvx hdvx hε] with R hM hR
  have hG := (memLp_uncurry_gluedCoeff hMu hMv R).1
  -- The operators differ by at most the essential supremum of the difference of the coefficients.
  have hsup : (eLpNorm (ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
      (preglue x u v R) - Function.uncurry (gluedCoeff
        (Function.curry (ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u))
        (Function.curry (ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v))
        R)) ∞ stripMeasure).toReal ≤ ε := by
    rw [eLpNorm_exponent_top (hM.sub hG).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hε.le
      (eLpNormEssSup_le_of_ae_bound (Eventually.of_forall hR))
  rw [floerSobolevOperator_def, ← ContinuousLinearMap.sub_comp]
  refine (opNorm_comp_le _ _).trans ?_
  calc _ ≤ ε * 1 := mul_le_mul ((norm_jetOperator_sub_le hM hG).trans hsup)
          (Submodule.norm_subtypeL_le _) (by positivity) hε.le
    _ = ε := mul_one ε

/-- **The linearized operator along the pre-glued map is bounded uniformly in `R`.** Under the
hypotheses of `TauCeti.SymplecticForm.eventually_norm_floerSobolevOperator_preglue_sub_le`, for
every large `R` the realization `W^{1,q}(ℝ × S¹, V) → L^q(ℝ × S¹, V)` of the linearized operator
along the pre-glued map `w_R` has operator norm at most `‖C_u‖_∞ + ‖C_v‖_∞ + 1`, where `C_u` and
`C_v` are the coefficient fields of the linearized operators along `u` and `v`. -/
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
            stripMeasure + 1 := by
  filter_upwards [ω.eventually_norm_floerSobolevOperator_preglue_sub_le (q := q) hJ hH hJp hHp hx
    hxp hu hv hux hdux hvx hdvx hMu hMv one_pos] with R hR
  obtain ⟨hG, hGB⟩ := memLp_uncurry_gluedCoeff hMu hMv R
  set Cu := ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u
  set Cv := ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v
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

/-- **Uniformly bounded right inverses of the stabilized operator along the pre-glued map.** Let
`J` be a `C¹` family of endomorphisms and `H` a `C²` Hamiltonian, both of period one in `t`, and
let `x` be an orbit of `X_{H_t}` of period one. Let `u` and `v` be `C¹` maps converging to `x` in
`C¹`, uniformly in `t`, as `s → +∞` and as `s → -∞` respectively, along which the coefficients of
the linearized operators of the datum `K = H_t dt` are essentially bounded. Stabilize the
realizations `D_u` and `D_v` of these operators, from `W^{1,q}(ℝ × S¹, V)` to `L^q(ℝ × S¹, V)`
for an exponent `1 ≤ q`, by maps `ιᵢ : Sᵢ → L^q` whose sections vanish for `s > T` and for
`s < -T` respectively, so that `(ξ, σ) ↦ D_u ξ + ι₁ σ` and `(ξ, σ) ↦ D_v ξ + ι₂ σ` have bounded
linear right inverses `Q₁` and `Q₂`. Then for every large gluing parameter `R`, the stabilized
operator `(ξ, σ₁, σ₂) ↦ D_{w_R} ξ + j_R (σ₁, σ₂)` along the pre-glued map `w_R`, with the
stabilizers translated to the two ends of the neck
(`j_R = TauCeti.StripSobolev.gluedStabilizer ι₁ ι₂ R`), has a bounded linear right inverse of norm
at most `8 (‖Q₁‖ + ‖Q₂‖)`, independent of `R`. -/
theorem eventually_exists_rightInverse_coprod_floerSobolevOperator_preglue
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
    (hMu : MemLp (ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u) ∞
      stripMeasure)
    (hMv : MemLp (ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v) ∞
      stripMeasure)
    {S₁ S₂ : Type*} [NormedAddCommGroup S₁] [NormedSpace ℝ S₁] [NormedAddCommGroup S₂]
    [NormedSpace ℝ S₂] {ι₁ : S₁ →L[ℝ] Lp V q stripMeasure} {ι₂ : S₂ →L[ℝ] Lp V q stripMeasure}
    {T : ℝ}
    (hι₁ : ∀ σ, ∀ᵐ z ∂stripMeasure, T < z.1 → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ z ∂stripMeasure, z.1 < -T → ι₂ σ z = 0)
    {Q₁ : Lp V q stripMeasure →L[ℝ] W1p V q × S₁} {Q₂ : Lp V q stripMeasure →L[ℝ] W1p V q × S₂}
    (hQ₁ : ((ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).coprod
      ι₁).comp Q₁ = ContinuousLinearMap.id ℝ _)
    (hQ₂ : ((ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v).coprod
      ι₂).comp Q₂ = ContinuousLinearMap.id ℝ _) :
    ∀ᶠ R in atTop, ∃ Q : Lp V q stripMeasure →L[ℝ] W1p V q × (S₁ × S₂),
      ((ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
          (preglue x u v R)).coprod (gluedStabilizer ι₁ ι₂ R)).comp Q =
          ContinuousLinearMap.id ℝ _ ∧
        ‖Q‖ ≤ 8 * (‖Q₁‖ + ‖Q₂‖) := by
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt
  -- The stabilized operators of the glued coefficient fields have right inverses bounded by `4 K`.
  obtain ⟨R₀, hR₀⟩ := exists_forall_ge_exists_rightInverse_coprod_jetOperator_gluedCoeff hMu hMv
    (tendstoUniformlyOn_curry_floerJetCoeff ω hJ hH hJp hHp hxc hxp hux hdux)
    (tendstoUniformlyOn_curry_floerJetCoeff ω hJ hH hJp hHp hxc hxp hvx hdvx) hι₁ hι₂
    (by rw [← floerSobolevOperator_def ω q]; exact hQ₁)
    (by rw [← floerSobolevOperator_def ω q]; exact hQ₂)
  obtain ⟨K, hK⟩ : ∃ K, K = ‖Q₁‖ + ‖Q₂‖ := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  filter_upwards [eventually_ge_atTop R₀, ω.eventually_norm_floerSobolevOperator_preglue_sub_le
    (q := q) hJ hH hJp hHp hx hxp hu hv hux hdux hvx hdvx hMu hMv
    (by positivity : 0 < 1 / (8 * (K + 1)))] with R hR hS
  obtain ⟨Q, hQ, hQn⟩ := hR₀ R hR
  rw [← hK] at hQn
  -- The stabilized operators differ by `D_{w_R}` minus the glued operator on the first factor, and
  -- a Neumann series corrects `Q`.
  obtain ⟨Q', hQ', hQ'n⟩ := exists_rightInverse_of_norm_sub_mul_le_half hQ _ (by
    calc _ ≤ 1 / (8 * (K + 1)) * (4 * K) :=
          mul_le_mul ((opNorm_coprod_sub_coprod_le _ _ _).trans hS) hQn (opNorm_nonneg _)
            (by positivity)
      _ ≤ 1 / 2 := by
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
        linarith)
  exact ⟨Q', hQ', hK ▸ hQ'n.trans (by linarith)⟩

/-- **Uniformly bounded right inverses along the pre-glued map.** Let `J` be a `C¹` family of
endomorphisms and `H` a `C²` Hamiltonian, both of period one in `t`, and let `x` be an orbit of
`X_{H_t}` of period one. Let `u` and `v` be `C¹` maps converging to `x` in `C¹`, uniformly in `t`,
as `s → +∞` and as `s → -∞` respectively. Suppose that the realizations of the linearized operators
`D_u` and `D_v` of the datum `K = H_t dt`, from `W^{1,q}(ℝ × S¹, V)` to `L^q(ℝ × S¹, V)` for an
exponent `1 ≤ q`, have bounded linear right inverses `Q_u` and `Q_v`, as they do when `u` and `v`
are regular Floer trajectories. Then for every large gluing parameter `R`, the realization of the
linearized operator `D_{w_R}` along the pre-glued map `w_R` has a bounded linear right inverse of
norm at most `8 (‖Q_u‖ + ‖Q_v‖)`, independent of `R`. For `q > 2`, where `W^{1,q}` sections are
continuous, this is the linear estimate of the Newton iteration that glues broken trajectories. -/
theorem eventually_exists_rightInverse_floerSobolevOperator_preglue (ω : SymplecticForm V)
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) (hJp : Periodic J 1)
    (hHp : Periodic H 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hux : TendstoUniformly (fun s t ↦ u (s, t)) x atTop)
    (hdux : TendstoUniformly (fun s t ↦ fderiv ℝ u (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atTop)
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atBot)
    (hdvx : TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atBot)
    {Qu Qv : Lp V q stripMeasure →L[ℝ] W1p V q}
    (hQu : (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).comp Qu =
      ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v).comp Qv =
      ContinuousLinearMap.id ℝ _) :
    ∀ᶠ R in atTop, ∃ Q : Lp V q stripMeasure →L[ℝ] W1p V q,
      (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
          (preglue x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧
        ‖Q‖ ≤ 8 * (‖Qu‖ + ‖Qv‖) := by
  -- If `L^q` is trivial, so is every operator into it.
  rcases subsingleton_or_nontrivial (Lp V q stripMeasure) with hL | hL
  · exact Eventually.of_forall fun R ↦ ⟨0, ContinuousLinearMap.ext fun _ ↦ Subsingleton.elim _ _,
      (norm_zero (E := Lp V q stripMeasure →L[ℝ] W1p V q)).trans_le (by positivity)⟩
  -- This is the case of the zero stabilizers on the zero space.
  exact (ω.eventually_exists_rightInverse_coprod_floerSobolevOperator_preglue hJ hH hJp hHp hx
    hxp hu hv hux hdux hvx hdvx (memLp_floerJetCoeff_of_comp_eq_id ω hQu)
    (memLp_floerJetCoeff_of_comp_eq_id ω hQv) (T := 0)
    (ι₁ := (0 : Unit →L[ℝ] Lp V q stripMeasure)) (ι₂ := (0 : Unit →L[ℝ] Lp V q stripMeasure))
    StripSobolev.ae_zero_apply_eq_zero StripSobolev.ae_zero_apply_eq_zero
    (Q₁ := Qu.prod 0) (Q₂ := Qv.prod 0) (by rw [coprod_zero_comp_prod_zero, hQu])
    (by rw [coprod_zero_comp_prod_zero, hQv])).mono fun _ ↦
      StripSobolev.exists_rightInverse_of_coprod_gluedStabilizer_zero

/-- **The linearized operator along the pre-glued map is onto.** Under the hypotheses of
`TauCeti.SymplecticForm.eventually_exists_rightInverse_floerSobolevOperator_preglue`, for every
large gluing parameter `R` the realization `W^{1,q}(ℝ × S¹, V) → L^q(ℝ × S¹, V)` of the linearized
operator along the pre-glued map `w_R` is onto. -/
theorem eventually_surjective_floerSobolevOperator_preglue (ω : SymplecticForm V)
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) (hJp : Periodic J 1)
    (hHp : Periodic H 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hux : TendstoUniformly (fun s t ↦ u (s, t)) x atTop)
    (hdux : TendstoUniformly (fun s t ↦ fderiv ℝ u (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atTop)
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atBot)
    (hdvx : TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atBot)
    {Qu Qv : Lp V q stripMeasure →L[ℝ] W1p V q}
    (hQu : (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).comp Qu =
      ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v).comp Qv =
      ContinuousLinearMap.id ℝ _) :
    ∀ᶠ R in atTop, Surjective
      (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
        (preglue x u v R)) := by
  filter_upwards [ω.eventually_exists_rightInverse_floerSobolevOperator_preglue hJ hH hJp hHp hx
    hxp hu hv hux hdux hvx hdvx hQu hQv] with R ⟨Q, hQ, _⟩
  exact surjective_of_comp_eq_id hQ

/-- **The index along the pre-glued map is additive.** Let `J` be a `C¹` family of endomorphisms and
`H` a `C²` Hamiltonian, both of period one in `t`, and let `x` be an orbit of `X_{H_t}` of period
one. Let `u` and `v` be `C¹` maps converging to `x` in `C¹`, uniformly in `t`, as `s → +∞` and as
`s → -∞` respectively, along which the coefficients of the linearized operators of the datum
`K = H_t dt` are essentially bounded. If the realizations `D_u` and `D_v` of these operators, from
`W^{1,q}(ℝ × S¹, V)` to `L^q(ℝ × S¹, V)` for a finite exponent `1 ≤ q`, are Fredholm, then for
every large gluing parameter `R` the realization `D_{w_R}` along the pre-glued map `w_R` is
Fredholm, and `ind D_{w_R} = ind D_u + ind D_v`. -/
theorem eventually_isFredholm_and_index_floerSobolevOperator_preglue (ω : SymplecticForm V)
    (hq : q ≠ ∞) (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H))
    (hJp : Periodic J 1) (hHp : Periodic H 1)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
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
    (hDu : (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).IsFredholm)
    (hDv : (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v).IsFredholm) :
    ∀ᶠ R in atTop,
      (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
          (preglue x u v R)).IsFredholm ∧
        (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
            (preglue x u v R)).index =
          (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).index +
            (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v).index := by
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt
  rw [floerSobolevOperator_def] at hDu hDv
  -- Every operator within `ε` of the glued operators has the sum of the indices, for long necks.
  obtain ⟨ε, hε, R₀, hR₀⟩ :=
    exists_pos_exists_forall_ge_isFredholm_and_index_eq_of_norm_sub_jetOperator_gluedCoeff_le
      hq hMu hMv
      (tendstoUniformlyOn_curry_floerJetCoeff ω hJ hH hJp hHp hxc hxp hux hdux)
      (tendstoUniformlyOn_curry_floerJetCoeff ω hJ hH hJp hHp hxc hxp hvx hdvx) hDu hDv
  filter_upwards [eventually_ge_atTop R₀, ω.eventually_norm_floerSobolevOperator_preglue_sub_le
    (q := q) hJ hH hJp hHp hx hxp hu hv hux hdux hvx hdvx hMu hMv hε] with R hR hS
  simpa only [floerSobolevOperator_def] using hR₀ R hR _ hS

/-- **The kernel along the pre-glued map of a regular broken trajectory.** Let `J` be a `C¹` family
of endomorphisms and `H` a `C²` Hamiltonian, both of period one in `t`, and let `x` be an orbit of
`X_{H_t}` of period one. Let `u` and `v` be `C¹` maps converging to `x` in `C¹`, uniformly in `t`,
as `s → +∞` and as `s → -∞` respectively, along which the coefficients of the linearized operators
of the datum `K = H_t dt` are essentially bounded. Suppose that the realizations `D_u` and `D_v` of
these operators, from `W^{1,q}(ℝ × S¹, V)` to `L^q(ℝ × S¹, V)` for a finite exponent `1 ≤ q`, have
bounded linear right inverses and finite-dimensional kernels, as they do along regular Floer
trajectories between nondegenerate orbits. Then for every large gluing parameter `R` the kernel of
the realization `D_{w_R}` along the pre-glued map `w_R` is finite-dimensional, and
`dim ker D_{w_R} = dim ker D_u + dim ker D_v`. The operator `D_{w_R}` is then onto
(`TauCeti.SymplecticForm.eventually_surjective_floerSobolevOperator_preglue`), so its kernel is the
tangent space that the glued solutions near `w_R` are modelled on. -/
theorem eventually_finiteDimensional_and_finrank_ker_floerSobolevOperator_preglue
    (ω : SymplecticForm V) (hq : q ≠ ∞) (hJ : ContDiff ℝ 1 (uncurry J))
    (hH : ContDiff ℝ 2 (uncurry H)) (hJp : Periodic J 1) (hHp : Periodic H 1)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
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
    {Qu Qv : Lp V q stripMeasure →L[ℝ] W1p V q}
    (hQu : (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).comp Qu =
      ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v).comp Qv =
      ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ
      (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).ker]
    [FiniteDimensional ℝ
      (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v).ker] :
    ∀ᶠ R in atTop,
      FiniteDimensional ℝ (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0)
          (fun p ↦ H p.2) (preglue x u v R)).ker ∧
        Module.finrank ℝ (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
            (preglue x u v R)).ker =
          Module.finrank ℝ (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
              u).ker +
            Module.finrank ℝ (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
              v).ker := by
  -- A right inverse makes each piece onto, hence Fredholm of index the dimension of its kernel.
  have hsu : Surjective (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0)
      (fun p ↦ H p.2) u) := surjective_of_comp_eq_id hQu
  have hsv : Surjective (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0)
      (fun p ↦ H p.2) v) := surjective_of_comp_eq_id hQv
  filter_upwards [ω.eventually_isFredholm_and_index_floerSobolevOperator_preglue hq hJ hH hJp hHp
    hx hxp hu hv hux hdux hvx hdvx hMu hMv (IsFredholm.of_surjective hsu)
    (IsFredholm.of_surjective hsv),
    ω.eventually_surjective_floerSobolevOperator_preglue hJ hH hJp hHp hx hxp hu hv hux hdux hvx
      hdvx hQu hQv] with R ⟨hF, hind⟩ hs
  -- The index of the onto operator along `w_R` is the dimension of its kernel.
  have := hF.finite_ker
  refine ⟨this, ?_⟩
  rw [index_of_surjective _ hs, index_of_surjective _ hsu, index_of_surjective _ hsv] at hind
  exact_mod_cast hind

section Kernel

variable {S₁ S₂ : Type*} [NormedAddCommGroup S₁] [NormedSpace ℝ S₁] [NormedAddCommGroup S₂]
  [NormedSpace ℝ S₂]

/-- **The kernel along the pre-glued map.** Under the hypotheses of
`TauCeti.SymplecticForm.eventually_exists_rightInverse_coprod_floerSobolevOperator_preglue` on
`W^{1,q}`, for a finite exponent `1 ≤ q`, suppose that the stabilized operators
`(ξ, σ) ↦ D_u ξ + ι₁ σ` and `(ξ, σ) ↦ D_v ξ + ι₂ σ` have finite-dimensional kernels `E₁` and
`E₂`; for regular trajectories the stabilizers can be the zero maps on the zero space
(`Sᵢ = Unit`), and then `Eᵢ` is a copy of the kernel of `D_u` or `D_v`. Let `A_R` be the
stabilized operator of the glued coefficient field and
`A'_R (ξ, σ₁, σ₂) = D_{w_R} ξ + j_R (σ₁, σ₂)` the stabilized operator along the pre-glued map
`w_R`. Then for every bound `C` and every large gluing parameter `R`, the kernel of `A'_R` is a
copy of `E₁ × E₂`: for right inverses `Q` of `A_R` and `Q'` of `A'_R`, both of norm at most `C`,
the linear map sending `k ∈ E₁ × E₂` to `p - Q' (A'_R p)`, where `p` is the element of the kernel
of `A_R` that the gluing map `TauCeti.StripSobolev.gluingKerMap` attaches to `k`, is a
bijection onto the kernel of `A'_R`.
Right inverses of `A_R` and `A'_R` with norms bounded independently of `R` exist
(`TauCeti.StripSobolev.exists_forall_ge_exists_rightInverse_coprod_jetOperator_gluedCoeff`,
`TauCeti.SymplecticForm.eventually_exists_rightInverse_coprod_floerSobolevOperator_preglue`).

The gluing map is a bijection onto the kernel of `A_R` for long necks
(`TauCeti.StripSobolev.exists_forall_ge_forall_gluingKerMap_bijective`). The operators `A_R`
and `A'_R` are close for long necks, so each kernel embeds into the other along the range of a right
inverse (`ContinuousLinearMap.projKerOfRightInverse_comp_ker_subtypeL_bijective`). -/
theorem eventually_forall_projKerOfRightInverse_gluingKerMap_bijective_preglue
    (ω : SymplecticForm V) (hq : q ≠ ∞)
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
    {ι₁ : S₁ →L[ℝ] Lp V q stripMeasure} {ι₂ : S₂ →L[ℝ] Lp V q stripMeasure} {T : ℝ}
    (hι₁ : ∀ σ, ∀ᵐ z ∂stripMeasure, T < z.1 → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ z ∂stripMeasure, z.1 < -T → ι₂ σ z = 0)
    {Q₁ : Lp V q stripMeasure →L[ℝ] W1p V q × S₁} {Q₂ : Lp V q stripMeasure →L[ℝ] W1p V q × S₂}
    (hQ₁ : ((ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).coprod
      ι₁).comp Q₁ = ContinuousLinearMap.id ℝ _)
    (hQ₂ : ((ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v).coprod
      ι₂).comp Q₂ = ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ
      ((ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).coprod ι₁).ker]
    [FiniteDimensional ℝ
      ((ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v).coprod ι₂).ker]
    (C : ℝ) :
    ∀ᶠ R in atTop,
      ∀ (Q : Lp V q stripMeasure →L[ℝ] W1p V q × (S₁ × S₂))
        (hQ : Function.RightInverse Q (((jetOperator q stripMeasure (uncurry (gluedCoeff
          (curry (ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u))
          (curry (ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v)) R))).comp
            (W1p V q).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)))
        (Q' : Lp V q stripMeasure →L[ℝ] W1p V q × (S₁ × S₂))
        (hQ' : Function.RightInverse Q' ((ω.floerSobolevOperator q (fun p ↦ J p.2)
          (fun _ _ ↦ 0) (fun p ↦ H p.2) (preglue x u v R)).coprod (gluedStabilizer ι₁ ι₂ R))),
        ‖Q‖ ≤ C → ‖Q'‖ ≤ C →
        Function.Bijective fun k ↦ ((ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0)
          (fun p ↦ H p.2) (preglue x u v R)).coprod (gluedStabilizer ι₁ ι₂ R)).projKerOfRightInverse
            Q' hQ' (gluingKerMap hQ k : W1p V q × (S₁ × S₂)) := by
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt
  -- For long necks the gluing map of the glued coefficient field is a bijection.
  have : FiniteDimensional ℝ (((jetOperator q stripMeasure
      (ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u)).comp
        (W1p V q).subtypeL).coprod ι₁).ker := by
    rw [← floerSobolevOperator_def ω q]
    infer_instance
  have : FiniteDimensional ℝ (((jetOperator q stripMeasure
      (ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v)).comp
        (W1p V q).subtypeL).coprod ι₂).ker := by
    rw [← floerSobolevOperator_def ω q]
    infer_instance
  obtain ⟨R₀, hR₀⟩ := exists_forall_ge_forall_gluingKerMap_bijective
    hq hMu hMv
    (tendstoUniformlyOn_curry_floerJetCoeff ω hJ hH hJp hHp hxc hxp hux hdux)
    (tendstoUniformlyOn_curry_floerJetCoeff ω hJ hH hJp hHp hxc hxp hvx hdvx) hι₁ hι₂
    (by rw [← floerSobolevOperator_def ω q]; exact hQ₁)
    (by rw [← floerSobolevOperator_def ω q]; exact hQ₂) C
  -- The stabilized operators along `w_R` and of the glued coefficient field are within
  -- `1 / (2 (|C| + 1))`, which is small against the bound `C` on the right inverses.
  filter_upwards [eventually_ge_atTop R₀, ω.eventually_norm_floerSobolevOperator_preglue_sub_le
    (q := q) hJ hH hJp hHp hx hxp hu hv hux hdux hvx hdvx hMu hMv
    (by positivity : 0 < 1 / (2 * (|C| + 1)))] with R hR hS Q hQ Q' hQ' hQn hQ'n
  have hδ := (norm_sub_rev (E := W1p V q × (S₁ × S₂) →L[ℝ] Lp V q stripMeasure) _ _).trans_le
    ((opNorm_coprod_sub_coprod_le _ _ (gluedStabilizer ι₁ ι₂ R)).trans hS)
  have hsmall {c δ : ℝ} (hc : c ≤ C) (hδ0 : 0 ≤ δ) (hδC : δ ≤ 1 / (2 * (|C| + 1))) :
      c * δ < 1 :=
    (mul_le_mul (hc.trans (le_abs_self C)) hδC hδ0 (abs_nonneg C)).trans_lt (by
      rw [mul_one_div, div_lt_one (by positivity)]
      linarith [abs_nonneg C])
  -- The kernel of the stabilized glued operator is finite-dimensional, as the image of `E₁ × E₂`.
  have hg := (hR₀ R hR).2 Q hQ hQn
  have := Module.Finite.of_surjective (gluingKerMap hQ).toLinearMap hg.2
  exact (projKerOfRightInverse_comp_ker_subtypeL_bijective hQ' hQ
    (hsmall hQ'n (norm_nonneg _) hδ) (hsmall hQn (norm_nonneg _) hδ)).comp hg

end Kernel

end Exponent

end RightInverse

end TauCeti.SymplecticForm
