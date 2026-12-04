/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Pregluing.Linearization
public import TauCeti.Geometry.Symplectic.Floer.Translation.Sobolev
import TauCeti.Analysis.Fredholm.Parametric
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Coprod

/-!
# The kernel along a pre-glued pair of index-one Floer trajectories

Let `(V, ω)` be a finite-dimensional symplectic vector space, `H_t` a `C²` Hamiltonian and
`J_t(y)` a `C¹` family of endomorphisms, both of period one in `t`, and let `u` and `v` be Floer
trajectories of the datum `K = H_t dt` forming a trajectory broken once at a one-periodic orbit
`x`: `u` converges to `x` as `s → +∞` and `v` as `s → -∞`. The Floer differential counts such
trajectories when they are regular of index one: the realizations `D_u` and `D_v` of the
linearized operators, from `W^{1,q}(ℝ × S¹, V)` to `L^q(ℝ × S¹, V)` for a finite exponent
`1 ≤ q`, are onto with index one. The kernel of each is then the line spanned by its infinitesimal
translation `∂s u` or `∂s v`
(`TauCeti.SymplecticForm.exists_ker_floerSobolevOperator_eq_span_singleton_of_index_eq_one`).

The gluing theorem parametrizes the Floer cylinders near the pre-glued map
`w_R = TauCeti.Floer.preglue x u v R` by the kernel of `D_{w_R}`
(`exists_pos_eventually_exists_rightInverse_ae_floer_preglue_add_sub_apply_eq`, in the namespace
`TauCeti.SymplecticForm`), and for long necks that kernel is a copy of the product of the kernels
of `D_u` and `D_v`
(`TauCeti.SymplecticForm.eventually_forall_projKerOfRightInverse_gluingKerMap_bijective_preglue`).
This file specializes it to index-one trajectories.

* **Dimension two.** For every large gluing parameter `R`, the kernel of `D_{w_R}` has dimension
  two (`TauCeti.SymplecticForm.eventually_finrank_ker_floerSobolevOperator_preglue_eq_two`). This
  is the dimension of the moduli space of Floer cylinders between the outer orbits of `u` and `v`
  near the broken trajectory: one direction for the gluing parameter, one for the translations.
* **The glued translations span it.** The pregluing of the kernels of the two pieces
  (`TauCeti.StripSobolev.gluingKerMap`), corrected along the range of a right inverse of `D_{w_R}`,
  sends the translation direction `∂s u` of the first piece and the translation direction `∂s v` of
  the second to two vectors spanning the kernel of `D_{w_R}`, for every large `R` and all right
  inverses of norm at most a given bound
  (`TauCeti.SymplecticForm.exists_eventually_ker_floerSobolevOperator_preglue_eq_span_pair`). The
  pregluing places the translates `∂s u(· + R, ·)` and `∂s v(· - R, ·)` on the two halves of the
  neck, cut off at its middle.

The two spanning vectors come from the translations of the two pieces separately. Their sum and
difference are the directions expected to correspond to the translation of the glued solutions and
to their gluing parameter `R`. That identification needs the dependence of the glued solutions on
`R`, and is not treated here.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on gluing index-one trajectories.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on the kernel of the linearized operator along
  the pre-glued map.
-/

public section

open Filter Set Function MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace TauCeti.SymplecticForm

open Floer CylinderSobolev
open StripSobolev (stripMeasure jet gluedStabilizer gluingKerMap)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : ℝ → V → V →L[ℝ] V} {H : ℝ → V → ℝ} {x : ℝ → V}
  {u v : ℝ × ℝ → V} {q : ℝ≥0∞} [Fact (1 ≤ q)]

/-- An onto realization of the linearized Floer operator with index one has a one-dimensional
kernel. -/
private theorem finrank_ker_floerSobolevOperator_eq_one {w : ℝ × ℝ → V}
    {Q : Lp V q stripMeasure →L[ℝ] W1p V q}
    (hQ : (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) w).comp Q =
      ContinuousLinearMap.id ℝ _)
    (hi : (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) w).index = 1) :
    Module.finrank ℝ
      (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) w).ker = 1 :=
  (finrank_ker_eq_iff_index_eq _ fun f ↦ ⟨Q f, by simpa using DFunLike.congr_fun hQ f⟩).2
    (by exact_mod_cast hi)

/-- **The kernel along the pre-glued map of index-one trajectories is two-dimensional.** Under
the hypotheses of
`TauCeti.SymplecticForm.eventually_finiteDimensional_and_finrank_ker_floerSobolevOperator_preglue`,
suppose that the onto realizations `D_u` and `D_v` from `W^{1,q}(ℝ × S¹, V)` to
`L^q(ℝ × S¹, V)` have index one, as along the trajectories counted by the Floer differential.
Then for every large gluing parameter `R` the kernel of the realization `D_{w_R}` along the
pre-glued map has dimension two. -/
theorem eventually_finrank_ker_floerSobolevOperator_preglue_eq_two (ω : SymplecticForm V)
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
    {Qu Qv : Lp V q stripMeasure →L[ℝ] W1p V q}
    (hQu : (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).comp Qu =
      ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v).comp Qv =
      ContinuousLinearMap.id ℝ _)
    (hiu : (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).index = 1)
    (hiv : (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v).index = 1) :
    ∀ᶠ R in atTop, Module.finrank ℝ (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0)
      (fun p ↦ H p.2) (preglue x u v R)).ker = 2 := by
  have hfu := finrank_ker_floerSobolevOperator_eq_one hQu hiu
  have hfv := finrank_ker_floerSobolevOperator_eq_one hQv hiv
  have : FiniteDimensional ℝ
      (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).ker :=
    .of_finrank_pos (by rw [hfu]; exact one_pos)
  have : FiniteDimensional ℝ
      (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v).ker :=
    .of_finrank_pos (by rw [hfv]; exact one_pos)
  filter_upwards [ω.eventually_finiteDimensional_and_finrank_ker_floerSobolevOperator_preglue hq
    hJ hH hJp hHp hx hxp hu hv hux hdux hvx hdvx hMu hMv hQu hQv] with R ⟨_, hrank⟩
  rw [hrank, hfu, hfv]

/-- Along a regular, nonstationary index-one trajectory `w`, the class of the jet of `∂s w` is a
nonzero element of `W^{1,q}` which, with the zero stabilizer on the zero space, lies in the
stabilized kernel of `D_w`, and that stabilized kernel is finite-dimensional. -/
private theorem exists_ne_zero_coprod_zero_apply_eq_zero (hq : q ≠ ∞)
    (hH : ContDiff ℝ 2 (uncurry H)) (hJ : ContDiff ℝ 1 (uncurry J)) {w : ℝ × ℝ → V}
    (hw : ContDiff ℝ 3 w) (hper : ∀ s t, w (s, t + 1) = w (s, t))
    (hF : ∀ z, ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) w z = 0)
    (hM : MemLp (ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) w) ∞
      stripMeasure)
    (hj : MemLp (jet fun z ↦ fderiv ℝ w z (1, 0)) q stripMeasure)
    (hne : ∃ z, fderiv ℝ w z (1, 0) ≠ 0) {Q : Lp V q stripMeasure →L[ℝ] W1p V q}
    (hQ : (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) w).comp Q =
      ContinuousLinearMap.id ℝ _)
    (hi : (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) w).index = 1) :
    ∃ ξ : W1p V q, ξ ≠ 0 ∧
      (ξ : Lp (V × V × V) q stripMeasure) = hj.toLp (jet fun z ↦ fderiv ℝ w z (1, 0)) ∧
      (((jetOperator q stripMeasure
        (ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) w)).comp
          (W1p V q).subtypeL).coprod (0 : Unit →L[ℝ] Lp V q stripMeasure)) (ξ, ()) = 0 ∧
      FiniteDimensional ℝ ((ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0)
        (fun p ↦ H p.2) w).coprod (0 : Unit →L[ℝ] Lp V q stripMeasure)).ker := by
  obtain ⟨ξ, hξ, hspan⟩ := exists_ker_floerSobolevOperator_eq_span_singleton_of_index_eq_one
    ω hq hH hJ hw hper hF hM hj hne
    (fun f ↦ ⟨Q f, by simpa using DFunLike.congr_fun hQ f⟩) hi
  have hf := finrank_ker_floerSobolevOperator_eq_one hQ hi
  have : FiniteDimensional ℝ
      (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) w).ker :=
    .of_finrank_pos (by rw [hf]; exact one_pos)
  -- `ξ` spans the one-dimensional kernel, so it is nonzero and lies in it.
  refine ⟨ξ, fun h ↦ ?_, hξ, ?_, finiteDimensional_ker_coprod _ _⟩
  · rw [hspan, h, Submodule.span_singleton_eq_bot.2 rfl, finrank_bot] at hf
    exact zero_ne_one hf
  · have h : ξ ∈ (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0)
        (fun p ↦ H p.2) w).ker := hspan ▸ Submodule.mem_span_singleton_self ξ
    rw [LinearMap.mem_ker, coe_coe, floerSobolevOperator_def] at h
    simpa using h

omit [FiniteDimensional ℝ V] in
/-- The glued stabilizer of the zero stabilizers vanishes, so the kernel of the stabilized operator
lies over the kernel of the operator. -/
private theorem fst_mem_ker_of_mem_ker_coprod_gluedStabilizer_zero
    {D : W1p V q →L[ℝ] Lp V q stripMeasure} {R : ℝ} {y : W1p V q × (Unit × Unit)}
    (hy : y ∈ (D.coprod (gluedStabilizer (0 : Unit →L[ℝ] Lp V q stripMeasure)
      (0 : Unit →L[ℝ] Lp V q stripMeasure) R)).ker) : y.1 ∈ D.ker := by
  rw [LinearMap.mem_ker, coe_coe, coprod_apply, StripSobolev.gluedStabilizer_zero, zero_apply,
    add_zero] at hy
  rw [LinearMap.mem_ker, coe_coe]
  exact hy

/-- **The glued translations span the kernel along the pre-glued map.** Under the hypotheses of
`TauCeti.SymplecticForm.eventually_finrank_ker_floerSobolevOperator_preglue_eq_two`, let `u` and
`v` be `C³` Floer trajectories of period one in `t`, not stationary, whose infinitesimal
translations `∂s u` and `∂s v` have jets in `L^q` on the strip. Stabilize `D_u` and `D_v` by the
zero map on the zero space, so that their stabilized kernels `E₁` and `E₂` are copies of their
kernels. Then there are `k_u ∈ E₁` and `k_v ∈ E₂`, the classes of the jets of `∂s u` and `∂s v`,
such that for every bound `C`, every large gluing parameter `R` and all right inverses `Q` of the
stabilized operator of the glued coefficient field and `Q'` of the stabilized operator along `w_R`
of norm at most `C`, the kernel of `D_{w_R}` is spanned by the two vectors `η_u` and `η_v`
obtained from `(k_u, 0)` and `(0, k_v)` by the gluing map `TauCeti.StripSobolev.gluingKerMap` of
`Q`, followed by the projection `ξ ↦ ξ - Q' (A'_R ξ)` onto the kernel along `w_R`. -/
theorem exists_eventually_ker_floerSobolevOperator_preglue_eq_span_pair (ω : SymplecticForm V)
    (hq : q ≠ ∞) (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H))
    (hJp : Periodic J 1) (hHp : Periodic H 1)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) (hu : ContDiff ℝ 3 u) (hv : ContDiff ℝ 3 v)
    (huper : ∀ s t, u (s, t + 1) = u (s, t)) (hvper : ∀ s t, v (s, t + 1) = v (s, t))
    (hFu : ∀ z, ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u z = 0)
    (hFv : ∀ z, ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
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
    (hju : MemLp (jet fun z ↦ fderiv ℝ u z (1, 0)) q stripMeasure)
    (hjv : MemLp (jet fun z ↦ fderiv ℝ v z (1, 0)) q stripMeasure)
    (hneu : ∃ z, fderiv ℝ u z (1, 0) ≠ 0) (hnev : ∃ z, fderiv ℝ v z (1, 0) ≠ 0)
    {Qu Qv : Lp V q stripMeasure →L[ℝ] W1p V q}
    (hQu : (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).comp Qu =
      ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v).comp Qv =
      ContinuousLinearMap.id ℝ _)
    (hiu : (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).index = 1)
    (hiv : (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v).index = 1)
    (C : ℝ) :
    ∃ (ku : (((jetOperator q stripMeasure
        (ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u)).comp
          (W1p V q).subtypeL).coprod (0 : Unit →L[ℝ] Lp V q stripMeasure)).ker)
      (kv : (((jetOperator q stripMeasure
        (ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v)).comp
          (W1p V q).subtypeL).coprod (0 : Unit →L[ℝ] Lp V q stripMeasure)).ker),
      (((ku : W1p V q × Unit).1 : Lp (V × V × V) q stripMeasure) =
          hju.toLp (jet fun z ↦ fderiv ℝ u z (1, 0))) ∧
        (((kv : W1p V q × Unit).1 : Lp (V × V × V) q stripMeasure) =
          hjv.toLp (jet fun z ↦ fderiv ℝ v z (1, 0))) ∧
      ∀ᶠ R in atTop,
        ∀ (Q : Lp V q stripMeasure →L[ℝ] W1p V q × (Unit × Unit))
          (hQ : Function.RightInverse Q (((jetOperator q stripMeasure (uncurry (gluedCoeff
            (curry (ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u))
            (curry (ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v)) R))).comp
              (W1p V q).subtypeL).coprod
                (gluedStabilizer (0 : Unit →L[ℝ] Lp V q stripMeasure) 0 R)))
          (Q' : Lp V q stripMeasure →L[ℝ] W1p V q × (Unit × Unit))
          (hQ' : Function.RightInverse Q' ((ω.floerSobolevOperator q (fun p ↦ J p.2)
            (fun _ _ ↦ 0) (fun p ↦ H p.2) (preglue x u v R)).coprod
              (gluedStabilizer (0 : Unit →L[ℝ] Lp V q stripMeasure) 0 R))),
          ‖Q‖ ≤ C → ‖Q'‖ ≤ C →
          (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
              (preglue x u v R)).ker =
            Submodule.span ℝ
              {(((ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
                  (preglue x u v R)).coprod (gluedStabilizer 0 0 R)).projKerOfRightInverse Q' hQ'
                    (gluingKerMap hQ (ku, 0) : W1p V q × (Unit × Unit)) :
                    W1p V q × (Unit × Unit)).1,
                (((ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
                  (preglue x u v R)).coprod (gluedStabilizer 0 0 R)).projKerOfRightInverse Q' hQ'
                    (gluingKerMap hQ (0, kv) : W1p V q × (Unit × Unit)) :
                    W1p V q × (Unit × Unit)).1} := by
  -- The translations of `u` and `v`, with the zero stabilizers, lie in the stabilized kernels.
  obtain ⟨ξu, hξu0, hξu, hmu, _⟩ := exists_ne_zero_coprod_zero_apply_eq_zero hq hH hJ hu huper hFu
    hMu hju hneu hQu hiu
  obtain ⟨ξv, hξv0, hξv, hmv, _⟩ := exists_ne_zero_coprod_zero_apply_eq_zero hq hH hJ hv hvper hFv
    hMv hjv hnev hQv hiv
  refine ⟨⟨(ξu, ()), LinearMap.mem_ker.2 hmu⟩, ⟨(ξv, ()), LinearMap.mem_ker.2 hmv⟩, hξu, hξv, ?_⟩
  filter_upwards [ω.eventually_finrank_ker_floerSobolevOperator_preglue_eq_two hq hJ hH hJp hHp
      hx hxp (hu.of_le (by norm_num)) (hv.of_le (by norm_num)) hux hdux hvx hdvx hMu hMv hQu hQv
      hiu hiv,
    ω.eventually_forall_projKerOfRightInverse_gluingKerMap_bijective_preglue hq hJ hH hJp hHp hx
      hxp (hu.of_le (by norm_num)) (hv.of_le (by norm_num)) hux hdux hvx hdvx hMu hMv
      (ι₁ := (0 : Unit →L[ℝ] Lp V q stripMeasure)) (ι₂ := (0 : Unit →L[ℝ] Lp V q stripMeasure))
      (T := 0) StripSobolev.ae_zero_apply_eq_zero StripSobolev.ae_zero_apply_eq_zero
      (Q₁ := Qu.prod (0 : Lp V q stripMeasure →L[ℝ] Unit))
      (Q₂ := Qv.prod (0 : Lp V q stripMeasure →L[ℝ] Unit)) (by rw [coprod_zero_comp_prod_zero, hQu])
      (by rw [coprod_zero_comp_prod_zero, hQv]) C]
    with R hrank hbij Q hQ Q' hQ' hQn hQ'n
  set A' := (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
    (preglue x u v R)).coprod (gluedStabilizer (0 : Unit →L[ℝ] Lp V q stripMeasure)
      (0 : Unit →L[ℝ] Lp V q stripMeasure) R)
  -- The kernel vectors along `w_R`, as a linear map on `E₁ × E₂`.
  obtain ⟨L, hL⟩ : ∃ L : _ →L[ℝ] W1p V q, ∀ k, L k = ((A'.projKerOfRightInverse Q' hQ'
      (gluingKerMap hQ k : W1p V q × (Unit × Unit)) : W1p V q × (Unit × Unit))).1 :=
    ⟨(ContinuousLinearMap.fst ℝ (W1p V q) (Unit × Unit)).comp (A'.ker.subtypeL.comp
      ((A'.projKerOfRightInverse Q' hQ').comp ((Submodule.subtypeL _).comp (gluingKerMap hQ)))),
      fun _ ↦ rfl⟩
  -- `L` is injective: it is the bijection onto the kernel of `A'_R` followed by the first
  -- projection, which is injective on `W1p V q × (Unit × Unit)`.
  have hinj : Injective L := fun k k' h ↦ by
    rw [hL, hL] at h
    exact (hbij Q hQ Q' hQ' hQn hQ'n).1 (Subtype.ext (Prod.ext h (Subsingleton.elim _ _)))
  -- The two kernel vectors are linearly independent, and they lie in the kernel of `D_{w_R}`.
  have hli : LinearIndependent ℝ ![L (⟨(ξu, ()), LinearMap.mem_ker.2 hmu⟩, 0),
      L (0, ⟨(ξv, ()), LinearMap.mem_ker.2 hmv⟩)] := by
    refine LinearIndependent.pair_iff.2 fun a b hab ↦ ?_
    rw [← map_smul, ← map_smul, ← map_add, ← map_zero L] at hab
    have hab' := hinj hab
    have h₁ := congrArg (fun k ↦ ((k.1 : W1p V q × Unit)).1) hab'
    have h₂ := congrArg (fun k ↦ ((k.2 : W1p V q × Unit)).1) hab'
    simp only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, zero_add, Prod.fst_zero,
      Submodule.coe_smul, ZeroMemClass.coe_zero] at h₁ h₂
    exact ⟨(smul_eq_zero.1 h₁).resolve_right hξu0, (smul_eq_zero.1 h₂).resolve_right hξv0⟩
  have hmem (k) : L k ∈ (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0)
      (fun p ↦ H p.2) (preglue x u v R)).ker := by
    rw [hL]
    exact fst_mem_ker_of_mem_ker_coprod_gluedStabilizer_zero (A'.projKerOfRightInverse Q' hQ'
      (gluingKerMap hQ k : W1p V q × (Unit × Unit))).property
  -- They span a plane in the two-dimensional kernel, hence all of it.
  have hrange := finrank_span_eq_card hli
  rw [Fintype.card_fin, Matrix.range_cons_cons_empty, hL, hL] at hrange
  have : FiniteDimensional ℝ (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0)
      (fun p ↦ H p.2) (preglue x u v R)).ker :=
    .of_finrank_pos (by rw [hrank]; exact two_pos)
  refine (Submodule.eq_of_le_of_finrank_eq ?_ (by rw [hrange, hrank])).symm
  rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff, ← hL, ← hL]
  exact ⟨hmem _, hmem _⟩

end TauCeti.SymplecticForm
