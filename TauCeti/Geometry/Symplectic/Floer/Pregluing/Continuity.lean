/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Pregluing
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Section
import TauCeti.Analysis.Sobolev.Cylinder.Holder
import TauCeti.Analysis.Sobolev.Cylinder.Regularity
import TauCeti.Analysis.Sobolev.Strip.Increment
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Newton

/-!
# Continuity of glued Floer cylinders in the gluing parameter

Let `(V, ω)` be a finite-dimensional symplectic vector space, `H_t` a Hamiltonian, `J_t(y)` a
family of endomorphisms and `x` a one-periodic orbit of `X_{H_t}`. Two Floer cylinders `u` and `v`
broken at `x` are pre-glued to `w_R = TauCeti.Floer.preglue x u v R`, and for large gluing
parameters `R` the map `w_R` is corrected to a solution `w_R + ξ_R` of the Floer equation by a small
section `ξ_R ∈ W^{1,q}(ℝ × S¹, V)`, `2 < q < ∞`. When `D_u` and `D_v` have kernels, for instance
when `u` and `v` are nonstationary, `D_{w_R}` has one too and the small solutions near `w_R` form a
family. A linear condition `ℓ_R ξ_R = 0` for which `(D_{w_R}, ℓ_R)` is invertible singles out one of
them. This file proves that the solutions so chosen depend continuously on `R`, in `W^{1,q}` and
uniformly on the plane.

## Main results

* **Pre-glued maps are Lipschitz in `R`.** The cutoffs of the pre-gluing do not depend on `R` and
  the orbit `x` cancels in `w_R - w_{R'}` (`TauCeti.Floer.preglue_sub_preglue`), so the translation
  estimate for `u` and `v` represents this difference by an element of `W^{1,q}` of norm at most
  `C |R - R'|` (`TauCeti.Floer.exists_W1p_ae_eq_jet_preglue_sub_preglue`).
* **Comparison of solutions for different gluing parameters.** If `w_R + ξ` and `w_{R'} + η` are
  weak solutions with `ξ` and `η` small, and `(D_{w_{R'}}, ℓ)` has a left inverse of norm at most
  `A`, then `‖ξ - η‖ ≤ 2 A ‖ℓ (ξ - η)‖ + C (1 + A ‖ℓ‖) |R - R'|`, with `C` and the size of the
  sections independent of `R` and `R'`
  (`TauCeti.SymplecticForm.exists_pos_exists_norm_sub_le_of_ae_floer_preglue_add`).
* **Continuity.** If `ℓ_R` is continuous in `R` in the operator norm and `(D_{w_R}, ℓ_R)` has left
  inverses bounded uniformly in `R`, then small weak solutions `w_R + ξ_R` with `ℓ_R ξ_R`
  continuous in `R` have `ξ_R` continuous in `R` in `W^{1,q}`
  (`TauCeti.SymplecticForm.exists_pos_continuousOn_of_ae_floer_preglue_add`), and then `w_R + ξ_R`
  is continuous in `R` for uniform convergence on the plane
  (`TauCeti.Floer.tendstoUniformly_preglue_add_continuousValue`).
* **Normalization at two points.** The conditions that `w_R + ξ_R` cross given hyperplanes at the
  points `zu - (R, 0)` and `zv + (R, 0)`, which move with the two halves of the neck, are continuous
  in `R` by the Hölder embedding of `W^{1,q}`
  (`TauCeti.CylinderSobolev.continuous_evalCLM_comp_continuousValue`), so the solutions they select
  are continuous in `R`
  (`TauCeti.SymplecticForm.exists_pos_continuousOn_of_ae_floer_preglue_add_of_eval_eq_zero`).

The comparison moves the solution `w_R + ξ` to the base map `w_{R'}`, where it is `w_{R'} + (ξ + δ)`
for the section `δ` representing `w_R - w_{R'}`, and applies the uniqueness half of the Newton
iteration (`TauCeti.SymplecticForm.one_sub_mul_norm_sub_le_norm_sub_sub_of_ae_floer_add`) with the
bounded linear map `y ↦ S (y, 0)`, for a left inverse `S` of `(D_{w_{R'}}, ℓ)`. The existence of the
solutions `w_R + ξ_R` and the bounds on the inverses of `(D_{w_R}, ℓ_R)` are hypotheses here.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on gluing Floer trajectories.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on the gluing map.
-/

public section

open Filter Set Function MeasureTheory Topology
open scoped ENNReal NNReal

namespace TauCeti

open CylinderSobolev (continuousValue coe_continuousValue_eq_of_ae_eq_jet toLp_jet_mem_W1p)
open StripSobolev (stripMeasure jet jet_apply eLpNorm_jet_smul_fst_le
  eLpNorm_jet_comp_add_sub_comp_add_le jet_add continuous_jet)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Floer

variable {x : ℝ → V} {u v : ℝ × ℝ → V}

/-- **The difference of two pre-glued maps** of the same maps does not see the orbit `x`: it is the
cut-off sum of the differences of the translates of `u` and `v`. -/
theorem preglue_sub_preglue (x : ℝ → V) (u v : ℝ × ℝ → V) (R R' : ℝ) (z : ℝ × ℝ) :
    preglue x u v R z - preglue x u v R' z =
      pregluingCutoff z.1 • (u (z + (R, 0)) - u (z + (R', 0))) +
        pregluingCutoff (-z.1) • (v (z - (R, 0)) - v (z - (R', 0))) := by
  rw [← sub_sub_sub_cancel_right _ _ (x z.2), preglue_sub, preglue_sub]
  simp only [smul_sub]
  abel

/-- The difference of two pre-glued maps of `Cⁿ` maps is `Cⁿ`, whatever the orbit `x`. -/
private theorem contDiff_preglue_sub_preglue {n : ℕ∞} (x : ℝ → V) (hu : ContDiff ℝ n u)
    (hv : ContDiff ℝ n v) (R R' : ℝ) :
    ContDiff ℝ n fun z ↦ preglue x u v R z - preglue x u v R' z := by
  simp only [preglue_sub_preglue]
  exact ((contDiff_pregluingCutoff.comp contDiff_fst).smul
    ((hu.comp (contDiff_id.add contDiff_const)).sub (hu.comp (contDiff_id.add contDiff_const)))).add
    ((contDiff_pregluingCutoff.comp contDiff_fst.neg).smul
      ((hv.comp (contDiff_id.sub contDiff_const)).sub (hv.comp (contDiff_id.sub contDiff_const))))

/-- The difference of two pre-glued maps of maps of period one in `t` has period one in `t`. -/
private theorem preglue_sub_preglue_add_one (x : ℝ → V)
    (hup : ∀ s, Periodic (fun t ↦ u (s, t)) 1) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (R R' s t : ℝ) : preglue x u v R (s, t + 1) - preglue x u v R' (s, t + 1) =
      preglue x u v R (s, t) - preglue x u v R' (s, t) := by
  simp only [preglue_sub_preglue, Prod.mk_add_mk, Prod.mk_sub_mk, add_zero, sub_zero, hup _ t,
    hvp _ t]

/-- The `L^q` norm on the strip of the jet of `w_R - w_{R'}` is at most
`(1 + B) (‖jet ∂s u‖_q + ‖jet ∂s v‖_q) |R - R'|`, for a bound `B` on the derivative of the cutoff:
the translation estimate for `u` and for `v`, multiplied by the cutoffs. -/
private theorem eLpNorm_jet_preglue_sub_preglue_le {q : ℝ≥0∞} (hq : 1 ≤ q) (x : ℝ → V)
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) {B : ℝ}
    (hB : ∀ s, |deriv pregluingCutoff s| ≤ B) (R R' : ℝ) :
    eLpNorm (jet fun z ↦ preglue x u v R z - preglue x u v R' z) q stripMeasure ≤
      ENNReal.ofReal (1 + B) * (eLpNorm (jet fun z ↦ fderiv ℝ u z (1, 0)) q stripMeasure +
        eLpNorm (jet fun z ↦ fderiv ℝ v z (1, 0)) q stripMeasure) * ‖R - R'‖ₑ := by
  have hρ : ContDiff ℝ 1 pregluingCutoff := contDiff_pregluingCutoff (n := 1)
  have hρ' : ContDiff ℝ 1 fun s ↦ pregluingCutoff (-s) := hρ.comp contDiff_neg
  have hρB (s : ℝ) : |pregluingCutoff s| + |deriv pregluingCutoff s| ≤ 1 + B :=
    add_le_add (abs_le.2 ⟨by linarith [pregluingCutoff_nonneg s], pregluingCutoff_le_one s⟩) (hB s)
  have hρ'B (s : ℝ) :
      |pregluingCutoff (-s)| + |deriv (fun s ↦ pregluingCutoff (-s)) s| ≤ 1 + B := by
    rw [deriv_comp_neg, abs_neg]
    exact hρB (-s)
  have hinc {f : ℝ × ℝ → V} (hf : ContDiff ℝ 2 f) (a b : ℝ) :
      ContDiff ℝ 1 fun z ↦ f (z + (a, 0)) - f (z + (b, 0)) :=
    ((hf.comp (contDiff_id.add contDiff_const)).sub
      (hf.comp (contDiff_id.add contDiff_const))).of_le one_le_two
  have hdu : ContDiff ℝ 1 fun z : ℝ × ℝ ↦
      pregluingCutoff z.1 • (u (z + (R, 0)) - u (z + (R', 0))) :=
    (hρ.comp contDiff_fst).smul (hinc hu R R')
  have hdv : ContDiff ℝ 1 fun z : ℝ × ℝ ↦
      pregluingCutoff (-z.1) • (v (z + (-R, 0)) - v (z + (-R', 0))) :=
    (hρ'.comp contDiff_fst).smul (hinc hv (-R) (-R'))
  have hd : (fun z ↦ preglue x u v R z - preglue x u v R' z) =
      (fun z ↦ pregluingCutoff z.1 • (u (z + (R, 0)) - u (z + (R', 0)))) +
        fun z ↦ pregluingCutoff (-z.1) • (v (z + (-R, 0)) - v (z + (-R', 0))) := by
    funext z
    simp only [preglue_sub_preglue, Pi.add_apply, sub_eq_add_neg z, Prod.neg_mk, neg_zero]
  have h₁ := (eLpNorm_jet_smul_fst_le hρ hρB (hinc hu R R') q).trans
    (mul_le_mul_right (eLpNorm_jet_comp_add_sub_comp_add_le hu hq R R') _)
  have h₂ := (eLpNorm_jet_smul_fst_le hρ' hρ'B (hinc hv (-R) (-R')) q).trans
    (mul_le_mul_right (eLpNorm_jet_comp_add_sub_comp_add_le hv hq (-R) (-R')) _)
  rw [show -R - -R' = -(R - R') by ring, eNorm_neg] at h₂
  rw [hd, jet_add (hdu.differentiable one_ne_zero) (hdv.differentiable one_ne_zero)]
  refine (eLpNorm_add_le hq).trans ((add_le_add h₁ h₂).trans_eq ?_)
  ring

/-- **Pre-glued maps are Lipschitz in the gluing parameter in `W^{1,q}`.** Let `1 ≤ q < ∞`, and let
`u` and `v` be of class `C²` and of period one in `t`, with the jets of `∂s u` and `∂s v` in `L^q`
of the strip. Then there is a constant `C` such that for all gluing parameters `R` and `R'` the
jet of the difference `w_R - w_{R'}` of the pre-glued maps represents an element of
`W^{1,q}(ℝ × S¹, V)` of norm at most `C |R - R'|`. The pre-glued maps themselves need not lie in
`W^{1,q}`. -/
theorem exists_W1p_ae_eq_jet_preglue_sub_preglue {q : ℝ≥0∞} [Fact (1 ≤ q)] (hqt : q ≠ ∞)
    (x : ℝ → V) (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hup : ∀ s, Periodic (fun t ↦ u (s, t)) 1) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hju : MemLp (jet fun z ↦ fderiv ℝ u z (1, 0)) q stripMeasure)
    (hjv : MemLp (jet fun z ↦ fderiv ℝ v z (1, 0)) q stripMeasure) :
    ∃ C : ℝ≥0, ∀ R R' : ℝ, ∃ δ : CylinderSobolev.W1p V q,
      (δ : Lp (V × V × V) q stripMeasure) =ᵐ[stripMeasure]
          jet (fun z ↦ preglue x u v R z - preglue x u v R' z) ∧
        ‖δ‖ ≤ C * |R - R'| := by
  have hq : (1 : ℝ≥0∞) ≤ q := Fact.out
  obtain ⟨B, hB⟩ := exists_abs_deriv_pregluingCutoff_le
  set C : ℝ≥0∞ := ENNReal.ofReal (1 + B) *
    (eLpNorm (jet fun z ↦ fderiv ℝ u z (1, 0)) q stripMeasure +
      eLpNorm (jet fun z ↦ fderiv ℝ v z (1, 0)) q stripMeasure)
  have hC : C ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.2 ⟨hju.eLpNorm_ne_top, hjv.eLpNorm_ne_top⟩)
  refine ⟨C.toNNReal, fun R R' ↦ ?_⟩
  have hle := eLpNorm_jet_preglue_sub_preglue_le hq x hu hv hB R R'
  have hfin : C * ‖R - R'‖ₑ ≠ ∞ := ENNReal.mul_ne_top hC eNorm_ne_top
  have hj := (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hq).ne').2
    (hle.trans_lt hfin.lt_top)
  refine ⟨⟨hj.toLp _, toLp_jet_mem_W1p hqt (contDiff_preglue_sub_preglue (n := 2) x hu hv R R')
    (preglue_sub_preglue_add_one x hup hvp R R') hj⟩, hj.coeFn_toLp, ?_⟩
  rw [← Submodule.norm_coe, Submodule.coe_mk, Lp.norm_toLp]
  refine (ENNReal.toReal_mono hfin hle).trans_eq ?_
  rw [ENNReal.toReal_mul, toReal_eNorm, Real.norm_eq_abs]
  rfl

/-- **Convergence of the corrections gives uniform convergence of the corrected pre-glued maps.**
Let `2 < q < ∞`, and let `u` and `v` be as in
`TauCeti.Floer.exists_W1p_ae_eq_jet_preglue_sub_preglue`. If sections
`ξ_R ∈ W^{1,q}` converge to `ξ₀` in `W^{1,q}` as `R → R₀`, along any filter, then the maps
`w_R + ξ_R`, read through the continuous representatives, converge to `w_{R₀} + ξ₀` uniformly on
the whole plane. -/
theorem tendstoUniformly_preglue_add_continuousValue [CompleteSpace V] {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq : 2 < q) (hqt : q ≠ ∞) (x : ℝ → V) (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hup : ∀ s, Periodic (fun t ↦ u (s, t)) 1) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hju : MemLp (jet fun z ↦ fderiv ℝ u z (1, 0)) q stripMeasure)
    (hjv : MemLp (jet fun z ↦ fderiv ℝ v z (1, 0)) q stripMeasure) {l : Filter ℝ} {R₀ : ℝ}
    (hl : l ≤ 𝓝 R₀) {ξ : ℝ → CylinderSobolev.W1p V q} {ξ₀ : CylinderSobolev.W1p V q}
    (hξ : Tendsto ξ l (𝓝 ξ₀)) :
    TendstoUniformly (fun R z ↦ preglue x u v R z + continuousValue q (ξ R) z)
      (fun z ↦ preglue x u v R₀ z + continuousValue q ξ₀ z) l := by
  obtain ⟨C, hC⟩ := exists_W1p_ae_eq_jet_preglue_sub_preglue hqt x hu hv hup hvp hju hjv
  choose δ hδ hδn using hC
  have hcv (R : ℝ) (z : ℝ × ℝ) :
      continuousValue q (δ R R₀) z = preglue x u v R z - preglue x u v R₀ z :=
    congrFun (coe_continuousValue_eq_of_ae_eq_jet hq hqt
      (contDiff_preglue_sub_preglue (n := 2) x hu hv R R₀).continuous
      (preglue_sub_preglue_add_one x hup hvp R R₀) (δ R R₀) (hδ R R₀)) z
  have hδ0 : Tendsto (fun R ↦ δ R R₀) l (𝓝 0) := by
    refine squeeze_zero_norm (fun R ↦ hδn R R₀) ?_
    have h : Tendsto (fun R : ℝ ↦ C * |R - R₀|) (𝓝 R₀) (𝓝 (C * |R₀ - R₀|)) := by
      exact (continuous_const.mul (continuous_id.sub continuous_const).abs).tendsto _
    rw [sub_self, abs_zero, mul_zero] at h
    exact h.mono_left hl
  have hsum := ((continuousValue (V := V) q).continuous.tendsto _).comp (hξ.add hδ0)
  rw [add_zero, Metric.tendsto_nhds] at hsum
  refine Metric.tendstoUniformly_iff.2 fun ε hε ↦ (hsum ε hε).mono fun R hR z ↦ ?_
  have hz := (BoundedContinuousFunction.dist_coe_le_dist z).trans_lt hR
  rw [Function.comp_apply, map_add, add_apply, hcv] at hz
  rw [dist_comm, ← dist_add_left (preglue x u v R₀ z)] at hz
  convert hz using 2
  abel

end Floer

/-- A bounded family `ξ_R`, `R ∈ I`, is continuous when `ℓ_R` and `ℓ_R ξ_R` are, for bounded linear
maps `ℓ_R`, and `ξ_R - ξ_{R₀}` is controlled by its value under `ℓ_{R₀}` and by `|R - R₀|`. -/
private theorem continuousOn_of_norm_sub_le {X F : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F] {ℓ : ℝ → X →L[ℝ] F} {ξ : ℝ → X}
    {I : Set ℝ} {a r : ℝ} {b : ℝ → ℝ} (ha : 0 ≤ a) (hℓ : ContinuousOn ℓ I)
    (hξr : ∀ R ∈ I, ‖ξ R‖ ≤ r) (hℓξ : ContinuousOn (fun R ↦ ℓ R (ξ R)) I)
    (h : ∀ R ∈ I, ∀ R₀ ∈ I,
      ‖ξ R - ξ R₀‖ ≤ 2 * (a * ‖ℓ R₀ (ξ R - ξ R₀)‖) + b R₀ * |R - R₀|) :
    ContinuousOn ξ I := fun R₀ hR₀ ↦ by
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h₁ := (tendsto_iff_norm_sub_tendsto_zero.1 (hℓ R₀ hR₀)).mul_const r
  have h₂ := tendsto_iff_norm_sub_tendsto_zero.1 (hℓξ R₀ hR₀)
  have h₃ : Tendsto (fun R ↦ |R - R₀|) (𝓝[I] R₀) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_id.mono_left nhdsWithin_le_nhds)
  have hlim := (((h₁.add h₂).const_mul a).const_mul 2).add (h₃.const_mul (b R₀))
  simp only [zero_mul, add_zero, mul_zero] at hlim
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with R hR
  refine (h R hR R₀ hR₀).trans ?_
  have hsplit : ℓ R₀ (ξ R - ξ R₀) = -((ℓ R - ℓ R₀) (ξ R)) + (ℓ R (ξ R) - ℓ R₀ (ξ R₀)) := by
    rw [map_sub, sub_apply]
    abel
  have hle : ‖ℓ R₀ (ξ R - ξ R₀)‖ ≤ ‖ℓ R - ℓ R₀‖ * r + ‖ℓ R (ξ R) - ℓ R₀ (ξ R₀)‖ := by
    rw [hsplit]
    exact norm_add_le_of_le ((norm_neg _).trans_le
      ((ℓ R - ℓ R₀).le_opNorm_of_le (hξr R hR))) le_rfl
  gcongr

/-- A left inverse `S` of `(D, ℓ)` recovers `x` from `D x` and `ℓ x`: with `Q y = S (y, 0)`, which
has norm at most `‖S‖`, the component `x - Q (D x)` is `S (0, ℓ x)`. -/
private theorem exists_clm_sub_apply_eq_of_comp_prod_eq_id {X Y F : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {D : X →L[ℝ] Y} {ℓ : X →L[ℝ] F} {S : Y × F →L[ℝ] X}
    (hS : S.comp (D.prod ℓ) = ContinuousLinearMap.id ℝ X) :
    ∃ Q : Y →L[ℝ] X, ‖Q‖ ≤ ‖S‖ ∧ ∀ x, x - Q (D x) = S (0, ℓ x) := by
  refine ⟨S.comp (ContinuousLinearMap.inl ℝ Y F), ?_, fun x ↦ ?_⟩
  · exact (S.opNorm_comp_le _).trans (mul_le_of_le_one_right (norm_nonneg _)
      (ContinuousLinearMap.norm_inl_le_one ℝ Y F))
  · have h : S (D x, ℓ x) = x := congr($hS x)
    calc x - S (D x, 0) = S (D x, ℓ x) - S (D x, 0) := by rw [h]
      _ = S (0, ℓ x) := by rw [← map_sub]; simp

namespace SymplecticForm

open Floer

variable [FiniteDimensional ℝ V] {J : ℝ → V → V →L[ℝ] V} {H : ℝ → V → ℝ} {x : ℝ → V}
  {u v : ℝ × ℝ → V} {q : ℝ≥0∞} [Fact (1 ≤ q)]

/-- **Moving the base map of a weak solution.** If `δ ∈ W^{1,q}` represents `w - w'`, then
`w' + (ξ + δ)` is a weak solution of the Floer equation when `w + ξ` is. -/
private theorem ae_floer_add_of_ae_eq_jet_sub (ω : SymplecticForm V) (hq : 2 < q) (hqt : q ≠ ∞)
    {w w' : ℝ × ℝ → V} (hw : Differentiable ℝ w) (hw' : Differentiable ℝ w')
    (hp : ∀ s t, w (s, t + 1) - w' (s, t + 1) = w (s, t) - w' (s, t))
    {δ ξ : CylinderSobolev.W1p V q}
    (hδ : (δ : Lp (V × V × V) q stripMeasure) =ᵐ[stripMeasure] jet fun z ↦ w z - w' z)
    (hξ : ∀ᵐ z ∂stripMeasure,
      fderiv ℝ w z (1, 0) + ((ξ : Lp (V × V × V) q stripMeasure) z).2.1 +
        J z.2 (w z + continuousValue q ξ z)
          (fderiv ℝ w z (0, 1) + ((ξ : Lp (V × V × V) q stripMeasure) z).2.2 -
            ω.hamiltonianVectorField (H z.2) (w z + continuousValue q ξ z)) = 0) :
    ∀ᵐ z ∂stripMeasure,
      fderiv ℝ w' z (1, 0) +
          (((ξ + δ : CylinderSobolev.W1p V q) : Lp (V × V × V) q stripMeasure) z).2.1 +
        J z.2 (w' z + continuousValue q (ξ + δ) z)
          (fderiv ℝ w' z (0, 1) +
              (((ξ + δ : CylinderSobolev.W1p V q) : Lp (V × V × V) q stripMeasure) z).2.2 -
            ω.hamiltonianVectorField (H z.2) (w' z + continuousValue q (ξ + δ) z)) = 0 := by
  have hcv := coe_continuousValue_eq_of_ae_eq_jet hq hqt (hw.continuous.sub hw'.continuous) hp δ hδ
  filter_upwards [hξ, hδ, CylinderSobolev.coeFn_W1p_add ξ δ] with z hz hδz hadd
  have h0 : w' z + continuousValue q (ξ + δ) z = w z + continuousValue q ξ z := by
    rw [map_add, add_apply, congrFun hcv z, Pi.sub_apply]
    abel
  rw [h0, hadd, hδz, jet_apply]
  simp only [fderiv_fun_sub (hw z) (hw' z), sub_apply, Prod.snd_add, Prod.fst_add]
  have hadd' (a b c : V) : a + (b + (c - a)) = c + b := by abel
  rw [hadd', hadd', hz]

/-- **Two weak solutions near one map are compared through a constraint.** Under the bounds on the
data of `TauCeti.SymplecticForm.exists_eventually_exists_mem_range_ae_floer_preglue_add`, let `w` be
a continuous map with `∂t w` bounded by `B'`, let `S`, of norm at most `A`, be a left inverse of
`(D_w, ℓ)`, and let `Λ ≥ ‖e‖ (2 K + M B' + N)`. If `w + ξ` and `w + η` are weak solutions with
`‖ξ‖, ‖η‖ ≤ r` and `2 A Λ r ≤ 1`, then `‖ξ - η‖ ≤ 2 A ‖ℓ (ξ - η)‖`. -/
private theorem norm_sub_le_of_ae_floer_add_of_comp_prod_eq_id (ω : SymplecticForm V)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (hq : 2 < q) (hqt : q ≠ ∞)
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) {C₀ : ℝ} {K L M N : ℝ≥0}
    (hJC : ∀ t y, ‖J t y‖ ≤ C₀) (hJ'K : ∀ t y, ‖fderiv ℝ (J t) y‖ ≤ K)
    (hJ'L : ∀ t, LipschitzWith M (fderiv ℝ (J t)))
    (hG'K : ∀ z y,
      ‖fderiv ℝ (ω.floerZerothOrder (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) z) y‖ ≤ L)
    (hG'L : ∀ z, LipschitzWith N
      (fderiv ℝ (ω.floerZerothOrder (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) z)))
    {w : ℝ × ℝ → V} (hw : Continuous w) {B' : ℝ} (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B')
    {ℓ : CylinderSobolev.W1p V q →L[ℝ] F}
    {S : Lp V q stripMeasure × F →L[ℝ] CylinderSobolev.W1p V q}
    (hS : S.comp ((ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) w).prod
      ℓ) = ContinuousLinearMap.id ℝ _) {A Λ r : ℝ} (hSA : ‖S‖ ≤ A)
    (hΛ : ‖continuousValue (V := V) q‖ * (2 * K + M * B' + N) ≤ Λ) (hr : 2 * (A * Λ * r) ≤ 1)
    {ξ η : CylinderSobolev.W1p V q} (hξr : ‖ξ‖ ≤ r) (hηr : ‖η‖ ≤ r)
    (hξ : ∀ᵐ z ∂stripMeasure,
      fderiv ℝ w z (1, 0) + ((ξ : Lp (V × V × V) q stripMeasure) z).2.1 +
        J z.2 (w z + continuousValue q ξ z)
          (fderiv ℝ w z (0, 1) + ((ξ : Lp (V × V × V) q stripMeasure) z).2.2 -
            ω.hamiltonianVectorField (H z.2) (w z + continuousValue q ξ z)) = 0)
    (hη : ∀ᵐ z ∂stripMeasure,
      fderiv ℝ w z (1, 0) + ((η : Lp (V × V × V) q stripMeasure) z).2.1 +
        J z.2 (w z + continuousValue q η z)
          (fderiv ℝ w z (0, 1) + ((η : Lp (V × V × V) q stripMeasure) z).2.2 -
            ω.hamiltonianVectorField (H z.2) (w z + continuousValue q η z)) = 0) :
    ‖ξ - η‖ ≤ 2 * (A * ‖ℓ (ξ - η)‖) := by
  obtain ⟨hJd, hGd, ⟨hJc, hGc, hJ'c, hG'c⟩, hX⟩ := ω.floerData_of_contDiff hJ hH
  obtain ⟨Q, hQ, hQS⟩ := exists_clm_sub_apply_eq_of_comp_prod_eq_id hS
  have hiff := ae_floer_add_iff (ω := ω) (J := fun p : ℝ × ℝ ↦ J p.2)
    (Ks := fun _ _ ↦ 0) (Kt := fun p ↦ H p.2) (w := w) (p := q) (μ := stripMeasure)
    (e := continuousValue q)
  simp only [hamiltonianVectorField_const, Pi.zero_apply, sub_zero] at hiff
  have h := one_sub_mul_norm_sub_le_norm_sub_sub_of_ae_floer_add (ω := ω)
    (J' := fun z y ↦ fderiv ℝ (J z.2) y)
    (G' := fun z y ↦ fderiv ℝ
      (ω.floerZerothOrder (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) z) y)
    hq hqt hJc hGc hJ'c hG'c hw.aestronglyMeasurable hwB (fun z y ↦ hJC z.2 y) hJd
    (fun z y ↦ hJ'K z.2 y) (fun z ↦ hJ'L z.2) hGd hG'K hG'L
    (fun _ ↦ by simp [hamiltonianVectorField_const]) (fun z ↦ (hX z (w z)).2) Q hξr hηr
    ((hiff ξ).2 hξ) ((hiff η).2 hη)
  -- The kernel components differ by `S (0, ℓ (ξ - η))`.
  have hS0 : ‖(ξ - Q (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) w ξ)) -
      (η - Q (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) w η))‖ ≤
        A * ‖ℓ (ξ - η)‖ := by
    rw [hQS, hQS, ← map_sub, Prod.mk_sub_mk, sub_zero, ← map_sub]
    refine (S.le_of_opNorm_le hSA _).trans_eq ?_
    rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
  have hr0 : 0 ≤ r := (norm_nonneg ξ).trans hξr
  have hB' : 0 ≤ B' := (norm_nonneg _).trans (hwB 0)
  have hQΛ : ‖Q‖ * (‖continuousValue (V := V) q‖ * (2 * K + M * B' + N)) * r ≤ A * Λ * r := by
    have hA : 0 ≤ A := (norm_nonneg S).trans hSA
    gcongr
    exact hQ.trans hSA
  nlinarith [norm_nonneg (ξ - η), h.trans hS0]

/-- **Weak solutions near two pre-glued maps are compared through a constraint.** Let `2 < q < ∞`.
Let `J` be a `C¹` family of endomorphisms and `H` a `C²` Hamiltonian, with `J`, its derivative
`∂_y J` and the derivative `∂_y G` of the zeroth-order term `G = -J X_H` of the Floer operator of
the datum `K = H_t dt` bounded, and `∂_y J` and `∂_y G` Lipschitz in `y`, uniformly in the other
variables. Let `x` be a one-periodic orbit of `X_{H_t}`, and let `u` and `v` be maps of class `C²`
and of period one in `t`, with bounded `t`-derivatives and with the jets of `∂s u` and `∂s v` in
`L^q` of the strip.

Then for every `A` there are `r > 0` and `C` such that the following holds for all gluing parameters
`R` and `R'`. Let `w_R + ξ` and `w_{R'} + η` be weak solutions of the Floer equation, with
`ξ, η ∈ W^{1,q}` of norm at most `r`, and let `ℓ` be a bounded linear map on `W^{1,q}` such that
`(D_{w_{R'}}, ℓ)` has a left inverse of norm at most `A`. Then
`‖ξ - η‖ ≤ 2 A ‖ℓ (ξ - η)‖ + C (1 + A ‖ℓ‖) |R - R'|`.

For `R = R'` this says that the weak solutions near `w_R` are determined by the value of `ℓ`. -/
theorem exists_pos_exists_norm_sub_le_of_ae_floer_preglue_add (ω : SymplecticForm V)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (hq : 2 < q) (hqt : q ≠ ∞)
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) {C₀ : ℝ} {K L M N : ℝ≥0}
    (hJC : ∀ t y, ‖J t y‖ ≤ C₀) (hJ'K : ∀ t y, ‖fderiv ℝ (J t) y‖ ≤ K)
    (hJ'L : ∀ t, LipschitzWith M (fderiv ℝ (J t)))
    (hG'K : ∀ z y,
      ‖fderiv ℝ (ω.floerZerothOrder (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) z) y‖ ≤ L)
    (hG'L : ∀ z, LipschitzWith N
      (fderiv ℝ (ω.floerZerothOrder (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) z)))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hxp : Periodic x 1)
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hup : ∀ s, Periodic (fun t ↦ u (s, t)) 1) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) {B : ℝ}
    (huB : ∀ z, ‖fderiv ℝ u z (0, 1)‖ ≤ B) (hvB : ∀ z, ‖fderiv ℝ v z (0, 1)‖ ≤ B)
    (hju : MemLp (jet fun z ↦ fderiv ℝ u z (1, 0)) q stripMeasure)
    (hjv : MemLp (jet fun z ↦ fderiv ℝ v z (1, 0)) q stripMeasure) (A : ℝ≥0) :
    ∃ r > 0, ∃ C : ℝ≥0, ∀ (R R' : ℝ) (ℓ : CylinderSobolev.W1p V q →L[ℝ] F)
      (S : Lp V q stripMeasure × F →L[ℝ] CylinderSobolev.W1p V q),
      S.comp ((ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
          (preglue x u v R')).prod ℓ) = ContinuousLinearMap.id ℝ _ → ‖S‖ ≤ A →
      ∀ ξ η : CylinderSobolev.W1p V q, ‖ξ‖ ≤ r → ‖η‖ ≤ r →
        (∀ᵐ z ∂stripMeasure,
          fderiv ℝ (preglue x u v R) z (1, 0) +
              ((ξ : Lp (V × V × V) q stripMeasure) z).2.1 +
            J z.2 (preglue x u v R z + continuousValue q ξ z)
              (fderiv ℝ (preglue x u v R) z (0, 1) +
                  ((ξ : Lp (V × V × V) q stripMeasure) z).2.2 -
                ω.hamiltonianVectorField (H z.2)
                  (preglue x u v R z + continuousValue q ξ z)) = 0) →
        (∀ᵐ z ∂stripMeasure,
          fderiv ℝ (preglue x u v R') z (1, 0) +
              ((η : Lp (V × V × V) q stripMeasure) z).2.1 +
            J z.2 (preglue x u v R' z + continuousValue q η z)
              (fderiv ℝ (preglue x u v R') z (0, 1) +
                  ((η : Lp (V × V × V) q stripMeasure) z).2.2 -
                ω.hamiltonianVectorField (H z.2)
                  (preglue x u v R' z + continuousValue q η z)) = 0) →
        ‖ξ - η‖ ≤ 2 * (A * ‖ℓ (ξ - η)‖) + C * (1 + A * ‖ℓ‖) * |R - R'| := by
  obtain ⟨B', hB'⟩ := ω.exists_forall_norm_fderiv_preglue_apply_le (hH.of_le one_le_two) hx hxp
    (hu.differentiable two_ne_zero) (hv.differentiable two_ne_zero) huB hvB
  obtain ⟨C, hC⟩ := exists_W1p_ae_eq_jet_preglue_sub_preglue hqt x hu hv hup hvp hju hjv
  have hB'0 : 0 ≤ B' := (norm_nonneg _).trans (hB' 0 0)
  set Λ := ‖continuousValue (V := V) q‖ * (2 * K + M * B' + N)
  set r := 1 / (4 * A * Λ + 1) with hr
  have hr0 : 0 < r := by positivity
  have hAr : 2 * (A * Λ * (r + r)) ≤ 1 := by
    have : 2 * (A * Λ * (r + r)) = 4 * A * Λ / (4 * A * Λ + 1) := by rw [hr]; ring
    rw [this]
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  have hw (R : ℝ) : Differentiable ℝ (preglue x u v R) :=
    differentiable_preglue (fun t ↦ (hx t).differentiableAt) (hu.differentiable two_ne_zero)
      (hv.differentiable two_ne_zero)
  refine ⟨r, hr0, 2 * C, fun R R' ℓ S hS hSA ξ η hξr hηr hξ hη ↦ ?_⟩
  obtain ⟨δ, hδ, hδC⟩ := hC R R'
  push_cast
  rcases le_total ‖δ‖ r with hδr | hδr
  · -- `w_{R'} + (ξ + δ)` is the same weak solution as `w_R + ξ`: compare it with `w_{R'} + η`.
    have h := ω.norm_sub_le_of_ae_floer_add_of_comp_prod_eq_id hq hqt hJ hH hJC hJ'K hJ'L hG'K
      hG'L (hw R').continuous (hB' R') hS hSA le_rfl hAr
      ((norm_add_le ξ δ).trans (add_le_add hξr hδr)) (hηr.trans (by linarith))
      (ω.ae_floer_add_of_ae_eq_jet_sub hq hqt (hw R) (hw R')
        (preglue_sub_preglue_add_one x hup hvp R R') hδ hξ) hη
    have hs : ξ + δ - η = (ξ - η) + δ := by abel
    have h₁ : ‖ξ - η‖ ≤ ‖ξ + δ - η‖ + ‖δ‖ := by
      rw [hs]
      simpa using norm_sub_le ((ξ - η) + δ) δ
    have h₂ : ‖ℓ (ξ + δ - η)‖ ≤ ‖ℓ (ξ - η)‖ + ‖ℓ‖ * (C * |R - R'|) := by
      rw [hs, map_add]
      exact norm_add_le_of_le le_rfl (ℓ.le_opNorm_of_le hδC)
    have h₃ := mul_le_mul_of_nonneg_left h₂ A.coe_nonneg
    have h₄ : 0 ≤ C * |R - R'| := by positivity
    linarith
  · -- When the pre-glued maps are far apart the bound on the norms suffices.
    have h₁ : ‖ξ - η‖ ≤ 2 * (C * |R - R'|) := (norm_sub_le ξ η).trans (by linarith)
    have h₂ : 0 ≤ A * ‖ℓ (ξ - η)‖ := by positivity
    have h₃ : 0 ≤ A * ‖ℓ‖ * (C * |R - R'|) := by positivity
    linarith

/-- **Constrained glued solutions depend continuously on the gluing parameter.** Under the
hypotheses of `TauCeti.SymplecticForm.exists_pos_exists_norm_sub_le_of_ae_floer_preglue_add`, for
every `A` there is `r > 0` with the following property. Let `I` be a set of gluing parameters, let
`ℓ_R`, `R ∈ I`, be bounded linear maps on `W^{1,q}(ℝ × S¹, V)` that are continuous in `R` in the
operator norm, such that every `(D_{w_R}, ℓ_R)` has a left inverse of norm at most `A`, and let
`ξ_R ∈ W^{1,q}` be sections with `‖ξ_R‖ ≤ r` such that every `w_R + ξ_R` is a weak solution of the
Floer equation. If the values `ℓ_R ξ_R` are continuous in `R ∈ I`, for instance if they vanish, then
`R ↦ ξ_R` is continuous on `I` into `W^{1,q}`. -/
theorem exists_pos_continuousOn_of_ae_floer_preglue_add (ω : SymplecticForm V)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (hq : 2 < q) (hqt : q ≠ ∞)
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) {C₀ : ℝ} {K L M N : ℝ≥0}
    (hJC : ∀ t y, ‖J t y‖ ≤ C₀) (hJ'K : ∀ t y, ‖fderiv ℝ (J t) y‖ ≤ K)
    (hJ'L : ∀ t, LipschitzWith M (fderiv ℝ (J t)))
    (hG'K : ∀ z y,
      ‖fderiv ℝ (ω.floerZerothOrder (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) z) y‖ ≤ L)
    (hG'L : ∀ z, LipschitzWith N
      (fderiv ℝ (ω.floerZerothOrder (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) z)))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hxp : Periodic x 1)
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hup : ∀ s, Periodic (fun t ↦ u (s, t)) 1) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) {B : ℝ}
    (huB : ∀ z, ‖fderiv ℝ u z (0, 1)‖ ≤ B) (hvB : ∀ z, ‖fderiv ℝ v z (0, 1)‖ ≤ B)
    (hju : MemLp (jet fun z ↦ fderiv ℝ u z (1, 0)) q stripMeasure)
    (hjv : MemLp (jet fun z ↦ fderiv ℝ v z (1, 0)) q stripMeasure) (A : ℝ≥0) :
    ∃ r > 0, ∀ (I : Set ℝ) (ℓ : ℝ → CylinderSobolev.W1p V q →L[ℝ] F)
      (ξ : ℝ → CylinderSobolev.W1p V q), ContinuousOn ℓ I →
      (∀ R ∈ I, ∃ S : Lp V q stripMeasure × F →L[ℝ] CylinderSobolev.W1p V q,
        S.comp ((ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
          (preglue x u v R)).prod (ℓ R)) = ContinuousLinearMap.id ℝ _ ∧ ‖S‖ ≤ A) →
      (∀ R ∈ I, ‖ξ R‖ ≤ r) →
      (∀ R ∈ I, ∀ᵐ z ∂stripMeasure,
          fderiv ℝ (preglue x u v R) z (1, 0) +
              ((ξ R : Lp (V × V × V) q stripMeasure) z).2.1 +
            J z.2 (preglue x u v R z + continuousValue q (ξ R) z)
              (fderiv ℝ (preglue x u v R) z (0, 1) +
                  ((ξ R : Lp (V × V × V) q stripMeasure) z).2.2 -
                ω.hamiltonianVectorField (H z.2)
                  (preglue x u v R z + continuousValue q (ξ R) z)) = 0) →
      ContinuousOn (fun R ↦ ℓ R (ξ R)) I → ContinuousOn ξ I := by
  obtain ⟨r, hr, C, h⟩ := ω.exists_pos_exists_norm_sub_le_of_ae_floer_preglue_add (F := F) hq hqt
    hJ hH hJC hJ'K hJ'L hG'K hG'L hx hxp hu hv hup hvp huB hvB hju hjv A
  refine ⟨r, hr, fun I ℓ ξ hℓ hS hξr hξ hℓξ ↦ ?_⟩
  refine continuousOn_of_norm_sub_le A.coe_nonneg hℓ hξr hℓξ
    (b := fun R₀ ↦ C * (1 + A * ‖ℓ R₀‖)) fun R hR R₀ hR₀ ↦ ?_
  obtain ⟨S, hS, hSA⟩ := hS R₀ hR₀
  exact h R R₀ (ℓ R₀) S hS hSA (ξ R) (ξ R₀) (hξr R hR) (hξr R₀ hR₀) (hξ R hR) (hξ R₀ hR₀)

/-- **Glued Floer cylinders normalized at two points depend continuously on the gluing parameter.**
Under the hypotheses of
`TauCeti.SymplecticForm.exists_pos_exists_norm_sub_le_of_ae_floer_preglue_add`, let `zu` and `zv` be
points of the plane and `lu` and `lv` functionals on `V`, and let `ℓ_R` be the pair of conditions
`ξ ↦ (lu (ξ (zu - (R, 0))), lv (ξ (zv + (R, 0))))`: for large `R` the pre-glued map `w_R` runs
through `u zu` at the first of these points and through `v zv` at the second. For every `A` there is
`r > 0` with the following property. Let `I` be a set of gluing parameters such that
`(D_{w_R}, ℓ_R)` has a left inverse of norm at most `A` for `R ∈ I`, and let
`ξ_R ∈ W^{1,q}(ℝ × S¹, V)`, with `‖ξ_R‖ ≤ r` and `ℓ_R ξ_R = 0`, be such that `w_R + ξ_R` is a weak
solution of the Floer equation for `R ∈ I`. Then `R ↦ ξ_R` is continuous on `I` into `W^{1,q}`, and
the cylinders `w_R + ξ_R` depend continuously on `R ∈ I` for uniform convergence on the plane. -/
theorem exists_pos_continuousOn_of_ae_floer_preglue_add_of_eval_eq_zero (ω : SymplecticForm V)
    (hq : 2 < q) (hqt : q ≠ ∞)
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) {C₀ : ℝ} {K L M N : ℝ≥0}
    (hJC : ∀ t y, ‖J t y‖ ≤ C₀) (hJ'K : ∀ t y, ‖fderiv ℝ (J t) y‖ ≤ K)
    (hJ'L : ∀ t, LipschitzWith M (fderiv ℝ (J t)))
    (hG'K : ∀ z y,
      ‖fderiv ℝ (ω.floerZerothOrder (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) z) y‖ ≤ L)
    (hG'L : ∀ z, LipschitzWith N
      (fderiv ℝ (ω.floerZerothOrder (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) z)))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hxp : Periodic x 1)
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hup : ∀ s, Periodic (fun t ↦ u (s, t)) 1) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) {B : ℝ}
    (huB : ∀ z, ‖fderiv ℝ u z (0, 1)‖ ≤ B) (hvB : ∀ z, ‖fderiv ℝ v z (0, 1)‖ ≤ B)
    (hju : MemLp (jet fun z ↦ fderiv ℝ u z (1, 0)) q stripMeasure)
    (hjv : MemLp (jet fun z ↦ fderiv ℝ v z (1, 0)) q stripMeasure) (A : ℝ≥0)
    (zu zv : ℝ × ℝ) (lu lv : V →L[ℝ] ℝ) :
    ∃ r > 0, ∀ (I : Set ℝ) (ξ : ℝ → CylinderSobolev.W1p V q),
      (∀ R ∈ I, ∃ S : Lp V q stripMeasure × (ℝ × ℝ) →L[ℝ] CylinderSobolev.W1p V q,
        S.comp ((ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
          (preglue x u v R)).prod
          (((lu.comp (BoundedContinuousFunction.evalCLM ℝ (zu - (R, 0)))).prod
            (lv.comp (BoundedContinuousFunction.evalCLM ℝ (zv + (R, 0))))).comp
              (continuousValue q))) = ContinuousLinearMap.id ℝ _ ∧ ‖S‖ ≤ A) →
      (∀ R ∈ I, ‖ξ R‖ ≤ r) →
      (∀ R ∈ I, lu (continuousValue q (ξ R) (zu - (R, 0))) = 0 ∧
        lv (continuousValue q (ξ R) (zv + (R, 0))) = 0) →
      (∀ R ∈ I, ∀ᵐ z ∂stripMeasure,
          fderiv ℝ (preglue x u v R) z (1, 0) +
              ((ξ R : Lp (V × V × V) q stripMeasure) z).2.1 +
            J z.2 (preglue x u v R z + continuousValue q (ξ R) z)
              (fderiv ℝ (preglue x u v R) z (0, 1) +
                  ((ξ R : Lp (V × V × V) q stripMeasure) z).2.2 -
                ω.hamiltonianVectorField (H z.2)
                  (preglue x u v R z + continuousValue q (ξ R) z)) = 0) →
      ContinuousOn ξ I ∧ ∀ R₀ ∈ I,
        TendstoUniformly (fun R z ↦ preglue x u v R z + continuousValue q (ξ R) z)
          (fun z ↦ preglue x u v R₀ z + continuousValue q (ξ R₀) z) (𝓝[I] R₀) := by
  obtain ⟨r, hr, h⟩ := ω.exists_pos_continuousOn_of_ae_floer_preglue_add (F := ℝ × ℝ) hq hqt hJ hH
    hJC hJ'K hJ'L hG'K hG'L hx hxp hu hv hup hvp huB hvB hju hjv A
  refine ⟨r, hr, fun I ξ hS hξr hξ0 hξ ↦ ?_⟩
  -- The conditions depend continuously on `R` in the operator norm, by the Hölder embedding.
  have hev := CylinderSobolev.continuous_evalCLM_comp_continuousValue (V := V) hq hqt
  have hzu : Continuous fun R : ℝ ↦ zu - (R, 0) := by fun_prop
  have hzv : Continuous fun R : ℝ ↦ zv + (R, 0) := by fun_prop
  have hℓ := ((continuous_const (y := (ContinuousLinearMap.inl ℝ ℝ ℝ).comp lu)).clm_comp
    (hev.comp hzu)).add
    ((continuous_const (y := (ContinuousLinearMap.inr ℝ ℝ ℝ).comp lv)).clm_comp (hev.comp hzv))
  have hξc : ContinuousOn ξ I := by
    refine h I (fun R ↦ ((lu.comp (BoundedContinuousFunction.evalCLM ℝ (zu - (R, 0)))).prod
      (lv.comp (BoundedContinuousFunction.evalCLM ℝ (zv + (R, 0))))).comp (continuousValue q)) ξ
      (hℓ.congr fun R ↦ ?_).continuousOn hS hξr hξ ?_
    · ext y <;> simp
    · exact (continuousOn_const (c := (0 : ℝ × ℝ))).congr fun R hR ↦
        Prod.ext (hξ0 R hR).1 (hξ0 R hR).2
  exact ⟨hξc, fun R₀ hR₀ ↦ tendstoUniformly_preglue_add_continuousValue hq hqt x hu hv hup hvp
    hju hjv nhdsWithin_le_nhds (hξc R₀ hR₀)⟩

end SymplecticForm

end TauCeti
