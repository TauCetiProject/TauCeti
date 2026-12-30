/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.CauchyRiemann.Weak
public import TauCeti.Geometry.Symplectic.JHolomorphic.ContinuousW1p
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ContDiff.ContinuousLinearMap
import TauCeti.Analysis.Calculus.ContDiff.PartialDerivatives
import TauCeti.Analysis.Complex.CauchyRiemann.Weak.Bootstrap
import TauCeti.Analysis.Complex.CauchyRiemann.Weak.Compactness.Uniform
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Smooth dependence of pseudoholomorphic maps on parameters

Let `Ω ⊆ ℂ` be an open set with compact closure, let `J` be a smooth almost complex structure on an
open set `W` of a finite-dimensional real vector space `V`, and let `2 < p < ∞`. A family `F t` of
solutions of `∂ₛu + J(u) ∂ₜu = 0` in the Banach space `W^{1,p}(Ω, V) ∩ C⁰(closure Ω, V)`
(`TauCeti.ContinuousW1p`), for instance one given by the implicit function theorem, is a priori
smooth in the parameter only as a map to this Banach space. This file proves that it is smooth in
the parameter and the point together: if `F` is `C^n` in a finite-dimensional parameter `t`, then
`(t, z) ↦ F t z` is `C^n` on the interior, and so are its derivatives of all orders in `z`
(`TauCeti.ContinuousW1p.contDiffOn_iteratedFDeriv_extendZero`).

The case `n = 0` is elliptic regularity with estimates: solutions which converge in `W^{1,p} ∩ C⁰`
converge with all derivatives on the compact subsets of `Ω`
(`TauCeti.ContinuousW1p.continuousOn_iteratedFDeriv_extendZero`).

The general case is by induction on `n`, applied to the **prolongation** of the equation. If
`F t` is a family of solutions for `J`, then `(F t, dF_t e)` is a family of solutions, with
parameter `(t, e)`, for the structure

`(x, y) ↦ ((v, w) ↦ (J x v, (dJ x y) v + J x w))`

on `V × V` (`TauCeti.tangentStructure`), which is again almost complex. It is of class `C^n` if `F`
is of class `C^{n+1}`. So by induction the derivatives in `z` of `F t` and of `dF_t e` are `C^n` in
`(t, z)`, and the derivatives in `z` of `F t` are `C^{n+1}`
(`TauCeti.contDiffOn_succ_iteratedFDeriv_of_hasLineDerivAt`).

## Main definitions

* `TauCeti.tangentStructure`: the structure on `F × F` induced by a field of endomorphisms of `F`.

## Main results

* `TauCeti.tangentStructure_mul_self`: it is almost complex if the given field is.
* `TauCeti.ContinuousW1p.cauchyRiemannSection_lsmul_I_eq_zero_iff`: on a plane domain, the zeros of
  the Cauchy–Riemann section are the weak solutions of `∂ₛu + J(u) ∂ₜu = 0`.
* `TauCeti.ContinuousW1p.continuousOn_iteratedFDeriv_extendZero`: the topology of `W^{1,p} ∩ C⁰`
  controls all derivatives of the solutions in the interior.
* `TauCeti.ContinuousW1p.contDiffOn_iteratedFDeriv_extendZero`,
  `TauCeti.ContinuousW1p.contDiffOn_extendZero` and `TauCeti.ContinuousW1p.contDiffAt_extendZero`:
  families of solutions are smooth jointly in the parameter and the point.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52 (2012), Appendix B.4 (elliptic regularity and compactness).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open ContinuousMap (closureToLp extendZero_of_mem)
open scoped ContDiff ENNReal NNReal

namespace TauCeti

/-! ### The tangent structure -/

section TangentStructure

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The tangent structure** of a field `J` of endomorphisms of `F`: the field
`(x, y) ↦ ((v, w) ↦ (J x v, (dJ x y) v + J x w))` of endomorphisms of `TF = F × F`. -/
def tangentStructure (J : F → F →L[ℝ] F) (q : F × F) : F × F →L[ℝ] F × F :=
  ((J q.1).comp (.fst ℝ F F)).prod
    ((fderiv ℝ J q.1 q.2).comp (.fst ℝ F F) + (J q.1).comp (.snd ℝ F F))

/-- The value of the tangent structure at `(x, y)` on `(v, w)` is
`(J x v, (dJ x y) v + J x w)`. -/
@[simp]
theorem tangentStructure_apply (J : F → F →L[ℝ] F) (q v : F × F) :
    tangentStructure J q v = (J q.1 v.1, fderiv ℝ J q.1 q.2 v.1 + J q.1 v.2) := by
  simp [tangentStructure]

/-- The tangent structure of an almost complex structure is an almost complex structure. -/
theorem tangentStructure_mul_self {J : F → F →L[ℝ] F} {W : Set F} (hW : IsOpen W)
    (hJ : ContDiffOn ℝ 1 J W) (hJsq : ∀ x ∈ W, J x * J x = -1) {q : F × F} (hq : q.1 ∈ W) :
    tangentStructure J q * tangentStructure J q = -1 := by
  have hd := ((hJ.contDiffAt (hW.mem_nhds hq)).differentiableAt one_ne_zero).hasFDerivAt
  have hsq (v : F) : J q.1 (J q.1 v) = -v := by simpa using DFunLike.congr_fun (hJsq _ hq) v
  refine ContinuousLinearMap.ext fun v ↦ ?_
  -- Differentiate `(-J) J = 1`.
  have hv : J q.1 (fderiv ℝ J q.1 q.2 v.1) + fderiv ℝ J q.1 q.2 (J q.1 v.1) = 0 := by
    have := hd.neg.apply_apply_eq_neg_of_eventually_comp_eq_id hd
      (eventually_of_mem (hW.mem_nhds hq) fun x hx ↦ ContinuousLinearMap.ext fun v ↦ by
        simpa [neg_eq_iff_eq_neg] using DFunLike.congr_fun (hJsq x hx) v) q.2 v.1
    simpa [neg_eq_iff_add_eq_zero, add_comm] using this
  ext
  · simp [hsq]
  · simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      tangentStructure_apply, map_add, hsq]
    rw [← add_assoc, add_comm (fderiv ℝ J q.1 q.2 (J q.1 v.1)), hv]
    simp

/-- The tangent structure of a field of class `C^{n+1}` is of class `C^n`. -/
theorem contDiffOn_tangentStructure {n : ℕ∞} {J : F → F →L[ℝ] F} {W : Set F} (hW : IsOpen W)
    (hJ : ContDiffOn ℝ ((n : ℕ∞ω) + 1) J W) :
    ContDiffOn ℝ n (tangentStructure J) (W ×ˢ univ) := by
  have h₁ : ContDiffOn ℝ n (fun q : F × F ↦ J q.1) (W ×ˢ univ) :=
    (hJ.of_le (by exact_mod_cast le_self_add)).comp contDiff_fst.contDiffOn fun _ hq ↦
      (mem_prod.1 hq).1
  have h₂ : ContDiffOn ℝ n (fun q : F × F ↦ fderiv ℝ J q.1 q.2) (W ×ˢ univ) :=
    ((hJ.fderiv_of_isOpen hW le_rfl).comp contDiff_fst.contDiffOn fun _ hq ↦
      (mem_prod.1 hq).1).clm_apply contDiff_snd.contDiffOn
  exact (ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := F × F) (F := F) (G := F) ℝ).contDiff
    |>.comp_contDiffOn ((h₁.clm_comp contDiffOn_const).prodMk
      ((h₂.clm_comp contDiffOn_const).add (h₁.clm_comp contDiffOn_const)))

end TangentStructure

namespace ContinuousW1p

open WeakDerivStep

/-! ### Prolongation of the Cauchy–Riemann equation -/

section Prolongation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  [CompactSpace (closure (Ω : Set E))] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The element `x ↦ (u x, ξ x)` of `W^{1,p}(Ω, F × F) ∩ C⁰`, for a map `u` and a vector field `ξ`
along it. -/
private def tangentPair (u ξ : ContinuousW1p μ Ω p F) : ContinuousW1p μ Ω p (F × F) :=
  postcompL μ Ω p (.inl ℝ F F) u + postcompL μ Ω p (.inr ℝ F F) ξ

private theorem prev_tangentPair_apply (u ξ : ContinuousW1p μ Ω p F) (x : closure (Ω : Set E)) :
    prev _ (tangentPair u ξ) x = (prev _ u x, prev _ ξ x) := by
  simp [tangentPair]

private theorem coeFn_weakFDeriv_tangentPair (u ξ : ContinuousW1p μ Ω p F) :
    weakFDeriv _ (tangentPair u ξ) =ᵐ[μ.restrict (Ω : Set E)] fun x ↦
      (weakFDeriv _ u x).prod (weakFDeriv _ ξ x) := by
  rw [tangentPair, ← weakFDerivL_apply, map_add, weakFDerivL_apply, weakFDerivL_apply,
    weakFDeriv_postcompL, weakFDeriv_postcompL]
  filter_upwards [Lp.coeFn_add
      ((ContinuousLinearMap.compL ℝ E F (F × F) (.inl ℝ F F)).compLpL p _ (weakFDeriv _ u))
      ((ContinuousLinearMap.compL ℝ E F (F × F) (.inr ℝ F F)).compLpL p _ (weakFDeriv _ ξ)),
    (ContinuousLinearMap.compL ℝ E F (F × F) (.inl ℝ F F)).coeFn_compLpL (weakFDeriv _ u),
    (ContinuousLinearMap.compL ℝ E F (F × F) (.inr ℝ F F)).coeFn_compLpL (weakFDeriv _ ξ)]
    with x h h₁ h₂
  rw [h, Pi.add_apply, h₁, h₂]
  ext v <;> simp

/-- **Prolongation of the Cauchy–Riemann equation.** Let `u` be a zero of the Cauchy–Riemann section
of `J`, and `ξ` a zero of its linearization at `u`. Then `(u, ξ)` is a zero of the section of the
tangent structure of `J`. -/
private theorem cauchyRiemannSection_tangentPair_eq_zero (j : E →L[ℝ] E) {J : F → F →L[ℝ] F}
    {W : Set F} (hW : IsOpen W) (hJ : ContDiffOn ℝ 1 J W) {u ξ : ContinuousW1p μ Ω p F}
    (hu : u ∈ mapsToSet W) (h : cauchyRiemannSection j J u = 0)
    (hξ : fderiv ℝ (cauchyRiemannSection (μ := μ) (Ω := Ω) (p := p) j J) u ξ = 0) :
    cauchyRiemannSection j (tangentStructure J) (tangentPair u ξ) = 0 := by
  have hJu (x) : ContDiffAt ℝ 1 J (prev _ u x) := hJ.contDiffAt (hW.mem_nhds (mem_mapsToSet.1 hu x))
  have hJ0 : Continuous fun x ↦ J (prev _ u x) := continuous_iff_continuousAt.2 fun x ↦
    (hJu x).continuousAt.comp (prev _ u).continuous.continuousAt
  have hT : Continuous fun x ↦ tangentStructure J (prev _ (tangentPair u ξ) x) :=
    (contDiffOn_tangentStructure (n := 0) hW (by simpa using hJ)).continuousOn.comp_continuous
      (prev _ (tangentPair u ξ)).continuous fun x ↦ by
        rw [prev_tangentPair_apply]
        exact ⟨mem_mapsToSet.1 hu x, mem_univ _⟩
  rw [cauchyRiemannSection_eq_zero_iff j hT]
  rw [cauchyRiemannSection_eq_zero_iff j hJ0] at h
  rw [Lp.eq_zero_iff_ae_eq_zero] at hξ
  filter_upwards [h, hξ, coeFn_fderiv_cauchyRiemannSection_right j hJu ξ,
    coeFn_weakFDeriv_tangentPair u ξ, ae_restrict_mem Ω.isOpen.measurableSet] with x h₁ h₂ h₃ h₄ hx
  rw [h₂, Pi.zero_apply, eq_comm, sub_sub, sub_eq_zero] at h₃
  rw [h₄]
  rw [extendZero_of_mem _ (subset_closure hx)] at h₁ h₃ ⊢
  rw [extendZero_of_mem _ (subset_closure hx)] at h₃
  rw [prev_tangentPair_apply]
  ext v
  · simpa using DFunLike.congr_fun h₁ v
  · simpa [add_comm] using DFunLike.congr_fun h₃ v

end Prolongation

/-! ### Regularity of single maps and convergence -/

section Plane

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {Ω : Opens ℂ} [CompactSpace (closure (Ω : Set ℂ))] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {J : V → V →L[ℝ] V} {W : Set V}

/-- **Zeros of the Cauchy–Riemann section on a plane domain** are the weak solutions of
`∂ₛu + J(u) ∂ₜu = 0`. -/
theorem cauchyRiemannSection_lsmul_I_eq_zero_iff {u : ContinuousW1p volume Ω p V}
    (hJ : Continuous fun x ↦ J (prev _ u x))
    (hJsq : ∀ x, J (prev _ u x) * J (prev _ u x) = -1) :
    cauchyRiemannSection (ContinuousLinearMap.lsmul ℝ ℂ Complex.I) J u = 0 ↔
      IsWeakCauchyRiemannOn p Ω (fun _ ↦ J) 0 (prev _ u).extendZero := by
  rw [cauchyRiemannSection_eq_zero_iff _ hJ]
  have hsq {z : ℂ} (hz : z ∈ Ω) (v : V) :
      J ((prev _ u).extendZero z) (J ((prev _ u).extendZero z) v) = -v := by
    rw [extendZero_of_mem _ (subset_closure hz)]
    simpa using DFunLike.congr_fun (hJsq ⟨z, subset_closure hz⟩) v
  constructor
  · intro h
    refine isWeakCauchyRiemannOn_iff_of_isOpen.2
      ⟨(prev _ u).continuousOn_extendZero.mono subset_closure,
        (ContinuousMap.memLp_extendZero volume p (prev _ u)).memLpLoc, _, hasWeakFDerivOn u,
        (Lp.memLp (weakFDeriv _ u)).memLpLoc, ?_⟩
    filter_upwards [h, ae_restrict_mem Ω.isOpen.measurableSet] with z hz hzΩ
    have h₁ : weakFDeriv _ u z Complex.I = J ((prev _ u).extendZero z) (weakFDeriv _ u z 1) := by
      simpa using DFunLike.congr_fun hz 1
    simp [h₁, hsq hzΩ]
  · intro h
    filter_upwards [h.ae_eq_of_hasWeakFDerivOn_of_isOpen (hasWeakFDerivOn u),
      ae_restrict_mem Ω.isOpen.measurableSet] with z hz hzΩ
    have h₁ := eq_neg_of_add_eq_zero_left hz
    refine ContinuousLinearMap.coe_injective (Complex.basisOneI.ext fun k ↦ ?_)
    fin_cases k
    · simp [h₁, hsq hzΩ]
    · simp [h₁]

private theorem isWeakCauchyRiemannOn_extendZero (hJ : ContinuousOn J W)
    (hJsq : ∀ x ∈ W, J x * J x = -1) {u : ContinuousW1p volume Ω p V} (hu : u ∈ mapsToSet W)
    (h : cauchyRiemannSection (ContinuousLinearMap.lsmul ℝ ℂ Complex.I) J u = 0) :
    IsWeakCauchyRiemannOn p Ω (fun _ ↦ J) 0 (prev _ u).extendZero :=
  (cauchyRiemannSection_lsmul_I_eq_zero_iff (hJ.comp_continuous (prev _ u).continuous
    (mem_mapsToSet.1 hu)) fun x ↦ hJsq _ (mem_mapsToSet.1 hu x)).1 h

/-- **Interior regularity.** The zeros of the Cauchy–Riemann section of an almost complex structure
of class `C^n`, `n ≤ ∞`, are of class `C^n` on the domain. -/
theorem contDiffOn_extendZero_of_cauchyRiemannSection_eq_zero (hp : 2 < p) (hW : IsOpen W)
    {n : ℕ∞} (hJ : ContDiffOn ℝ n J W) (hJsq : ∀ x ∈ W, J x * J x = -1)
    {u : ContinuousW1p volume Ω p V} (hu : u ∈ mapsToSet W)
    (h : cauchyRiemannSection (ContinuousLinearMap.lsmul ℝ ℂ Complex.I) J u = 0) :
    ContDiffOn ℝ n (prev _ u).extendZero Ω := by
  have hmaps : MapsTo (prev _ u).extendZero Ω W := fun z hz ↦ by
    rw [extendZero_of_mem _ (subset_closure hz)]
    exact mem_mapsToSet.1 hu _
  exact contDiffOn_of_isWeakCauchyRiemannOn_of_sq_eq_neg_one hp hW hJ hmaps
    (fun z hz v ↦ by simpa using DFunLike.congr_fun (hJsq _ (hmaps hz)) v)
    (isWeakCauchyRiemannOn_extendZero hJ.continuousOn hJsq hu h)

private theorem dist_extendZero_le {z : ℂ} (hz : z ∈ Ω) (u v : ContinuousW1p volume Ω p V) :
    dist ((prev _ u).extendZero z) ((prev _ v).extendZero z) ≤ dist u v := by
  rw [extendZero_of_mem _ (subset_closure hz), extendZero_of_mem _ (subset_closure hz)]
  refine (ContinuousMap.dist_apply_le_dist _).trans ?_
  rw [dist_eq_norm, dist_eq_norm, ← prev_sub]
  exact norm_prev_le _ _

private theorem eNorm_weakFDeriv_le_of_dist_lt {u v : ContinuousW1p volume Ω p V}
    (h : dist v u < 1) (O : Set ℂ) (hO : O ⊆ Ω) :
    eLpNorm (weakFDeriv _ v) p (volume.restrict O) ≤ ((‖u‖₊ + 1 : ℝ≥0) : ℝ≥0∞) := by
  refine (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hO)).trans
    ((Lp.eNorm_def _).symm.le.trans (eNorm_le_coe.2 (NNReal.coe_le_coe.1
      ((norm_weakFDeriv_le _ v).trans ?_))))
  have h₁ := norm_le_norm_add_norm_sub' v u
  rw [dist_eq_norm] at h
  push_cast
  linarith

/-- Let `u` be a map with values in an open set `W`, and `z₀ ∈ Ω`. On a small ball about `z₀`, the
maps near `u` take values in a small ball about `u z₀`. -/
private theorem exists_forall_mapsTo_closedBall (hW : IsOpen W) {u : ContinuousW1p volume Ω p V}
    (hu : u ∈ mapsToSet W) {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) :
    ∃ ε > 0, ball ((prev _ u).extendZero z₀) ε ⊆ W ∧ ∃ ρ > 0, ball z₀ ρ ⊆ Ω ∧
      ∀ v : ContinuousW1p volume Ω p V, dist v u < ε / 4 →
        MapsTo (prev _ v).extendZero (ball z₀ ρ)
          (closedBall ((prev _ u).extendZero z₀) (ε / 2)) := by
  obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.1 hW ((prev _ u).extendZero z₀) (by
    rw [extendZero_of_mem _ (subset_closure hz₀)]
    exact mem_mapsToSet.1 hu _)
  have hcu : ContinuousAt (prev _ u).extendZero z₀ := ((prev _ u).continuousOn_extendZero.mono
    subset_closure).continuousAt (Ω.isOpen.mem_nhds hz₀)
  obtain ⟨ρ, hρ, h⟩ := Metric.eventually_nhds_iff_ball.1 ((Ω.isOpen.eventually_mem hz₀).and
    (hcu.eventually (ball_mem_nhds _ (by positivity : 0 < ε / 4))))
  refine ⟨ε, hε, hεW, ρ, hρ, fun z hz ↦ (h z hz).1, fun v hv z hz ↦ ?_⟩
  have h₁ := (dist_extendZero_le (h z hz).1 v u).trans_lt hv
  have h₂ : dist ((prev _ u).extendZero z) ((prev _ u).extendZero z₀) < ε / 4 := (h z hz).2
  have h₃ := dist_triangle ((prev _ v).extendZero z) ((prev _ u).extendZero z)
    ((prev _ u).extendZero z₀)
  rw [mem_closedBall]
  linarith

/-- The zeros of the Cauchy–Riemann section near `u` which converge to `u` do so with all
derivatives, uniformly near every point of the domain. -/
private theorem exists_tendstoLocallyUniformlyOn_iteratedFDeriv_extendZero (hp : 2 < p)
    (hp_top : p ≠ ⊤) (hW : IsOpen W) (hJ : ContDiffOn ℝ ∞ J W)
    (hJsq : ∀ x ∈ W, J x * J x = -1) {u : ContinuousW1p volume Ω p V} (hu : u ∈ mapsToSet W)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) (i : ℕ) :
    ∃ ρ > 0, ∃ η > 0, ∀ w : ℕ → ContinuousW1p volume Ω p V, (∀ n, dist (w n) u < η) →
      (∀ n, w n ∈ mapsToSet W) →
      (∀ n, cauchyRiemannSection (ContinuousLinearMap.lsmul ℝ ℂ Complex.I) J (w n) = 0) →
      Tendsto w atTop (𝓝 u) →
        TendstoLocallyUniformlyOn (fun n ↦ iteratedFDeriv ℝ i (prev _ (w n)).extendZero)
          (iteratedFDeriv ℝ i (prev _ u).extendZero) atTop (ball z₀ ρ) := by
  obtain ⟨ε, hε, hεW, ρ, hρ, hρΩ, hmaps⟩ := exists_forall_mapsTo_closedBall hW hu hz₀
  refine ⟨ρ, hρ, min 1 (ε / 4), lt_min one_pos (by positivity), fun w hwd hwW hw0 hw ↦ ?_⟩
  have hsub : closedBall ((prev _ u).extendZero z₀) (ε / 2) ⊆ ball ((prev _ u).extendZero z₀) ε :=
    closedBall_subset_ball (by linarith)
  have hmaps' (n : ℕ) := hmaps (w n) ((hwd n).trans_le (min_le_right _ _))
  have hJ' : ContDiffOn ℝ ((i + 1 : ℕ) : ℕ∞ω) (fun z : ℂ × V ↦ J z.2)
      (univ ×ˢ ball ((prev _ u).extendZero z₀) ε) :=
    ((hJ.mono hεW).of_le (by exact_mod_cast le_top)).comp contDiff_snd.contDiffOn fun _ hz ↦ hz.2
  obtain ⟨d, hd, hdT, hdId, -⟩ := exists_contDiff_cutoff_self ((prev _ u).extendZero z₀)
    (half_pos hε) (half_lt_self hε)
  have hconv : TendstoUniformlyOn (fun n ↦ (prev _ (w n)).extendZero) (prev _ u).extendZero atTop
      (ball z₀ ρ) := by
    refine Metric.tendstoUniformlyOn_iff.2 fun δ hδ ↦ ?_
    filter_upwards [hw.eventually (ball_mem_nhds u hδ)] with n hn z hz
    rw [dist_comm]
    exact (dist_extendZero_le (hρΩ hz) _ _).trans_lt hn
  -- The elliptic estimates, for the constant sequence of structures `J`.
  exact (forall_le_tendstoLocallyUniformlyOn_of_isWeakCauchyRiemannOn_of_contDiffOn hp hp_top
    (Nat.le_add_left 1 i) isOpen_univ isOpen_ball (F := fun _ _ ↦ J) (G := fun _ _ _ ↦ 0)
    (F₀ := fun _ ↦ J) (G₀ := fun _ _ ↦ 0) (Ω := ⟨ball z₀ ρ, isOpen_ball⟩)
    (fun _ ↦ hJ') (fun _ ↦ contDiffOn_const) hJ' contDiffOn_const
    (fun _ _ ↦ (tendstoLocallyUniformly_const _).tendstoLocallyUniformlyOn)
    (fun _ _ ↦ (tendstoLocallyUniformly_const _).tendstoLocallyUniformlyOn)
    (isCompact_closedBall _ _)
    (fun n ↦ (ae_restrict_mem measurableSet_ball).mono fun z hz ↦
      hJsq _ (hεW (hsub (hmaps' n hz)))) hmaps'
    (fun n ↦ (isWeakCauchyRiemannOn_extendZero hJ.continuousOn hJsq (hwW n) (hw0 n)).mono hρΩ)
    (fun O _ hO ↦ ⟨‖u‖₊ + 1, fun n ↦ ⟨weakFDeriv _ (w n),
      (hasWeakFDerivOn (w n)).mono ((subset_closure.trans hO).trans hρΩ),
      eNorm_weakFDeriv_le_of_dist_lt ((hwd n).trans_le (min_le_left _ _)) _
        ((subset_closure.trans hO).trans hρΩ)⟩⟩)
    hconv.tendstoLocallyUniformlyOn contDiff_id (mapsTo_univ _ _) (fun _ _ ↦ rfl)
    (hd.of_le (by exact_mod_cast le_top)) (fun y _ ↦ hdT y) hdId).2.2.2 i
      (by exact_mod_cast Nat.le_succ i)

/-- **The `W^{1,p} ∩ C⁰` topology controls all derivatives of pseudoholomorphic maps.** Let
`2 < p < ∞`. On the pairs of a zero `u` of the Cauchy–Riemann section of a smooth almost complex
structure and a point `z` of the domain, the derivatives of all orders of `u` at `z` are continuous
in `(u, z)`. In particular, zeros which converge in `W^{1,p} ∩ C⁰` converge in `C^∞` on the compact
subsets of the domain. -/
theorem continuousOn_iteratedFDeriv_extendZero (hp : 2 < p) (hp_top : p ≠ ⊤) (hW : IsOpen W)
    (hJ : ContDiffOn ℝ ∞ J W) (hJsq : ∀ x ∈ W, J x * J x = -1) (i : ℕ) :
    ContinuousOn (fun q : ContinuousW1p volume Ω p V × ℂ ↦
        iteratedFDeriv ℝ i (prev _ q.1).extendZero q.2)
      ({u | u ∈ mapsToSet W ∧
        cauchyRiemannSection (ContinuousLinearMap.lsmul ℝ ℂ Complex.I) J u = 0} ×ˢ Ω) := by
  rintro ⟨u, z₀⟩ ⟨⟨huW, hu⟩, hz₀⟩
  have hz₀' : z₀ ∈ Ω := hz₀
  obtain ⟨ρ, hρ, η, hη, H⟩ := exists_tendstoLocallyUniformlyOn_iteratedFDeriv_extendZero hp hp_top
    hW hJ hJsq huW hz₀' i
  refine tendsto_of_seq_tendsto fun q hq ↦ ?_
  obtain ⟨hq₁, hqm⟩ := tendsto_nhdsWithin_iff.1 hq
  have hq₁' : Tendsto (fun n ↦ (q n).1) atTop (𝓝 u) := (continuous_fst.tendsto _).comp hq₁
  -- Discard the first terms of the sequence.
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hqm.and (hq₁'.eventually (ball_mem_nhds u hη)))
  have hgood (n : ℕ) := hn₀ (n + n₀) (Nat.le_add_left _ _)
  have ht := H (fun n ↦ (q (n + n₀)).1) (fun n ↦ (hgood n).2) (fun n ↦ (hgood n).1.1.1)
    (fun n ↦ (hgood n).1.1.2) ((tendsto_add_atTop_iff_nat n₀).2 hq₁')
  refine (tendsto_add_atTop_iff_nat n₀).1 ?_
  have hz : Tendsto (fun n ↦ (q (n + n₀)).2) atTop (𝓝 z₀) :=
    (tendsto_add_atTop_iff_nat n₀).2 ((continuous_snd.tendsto _).comp hq₁)
  have hcont : ContinuousAt (iteratedFDeriv ℝ i (prev _ u).extendZero) z₀ :=
    (((contDiffOn_extendZero_of_cauchyRiemannSection_eq_zero (n := ⊤) hp hW hJ hJsq huW hu
      ).contDiffAt (Ω.isOpen.mem_nhds hz₀')).differentiableAt_iteratedFDeriv
        (m := i) (by exact_mod_cast ENat.natCast_lt_top i)).continuousAt
  exact ht.tendsto_apply_of_tendsto tendsto_id (mem_ball_self hρ)
    (tendsto_nhdsWithin_iff.2 ⟨hz, hz.eventually (ball_mem_nhds _ hρ)⟩) (hcont.tendsto.comp hz)

/-! ### Families of pseudoholomorphic maps -/

/-- The evaluation of the elements of `W^{1,p} ∩ C⁰` at a point of the domain, as a continuous
linear map. -/
private def evalAtL {z : ℂ} (hz : z ∈ Ω) : ContinuousW1p volume Ω p V →L[ℝ] V :=
  ContinuousMap.evalCLM ℝ (⟨z, subset_closure hz⟩ : closure (Ω : Set ℂ)) ∘L
    prevL (closureToLp volume p ℝ (Ω := Ω) (F := V))

private theorem evalAtL_apply {z : ℂ} (hz : z ∈ Ω) (u : ContinuousW1p volume Ω p V) :
    evalAtL hz u = (prev _ u).extendZero z := by
  rw [extendZero_of_mem _ (subset_closure hz)]
  simp [evalAtL]

private theorem extendZero_eq_snd_tangentPair (u ξ : ContinuousW1p volume Ω p V) :
    (prev _ ξ).extendZero =
      ContinuousLinearMap.snd ℝ V V ∘ (prev _ (tangentPair u ξ)).extendZero := by
  funext z
  by_cases hz : z ∈ closure (Ω : Set ℂ)
  · simp [extendZero_of_mem _ hz, prev_tangentPair_apply]
  · simp [ContinuousMap.extendZero_of_notMem _ hz]

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- **Prolongation of a family.** The derivatives of a family of zeros of the Cauchy–Riemann section
of `J`, together with the family, are zeros of the section of the tangent structure of `J`. -/
private theorem cauchyRiemannSection_tangentPair_fderiv_eq_zero (hW : IsOpen W)
    (hJ : ContDiffOn ℝ 1 J W) {U : Set P} (hU : IsOpen U)
    {F : P → ContinuousW1p volume Ω p V} (hF : DifferentiableOn ℝ F U)
    (hFW : ∀ t ∈ U, F t ∈ mapsToSet W)
    (hF0 : ∀ t ∈ U, cauchyRiemannSection (ContinuousLinearMap.lsmul ℝ ℂ Complex.I) J (F t) = 0)
    {t : P} (ht : t ∈ U) (e : P) :
    cauchyRiemannSection (ContinuousLinearMap.lsmul ℝ ℂ Complex.I) (tangentStructure J)
      (tangentPair (F t) (fderiv ℝ F t e)) = 0 := by
  refine cauchyRiemannSection_tangentPair_eq_zero _ hW hJ (hFW _ ht) (hF0 _ ht) ?_
  have hS := (contDiffAt_cauchyRiemannSection_right 1
    (ContinuousLinearMap.lsmul ℝ ℂ Complex.I) (J := J) (u := F t) fun x ↦
      hJ.contDiffAt (hW.mem_nhds (mem_mapsToSet.1 (hFW t ht) x))).differentiableAt (by simp)
  have h0 := (hasFDerivAt_const (𝕜 := ℝ) (0 : Lp (ℂ →L[ℝ] V) p (volume.restrict (Ω : Set ℂ))) t
    ).congr_of_eventuallyEq (eventually_of_mem (hU.mem_nhds ht) hF0)
  exact DFunLike.congr_fun ((hS.hasFDerivAt.comp t
    (hF.differentiableAt (hU.mem_nhds ht)).hasFDerivAt).unique h0) e

private theorem contDiffOn_tangentPair_fderiv {U : Set P} (hU : IsOpen U)
    {F : P → ContinuousW1p volume Ω p V} {n : ℕ} (hF : ContDiffOn ℝ (n + 1) F U) :
    ContDiffOn ℝ n (fun r : P × P ↦ tangentPair (F r.1) (fderiv ℝ F r.1 r.2)) (U ×ˢ univ) := by
  have h₁ : ContDiffOn ℝ n (fun r : P × P ↦ F r.1) (U ×ˢ univ) :=
    (hF.of_le (by exact_mod_cast n.le_succ)).comp contDiffOn_fst fun _ hr ↦ (mem_prod.1 hr).1
  have h₂ : ContDiffOn ℝ n (fun r : P × P ↦ fderiv ℝ F r.1 r.2) (U ×ˢ univ) :=
    ((hF.fderiv_of_isOpen hU le_rfl).comp contDiffOn_fst fun _ hr ↦ (mem_prod.1 hr).1).clm_apply
      contDiffOn_snd
  exact ((postcompL volume Ω p (.inl ℝ V V)).contDiff.comp_contDiffOn h₁).add
    ((postcompL volume Ω p (.inr ℝ V V)).contDiff.comp_contDiffOn h₂)

variable [FiniteDimensional ℝ P]

/-- The induction step in `contDiffOn_iteratedFDeriv_extendZero`: the derivatives in `z` of the
family `F` are `C^{n+1}` if those of `F` and of its prolongation are `C^n`. -/
private theorem contDiffOn_succ_iteratedFDeriv_extendZero {U : Set P}
    (hU : IsOpen U) {F : P → ContinuousW1p volume Ω p V} {n : ℕ} (hF : DifferentiableOn ℝ F U)
    (hFs : ∀ t ∈ U, ContDiffOn ℝ ∞ (prev _ (F t)).extendZero Ω)
    (hGs : ∀ r ∈ U ×ˢ (univ : Set P),
      ContDiffOn ℝ ∞ (prev _ (tangentPair (F r.1) (fderiv ℝ F r.1 r.2))).extendZero Ω)
    (hFn : ∀ i, ContDiffOn ℝ n
      (fun q : P × ℂ ↦ iteratedFDeriv ℝ i (prev _ (F q.1)).extendZero q.2) (U ×ˢ Ω))
    (hGn : ∀ i, ContDiffOn ℝ n (fun q : (P × P) × ℂ ↦ iteratedFDeriv ℝ i
      (prev _ (tangentPair (F q.1.1) (fderiv ℝ F q.1.1 q.1.2))).extendZero q.2)
        ((U ×ˢ univ) ×ˢ Ω)) (i : ℕ) :
    ContDiffOn ℝ (n + 1) (fun q : P × ℂ ↦ iteratedFDeriv ℝ i (prev _ (F q.1)).extendZero q.2)
      (U ×ˢ Ω) := by
  have hsnd (t e : P) := extendZero_eq_snd_tangentPair (F t) (fderiv ℝ F t e)
  have hGs' (e : P) {q : P × ℂ} (hq : q ∈ U ×ˢ (Ω : Set ℂ)) :=
    (hGs (q.1, e) ⟨hq.1, mem_univ _⟩).contDiffAt (Ω.isOpen.mem_nhds hq.2)
  refine contDiffOn_succ_iteratedFDeriv_of_hasLineDerivAt (hU.prod Ω.isOpen) (n := n)
    (h := fun t ↦ (prev _ (F t)).extendZero) (k := fun e t ↦ (prev _ (fderiv ℝ F t e)).extendZero)
    (fun q hq ↦ (hFs _ hq.1).contDiffAt (Ω.isOpen.mem_nhds hq.2)) (fun e q hq ↦ ?_)
    (fun e q hq ↦ ?_) hFn (fun e i ↦ ?_) i
  · rw [hsnd]
    exact (ContinuousLinearMap.contDiff _).contDiffAt.comp _ (hGs' e hq)
  · have := ((evalAtL hq.2).hasFDerivAt.comp q.1
      (hF.differentiableAt (hU.mem_nhds hq.1)).hasFDerivAt).hasLineDerivAt e
    simpa only [Function.comp_def, evalAtL_apply, ContinuousLinearMap.comp_apply] using this
  · have h₁ : ContDiffOn ℝ n (fun q : P × ℂ ↦ iteratedFDeriv ℝ i
        (prev _ (tangentPair (F q.1) (fderiv ℝ F q.1 e))).extendZero q.2) (U ×ˢ Ω) :=
      (hGn i).comp (f := fun q : P × ℂ ↦ ((q.1, e), q.2)) (s := U ×ˢ (Ω : Set ℂ)) (by fun_prop)
        fun q hq ↦ ⟨⟨hq.1, mem_univ _⟩, hq.2⟩
    refine ((ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin i ↦ ℂ)
      (V × V) V (.snd ℝ V V)).contDiff.comp_contDiffOn h₁).congr fun q hq ↦ ?_
    rw [hsnd, ContinuousLinearMap.iteratedFDeriv_comp_left _ (hGs' e hq)
      (by exact_mod_cast le_top)]
    rfl

private theorem contDiffOn_iteratedFDeriv_extendZero_nat (hp : 2 < p) (hp_top : p ≠ ⊤)
    (hW : IsOpen W) (hJ : ContDiffOn ℝ ∞ J W) (hJsq : ∀ x ∈ W, J x * J x = -1) {U : Set P}
    (hU : IsOpen U) {F : P → ContinuousW1p volume Ω p V} (n : ℕ) (hF : ContDiffOn ℝ n F U)
    (hFW : ∀ t ∈ U, F t ∈ mapsToSet W)
    (hF0 : ∀ t ∈ U, cauchyRiemannSection (ContinuousLinearMap.lsmul ℝ ℂ Complex.I) J (F t) = 0)
    (i : ℕ) :
    ContDiffOn ℝ n (fun q : P × ℂ ↦ iteratedFDeriv ℝ i (prev _ (F q.1)).extendZero q.2)
      (U ×ˢ Ω) := by
  -- The target space and the parameter space are doubled at every step.
  induction n generalizing V P i with
  | zero =>
    refine contDiffOn_zero.2 ((continuousOn_iteratedFDeriv_extendZero hp hp_top hW hJ hJsq i).comp
      (f := fun q : P × ℂ ↦ (F q.1, q.2)) (s := U ×ˢ (Ω : Set ℂ)) ?_
      fun q hq ↦ ⟨⟨hFW _ hq.1, hF0 _ hq.1⟩, hq.2⟩)
    exact (hF.continuousOn.comp continuousOn_fst fun _ hq ↦ (mem_prod.1 hq).1).prodMk
      continuousOn_snd
  | succ n ih =>
    have hF' : ContDiffOn ℝ ((n : ℕ∞ω) + 1) F U := by exact_mod_cast hF
    have hJ1 : ContDiffOn ℝ 1 J W := hJ.of_le (by exact_mod_cast le_top)
    have hFd : DifferentiableOn ℝ F U := hF'.differentiableOn (by simp)
    have hT := contDiffOn_tangentStructure (n := ⊤) hW (by simpa using hJ)
    have hTsq : ∀ q ∈ W ×ˢ (univ : Set V), tangentStructure J q * tangentStructure J q = -1 :=
      fun q hq ↦ tangentStructure_mul_self hW hJ1 hJsq hq.1
    have hGW : ∀ r ∈ U ×ˢ (univ : Set P),
        tangentPair (F r.1) (fderiv ℝ F r.1 r.2) ∈ mapsToSet (W ×ˢ (univ : Set V)) := fun r hr ↦
      mem_mapsToSet.2 fun x ↦ by
        rw [prev_tangentPair_apply]
        exact ⟨mem_mapsToSet.1 (hFW _ hr.1) x, mem_univ _⟩
    have hG0 := fun r (hr : r ∈ U ×ˢ (univ : Set P)) ↦
      cauchyRiemannSection_tangentPair_fderiv_eq_zero hW hJ1 hU hFd hFW hF0 hr.1 r.2
    exact_mod_cast contDiffOn_succ_iteratedFDeriv_extendZero hU hFd
      (fun t ht ↦ contDiffOn_extendZero_of_cauchyRiemannSection_eq_zero (n := ⊤) hp hW hJ hJsq
        (hFW _ ht) (hF0 _ ht))
      (fun r hr ↦ contDiffOn_extendZero_of_cauchyRiemannSection_eq_zero (n := ⊤) hp
        (hW.prod isOpen_univ) hT hTsq (hGW r hr) (hG0 r hr))
      (ih hW hJ hJsq hU (hF'.of_le (by exact_mod_cast n.le_succ)) hFW hF0)
      (ih (hW.prod isOpen_univ) hT hTsq (hU.prod isOpen_univ)
        (contDiffOn_tangentPair_fderiv hU hF') hGW hG0) i

/-- **Smooth dependence of pseudoholomorphic maps on parameters.** Let `J` be a smooth almost
complex structure on an open set `W` of a finite-dimensional space `V`, and let `2 < p < ∞`. Let
`F` be a family of elements of `W^{1,p}(Ω, V) ∩ C⁰(closure Ω, V)`, with values in `W`, of class
`C^n` in a finite-dimensional parameter `t` ranging over an open set `U`. If every `F t` solves
`∂ₛu + J(u) ∂ₜu = 0`, then the derivatives of all orders in `z` of the maps `F t` are of class `C^n`
in `(t, z) ∈ U × Ω`. For the order `0` this says that `(t, z) ↦ F t z` is of class `C^n`. -/
theorem contDiffOn_iteratedFDeriv_extendZero (hp : 2 < p) (hp_top : p ≠ ⊤)
    (hW : IsOpen W) (hJ : ContDiffOn ℝ ∞ J W) (hJsq : ∀ x ∈ W, J x * J x = -1) {U : Set P}
    (hU : IsOpen U) {F : P → ContinuousW1p volume Ω p V} {n : ℕ∞} (hF : ContDiffOn ℝ n F U)
    (hFW : ∀ t ∈ U, F t ∈ mapsToSet W)
    (hF0 : ∀ t ∈ U, cauchyRiemannSection (ContinuousLinearMap.lsmul ℝ ℂ Complex.I) J (F t) = 0)
    (i : ℕ) :
    ContDiffOn ℝ n (fun q : P × ℂ ↦ iteratedFDeriv ℝ i (prev _ (F q.1)).extendZero q.2)
      (U ×ˢ Ω) :=
  contDiffOn_iff_forall_nat_le.2 fun m hm ↦ contDiffOn_iteratedFDeriv_extendZero_nat hp hp_top hW hJ
    hJsq hU m (hF.of_le (by exact_mod_cast hm)) hFW hF0 i

/-- **Joint smoothness of families of pseudoholomorphic maps**: under the hypotheses of
`TauCeti.ContinuousW1p.contDiffOn_iteratedFDeriv_extendZero`, the map `(t, z) ↦ F t z` is of class
`C^n` on `U × Ω`. -/
theorem contDiffOn_extendZero (hp : 2 < p) (hp_top : p ≠ ⊤)
    (hW : IsOpen W) (hJ : ContDiffOn ℝ ∞ J W) (hJsq : ∀ x ∈ W, J x * J x = -1) {U : Set P}
    (hU : IsOpen U) {F : P → ContinuousW1p volume Ω p V} {n : ℕ∞} (hF : ContDiffOn ℝ n F U)
    (hFW : ∀ t ∈ U, F t ∈ mapsToSet W)
    (hF0 : ∀ t ∈ U, cauchyRiemannSection (ContinuousLinearMap.lsmul ℝ ℂ Complex.I) J (F t) = 0) :
    ContDiffOn ℝ n (fun q : P × ℂ ↦ (prev _ (F q.1)).extendZero q.2) (U ×ˢ Ω) :=
  ((continuousMultilinearCurryFin0 ℝ ℂ V).contDiff.comp_contDiffOn
    (contDiffOn_iteratedFDeriv_extendZero hp hp_top hW hJ hJsq hU hF hFW hF0 0)).congr
      fun q _ ↦ by simp

/-- **Joint smoothness of families of pseudoholomorphic maps, at a point.** Let `J` be a smooth
almost complex structure on the open set `W`, and `2 < p < ∞`. Let `F` be a family of elements of
`W^{1,p}(Ω, V) ∩ C⁰(closure Ω, V)` which is `C^n` at the parameter `t₀`. If `F t` has values in `W`
and solves `∂ₛu + J(u) ∂ₜu = 0` for all `t` near `t₀`, then `(t, z) ↦ F t z` is `C^n` at `(t₀, z₀)`
for every `z₀ ∈ Ω`. -/
theorem contDiffAt_extendZero (hp : 2 < p) (hp_top : p ≠ ⊤) (hW : IsOpen W)
    (hJ : ContDiffOn ℝ ∞ J W) (hJsq : ∀ x ∈ W, J x * J x = -1)
    {F : P → ContinuousW1p volume Ω p V} {n : ℕ∞} {t₀ : P} (hF : ContDiffAt ℝ n F t₀)
    (hFW : ∀ᶠ t in 𝓝 t₀, F t ∈ mapsToSet W)
    (hF0 : ∀ᶠ t in 𝓝 t₀,
      cauchyRiemannSection (ContinuousLinearMap.lsmul ℝ ℂ Complex.I) J (F t) = 0)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) :
    ContDiffAt ℝ n (fun q : P × ℂ ↦ (prev _ (F q.1)).extendZero q.2) (t₀, z₀) := by
  refine contDiffWithinAt_univ.1 (contDiffWithinAt_iff_forall_nat_le.2 fun m hm ↦
    contDiffWithinAt_univ.2 ?_)
  obtain ⟨O, hO, -, hFO⟩ := ((hF.of_le (m := m) (by exact_mod_cast hm)).contDiffWithinAt
    (s := univ)).contDiffOn le_rfl (by simp)
  rw [insert_eq_of_mem (mem_univ _), nhdsWithin_univ] at hO
  obtain ⟨U, hU, hUo, htU⟩ := _root_.mem_nhds_iff.1 (inter_mem hO (hFW.and hF0))
  exact (contDiffOn_extendZero (n := m) hp hp_top hW hJ hJsq hUo (hFO.mono fun t ht ↦ (hU ht).1)
    (fun t ht ↦ (hU ht).2.1) fun t ht ↦ (hU ht).2.2).contDiffAt
      ((hUo.prod Ω.isOpen).mem_nhds ⟨htU, hz₀⟩)

end Plane

end ContinuousW1p

end TauCeti
