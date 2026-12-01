/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.Calculus.Variational.QuadraticAction.FirstVariation
public import TauCeti.Analysis.Calculus.Variational.QuadraticAction.Force
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.PicardLindelof
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval.Momentum
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Topology.Compactness.Normed
import TauCeti.MeasureTheory.Integral.IntervalIntegral.InnerProduct

/-!
# Smoothness of weak minimizers of quadratic actions

A weak quadratic-action minimizer is stationary under `C¹` variations vanishing at the
endpoints when its coefficients are `C¹` and the kinetic form is symmetric. If the kinetic
operator is pointwise invertible, the velocity has a continuous representative. With
`C^(n+1)` coefficients, the minimizing position is `C^n` on the closed time interval.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Lemma 7.2.
* The reduced-action development in `frenzymath/lean-eval-submissions` and
  `frenzymath/PoincareConjecture`.
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped intervalIntegral ContDiff

namespace TauCeti

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- Cache the canonical nested operator-space instances for the spatial kinetic derivative.
/-- The canonical normed additive structure on the operator coefficient space. -/
local instance quadraticMinimizerDualNormedAddCommGroup : NormedAddCommGroup (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
/-- The canonical real normed-space structure on the operator coefficient space. -/
local instance quadraticMinimizerDualNormedSpace : NormedSpace ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
/-- The canonical normed additive structure on the operator coefficient space. -/
local instance quadraticMinimizerBilinearNormedAddCommGroup :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
/-- The canonical real normed-space structure on the operator coefficient space. -/
local instance quadraticMinimizerBilinearNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
/-- The canonical normed additive structure on the operator coefficient space. -/
local instance quadraticMinimizerTrilinearNormedAddCommGroup :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
/-- The canonical real normed-space structure on the operator coefficient space. -/
local instance quadraticMinimizerTrilinearNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

variable {G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ} {V : ℝ × E → ℝ}
  {U : Set E} {u w : ℝ → E} {a b : ℝ}

/-- The fixed-time slice derivatives of the kinetic and potential coefficients are `C^m`
up to the endpoints of a nontrivial time interval when the coefficients are `C^n` and
`m + 1 ≤ n`. -/
private theorem contDiffOn_quadraticSpatialDerivatives {m n : ℕ∞ω}
    (hab : a < b) (hU : IsOpen U) (hmn : m + 1 ≤ n)
    (hG : ContDiffOn ℝ n G (Icc a b ×ˢ U)) (hV : ContDiffOn ℝ n V (Icc a b ×ˢ U)) :
    ContDiffOn ℝ m (fun z ↦ fderiv ℝ (fun y ↦ G (z.1, y)) z.2) (Icc a b ×ˢ U) ∧
    ContDiffOn ℝ m (fun z ↦ fderiv ℝ (fun y ↦ V (z.1, y)) z.2) (Icc a b ×ˢ U) := by
  have hIcc := uniqueDiffOn_Icc hab
  exact ⟨hG.fderiv_timeSlice_of_uniqueDiffOn_prod_isOpen hIcc hU hmn,
    hV.fderiv_timeSlice_of_uniqueDiffOn_prod_isOpen hIcc hU hmn⟩

/-- Continuous coefficients on the compact variation domain and continuous directions on
the parameter interval admit uniform norm bounds. -/
private theorem exists_quadraticAffine_bounds {K : Set E} (hK : IsCompact K)
    {DG : ℝ × E → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ} {DV : ℝ × E → E →L[ℝ] ℝ}
    {η ν : ℝ → E} (hG : ContinuousOn G (Icc a b ×ˢ K))
    (hDG : ContinuousOn DG (Icc a b ×ˢ K)) (hDV : ContinuousOn DV (Icc a b ×ˢ K))
    (hη : ContinuousOn η (Icc a b)) (hν : ContinuousOn ν (Icc a b)) :
    ∃ C D : ℝ, (∀ s ∈ Icc a b, ∀ x ∈ K,
      ‖G (s, x)‖ ≤ C ∧ ‖DG (s, x)‖ ≤ C ∧ ‖DV (s, x)‖ ≤ C) ∧
      ∀ s ∈ Icc a b, ‖η s‖ ≤ D ∧ ‖ν s‖ ≤ D := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
    ((hG.prodMk hDG).prodMk hDV)
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn (hη.prodMk hν)
  refine ⟨C, D, fun s hs x hx ↦ ?_, fun s hs ↦ ?_⟩
  · simpa only [Prod.norm_def, max_le_iff, and_assoc] using hC (s, x) ⟨hs, hx⟩
  · simpa only [Prod.norm_def, max_le_iff] using hD s hs

/-- Minimality against all weak competitors gives a local minimum along an admissible
endpoint-fixed affine variation with continuous coefficients. -/
private theorem IsQuadraticActionMinimizerOn.isLocalMin_affine
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {G : ℝ × F → F →L[ℝ] F →L[ℝ] ℝ} {V : ℝ × F → ℝ}
    {U : Set F} {u w : ℝ → F} {a b δ : ℝ}
    (hmin : IsQuadraticActionMinimizerOn G V U u w a b)
    (η : ℝ → F) (hη : ContDiff ℝ 1 η) (hηa : η a = 0) (hηb : η b = 0)
    (hδ : 0 < δ)
    (hmem : ∀ ε ∈ Ioo (-δ) δ, MapsTo (fun s ↦ u s + ε • η s) (Icc a b) U)
    (hG : ContinuousOn G (Icc a b ×ˢ U)) (hV : ContinuousOn V (Icc a b ×ˢ U)) :
    IsLocalMin (fun ε : ℝ ↦ quadraticAction G V (fun s ↦ u s + ε • η s)
      (fun s ↦ w s + ε • deriv η s) a b) 0 := by
  have hν : Continuous (deriv η) := hη.continuous_deriv le_rfl
  have hνLp : MemLp (deriv η) 2 (volume.restrict (Icc a b)) :=
    hν.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Icc Subset.rfl 2
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ] with ε hε
  have hvel := hmin.memLp.add (hνLp.const_smul ε)
  have hΓ : ContinuousOn (fun s ↦ (s, u s + ε • η s)) (Icc a b) :=
    continuousOn_id.prodMk (hmin.continuousOn.add
      (continuousOn_const.smul hη.continuous.continuousOn))
  have hdom : MapsTo (fun s ↦ (s, u s + ε • η s)) (Icc a b) (Icc a b ×ˢ U) :=
    fun s hs ↦ ⟨hs, hmem ε hε hs⟩
  have hint := intervalIntegrable_quadraticDensity hmin.le (hG.comp hΓ hdom)
    (hV.comp hΓ hdom) hvel
  have hvar := hmin.quadraticAction_le (z := fun s ↦ w s + ε • deriv η s)
    hvel (hmem ε hε) (by simp [hηa]) (by simp [hηb]) ?_ hint
  · simpa only [quadraticAction_def, zero_smul, add_zero] using hvar
  intro s hs
  have hsub' : uIcc a s ⊆ Icc a b := by
    rw [uIcc_of_le hs.1]
    exact Icc_subset_Icc_right hs.2
  have hwint : IntervalIntegrable w volume a s :=
    (hmin.memLp.intervalIntegrable_of_Icc (by norm_num) hmin.le).mono_set
      (by rwa [uIcc_of_le hmin.le])
  have hνint : IntervalIntegrable (deriv η) volume a s := hν.intervalIntegrable _ _
  have hεν : IntervalIntegrable (fun r ↦ ε • deriv η r) volume a s := hνint.smul ε
  rw [intervalIntegral.integral_add hwint hεν,
    intervalIntegral.integral_smul,
    intervalIntegral.integral_deriv_eq_sub (fun r _ ↦ (hη.differentiable one_ne_zero) r)
      hνint, hmin.eq_add_integral hs]
  simp only [hηa, sub_zero, smul_zero, add_zero, add_assoc]

variable [CompleteSpace E]

/-- A weak quadratic minimizer with `C¹` coefficients and symmetric kinetic form has zero affine
first variation against every `C¹` variation field vanishing at the endpoints. -/
theorem IsQuadraticActionMinimizerOn.integral_firstVariation_eq_zero
    (hmin : IsQuadraticActionMinimizerOn G V U u w a b)
    (hU : IsOpen U)
    (hG : ContDiffOn ℝ 1 G (Icc a b ×ˢ U)) (hV : ContDiffOn ℝ 1 V (Icc a b ×ˢ U))
    (hsym : ∀ z ∈ Icc a b ×ˢ U, ∀ v v' : E, G z v v' = G z v' v)
    (η : ℝ → E) (hη : ContDiff ℝ 1 η) (hηa : η a = 0) (hηb : η b = 0) :
    (∫ s in a..b, fderiv ℝ (fun y ↦ G (s, y)) (u s) (η s) (w s) (w s) / 2 +
      G (s, u s) (w s) (deriv η s) + fderiv ℝ (fun y ↦ V (s, y)) (u s) (η s)) = 0 := by
  by_cases hab : a < b
  swap
  · rw [le_antisymm hmin.le (le_of_not_gt hab), intervalIntegral.integral_same]
  let DG := fun z : ℝ × E ↦ fderiv ℝ (fun y ↦ G (z.1, y)) z.2
  let DV := fun z : ℝ × E ↦ fderiv ℝ (fun y ↦ V (z.1, y)) z.2
  obtain ⟨hDG, hDV⟩ := contDiffOn_quadraticSpatialDerivatives (m := 0) hab hU (by simp) hG hV
  -- A single compact set contains every sufficiently small affine variation.
  obtain ⟨K, hK, hKU, δ, hδ, hδ1, hδK⟩ :=
    exists_isCompact_subset_mapsTo_affine hU u η hmin.continuousOn
      hη.continuous.continuousOn hmin.mapsTo
  have hsub : Icc a b ×ˢ K ⊆ Icc a b ×ˢ U := fun z hz ↦ ⟨hz.1, hKU hz.2⟩
  have hν : Continuous (deriv η) := hη.continuous_deriv le_rfl
  obtain ⟨C, D, hcoeff, hdir⟩ := exists_quadraticAffine_bounds hK
    (hG.continuousOn.mono hsub) (hDG.continuousOn.mono hsub) (hDV.continuousOn.mono hsub)
    hη.continuous.continuousOn hν.continuousOn
  have hd := (hasDerivAt_quadraticAction_affine hmin.le hδ hδ1 K u w η (deriv η)
    hmin.continuousOn hmin.memLp hη.continuous.continuousOn hν.continuousOn
    G V
    DG DV
    (hG.continuousOn.mono hsub) (hV.continuousOn.mono hsub)
    (hDG.continuousOn.mono hsub) (hDV.continuousOn.mono hsub)
    (fun ε hε s hs ↦ hδK ε (abs_lt.mpr hε) hs)
    (fun s hs x hx ↦ (hasFDerivAt_timeSlice_of_differentiableWithinAt hs (hKU hx) hU
      (hG.differentiableOn one_ne_zero (s, x) (hsub ⟨hs, hx⟩))).differentiableAt.hasFDerivAt)
    (fun s hs x hx ↦ (hasFDerivAt_timeSlice_of_differentiableWithinAt hs (hKU hx) hU
      (hV.differentiableOn one_ne_zero (s, x) (hsub ⟨hs, hx⟩))).differentiableAt.hasFDerivAt)
    (fun s hs x hx ↦ hsym (s, x) (hsub ⟨hs, hx⟩)) hcoeff hdir).2
  have hlocal := hmin.isLocalMin_affine η hη hηa hηb hδ
    (fun ε hε s hs ↦ hKU (hδK ε (abs_lt.mpr hε) hs))
    hG.continuousOn hV.continuousOn
  exact hlocal.hasDerivAt_eq_zero (by simpa only [quadraticAction_def] using hd)

end Normed

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
  {G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ} {V : ℝ × E → ℝ}
  {U : Set E} {u w : ℝ → E} {a b : ℝ}

-- Cache the canonical nested operator-space instances for the spatial kinetic derivative.
/-- The canonical normed additive structure on the operator coefficient space. -/
local instance quadraticMomentumDualNormedAddCommGroup : NormedAddCommGroup (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
/-- The canonical real normed-space structure on the operator coefficient space. -/
local instance quadraticMomentumDualNormedSpace : NormedSpace ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
/-- The canonical normed additive structure on the operator coefficient space. -/
local instance quadraticMomentumBilinearNormedAddCommGroup :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
/-- The canonical real normed-space structure on the operator coefficient space. -/
local instance quadraticMomentumBilinearNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
/-- The canonical normed additive structure on the operator coefficient space. -/
local instance quadraticMomentumTrilinearNormedAddCommGroup :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
/-- The canonical real normed-space structure on the operator coefficient space. -/
local instance quadraticMomentumTrilinearNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace


/-- A continuous velocity and its momentum primitive give `C^n` regularity of the position
for `C^(n+1)` quadratic coefficients and a `C^n` inverse kinetic operator. -/
private theorem contDiffOn_of_quadraticMomentum_primitive {n : ℕ∞} (hab : a < b)
    (hU : IsOpen U)
    (hG : ContDiffOn ℝ ((n : ℕ∞ω) + 1) G (Icc a b ×ˢ U))
    (hV : ContDiffOn ℝ ((n : ℕ∞ω) + 1) V (Icc a b ×ˢ U))
    (hB : ContDiffOn ℝ n
      (fun z ↦ Ring.inverse (InnerProductSpace.continuousLinearMapOfBilin (G z))) (Icc a b ×ˢ U))
    (hinv : ∀ z ∈ Icc a b ×ˢ U, ∀ v : E, Ring.inverse
      (InnerProductSpace.continuousLinearMapOfBilin (G z))
        (InnerProductSpace.continuousLinearMapOfBilin (G z) v) = v)
    (huU : MapsTo u (Icc a b) U) (q : ℝ → E) (hq : ContinuousOn q (Icc a b))
    (hprimq : ∀ s ∈ Icc a b, u s = u a + ∫ r in a..s, q r)
    (hPQ : ∀ s ∈ Icc a b,
      InnerProductSpace.continuousLinearMapOfBilin (G (s, u s)) (q s) =
        InnerProductSpace.continuousLinearMapOfBilin (G (a, u a)) (q a) +
          ∫ r in a..s, quadraticForceVector (fderiv ℝ (fun y ↦ G (r, y)) (u r))
            (fderiv ℝ (fun y ↦ V (r, y)) (u r)) (q r)) :
    ContDiffOn ℝ n u (Icc a b) := by
  let DG := fun z : ℝ × E ↦ fderiv ℝ (fun y ↦ G (z.1, y)) z.2
  let DV := fun z : ℝ × E ↦ fderiv ℝ (fun y ↦ V (z.1, y)) z.2
  let A := fun z : ℝ × E ↦ InnerProductSpace.continuousLinearMapOfBilin (G z)
  let B := fun z : ℝ × E ↦ Ring.inverse (A z)
  obtain ⟨hDG, hDV⟩ := contDiffOn_quadraticSpatialDerivatives (m := n) hab hU le_rfl hG hV
  have hdu := (intervalIntegral.hasDerivWithinAt_and_contDiffOn_of_forall_eq_add_integral
    hab u q hq hprimq).1
  have hu : ContinuousOn u (Icc a b) := HasDerivWithinAt.continuousOn hdu
  have hpair : ContinuousOn (fun s ↦ (s, u s)) (Icc a b) := continuousOn_id.prodMk hu
  have hdom : MapsTo (fun s ↦ (s, u s)) (Icc a b) (Icc a b ×ˢ U) :=
    fun s hs ↦ ⟨hs, huU hs⟩
  let P := fun s ↦ A (s, u s) (q s)
  let Qq := fun s ↦ quadraticForceVector (DG (s, u s)) (DV (s, u s)) (q s)
  have hQq : ContinuousOn Qq (Icc a b) :=
    (contDiff_quadraticForceVector (n := ∞)).continuous.comp_continuousOn
      (((hDG.continuousOn.comp hpair hdom).prodMk
        (hDV.continuousOn.comp hpair hdom)).prodMk hq)
  have hdP := (intervalIntegral.hasDerivWithinAt_and_contDiffOn_of_forall_eq_add_integral
    hab P Qq hQq hPQ).1
  let phase := fun (s : ℝ) (z : E × E) ↦
    let v := B (s, z.1) z.2
    (v, quadraticForceVector (DG (s, z.1)) (DV (s, z.1)) v)
  have hphase : ContDiffOn ℝ n (Function.uncurry phase) (Icc a b ×ˢ (U ×ˢ univ)) := by
    let k := fun z : ℝ × (E × E) ↦ (z.1, z.2.1)
    have hk : ContDiffOn ℝ n k (Icc a b ×ˢ (U ×ˢ univ)) :=
      contDiffOn_fst.prodMk contDiffOn_snd.fst
    have hkdom : MapsTo k (Icc a b ×ˢ (U ×ˢ univ)) (Icc a b ×ˢ U) :=
      fun z hz ↦ ⟨hz.1, hz.2.1⟩
    have hv := (hB.comp hk hkdom).clm_apply contDiffOn_snd.snd
    have hforce := contDiff_quadraticForceVector.comp_contDiffOn
      (((hDG.comp hk hkdom).prodMk (hDV.comp hk hkdom)).prodMk hv)
    exact hv.prodMk hforce
  have hsolve : ∀ s ∈ Icc a b,
      HasDerivWithinAt (fun r ↦ (u r, P r)) (phase s (u s, P s)) (Icc a b) s := by
    intro s hs
    have hvel : B (s, u s) (P s) = q s := hinv (s, u s) (hdom hs) (q s)
    have heval : phase s (u s, P s) = (q s, Qq s) := by
      simp only [phase, hvel, Qq]
    rw [heval]
    exact HasDerivWithinAt.prodMk (hdu s hs) (hdP s hs)
  exact (ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt (n := n) hphase hsolve
    (fun s hs ↦ ⟨huU hs, mem_univ _⟩)).fst

/-- The first variation tests of an actual minimizer give its vector momentum identity. -/
private theorem IsQuadraticActionMinimizerOn.integral_momentum_test
    (hmin : IsQuadraticActionMinimizerOn G V U u w a b)
    (hU : IsOpen U)
    (hG : ContDiffOn ℝ 1 G (Icc a b ×ˢ U)) (hV : ContDiffOn ℝ 1 V (Icc a b ×ˢ U))
    (hsym : ∀ z ∈ Icc a b ×ˢ U, ∀ v v' : E, G z v v' = G z v' v)
    (hPint : IntervalIntegrable (fun s ↦
      InnerProductSpace.continuousLinearMapOfBilin (G (s, u s)) (w s)) volume a b)
    (hQint : IntervalIntegrable (fun s ↦ quadraticForceVector
      (fderiv ℝ (fun y ↦ G (s, y)) (u s)) (fderiv ℝ (fun y ↦ V (s, y)) (u s)) (w s))
      volume a b)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hsupp : tsupport φ ⊆ Ioo a b) :
    (∫ s in a..b, deriv φ s • InnerProductSpace.continuousLinearMapOfBilin
      (G (s, u s)) (w s)) = -(∫ s in a..b, φ s • quadraticForceVector
        (fderiv ℝ (fun y ↦ G (s, y)) (u s)) (fderiv ℝ (fun y ↦ V (s, y)) (u s)) (w s)) := by
  have hφa : φ a = 0 := image_eq_zero_of_notMem_tsupport
    (fun h ↦ (lt_irrefl a) (hsupp h).1)
  have hφb : φ b = 0 := image_eq_zero_of_notMem_tsupport
    (fun h ↦ (lt_irrefl b) (hsupp h).2)
  apply integral_deriv_smul_eq_neg_integral_smul_of_forall_inner
    _ _ hPint hQint φ (hφ.of_le (by norm_num))
  intro z
  have hstat := hmin.integral_firstVariation_eq_zero hU
    hG hV hsym (fun s ↦ φ s • z) ((hφ.smul contDiff_const).of_le (by simp))
    (by simp [hφa]) (by simp [hφb])
  calc
    _ = ∫ s in a..b, fderiv ℝ (fun y ↦ G (s, y)) (u s) (φ s • z) (w s) (w s) / 2 +
        G (s, u s) (w s) (deriv φ s • z) + fderiv ℝ (fun y ↦ V (s, y)) (u s) (φ s • z) := by
      apply intervalIntegral.integral_congr
      intro s _
      dsimp only
      have hp : inner ℝ z (InnerProductSpace.continuousLinearMapOfBilin (G (s, u s)) (w s)) =
          G (s, u s) (w s) z := by
        rw [real_inner_comm]
        exact InnerProductSpace.continuousLinearMapOfBilin_apply _ _ _
      rw [hp, inner_quadraticForceVector]
      simp only [map_smul, smul_apply, smul_eq_mul]
      ring
    _ = 0 := by
      have hderiv (s : ℝ) := ((hφ.differentiable (by simp) s).hasDerivAt.smul_const z).deriv
      simpa only [hderiv] using hstat

/-- The actual weak momentum of a minimizer has a continuous velocity representative and
an integral primitive, before the smooth phase bootstrap. -/
private theorem IsQuadraticActionMinimizerOn.exists_continuous_velocity_with_primitive
    (hmin : IsQuadraticActionMinimizerOn G V U u w a b) (hab : a < b)
    (hU : IsOpen U)
    (hG : ContDiffOn ℝ 1 G (Icc a b ×ˢ U)) (hV : ContDiffOn ℝ 1 V (Icc a b ×ˢ U))
    (hsym : ∀ z ∈ Icc a b ×ˢ U, ∀ v v' : E, G z v v' = G z v' v)
    (hB : ContinuousOn
      (fun z ↦ Ring.inverse (InnerProductSpace.continuousLinearMapOfBilin (G z))) (Icc a b ×ˢ U))
    (hinv : ∀ z ∈ Icc a b ×ˢ U, ∀ v : E, Ring.inverse
      (InnerProductSpace.continuousLinearMapOfBilin (G z))
        (InnerProductSpace.continuousLinearMapOfBilin (G z) v) = v) :
    ∃ (c : E) (q : ℝ → E), ContinuousOn q (Icc a b) ∧
      w =ᵐ[volume.restrict (Icc a b)] q ∧
      (∀ s ∈ Icc a b, InnerProductSpace.continuousLinearMapOfBilin (G (s, u s)) (q s) =
        c + ∫ r in a..s, quadraticForceVector (fderiv ℝ (fun y ↦ G (r, y)) (u r))
          (fderiv ℝ (fun y ↦ V (r, y)) (u r)) (w r)) ∧
      ∀ s ∈ Icc a b, u s = u a + ∫ r in a..s, q r := by
  let DG := fun z : ℝ × E ↦ fderiv ℝ (fun y ↦ G (z.1, y)) z.2
  let DV := fun z : ℝ × E ↦ fderiv ℝ (fun y ↦ V (z.1, y)) z.2
  let A := fun z : ℝ × E ↦ InnerProductSpace.continuousLinearMapOfBilin (G z)
  let B := fun z : ℝ × E ↦ Ring.inverse (A z)
  obtain ⟨hDG, hDV⟩ := contDiffOn_quadraticSpatialDerivatives (m := 0) hab hU (by simp) hG hV
  have hA : ContinuousOn A (Icc a b ×ˢ U) :=
    InnerProductSpace.continuous_continuousLinearMapOfBilin.comp_continuousOn hG.continuousOn
  have hpair : ContinuousOn (fun s ↦ (s, u s)) (Icc a b) :=
    continuousOn_id.prodMk hmin.continuousOn
  have hdom : MapsTo (fun s ↦ (s, u s)) (Icc a b) (Icc a b ×ˢ U) :=
    fun s hs ↦ ⟨hs, hmin.mapsTo hs⟩
  let G₀ := fun s ↦ G (s, u s)
  let DG₀ := fun s ↦ DG (s, u s)
  let DV₀ := fun s ↦ DV (s, u s)
  have hG₀ : ContinuousOn G₀ (Icc a b) := hG.continuousOn.comp hpair hdom
  have hDG₀ : ContinuousOn DG₀ (Icc a b) := hDG.continuousOn.comp hpair hdom
  have hDV₀ : ContinuousOn DV₀ (Icc a b) := hDV.continuousOn.comp hpair hdom
  let Q := fun s ↦ quadraticForceVector (DG₀ s) (DV₀ s) (w s)
  obtain ⟨hPint, hQint⟩ := intervalIntegrable_quadraticMomentum_force hmin.le w hmin.memLp
    G₀ DG₀ DV₀ hG₀ hDG₀ hDV₀
  have hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ →
      tsupport φ ⊆ Ioo a b →
      (∫ s in a..b, deriv φ s • A (s, u s) (w s)) = -(∫ s in a..b, φ s • Q s) :=
    fun φ hφ hsupp ↦ hmin.integral_momentum_test hU hG hV hsym hPint hQint φ hφ hsupp
  obtain ⟨c, q, _, hq, hwq, hmomentum, hprimq, _, _⟩ :=
    exists_continuous_velocity_of_weak_momentum hab u w (fun _ hs ↦ hmin.eq_add_integral hs)
      (fun s ↦ A (s, u s)) (fun s ↦ B (s, u s))
      (hA.comp hpair hdom) (hB.comp hpair hdom)
      (fun s hs ↦ hinv (s, u s) (hdom hs)) Q hQint hPint hweak
  exact ⟨c, q, hq, hwq, hmomentum, hprimq⟩

/-- On a closed time segment with an open spatial domain, a weak minimizer for continuously
differentiable kinetic and potential coefficients has a continuous velocity representative
when the kinetic form is symmetric and its Riesz operator is pointwise invertible.
Position and momentum are integral primitives of that velocity and the corresponding force. -/
theorem IsQuadraticActionMinimizerOn.exists_continuous_velocity
    (hmin : IsQuadraticActionMinimizerOn G V U u w a b)
    (hU : IsOpen U)
    (hG : ContDiffOn ℝ 1 G (Icc a b ×ˢ U)) (hV : ContDiffOn ℝ 1 V (Icc a b ×ˢ U))
    (hsym : ∀ z ∈ Icc a b ×ˢ U, ∀ v v' : E, G z v v' = G z v' v)
    (hunit : ∀ z ∈ Icc a b ×ˢ U,
      IsUnit (InnerProductSpace.continuousLinearMapOfBilin (G z))) :
    ∃ q : ℝ → E, ContinuousOn q (Icc a b) ∧ w =ᵐ[volume.restrict (Icc a b)] q ∧
      (∀ s ∈ Icc a b, u s = u a + ∫ r in a..s, q r) ∧
      ∀ s ∈ Icc a b, InnerProductSpace.continuousLinearMapOfBilin (G (s, u s)) (q s) =
        InnerProductSpace.continuousLinearMapOfBilin (G (a, u a)) (q a) +
          ∫ r in a..s, quadraticForceVector (fderiv ℝ (fun y ↦ G (r, y)) (u r))
            (fderiv ℝ (fun y ↦ V (r, y)) (u r)) (q r) := by
  by_cases hab : a < b
  swap
  · have hs := subsingleton_Icc_of_ge (le_of_not_gt hab)
    refine ⟨w, hs.continuousOn _, EventuallyEq.rfl, fun _ ht ↦ hmin.eq_add_integral ht, ?_⟩
    intro s ht
    rw [hs ht (left_mem_Icc.mpr hmin.le), intervalIntegral.integral_same, add_zero]
  have hA := InnerProductSpace.contDiff_continuousLinearMapOfBilin.comp_contDiffOn hG
  have hB := hA.inverse hunit
  have hinv (z : ℝ × E) (hz : z ∈ Icc a b ×ˢ U) (v : E) :=
    ContinuousLinearMap.ringInverse_apply_apply (hunit z hz) v
  obtain ⟨c, q, hq, hwq, hmomentum, hprimq⟩ :=
    hmin.exists_continuous_velocity_with_primitive hab hU hG hV hsym hB.continuousOn hinv
  let A := fun z : ℝ × E ↦ InnerProductSpace.continuousLinearMapOfBilin (G z)
  let DG₀ := fun s ↦ fderiv ℝ (fun y ↦ G (s, y)) (u s)
  let DV₀ := fun s ↦ fderiv ℝ (fun y ↦ V (s, y)) (u s)
  let Q := fun s ↦ quadraticForceVector (DG₀ s) (DV₀ s) (w s)
  let P := fun s ↦ A (s, u s) (q s)
  let Qq := fun s ↦ quadraticForceVector (DG₀ s) (DV₀ s) (q s)
  have hca : P a = c := by
    simpa only [P, intervalIntegral.integral_same, add_zero] using
      hmomentum a (left_mem_Icc.mpr hab.le)
  refine ⟨q, hq, hwq, hprimq, fun s hs ↦ ?_⟩
  calc
    P s = c + ∫ r in a..s, Q r := hmomentum s hs
    _ = P a + ∫ r in a..s, Qq r := by
      rw [hca]
      congr 1
      apply intervalIntegral.integral_eq_of_ae_eq_Icc (s := s) _ hs
      filter_upwards [hwq] with r hr
      simp only [Q, Qq, hr]

/-- A weak minimizer of a quadratic action with `C^(n+1)` coefficients and a pointwise
invertible symmetric kinetic operator is `C^n` on its closed parameter interval. -/
theorem IsQuadraticActionMinimizerOn.contDiffOn {n : ℕ∞}
    (hmin : IsQuadraticActionMinimizerOn G V U u w a b)
    (hU : IsOpen U)
    (hG : ContDiffOn ℝ ((n : ℕ∞ω) + 1) G (Icc a b ×ˢ U))
    (hV : ContDiffOn ℝ ((n : ℕ∞ω) + 1) V (Icc a b ×ˢ U))
    (hsym : ∀ z ∈ Icc a b ×ˢ U, ∀ v v' : E, G z v v' = G z v' v)
    (hunit : ∀ z ∈ Icc a b ×ˢ U,
      IsUnit (InnerProductSpace.continuousLinearMapOfBilin (G z))) :
    ContDiffOn ℝ n u (Icc a b) := by
  by_cases hab : a < b
  · have h₁ : (1 : ℕ∞ω) ≤ (n : ℕ∞ω) + 1 := by simp
    obtain ⟨q, hq, _, hprimq, hPQ⟩ :=
      hmin.exists_continuous_velocity hU (hG.of_le h₁) (hV.of_le h₁) hsym hunit
    exact contDiffOn_of_quadraticMomentum_primitive hab hU hG hV
      ((InnerProductSpace.contDiff_continuousLinearMapOfBilin.comp_contDiffOn
        (hG.of_le (by simp))).inverse hunit)
      (fun z hz v ↦ ContinuousLinearMap.ringInverse_apply_apply (hunit z hz) v)
      hmin.mapsTo q hq hprimq hPQ
  intro x hx
  apply contDiffWithinAt_singleton.mono
  intro y hy
  exact mem_singleton_iff.mpr (subsingleton_Icc_of_ge (le_of_not_gt hab) hy hx)

end InnerProduct

end TauCeti
