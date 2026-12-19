/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.Normed.Operator.Splitting.Family
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Fredholm.ConstantNullity

/-!
# Transport of kernels along differentiable families

For a family of operators between finite-dimensional spaces, the dimension of the kernel
is upper semicontinuous. Along a real interval, a nonincreasing kernel dimension and a
derivative that annihilates the current kernel imply that the kernels decrease by inclusion.
The argument uses local splitting coordinates and works without symmetry or positivity.

## Main results

* `ContinuousLinearMap.eqOn_ker_of_derivative_apply_eq_zero`: constancy of the kernel on an
  interval of constant nullity, when the derivative annihilates every current kernel.
* `ContinuousLinearMap.antitoneOn_ker_of_derivative_apply_eq_zero`: backward inclusion
  of kernels even when nullity drops.
* `ContinuousLinearMap.antitoneOn_ker_of_derivative_apply₂_eq_zero`: the same criterion
  for a bilinear family, tested on fixed pairs of vectors.

## References

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincare conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Filter Function Module Set
open scoped Topology

namespace ContinuousLinearMap

section Splittings

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- Complementary coordinates chosen at a reference operator remain invertible near it. -/
private theorem exists_eventually_isInvertible_prod_comp {X : Type*} [TopologicalSpace X]
    {A : X → E →L[𝕜] F} {S : Set X} {t : X} (hA : ContinuousWithinAt A S t) :
    ∃ p : F →L[𝕜] (A t).range, ∃ q : E →L[𝕜] (A t).ker,
      (∀ v : (A t).ker, q v = v) ∧ ((p ∘L A t).prod q).IsInvertible ∧
      ∀ᶠ s in 𝓝[S] t, ((p ∘L A s).prod q).IsInvertible := by
  -- Work in the operator space so the argument also applies at boundary points of `S`.
  obtain ⟨p, -, q, hq, U, hU, htU, hinv⟩ := exists_isOpen_isInvertible_prod_comp
    (A := id) (x₀ := A t) continuousAt_id
  exact ⟨p, q, hq, hinv _ htU,
    (hA.eventually (hU.mem_nhds htU)).mono fun s hs ↦ hinv _ hs⟩

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] in
/-- Projecting the target preserves the kernel if the resulting split map is invertible
and the kernel already has the dimension of the complementary coordinate. -/
private theorem ker_comp_eq_of_finrank_eq {A : E →L[𝕜] F} {P K : Type*}
    [NormedAddCommGroup P] [NormedSpace 𝕜 P] [NormedAddCommGroup K] [NormedSpace 𝕜 K]
    {p : F →L[𝕜] P} {q : E →L[𝕜] K} (h : ((p ∘L A).prod q).IsInvertible)
    (hdim : finrank 𝕜 A.ker = finrank 𝕜 K) : (p ∘L A).ker = A.ker := by
  have hle : A.ker ≤ (p ∘L A).ker :=
    LinearMap.ker_le_ker_comp A.toLinearMap p.toLinearMap
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  rw [← (kerEquivOfProd _ q h).toLinearEquiv.finrank_eq, hdim]

end Splittings

section Derivative

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
/-- Differentiating the two equations for the kernel section gives zero derivative of the
section when the derivative of the operator annihilates the kernel. -/
private theorem hasDerivWithinAt_kerSection_zero {A D : ℝ → E →L[ℝ] F} {S : Set ℝ} {t : ℝ}
    {P K : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace E]
    {p : F →L[ℝ] P} {q : E →L[ℝ] K} (ht : t ∈ S) (hu : UniqueDiffWithinAt ℝ S t)
    (hA : HasDerivWithinAt A (D t) S t) (h : ∀ s ∈ S, ((p ∘L A s).prod q).IsInvertible)
    (hdim : finrank ℝ (A t).ker = finrank ℝ K) (hann : ∀ v ∈ (A t).ker, D t v = 0)
    (c : K) : HasDerivWithinAt (fun s ↦ (p ∘L A s).kerSection q c) 0 S t := by
  let B := fun s ↦ p ∘L A s
  let y := fun s ↦ (B s).kerSection q c
  have hB : HasDerivWithinAt B (p ∘L D t) S t := by
    simpa only [ContinuousLinearMap.zero_comp, zero_add] using
      (hasDerivWithinAt_const t S p).clm_comp hA
  have hy : DifferentiableWithinAt ℝ y S t := by
    apply DifferentiableWithinAt.clm_apply _ (differentiableWithinAt_const c)
    exact ((contDiffAt_kerSection (h t ht) (n := 1)).differentiableAt (by simp))
      |>.comp_differentiableWithinAt t
        (hB.differentiableWithinAt.prodMk (differentiableWithinAt_const q))
  let d := derivWithin y S t
  have hd : HasDerivWithinAt y d S t := hy.hasDerivWithinAt
  have hn : y t ∈ (A t).ker := by
    rw [← ker_comp_eq_of_finrank_eq (h t ht) hdim]
    exact (B t).kerSection_mem_ker (q := q) c
  have hf : HasDerivWithinAt (fun s ↦ B s (y s)) 0 S t :=
    (hasDerivWithinAt_const t S 0).congr_of_mem (fun s _ ↦ (B s).apply_kerSection (q := q) c) ht
  have hg : HasDerivWithinAt (fun s ↦ q (y s)) 0 S t :=
    (hasDerivWithinAt_const t S c).congr_of_mem
      (fun s hs ↦ apply_kerSection_right (h s hs) c) ht
  have hfirst : B t d = 0 := by
    have he := ((hB.clm_apply hd).derivWithin hu).symm.trans (hf.derivWithin hu)
    simpa only [comp_apply, hann _ hn, map_zero, zero_add] using he
  have hsecond : q d = 0 :=
    ((q.hasFDerivAt.comp_hasDerivWithinAt t hd).derivWithin hu).symm.trans (hg.derivWithin hu)
  have hzero : d = 0 := (h t ht).injective <| by
    rw [map_zero, prod_apply]
    exact Prod.ext hfirst hsecond
  simpa only [hzero] using hd

/-- On a convex set of constant nullity, a derivative that annihilates each current kernel
forces all the kernels to coincide. -/
theorem eqOn_ker_of_derivative_apply_eq_zero {A D : ℝ → E →L[ℝ] F} {S : Set ℝ}
    {k : ℕ}
    (hS : Convex ℝ S) (hu : UniqueDiffOn ℝ S) (hA : ∀ t ∈ S, HasDerivWithinAt A (D t) S t)
    (hdim : ∀ t ∈ S, finrank ℝ (A t).ker = k)
    (hann : ∀ t ∈ S, ∀ v ∈ (A t).ker, D t v = 0) {s : ℝ} (hs : s ∈ S) :
    EqOn (fun t ↦ (A t).ker) (fun _ ↦ (A s).ker) S := by
  have hlocal (t : ℝ) (ht : t ∈ S) :
      ∃ r > 0, ∀ z ∈ Metric.ball t r ∩ S, (A z).ker = (A t).ker := by
    obtain ⟨p, q, hq, hinv, hnear⟩ :=
      exists_eventually_isInvertible_prod_comp (hA t ht).continuousWithinAt
    obtain ⟨r, hr, hrad⟩ := Metric.mem_nhdsWithin_iff.mp hnear
    let V := S ∩ Metric.ball t r
    have htV : t ∈ V := ⟨ht, Metric.mem_ball_self hr⟩
    have hi (z : ℝ) (hz : z ∈ V) : ((p ∘L A z).prod q).IsInvertible := hrad ⟨hz.2, hz.1⟩
    have hdim' (z : ℝ) (hz : z ∈ V) : finrank ℝ (A z).ker = finrank ℝ (A t).ker :=
      (hdim z hz.1).trans (hdim t ht).symm
    let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
    refine ⟨r, hr, fun z hz ↦ ?_⟩
    have hzV : z ∈ V := ⟨hz.2, hz.1⟩
    refine (Submodule.eq_of_le_of_finrank_eq (fun v hv ↦ ?_) (hdim' z hzV).symm).symm
    let c : (A t).ker := ⟨v, hv⟩
    have hD (w : ℝ) (hw : w ∈ V) := hasDerivWithinAt_kerSection_zero hw
      ((hu.inter Metric.isOpen_ball) w hw) ((hA w hw.1).mono inter_subset_left)
      hi (hdim' w hw) (hann w hw.1) c
    have heq := (hS.inter (convex_ball t r)).norm_image_sub_le_of_norm_hasDerivWithin_le
      hD (fun _ _ ↦ le_rfl) htV hzV
    have hconst : (p ∘L A z).kerSection q c = (p ∘L A t).kerSection q c := by
      simpa only [norm_zero, zero_mul, norm_le_zero_iff, sub_eq_zero] using heq
    have hfix : (p ∘L A t).kerSection q c = v := by
      have hqv : q v = c := hq c
      rw [← hqv]
      exact kerSection_apply_of_mem_ker hinv (by simp only [LinearMap.mem_ker, coe_coe,
        comp_apply, show A t v = 0 from hv, map_zero])
    rw [← hconst.trans hfix, ← ker_comp_eq_of_finrank_eq (hi z hzV) (hdim' z hzV)]
    exact (p ∘L A z).kerSection_mem_ker (q := q) c
  let K : S → Submodule ℝ E := fun t ↦ (A t).ker
  have hK : IsLocallyConstant K := (IsLocallyConstant.iff_eventually_eq K).mpr fun t ↦ by
    obtain ⟨r, hr, h⟩ := hlocal t t.property
    filter_upwards [(continuous_subtypeVal.tendsto t).eventually (Metric.ball_mem_nhds t.val hr)]
      with z hz using h z ⟨hz, z.property⟩
  let : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS.isPreconnected
  exact fun t ht ↦ hK.apply_eq_of_preconnectedSpace ⟨t, ht⟩ ⟨s, hs⟩

/-- Near each time, the nonincreasing nullity is constant on a sufficiently short left interval.
The derivative condition then identifies all kernels on that interval. -/
private theorem exists_left_ker_eq {A D : ℝ → E →L[ℝ] F} {a b : ℝ}
    (hA : ∀ t ∈ Ioc a b, HasDerivWithinAt A (D t) (Ioc a b) t)
    (hdim : AntitoneOn (fun t ↦ finrank ℝ (A t).ker) (Ioc a b))
    (hann : ∀ t ∈ Ioc a b, ∀ v ∈ (A t).ker, D t v = 0)
    {t : ℝ} (ht : t ∈ Ioc a b) :
    ∃ r > 0, ∀ s ∈ Ioc a t, t - r < s → (A s).ker = (A t).ker := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  have hUpper : ∀ᶠ s in 𝓝[Ioc a b] t, finrank ℝ (A s).ker ≤ finrank ℝ (A t).ker :=
    (hA t ht).continuousWithinAt.eventually
      (IsFredholm.eventually_finrank_ker_le (T := id) (x₀ := A t)
        (isFredholm_of_finiteDimensional (A t)) continuousAt_id)
  obtain ⟨r, hr, hrad⟩ := Metric.mem_nhdsWithin_iff.mp hUpper
  refine ⟨r, hr, fun s hs hs' ↦ ?_⟩
  rcases hs.2.eq_or_lt with rfl | hst
  · rfl
  have hsub : Icc s t ⊆ Ioc a b := fun z hz ↦ ⟨hs.1.trans_le hz.1, hz.2.trans ht.2⟩
  have hdim' (z : ℝ) (hz : z ∈ Icc s t) : finrank ℝ (A z).ker = finrank ℝ (A t).ker := by
    refine le_antisymm (hrad ⟨?_, hsub hz⟩) (hdim (hsub hz) ht hz.2)
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hz.2)]
    linarith [hz.1]
  exact eqOn_ker_of_derivative_apply_eq_zero (convex_Icc s t) (uniqueDiffOn_Icc hst)
    (fun z hz ↦ (hA z (hsub hz)).mono hsub) hdim' (fun z hz ↦ hann z (hsub hz))
    (right_mem_Icc.mpr hst.le) (left_mem_Icc.mpr hst.le)

/-- If nullity is nonincreasing and the derivative annihilates the current kernel, all kernel
vectors at a later time already belong to the earlier kernels. Continuity suffices at the
initial endpoint. -/
theorem antitoneOn_ker_of_derivative_apply_eq_zero {A D : ℝ → E →L[ℝ] F} {a b : ℝ}
    (hc : ContinuousOn A (Icc a b))
    (hA : ∀ t ∈ Ioc a b, HasDerivWithinAt A (D t) (Ioc a b) t)
    (hdim : AntitoneOn (fun t ↦ finrank ℝ (A t).ker) (Ioc a b))
    (hann : ∀ t ∈ Ioc a b, ∀ v ∈ (A t).ker, D t v = 0) :
    AntitoneOn (fun t ↦ (A t).ker) (Icc a b) := by
  intro s hs t ht hst v hv
  rcases hst.eq_or_lt with rfl | hst
  · exact hv
  let Z := {r : ℝ | A r v = 0}
  have hcont : ContinuousOn (fun r ↦ A r v) (Icc a b) :=
    hc.clm_apply continuousOn_const
  obtain ⟨C, hC, hCZ⟩ := continuousOn_iff_isClosed.mp hcont {0} isClosed_singleton
  have hclosed : IsClosed (Z ∩ Icc s t) := by
    rw [show Z ∩ Icc s t = (Z ∩ Icc a b) ∩ Icc s t by
      rw [inter_assoc, inter_eq_right.mpr (Icc_subset_Icc hs.1 ht.2)],
      show Z ∩ Icc a b = C ∩ Icc a b from hCZ]
    exact (hC.inter isClosed_Icc).inter isClosed_Icc
  apply hclosed.mem_of_ge_of_forall_exists_lt (show t ∈ Z from hv) hst.le
  intro r hr
  obtain ⟨δ, hδ, h⟩ := exists_left_ker_eq hA hdim hann
    ⟨hs.1.trans_lt hr.2.1, hr.2.2.trans ht.2⟩
  obtain ⟨z, hz, hzr⟩ := exists_between (max_lt hr.2.1 (sub_lt_self r hδ))
  have hsz : s ≤ z := (le_max_left _ _).trans hz.le
  have hzr' : (A z).ker = (A r).ker := h z
    ⟨hs.1.trans_lt ((le_max_left _ _).trans_lt hz), hzr.le⟩ ((le_max_right _ _).trans_lt hz)
  have hzv : v ∈ (A z).ker := by
    rw [hzr']
    exact hr.1
  exact ⟨z, hzv, hsz, hzr⟩

end Derivative

/-- The kernel transport criterion can be tested on fixed pairings for a bilinear family
on finite-dimensional spaces. -/
theorem antitoneOn_ker_of_derivative_apply₂_eq_zero {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {A : ℝ → E →L[ℝ] F →L[ℝ] G} {a b : ℝ}
    (hc : ContinuousOn A (Icc a b))
    (hA : ∀ t ∈ Ioc a b, ∀ v w,
      DifferentiableWithinAt ℝ (fun s ↦ A s v w) (Ioc a b) t)
    (hdim : AntitoneOn (fun t ↦ finrank ℝ (A t).ker) (Ioc a b))
    (hann : ∀ t ∈ Ioc a b, ∀ v ∈ (A t).ker,
      ∀ w, HasDerivWithinAt (fun s ↦ A s v w) 0 (Ioc a b) t) :
    AntitoneOn (fun t ↦ (A t).ker) (Icc a b) := by
  let D := fun t ↦ derivWithin A (Ioc a b) t
  have hD (t : ℝ) (ht : t ∈ Ioc a b) : HasDerivWithinAt A (D t) (Ioc a b) t :=
    (TauCeti.differentiableWithinAt_clm_apply₂.mpr (hA t ht)).hasDerivWithinAt
  refine antitoneOn_ker_of_derivative_apply_eq_zero hc hD hdim fun t ht v hv ↦ ?_
  have hu := uniqueDiffOn_Ioc a b t ht
  ext w
  have h₁ := TauCeti.hasDerivWithinAt_clm_apply₂.mp (hD t ht) v w
  exact (h₁.derivWithin hu).symm.trans ((hann t ht v hv w).derivWithin hu)

end ContinuousLinearMap
