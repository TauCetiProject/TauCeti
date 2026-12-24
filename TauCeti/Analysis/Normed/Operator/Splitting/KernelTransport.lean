/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.Normed.Operator.Splitting.Family
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Topology.LocallyConstant.Preconnected
import TauCeti.Topology.Order.Interval.Basic

/-!
# Transport of kernels along differentiable families

For families of operators on a finite-dimensional real domain, constant nullity gives constant
kernels on a convex set if the derivative annihilates each current kernel. On `Icc a b`, kernels
decrease by inclusion if the family is continuous on `Icc a b`, its derivative exists and
annihilates the current kernel on `Ioo a b`, and nullity is nonincreasing on `Ioc a b`.
For bilinear families on two finite-dimensional real spaces, the derivative conditions can
be tested on fixed pairs of vectors.

## Main results

* `ContinuousLinearMap.eqOn_ker_of_hasDerivWithinAt_apply_eq_zero`: constancy of the kernel on a
  convex set of constant nullity, when the derivative annihilates every current kernel.
* `ContinuousLinearMap.antitoneOn_ker_of_hasDerivWithinAt_apply_eq_zero`: backward inclusion
  of kernels even when nullity drops.
* `ContinuousLinearMap.antitoneOn_ker_of_hasDerivWithinAt_apply₂_eq_zero`: the same criterion
  for a bilinear family, tested on fixed pairs of vectors.

## References

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincare conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Filter Function Module Set
open scoped Topology

namespace ContinuousLinearMap

section Derivative

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Differentiating the two equations for the kernel section gives zero derivative of the
section when the derivative of the operator annihilates the kernel. -/
private theorem hasDerivWithinAt_kerSection_zero {A D : ℝ → E →L[ℝ] F} {S : Set ℝ} {t : ℝ}
    {P K : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace E]
    {p : F →L[ℝ] P} {q : E →L[ℝ] K} (ht : t ∈ S) (hu : UniqueDiffWithinAt ℝ S t)
    (hA : HasDerivWithinAt A (D t) S t) (h : ∀ s ∈ S, ((p ∘L A s).prod q).IsInvertible)
    (hdim : finrank ℝ (A t).ker = finrank ℝ K) (hann : ∀ v ∈ (A t).ker, D t v = 0)
    (c : K) : HasDerivWithinAt (fun s ↦ (p ∘L A s).kerSection q c) 0 S t := by
  let B := fun s ↦ p ∘L A s
  let y := fun s ↦ (B s).kerSection q c
  have hB : HasDerivWithinAt B (p ∘L D t) S t := hA.const_clm_comp p
  have hy : DifferentiableWithinAt ℝ y S t := by
    apply DifferentiableWithinAt.clm_apply _ (differentiableWithinAt_const c)
    exact ((contDiffAt_kerSection (h t ht) (n := 1)).differentiableAt (by simp))
      |>.comp_differentiableWithinAt t
        (hB.differentiableWithinAt.prodMk (differentiableWithinAt_const q))
  let d := derivWithin y S t
  have hd : HasDerivWithinAt y d S t := hy.hasDerivWithinAt
  have hn : y t ∈ (A t).ker := by
    rw [← (A t).ker_comp_eq_of_finrank_eq (h t ht) hdim]
    exact (B t).kerSection_mem_ker (q := q) c
  have hf : HasDerivWithinAt (fun s ↦ B s (y s)) 0 S t :=
    (hasDerivWithinAt_const t S 0).congr_of_mem (fun s _ ↦ (B s).apply_kerSection (q := q) c) ht
  have hg : HasDerivWithinAt (fun s ↦ q (y s)) 0 S t :=
    (hasDerivWithinAt_const t S c).congr_of_mem
      (fun s hs ↦ apply_kerSection_right (h s hs) c) ht
  have hfirst : B t d = 0 := by
    have he := hu.eq_deriv _ (hB.clm_apply hd) hf
    simpa only [comp_apply, hann _ hn, map_zero, zero_add] using he
  have hsecond : q d = 0 :=
    hu.eq_deriv _ (q.hasFDerivAt.comp_hasDerivWithinAt t hd) hg
  have hzero : d = 0 := (h t ht).injective <| by
    rw [map_zero, prod_apply]
    exact Prod.ext hfirst hsecond
  simpa only [hzero] using hd

variable [FiniteDimensional ℝ E]

/-- In local splitting coordinates on a convex set of constant nullity, the derivative
condition identifies the kernels on a smaller neighbourhood. -/
private theorem exists_ball_ker_eq {A D : ℝ → E →L[ℝ] F} {S : Set ℝ}
    {k : ℕ}
    (hS : Convex ℝ S) (hu : UniqueDiffOn ℝ S) (hA : ∀ t ∈ S, HasDerivWithinAt A (D t) S t)
    (hdim : ∀ t ∈ S, finrank ℝ (A t).ker = k)
    (hann : ∀ t ∈ S, ∀ v ∈ (A t).ker, D t v = 0) {t : ℝ} (ht : t ∈ S) :
    ∃ r > 0, ∀ z ∈ Metric.ball t r ∩ S, (A z).ker = (A t).ker := by
  obtain ⟨p, -, q, hq, hinv, hnear⟩ :=
    exists_eventually_isInvertible_prod_comp (hA t ht).continuousWithinAt
      (Submodule.ClosedComplemented.of_finiteDimensional (A t).range)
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
  have hconst := (hS.inter (convex_ball t r)).isPreconnected.eq_of_hasDerivWithinAt_zero
    hD hzV htV
  have hfix : (p ∘L A t).kerSection q c = v := by
    have hqv : q v = c := hq c
    rw [← hqv]
    have hv₀ : A t v = 0 := LinearMap.mem_ker.mp hv
    exact kerSection_apply_of_mem_ker hinv (by simp only [LinearMap.mem_ker, coe_coe,
      comp_apply, hv₀, map_zero])
  rw [← hconst.trans hfix, ← (A z).ker_comp_eq_of_finrank_eq (hi z hzV) (hdim' z hzV)]
  exact (p ∘L A z).kerSection_mem_ker (q := q) c

/-- On a convex set of constant nullity, a derivative that annihilates each current kernel
forces all the kernels to coincide. -/
theorem eqOn_ker_of_hasDerivWithinAt_apply_eq_zero {A D : ℝ → E →L[ℝ] F} {S : Set ℝ}
    {k : ℕ}
    (hS : Convex ℝ S) (hA : ∀ t ∈ S, HasDerivWithinAt A (D t) S t)
    (hdim : ∀ t ∈ S, finrank ℝ (A t).ker = k)
    (hann : ∀ t ∈ S, ∀ v ∈ (A t).ker, D t v = 0) {s : ℝ} (hs : s ∈ S) :
    EqOn (fun t ↦ (A t).ker) (fun _ ↦ (A s).ker) S := by
  rcases S.subsingleton_or_nontrivial with h | h
  · exact fun t ht ↦ congrArg (fun z ↦ (A z).ker) (h ht hs)
  have hu := uniqueDiffOn_convex hS (hS.nontrivial_iff_nonempty_interior.mp h)
  intro t ht
  refine hS.isPreconnected.apply_eq_of_eventually_eq (f := fun u ↦ (A u).ker) (fun t ht ↦ ?_) ht hs
  exact Metric.mem_nhdsWithin_iff.mpr (exists_ball_ker_eq hS hu hA hdim hann ht)

/-- Near each time, the nonincreasing nullity is constant on a sufficiently short left interval.
The derivative condition identifies the kernels before the right endpoint. Continuity extends
kernel membership to that endpoint, and equal nullity gives equality there. -/
private theorem exists_left_ker_eq {A D : ℝ → E →L[ℝ] F} {a b : ℝ}
    (hc : ContinuousOn A (Icc a b))
    (hA : ∀ t ∈ Ioo a b, HasDerivWithinAt A (D t) (Ioo a b) t)
    (hdim : AntitoneOn (fun t ↦ finrank ℝ (A t).ker) (Ioc a b))
    (hann : ∀ t ∈ Ioo a b, ∀ v ∈ (A t).ker, D t v = 0)
    {t : ℝ} (ht : t ∈ Ioc a b) :
    ∃ r > 0, ∀ s ∈ Ioc a t, t - r < s → (A s).ker = (A t).ker := by
  obtain ⟨p, -, q, -, -, hnear⟩ :=
    exists_eventually_isInvertible_prod_comp (hc t (Ioc_subset_Icc_self ht))
      (Submodule.ClosedComplemented.of_finiteDimensional (A t).range)
  have hUpper : ∀ᶠ s in 𝓝[Icc a b] t, finrank ℝ (A s).ker ≤ finrank ℝ (A t).ker :=
    hnear.mono fun s hi ↦ calc
      finrank ℝ (A s).ker ≤ finrank ℝ (p ∘L A s).ker := by
        apply Submodule.finrank_mono
        simpa only [toLinearMap_comp] using
          LinearMap.ker_le_ker_comp (A s).toLinearMap p.toLinearMap
      _ = finrank ℝ (A t).ker := (kerEquivOfProd _ q hi).toLinearEquiv.finrank_eq.symm
  obtain ⟨r, hr, hrad⟩ := Metric.mem_nhdsWithin_iff.mp hUpper
  refine ⟨r, hr, fun s hs hs' ↦ ?_⟩
  rcases hs.2.eq_or_lt with rfl | hst
  · rfl
  have hsub : Icc s t ⊆ Ioc a b := Icc_subset_Ioc hs.1 ht.2
  have hdim' (z : ℝ) (hz : z ∈ Icc s t) : finrank ℝ (A z).ker = finrank ℝ (A t).ker :=
    le_antisymm (hrad ⟨Real.Icc_subset_ball hs' (lt_add_of_pos_right t hr) hz,
      Ioc_subset_Icc_self (hsub hz)⟩)
      (hdim (hsub hz) ht hz.2)
  have hinner : Ico s t ⊆ Ioo a b := Ico_subset_Ioo hs.1 ht.2
  have heq := eqOn_ker_of_hasDerivWithinAt_apply_eq_zero (convex_Ico s t)
    (fun z hz ↦ (hA z (hinner hz)).mono hinner) (fun z hz ↦ hdim' z (Ico_subset_Icc_self hz))
    (fun z hz ↦ hann z (hinner hz)) (left_mem_Ico.mpr hst)
  refine Submodule.eq_of_le_of_finrank_eq ?_ (hdim' s (left_mem_Icc.mpr hst.le))
  intro v hv
  have hzero : Set.EqOn (fun z ↦ A z v) (fun _ ↦ 0) (Ico s t) := by
    intro z hz
    have hz' : (A z).ker = (A s).ker := heq hz
    exact LinearMap.mem_ker.mp (hz'.symm ▸ hv : v ∈ (A z).ker)
  have hcont := (hc.mono (Icc_subset_Icc hs.1.le ht.2)).clm_apply (continuousOn_const (c := v))
  apply LinearMap.mem_ker.mpr
  exact hzero.of_subset_closure hcont continuousOn_const Ico_subset_Icc_self
    (closure_Ico hst.ne).symm.subset (right_mem_Icc.mpr hst.le)

/-- If nullity is nonincreasing and the derivative annihilates the current kernel, all kernel
vectors at a later time already belong to the earlier kernels. No derivative is required at
either endpoint. -/
theorem antitoneOn_ker_of_hasDerivWithinAt_apply_eq_zero {A D : ℝ → E →L[ℝ] F} {a b : ℝ}
    (hc : ContinuousOn A (Icc a b))
    (hA : ∀ t ∈ Ioo a b, HasDerivWithinAt A (D t) (Ioo a b) t)
    (hdim : AntitoneOn (fun t ↦ finrank ℝ (A t).ker) (Ioc a b))
    (hann : ∀ t ∈ Ioo a b, ∀ v ∈ (A t).ker, D t v = 0) :
    AntitoneOn (fun t ↦ (A t).ker) (Icc a b) := by
  intro s hs t ht hst v hv
  rcases hst.eq_or_lt with rfl | hst
  · exact hv
  let Z := (fun r ↦ A r v) ⁻¹' ({0} : Set F)
  have hcont : ContinuousOn (fun r ↦ A r v) (Icc a b) :=
    hc.clm_apply continuousOn_const
  have hclosed : IsClosed (Z ∩ Icc s t) := by
    rw [inter_comm]
    exact (hcont.mono (Icc_subset_Icc hs.1 ht.2)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_singleton
  have hmem (r : ℝ) : r ∈ Z ↔ A r v = 0 := mem_preimage.trans mem_singleton_iff
  apply LinearMap.mem_ker.mpr
  apply (hmem s).mp
  apply hclosed.mem_of_ge_of_forall_exists_lt ((hmem t).mpr (LinearMap.mem_ker.mp hv)) hst.le
  intro r hr
  obtain ⟨δ, hδ, h⟩ := exists_left_ker_eq hc hA hdim hann
    ⟨hs.1.trans_lt hr.2.1, hr.2.2.trans ht.2⟩
  obtain ⟨z, hz, hzr⟩ := exists_between (max_lt hr.2.1 (sub_lt_self r hδ))
  have hsz : s ≤ z := (le_max_left _ _).trans hz.le
  have hzr' : (A z).ker = (A r).ker := h z
    ⟨hs.1.trans_lt ((le_max_left _ _).trans_lt hz), hzr.le⟩ ((le_max_right _ _).trans_lt hz)
  have hzv : v ∈ (A z).ker := by
    rw [hzr']
    exact LinearMap.mem_ker.mpr ((hmem r).mp hr.1)
  exact ⟨z, (hmem z).mpr (LinearMap.mem_ker.mp hzv), hsz, hzr⟩

end Derivative

/-- The kernel transport criterion can be tested on fixed pairings for a bilinear family
with finite-dimensional input spaces. -/
theorem antitoneOn_ker_of_hasDerivWithinAt_apply₂_eq_zero {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {A : ℝ → E →L[ℝ] F →L[ℝ] G} {a b : ℝ}
    (hc : ContinuousOn A (Icc a b))
    (hA : ∀ t ∈ Ioo a b, ∀ v w,
      DifferentiableWithinAt ℝ (fun s ↦ A s v w) (Ioo a b) t)
    (hdim : AntitoneOn (fun t ↦ finrank ℝ (A t).ker) (Ioc a b))
    (hann : ∀ t ∈ Ioo a b, ∀ v ∈ (A t).ker,
      ∀ w, HasDerivWithinAt (fun s ↦ A s v w) 0 (Ioo a b) t) :
    AntitoneOn (fun t ↦ (A t).ker) (Icc a b) := by
  let D := fun t ↦ derivWithin A (Ioo a b) t
  have hD (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivWithinAt A (D t) (Ioo a b) t :=
    (TauCeti.differentiableWithinAt_clm_apply₂.mpr (hA t ht)).hasDerivWithinAt
  refine antitoneOn_ker_of_hasDerivWithinAt_apply_eq_zero hc hD hdim fun t ht v hv ↦ ?_
  have hu := uniqueDiffOn_Ioo a b t ht
  ext w
  have h₁ := TauCeti.hasDerivWithinAt_clm_apply₂.mp (hD t ht) v w
  exact hu.eq_deriv _ h₁ (hann t ht v hv w)

end ContinuousLinearMap
