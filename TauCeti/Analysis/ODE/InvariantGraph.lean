/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.ODE.InvariantSet
import TauCeti.Analysis.Normed.Group.Lipschitz
import TauCeti.Analysis.ODE.ExistUnique
import TauCeti.Analysis.ODE.UniformTime

/-!
# Invariant graphs of a vector field

For a vector field `v` on a product `E × F`, a graph `y = k x` is *invariant* when every solution
of `p' = v p` on an interval `[a, b]` with `a ≤ 0 ≤ b` that lies on the graph at time `0` lies on
it at all times of `[a, b]`. For a locally Lipschitz field and a `C¹` graph this holds exactly when
the field is tangent to the graph, `Dk(x) (v (x, k x)).1 = (v (x, k x)).2` for every `x`, provided
`E` and `F` are complete (completeness is needed only for the direction from invariance to
tangency).

## Main definitions

* `TauCeti.IsInvariantGraph v k`: every solution of `p' = v p` starting on the graph of `k` stays
  on it, forwards and backwards in time.

## Main results

* `TauCeti.isInvariantGraph_iff_isInvariantSet`: the graph of `k` is invariant exactly when the set
  `{p | p.2 = k p.1}` is invariant in the sense of `TauCeti.IsInvariantSet`.
* `TauCeti.IsInvariantGraph.fderiv_apply_fst_eq_snd`: an invariant graph of a locally Lipschitz
  field on a product of complete spaces is tangent to the field wherever `k` is differentiable.
* `LocallyLipschitz.isInvariantGraph_of_fderiv_apply_fst_eq_snd`: a `C¹` graph tangent to a
  locally Lipschitz field is invariant.
* `LocallyLipschitz.isInvariantGraph_iff`: the two combined, on a product of complete spaces.

## References

* E. Shchepakina, V. Sobolev and M. P. Mortell, *Singular Perturbations: Introduction to System
  Order Reduction Methods with Applications*, Lecture Notes in Mathematics 2114, Springer, 2014,
  Definition 4, §2.1, p. 25.
-/

public section

noncomputable section

open Set Topology
open scoped NNReal

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {v : E × F → E × F} {k : E → F}

/-- The graph `y = k x` is invariant under the vector field `v` on `E × F` when every solution of
`p' = v p` on an interval `[a, b]` with `a ≤ 0 ≤ b` which lies on the graph at time `0` lies on it
at every time of `[a, b]`. -/
def IsInvariantGraph (v : E × F → E × F) (k : E → F) : Prop :=
  ∀ (γ : ℝ → E × F) (a b : ℝ), a ≤ 0 → 0 ≤ b → IsIntegralCurveOn γ (fun _ => v) (Icc a b) →
    (γ 0).2 = k (γ 0).1 → ∀ t ∈ Icc a b, (γ t).2 = k (γ t).1

theorem isInvariantGraph_def (v : E × F → E × F) (k : E → F) :
    IsInvariantGraph v k ↔ ∀ (γ : ℝ → E × F) (a b : ℝ), a ≤ 0 → 0 ≤ b →
      IsIntegralCurveOn γ (fun _ => v) (Icc a b) → (γ 0).2 = k (γ 0).1 →
        ∀ t ∈ Icc a b, (γ t).2 = k (γ t).1 :=
  Iff.rfl

/-- A graph `y = k x` is invariant under a field `v` on `E × F` in the sense of
`TauCeti.IsInvariantGraph`, which tests solutions on intervals `[a, b]` with `a ≤ 0 ≤ b`, exactly
when it is an invariant set in the sense of `TauCeti.IsInvariantSet`, which tests solutions on any
interval of times containing `0`. -/
theorem isInvariantGraph_iff_isInvariantSet :
    IsInvariantGraph v k ↔ IsInvariantSet v {p | p.2 = k p.1} := by
  rw [isInvariantGraph_def]
  refine ⟨fun h ↦ isInvariantSet_iff.2 fun J hJ h₀ γ hγ hγ₀ t ht ↦ ?_, fun h γ a b ha hb hγ hγ₀ ↦
    h.mapsTo ordConnected_Icc ⟨ha, hb⟩ hγ hγ₀⟩
  -- To reach a time `t ∈ J`, restrict the solution to `[min 0 t, max 0 t] ⊆ J`.
  exact h γ _ _ (min_le_left 0 t) (le_max_left 0 t)
    (hγ.mono (hJ.out (min_rec' (· ∈ J) h₀ ht) (max_rec' (· ∈ J) h₀ ht))) hγ₀ t
    ⟨min_le_right 0 t, le_max_right 0 t⟩

/-- **Tangency of an invariant graph.** If the graph of `k` is invariant under a locally
Lipschitz field `v` on the product of complete spaces `E × F`, and `k` is differentiable at `x`,
then `v` is tangent to the graph at `(x, k x)`: `Dk(x) (v (x, k x)).1 = (v (x, k x)).2`. -/
theorem IsInvariantGraph.fderiv_apply_fst_eq_snd [CompleteSpace E] [CompleteSpace F]
    (h : IsInvariantGraph v k) (hv : LocallyLipschitz v) {x : E} (hk : DifferentiableAt ℝ k x) :
    fderiv ℝ k x (v (x, k x)).1 = (v (x, k x)).2 := by
  obtain ⟨δ, hδ, hα⟩ := hv.exists_eq_forall_mem_Icc_hasDerivWithinAt (x, k x)
  obtain ⟨α, hα0, hα'⟩ := hα 0
  rw [zero_sub, zero_add] at hα'
  have hI : Icc (-δ) δ ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (neg_neg_iff_pos.2 hδ) hδ
  -- The local solution through `(x, k x)` stays on the graph near time `0`.
  have hon : ∀ᶠ t in 𝓝 (0 : ℝ), (α t).2 = k (α t).1 :=
    Filter.mem_of_superset hI fun t ht =>
      h α (-δ) δ (neg_nonpos.2 hδ.le) hδ.le hα' (by rw [hα0]) t ht
  have hd : HasDerivAt α (v (α 0)) 0 := (hα' 0 (mem_of_mem_nhds hI)).hasDerivAt hI
  have hsnd : HasDerivAt (fun t => (α t).2) (v (α 0)).2 0 :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := α 0)).comp_hasDerivAt 0 hd
  have hfst : HasDerivAt (fun t => (α t).1) (v (α 0)).1 0 :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := α 0)).comp_hasDerivAt 0 hd
  have hcomp := hk.hasFDerivAt.comp_hasDerivAt_of_eq 0 hfst (by rw [hα0])
  have := (hcomp.congr_of_eventuallyEq hon).unique hsnd
  rwa [hα0] at this

/-- **Invariance of a tangent graph.** If `v` is a locally Lipschitz field on `E × F`, `k` is
`C¹` and `Dk(x) (v (x, k x)).1 = (v (x, k x)).2` for every `x`, then the graph of `k` is
invariant under `v`: along a solution the deviation `y - k x` solves a linear-growth equation
with the zero solution, so it vanishes once it vanishes at time `0`. -/
theorem _root_.LocallyLipschitz.isInvariantGraph_of_fderiv_apply_fst_eq_snd
    (hv : LocallyLipschitz v)
    (hk : ContDiff ℝ 1 k) (h : ∀ x, fderiv ℝ k x (v (x, k x)).1 = (v (x, k x)).2) :
    IsInvariantGraph v k := by
  intro γ a b ha hb hγ h0 t ht
  have hγc := hγ.continuousOn
  have hxc : ContinuousOn (fun s => (γ s).1) (Icc a b) := continuous_fst.comp_continuousOn hγc
  -- `v` is `L`-Lipschitz on the compact set of the points of the solution and of the graph
  -- above it, and `Dk` is bounded by `C` along the solution.
  set B := γ '' Icc a b ∪ (fun s => ((γ s).1, k (γ s).1)) '' Icc a b
  have hB : IsCompact B := (isCompact_Icc.image_of_continuousOn hγc).union
    (isCompact_Icc.image_of_continuousOn (hxc.prodMk (hk.continuous.comp_continuousOn hxc)))
  obtain ⟨L, hL⟩ := hv.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hB
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hk.continuous_fderiv one_ne_zero).comp_continuousOn hxc)
  -- The deviation `w = y - k x` solves `w' = V s w`, and so does `0`.
  set V : ℝ → F → F := fun s u =>
    (v ((γ s).1, k (γ s).1 + u)).2 - fderiv ℝ k (γ s).1 (v ((γ s).1, k (γ s).1 + u)).1
  have hι (x : E) (y : F) : LipschitzWith (1 * 1) fun u : F => (x, y + u) :=
    (LipschitzWith.prodMk_left x).comp (isometry_add_left y).lipschitzWith
  have hV (s : ℝ) (hs : s ∈ Icc a b) : LipschitzOnWith ((1 + C.toNNReal) * (L * (1 * 1)))
      (V s) {u | ((γ s).1, k (γ s).1 + u) ∈ B} :=
    (hL.comp (hι _ _).lipschitzOnWith fun _ hu ↦ hu).snd_sub_comp_fst
      ((fderiv ℝ k (γ s).1).lipschitzWith.weaken (by
        rw [← NNReal.coe_le_coe, coe_nnNorm]
        exact (hC s hs).trans (Real.le_coe_toNNReal C)))
  have hw := ODE.eqOn_Icc_of_lipschitzOnWith (f := fun s => (γ s).2 - k (γ s).1)
    (g := fun _ => 0) (fun s hs => hV s (Ioo_subset_Icc_self hs)) ⟨ha, hb⟩
    ((continuous_snd.comp_continuousOn hγc).sub (hk.continuous.comp_continuousOn hxc)) ?_ ?_
    continuousOn_const ?_ ?_ (sub_eq_zero.2 h0) ht
  · exact sub_eq_zero.1 hw
  · intro s hs
    have hd : HasDerivAt γ (v (γ s)) s :=
      (hγ s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    have hfst : HasDerivAt (fun r => (γ r).1) (v (γ s)).1 s :=
      (hasFDerivAt_fst (𝕜 := ℝ) (p := γ s)).comp_hasDerivAt s hd
    have hsnd : HasDerivAt (fun r => (γ r).2) (v (γ s)).2 s :=
      (hasFDerivAt_snd (𝕜 := ℝ) (p := γ s)).comp_hasDerivAt s hd
    exact (hsnd.sub (((hk.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt s hfst))
      |>.congr_deriv (by simp only [V, add_sub_cancel, Prod.mk.eta])
  · intro s hs
    simp only [mem_ofPred_eq, add_sub_cancel, Prod.mk.eta]
    exact Or.inl (mem_image_of_mem γ (Ioo_subset_Icc_self hs))
  · exact fun s _ => (hasDerivAt_const s (0 : F)).congr_deriv
      (by simp only [V, add_zero, h, sub_self])
  · intro s hs
    simp only [mem_ofPred_eq, add_zero]
    exact Or.inr ⟨s, Ioo_subset_Icc_self hs, rfl⟩

/-- **Invariant graphs of a locally Lipschitz field.** For a locally Lipschitz field `v` on the
product of complete spaces `E × F` and a `C¹` map `k`, the graph of `k` is invariant under `v` if
and only if `v` is tangent to it: `Dk(x) (v (x, k x)).1 = (v (x, k x)).2` for every `x`. -/
theorem _root_.LocallyLipschitz.isInvariantGraph_iff [CompleteSpace E] [CompleteSpace F]
    (hv : LocallyLipschitz v) (hk : ContDiff ℝ 1 k) :
    IsInvariantGraph v k ↔ ∀ x, fderiv ℝ k x (v (x, k x)).1 = (v (x, k x)).2 :=
  ⟨fun h _ => h.fderiv_apply_fst_eq_snd hv ((hk.differentiable one_ne_zero) _),
    hv.isInvariantGraph_of_fderiv_apply_fst_eq_snd hk⟩

end TauCeti
