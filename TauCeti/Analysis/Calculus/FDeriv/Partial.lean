/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Continuous partial derivatives give `C¹`

Let `b` be a basis of a finite-dimensional real normed space `E`, and let `f : E → G`. The partial
derivatives of `f` along `b` are the line derivatives `gᵢ(x) = d/dr f(x + r bᵢ)|_{r=0}`, Mathlib's
`HasLineDerivAt ℝ f (g i x) x (b i)`. If they exist near `x` and are continuous at `x`, then `f`
is strictly differentiable at `x`, with derivative `v ↦ ∑ᵢ vᵢ gᵢ(x)`, where `vᵢ` are the
coordinates of `v` in `b`. Consequently, on an open set, continuous partial derivatives give a
`C¹` function, and conversely (Rudin, *Principles of Mathematical Analysis*, Theorem 9.21).

The proof changes one coordinate at a time. Along the `k`-th coordinate, the mean value
inequality bounds `f(p + c bₖ) − f(p) − c gₖ(x)` by `|c|` times the oscillation of `gₖ` near `x`.

This extends Mathlib's two-variable `hasStrictFDerivAt_uncurry_coprod` to `n` variables. Unlike
an induction on the number of variables through that lemma, the point version needs the partial
derivatives to be continuous only at the point.

## Main declarations

* `TauCeti.hasStrictFDerivAt_of_hasLineDerivAt_basis`: the point version.
* `TauCeti.contDiffOn_one_of_hasLineDerivAt_basis`: the version on open sets, with the formula
  for the derivative.
* `TauCeti.contDiffOn_one_iff_lineDeriv_basis`: `C¹` on an open set means continuous partial
  derivatives.
* `TauCeti.contDiffOn_one_of_hasLineDerivAt_single`,
  `TauCeti.contDiffOn_one_of_hasLineDerivAt_prod_single`: the versions on `ℝⁿ` and on
  `ℝ × ℝⁿ`, with the time partial derivative added.

## References

* TauCetiRoadmap, SymmetricHyperbolicSystems, §1.1.
-/

@[expose] public section

open Asymptotics Filter Finset
open scoped ContDiff Topology

namespace TauCeti

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → G}

/-- One coordinate step: if `f` has line derivative `g y` in the direction `v` at every `y` near
`x`, and `g` is continuous at `x`, then `f (p + c • v) − f p − c • g x = o(c)` as `p → x` and
`c → 0`. The proof is the mean value inequality on the segment from `p` to `p + c • v`. -/
private theorem isLittleO_sub_sub_smul {α : Type*} {l : Filter α} {g : E → G} {v x : E}
    {p : α → E} {c : α → ℝ} (hp : Tendsto p l (𝓝 x)) (hc : Tendsto c l (𝓝 0))
    (hf : ∀ᶠ y in 𝓝 x, HasLineDerivAt ℝ f (g y) y v) (hg : ContinuousAt g x) :
    (fun a => f (p a + c a • v) - f (p a) - c a • g x) =o[l] c := by
  have hq : Tendsto (fun q : α × ℝ => p q.1 + q.2 • v) (l ×ˢ 𝓝 0) (𝓝 x) := by
    simpa using (hp.comp tendsto_fst).add ((tendsto_snd (f := l) (g := 𝓝 (0 : ℝ))).smul_const v)
  refine IsLittleO.of_bound fun ε hε => ?_
  have hev : ∀ᶠ y in 𝓝 x, HasLineDerivAt ℝ f (g y) y v ∧ ‖g y - g x‖ ≤ ε :=
    hf.and ((hg.eventually (Metric.closedBall_mem_nhds _ hε)).mono fun y hy => by
      rwa [dist_eq_norm] at hy)
  have hev' : ∀ᶠ q : α × ℝ in l ×ˢ 𝓝 0, (fun a r => HasLineDerivAt ℝ f (g (p a + r • v))
      (p a + r • v) v ∧ ‖g (p a + r • v) - g x‖ ≤ ε) q.1 q.2 := hq.eventually hev
  filter_upwards [Eventually.segment_of_prod_nhds (E := ℝ) (r := fun a r =>
      HasLineDerivAt ℝ f (g (p a + r • v)) (p a + r • v) v ∧ ‖g (p a + r • v) - g x‖ ≤ ε)
      tendsto_const_nhds hc hev'] with a ha
  have := (convex_segment (0 : ℝ) (c a)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r => f (p a + r • v) - r • g x) (f' := fun r => g (p a + r • v) - g x)
    (fun r hr => ?_) (fun r hr => (ha r hr).2) (left_mem_segment ..) (right_mem_segment ..)
  · simpa [sub_sub, add_comm (c a • g x)] using this
  · have h0 : HasDerivAt (fun s : ℝ => f (p a + r • v + s • v)) (g (p a + r • v)) (r - r) := by
      rw [sub_self]
      exact (ha r hr).1
    refine ((h0.comp_sub_const r r |>.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).sub
      (hasDerivAt_id r |>.smul_const (g x))).hasDerivWithinAt.congr_deriv (by simp)
    simp only [sub_smul]
    congr 1
    abel

/-- **Continuous partial derivatives give strict differentiability.** If the partial derivatives
`gᵢ` of `f` along a basis `b` exist near `x` and are continuous at `x`, then `f` is strictly
differentiable at `x`, with derivative `v ↦ ∑ᵢ vᵢ gᵢ(x)`. -/
theorem hasStrictFDerivAt_of_hasLineDerivAt_basis [FiniteDimensional ℝ E] {ι : Type*}
    [Fintype ι] (b : Module.Basis ι ℝ E) {g : ι → E → G} {x : E}
    (hf : ∀ᶠ y in 𝓝 x, ∀ i, HasLineDerivAt ℝ f (g i y) y (b i))
    (hg : ∀ i, ContinuousAt (g i) x) :
    HasStrictFDerivAt f (∑ i, (LinearMap.toContinuousLinearMap (b.coord i)).smulRight (g i x))
      x := by
  classical
  set ℓ : ι → E →L[ℝ] ℝ := fun i => LinearMap.toContinuousLinearMap (b.coord i)
  have hc (i : ι) : Tendsto (fun q : E × E => ℓ i (q.1 - q.2)) (𝓝 (x, x)) (𝓝 0) := by
    have : Continuous fun q : E × E => ℓ i (q.1 - q.2) := by fun_prop
    simpa using this.tendsto (x, x)
  have key (S : Finset ι) : (fun q : E × E => f (q.2 + ∑ i ∈ S, ℓ i (q.1 - q.2) • b i) - f q.2 -
      ∑ i ∈ S, ℓ i (q.1 - q.2) • g i x) =o[𝓝 (x, x)] fun q => q.1 - q.2 := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert k S hk ih =>
      have hp : Tendsto (fun q : E × E => q.2 + ∑ i ∈ S, ℓ i (q.1 - q.2) • b i) (𝓝 (x, x))
          (𝓝 x) := by
        have : Continuous fun q : E × E => q.2 + ∑ i ∈ S, ℓ i (q.1 - q.2) • b i := by fun_prop
        simpa using this.tendsto (x, x)
      have step := (isLittleO_sub_sub_smul hp (hc k) (hf.mono fun y hy => hy k)
        (hg k)).trans_isBigO ((ℓ k).isBigO_comp _ _)
      refine (step.add ih).congr_left fun q => ?_
      rw [sum_insert hk, sum_insert hk, add_comm (ℓ k (q.1 - q.2) • b k), ← add_assoc]
      abel
  rw [hasStrictFDerivAt_iff_isLittleO]
  refine (key univ).congr_left fun q => ?_
  have hsum : ∑ i, ℓ i (q.1 - q.2) • b i = q.1 - q.2 := by
    simpa [ℓ] using b.sum_repr (q.1 - q.2)
  rw [hsum, add_sub_cancel]
  simp [ℓ]

/-- **Continuous partial derivatives give `C¹`** on an open set, with the derivative
`fderiv ℝ f x v = ∑ᵢ vᵢ gᵢ(x)` assembled from the partial derivatives along the basis `b`. -/
theorem contDiffOn_one_of_hasLineDerivAt_basis {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ E) {g : ι → E → G} {s : Set E} (hs : IsOpen s)
    (hf : ∀ x ∈ s, ∀ i, HasLineDerivAt ℝ f (g i x) x (b i)) (hg : ∀ i, ContinuousOn (g i) s) :
    ContDiffOn ℝ 1 f s ∧ ∀ x ∈ s, ∀ v, fderiv ℝ f x v = ∑ i, b.repr v i • g i x := by
  have := b.finiteDimensional_of_finite
  have hd (x : E) (hx : x ∈ s) := hasStrictFDerivAt_of_hasLineDerivAt_basis b
    (eventually_of_mem (hs.mem_nhds hx) hf) fun i => (hg i).continuousAt (hs.mem_nhds hx)
  have hfd (x : E) (hx : x ∈ s) : fderiv ℝ f x =
      ∑ i, (LinearMap.toContinuousLinearMap (b.coord i)).smulRight (g i x) :=
    (hd x hx).hasFDerivAt.fderiv
  refine ⟨?_, fun x hx v => by simp [hfd x hx]⟩
  rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen hs, contDiffOn_zero]
  refine ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  refine ContinuousOn.congr (continuousOn_finsetSum _ fun i _ => ?_) hfd
  exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ E G _).continuous.comp_continuousOn
    (hg i)).congr fun x _ => rfl

/-- **`C¹` means continuous partial derivatives**: on an open set, `f` is `C¹` if and only if its
partial derivatives along a basis `b` exist and are continuous. -/
theorem contDiffOn_one_iff_lineDeriv_basis {ι : Type*} [Finite ι]
    (b : Module.Basis ι ℝ E) {s : Set E} (hs : IsOpen s) :
    ContDiffOn ℝ 1 f s ↔ (∀ x ∈ s, ∀ i, LineDifferentiableAt ℝ f x (b i)) ∧
      ∀ i, ContinuousOn (fun x => lineDeriv ℝ f x (b i)) s := by
  have := Fintype.ofFinite ι
  refine ⟨fun h => ?_, fun h => (contDiffOn_one_of_hasLineDerivAt_basis b hs
    (fun x hx i => (h.1 x hx i).hasLineDerivAt) h.2).1⟩
  have hd (x : E) (hx : x ∈ s) : HasFDerivAt f (fderiv ℝ f x) x :=
    ((h.differentiableOn one_ne_zero x hx).differentiableAt (hs.mem_nhds hx)).hasFDerivAt
  refine ⟨fun x hx i => ((hd x hx).hasLineDerivAt (b i)).lineDifferentiableAt, fun i => ?_⟩
  exact ((h.continuousOn_fderiv_of_isOpen hs le_rfl).clm_apply continuousOn_const).congr
    fun x hx => ((hd x hx).hasLineDerivAt (b i)).lineDeriv

/-- **Continuous partial derivatives give `C¹`** on an open subset of `ℝⁿ`: if the partial
derivatives `gᵢ(x) = d/dr f(x + r eᵢ)|_{r=0}` exist and are continuous on `s`, then `f` is `C¹`
on `s` with `fderiv ℝ f x v = ∑ᵢ vᵢ gᵢ(x)`. -/
theorem contDiffOn_one_of_hasLineDerivAt_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : Set (EuclideanSpace ℝ ι)} (hs : IsOpen s) {f : EuclideanSpace ℝ ι → G}
    {g : ι → EuclideanSpace ℝ ι → G}
    (hf : ∀ x ∈ s, ∀ i, HasLineDerivAt ℝ f (g i x) x (EuclideanSpace.single i 1))
    (hg : ∀ i, ContinuousOn (g i) s) :
    ContDiffOn ℝ 1 f s ∧ ∀ x ∈ s, ∀ v, fderiv ℝ f x v = ∑ i, v i • g i x := by
  simpa using contDiffOn_one_of_hasLineDerivAt_basis (EuclideanSpace.basisFun ι ℝ).toBasis hs
    (by simpa using hf) hg

/-- **Continuous partial derivatives give `C¹`** on an open subset of `ℝ × ℝⁿ`: if the time
partial derivative `g₀` and the space partial derivatives `gᵢ` exist and are continuous on `s`,
then `f` is `C¹` on `s` with `fderiv ℝ f (t, x) (τ, v) = τ g₀(t, x) + ∑ᵢ vᵢ gᵢ(t, x)`. -/
theorem contDiffOn_one_of_hasLineDerivAt_prod_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : Set (ℝ × EuclideanSpace ℝ ι)} (hs : IsOpen s) {f : ℝ × EuclideanSpace ℝ ι → G}
    {g₀ : ℝ × EuclideanSpace ℝ ι → G} {g : ι → ℝ × EuclideanSpace ℝ ι → G}
    (hf₀ : ∀ p ∈ s, HasLineDerivAt ℝ f (g₀ p) p (1, 0))
    (hf : ∀ p ∈ s, ∀ i, HasLineDerivAt ℝ f (g i p) p (0, EuclideanSpace.single i 1))
    (hg₀ : ContinuousOn g₀ s) (hg : ∀ i, ContinuousOn (g i) s) :
    ContDiffOn ℝ 1 f s ∧
      ∀ p ∈ s, ∀ τ v, fderiv ℝ f p (τ, v) = τ • g₀ p + ∑ i, v i • g i p := by
  have := contDiffOn_one_of_hasLineDerivAt_basis
    ((Module.Basis.singleton Unit ℝ).prod (EuclideanSpace.basisFun ι ℝ).toBasis)
    (f := f) (g := Sum.elim (fun _ => g₀) g) hs
    (fun p hp j => by cases j <;> simp [hf₀ p hp, hf p hp]) (fun j => by cases j <;> simp [hg₀, hg])
  refine ⟨this.1, fun p hp τ v => ?_⟩
  simp [this.2 p hp, Fintype.sum_sum_type]

end TauCeti
