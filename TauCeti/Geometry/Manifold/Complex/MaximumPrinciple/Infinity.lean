/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Complex
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The maximum principle at infinity on complex manifolds

Let `M` be a complex manifold without boundary, for instance the interior of a Riemann surface
with boundary and punctures, and let `f` be a holomorphic function on `M`. If `‖f‖` is at most
`c` *at infinity*, in the sense that for every `c' > c` the inequality `‖f x‖ ≤ c'` holds outside a
compact subset of `M`, and if no connected component of `M` is compact, then `‖f x‖ ≤ c` at every
point (`MDifferentiable.norm_le_of_forall_lt_eventually_cocompact_norm_le`). Moreover, if
`‖f x‖ = c` at some point `x`, then `‖f‖` is constant, equal to `c`, on the connected component of
`x` (`MDifferentiable.norm_eq_of_mem_connectedComponent`).

Indeed, if `‖f‖` exceeded `c` somewhere, it would exceed some `c' > c` there, so the superlevel
set `{‖f‖ ≥ c'}` would be a nonempty subset of a compact set `K` off which `‖f‖ ≤ c'`. The
function `‖f‖` would then attain its maximum over `M` at a point `x₀` of `K`, and by the maximum
modulus principle (`MDifferentiableOn.norm_eqOn_of_isPreconnected_of_isMaxOn`) it would be
constant on the connected component of `x₀`, which is open because manifolds are locally
connected. That component would lie in `{‖f‖ ≥ c'} ⊆ K`, and being closed it would be compact.

Through `‖exp f‖ = exp (re f)`, the same holds for the real part of a holomorphic function
`f : M → ℂ`, from above and from below: if `re f` lies in `[a, b]` at infinity, it lies in `[a, b]`
everywhere (`MDifferentiable.re_mem_Icc_of_forall_eventually_cocompact`), and in the open
interval `(a, b)` at every point whose connected component does not carry a constant `re f`
(`MDifferentiable.re_mem_Ioo_of_mem_connectedComponent`). This is how the end and boundary
conditions of a holomorphic curve, read through a holomorphic coordinate of its target, confine
the whole curve: the boundary of a Riemann surface with boundary and its punctures are at
infinity of its interior.

## Main results

* `MDifferentiable.norm_le_of_forall_lt_eventually_cocompact_norm_le`: a bound on `‖f‖` at
  infinity holds everywhere.
* `MDifferentiable.norm_eq_of_mem_connectedComponent`: where that bound is attained, `‖f‖` is
  constant on the connected component.
* `MDifferentiable.re_mem_Icc_of_forall_eventually_cocompact`,
  `MDifferentiable.re_mem_Ioo_of_mem_connectedComponent`: bounds on the real part at infinity hold
  everywhere, strictly off components on which the real part is constant.

## References

* L. V. Ahlfors, *Complex Analysis*, 3rd ed., McGraw–Hill, 1979, Chapter 4, §3.4 (the maximum
  principle).
-/

public section

open Filter Set
open scoped Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℂ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

namespace MDifferentiable

/-- **Maximum principle at infinity.** Let `f` be a holomorphic map from a complex manifold
without boundary, none of whose connected components is compact, to a complex normed space. If for
every `c' > c` the inequality `‖f x‖ ≤ c'` holds outside a compact set, then `‖f x‖ ≤ c`
everywhere. -/
theorem norm_le_of_forall_lt_eventually_cocompact_norm_le {f : M → F}
    (hf : MDifferentiable I 𝓘(ℂ, F) f) (hM : ∀ x : M, ¬IsCompact (connectedComponent x)) {c : ℝ}
    (hc : ∀ c' > c, ∀ᶠ x in cocompact M, ‖f x‖ ≤ c') (x : M) : ‖f x‖ ≤ c := by
  have : LocallyConnectedSpace H := I.toHomeomorph.locallyConnectedSpace
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace H M
  by_contra! hx
  -- Outside a compact set `K`, `‖f‖` stays below a level `c'` strictly between `c` and `‖f x‖`.
  have hc' : c < (c + ‖f x‖) / 2 := by linarith
  have hc'x : (c + ‖f x‖) / 2 < ‖f x‖ := by linarith
  obtain ⟨K, hK, hKc⟩ := mem_cocompact.1 (hc _ hc')
  -- So `‖f‖` attains its maximum over `M` at some point `x₀`.
  obtain ⟨x₀, hx₀⟩ := hf.continuous.norm.exists_forall_ge' x
    ((hc _ hc').mono fun _ hy ↦ hy.trans hc'x.le)
  -- By the maximum modulus principle `‖f‖` is constant on the component of `x₀`, which therefore
  -- lies in `K`, and is compact.
  have heq := hf.mdifferentiableOn.norm_eqOn_of_isPreconnected_of_isMaxOn
    (U := connectedComponent x₀) isPreconnected_connectedComponent isOpen_connectedComponent
    mem_connectedComponent fun y _ ↦ hx₀ y
  have hsub : connectedComponent x₀ ⊆ K := fun y hy ↦ by
    by_contra h
    have hy' : ‖f y‖ = ‖f x₀‖ := heq hy
    linarith [mem_ofPred.1 (hKc h), hx₀ x]
  exact hM x₀ (hK.of_isClosed_subset isClosed_connectedComponent hsub)

/-- **Strong maximum principle at infinity.** Under the hypotheses of
`MDifferentiable.norm_le_of_forall_lt_eventually_cocompact_norm_le`, if `‖f x‖ = c` then `‖f‖` is
equal to `c` on the whole connected component of `x`. -/
theorem norm_eq_of_mem_connectedComponent {f : M → F} (hf : MDifferentiable I 𝓘(ℂ, F) f)
    (hM : ∀ x : M, ¬IsCompact (connectedComponent x)) {c : ℝ}
    (hc : ∀ c' > c, ∀ᶠ x in cocompact M, ‖f x‖ ≤ c') {x y : M} (hx : ‖f x‖ = c)
    (hy : y ∈ connectedComponent x) : ‖f y‖ = c := by
  have : LocallyConnectedSpace H := I.toHomeomorph.locallyConnectedSpace
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace H M
  have hmax : IsMaxOn (norm ∘ f) (connectedComponent x) x := fun z _ ↦
    (hf.norm_le_of_forall_lt_eventually_cocompact_norm_le hM hc z).trans hx.ge
  rw [← hx]
  exact hf.mdifferentiableOn.norm_eqOn_of_isPreconnected_of_isMaxOn
    isPreconnected_connectedComponent isOpen_connectedComponent mem_connectedComponent hmax hy

/-- The exponential of a holomorphic function bounds its real part at infinity: if
`re f x ≤ c'` eventually for every `c' > c`, then `‖exp (f x)‖ ≤ c'` eventually for every
`c' > exp c`. -/
private theorem forall_lt_eventually_norm_exp_le {f : M → ℂ} {c : ℝ}
    (hc : ∀ c' > c, ∀ᶠ x in cocompact M, (f x).re ≤ c') :
    ∀ c' > Real.exp c, ∀ᶠ x in cocompact M, ‖Complex.exp (f x)‖ ≤ c' := fun c' hc' ↦ by
  have hpos : 0 < c' := (Real.exp_pos c).trans hc'
  filter_upwards [hc (Real.log c') ((Real.lt_log_iff_exp_lt hpos).2 hc')] with x hx
  rw [Complex.norm_exp]
  exact (Real.exp_le_exp.2 hx).trans (Real.exp_log hpos).le

/-- A bound `[a - ε, b + ε]` at infinity on the real part, for every `ε > 0`, gives the lower
bounds `c' ≤ re f` at infinity for every `c' < a`. -/
private theorem forall_lt_eventually_le_re_of_mem_Icc {f : M → ℂ} {a b : ℝ}
    (hab : ∀ ε > 0, ∀ᶠ x in cocompact M, (f x).re ∈ Icc (a - ε) (b + ε)) :
    ∀ c' < a, ∀ᶠ x in cocompact M, c' ≤ (f x).re := fun c' hc' ↦
  (hab (a - c') (sub_pos.2 hc')).mono fun _ h ↦ by simpa using h.1

/-- A bound `[a - ε, b + ε]` at infinity on the real part, for every `ε > 0`, gives the upper
bounds `re f ≤ c'` at infinity for every `c' > b`. -/
private theorem forall_lt_eventually_re_le_of_mem_Icc {f : M → ℂ} {a b : ℝ}
    (hab : ∀ ε > 0, ∀ᶠ x in cocompact M, (f x).re ∈ Icc (a - ε) (b + ε)) :
    ∀ c' > b, ∀ᶠ x in cocompact M, (f x).re ≤ c' := fun c' hc' ↦
  (hab (c' - b) (sub_pos.2 hc')).mono fun _ h ↦ by simpa using h.2

/-- Lower bounds `c' ≤ re f` at infinity for every `c' < c` are upper bounds `re (-f) ≤ c'` at
infinity for every `c' > -c`. -/
private theorem forall_lt_eventually_neg_re_le {f : M → ℂ} {c : ℝ}
    (hc : ∀ c' < c, ∀ᶠ x in cocompact M, c' ≤ (f x).re) :
    ∀ c' > -c, ∀ᶠ x in cocompact M, (-f x).re ≤ c' := fun c' hc' ↦
  (hc (-c') (neg_lt.1 hc')).mono fun _ hx ↦ by simpa [neg_le] using hx

/-- **Maximum principle at infinity for the real part.** Let `f` be a holomorphic function on a
complex manifold without boundary, none of whose connected components is compact. If for every
`c' > c` the inequality `re f x ≤ c'` holds outside a compact set, then `re f x ≤ c` everywhere. -/
theorem re_le_of_forall_lt_eventually_cocompact_re_le {f : M → ℂ}
    (hf : MDifferentiable I 𝓘(ℂ) f) (hM : ∀ x : M, ¬IsCompact (connectedComponent x)) {c : ℝ}
    (hc : ∀ c' > c, ∀ᶠ x in cocompact M, (f x).re ≤ c') (x : M) : (f x).re ≤ c := by
  have h := norm_le_of_forall_lt_eventually_cocompact_norm_le
    (Complex.differentiable_exp.comp_mdifferentiable hf) hM (forall_lt_eventually_norm_exp_le hc) x
  rwa [Function.comp_apply, Complex.norm_exp, Real.exp_le_exp] at h

/-- **Strong maximum principle at infinity for the real part.** Under the hypotheses of
`MDifferentiable.re_le_of_forall_lt_eventually_cocompact_re_le`, if `re f x = c` then `re f` is
equal to `c` on the whole connected component of `x`. -/
theorem re_eq_of_mem_connectedComponent_of_eventually_re_le {f : M → ℂ}
    (hf : MDifferentiable I 𝓘(ℂ) f)
    (hM : ∀ x : M, ¬IsCompact (connectedComponent x)) {c : ℝ}
    (hc : ∀ c' > c, ∀ᶠ x in cocompact M, (f x).re ≤ c') {x y : M} (hx : (f x).re = c)
    (hy : y ∈ connectedComponent x) : (f y).re = c := by
  have h := norm_eq_of_mem_connectedComponent (Complex.differentiable_exp.comp_mdifferentiable hf)
    hM (forall_lt_eventually_norm_exp_le hc) (by rw [Function.comp_apply, Complex.norm_exp, hx]) hy
  rwa [Function.comp_apply, Complex.norm_exp, Real.exp_eq_exp] at h

/-- **Minimum principle at infinity for the real part.** Let `f` be a holomorphic function on a
complex manifold without boundary, none of whose connected components is compact. If for every
`c' < c` the inequality `c' ≤ re f x` holds outside a compact set, then `c ≤ re f x` everywhere. -/
theorem le_re_of_forall_lt_eventually_cocompact_le_re {f : M → ℂ}
    (hf : MDifferentiable I 𝓘(ℂ) f) (hM : ∀ x : M, ¬IsCompact (connectedComponent x)) {c : ℝ}
    (hc : ∀ c' < c, ∀ᶠ x in cocompact M, c' ≤ (f x).re) (x : M) : c ≤ (f x).re := by
  have h := hf.neg.re_le_of_forall_lt_eventually_cocompact_re_le hM
    (forall_lt_eventually_neg_re_le hc) x
  simpa [neg_le_neg_iff] using h

/-- **Strong minimum principle at infinity for the real part.** Under the hypotheses of
`MDifferentiable.le_re_of_forall_lt_eventually_cocompact_le_re`, if `re f x = c` then `re f` is
equal to `c` on the whole connected component of `x`. -/
theorem re_eq_of_mem_connectedComponent_of_eventually_le_re {f : M → ℂ}
    (hf : MDifferentiable I 𝓘(ℂ) f) (hM : ∀ x : M, ¬IsCompact (connectedComponent x)) {c : ℝ}
    (hc : ∀ c' < c, ∀ᶠ x in cocompact M, c' ≤ (f x).re) {x y : M} (hx : (f x).re = c)
    (hy : y ∈ connectedComponent x) : (f y).re = c := by
  have h := hf.neg.re_eq_of_mem_connectedComponent_of_eventually_re_le hM
    (forall_lt_eventually_neg_re_le hc) (by simp [hx]) hy
  simpa using h

/-- **Two-sided maximum principle at infinity for the real part.** Let `f` be a holomorphic
function on a complex manifold without boundary, none of whose connected components is compact.
If for every `ε > 0` the real part of `f` lies in `[a - ε, b + ε]` outside a compact set, then it
lies in `[a, b]` everywhere. -/
theorem re_mem_Icc_of_forall_eventually_cocompact {f : M → ℂ} (hf : MDifferentiable I 𝓘(ℂ) f)
    (hM : ∀ x : M, ¬IsCompact (connectedComponent x)) {a b : ℝ}
    (hab : ∀ ε > 0, ∀ᶠ x in cocompact M, (f x).re ∈ Icc (a - ε) (b + ε)) (x : M) :
    (f x).re ∈ Icc a b :=
  ⟨hf.le_re_of_forall_lt_eventually_cocompact_le_re hM
      (forall_lt_eventually_le_re_of_mem_Icc hab) x,
    hf.re_le_of_forall_lt_eventually_cocompact_re_le hM
      (forall_lt_eventually_re_le_of_mem_Icc hab) x⟩

/-- **Two-sided strong maximum principle at infinity for the real part.** Under the hypotheses of
`MDifferentiable.re_mem_Icc_of_forall_eventually_cocompact`, the real part of `f` lies in the open
interval `(a, b)` at every point `x` whose connected component contains a point `y` where the real
part of `f` takes a different value. -/
theorem re_mem_Ioo_of_mem_connectedComponent {f : M → ℂ} (hf : MDifferentiable I 𝓘(ℂ) f)
    (hM : ∀ x : M, ¬IsCompact (connectedComponent x)) {a b : ℝ}
    (hab : ∀ ε > 0, ∀ᶠ x in cocompact M, (f x).re ∈ Icc (a - ε) (b + ε)) {x y : M}
    (hy : y ∈ connectedComponent x) (hne : (f y).re ≠ (f x).re) : (f x).re ∈ Ioo a b := by
  obtain ⟨hax, hxb⟩ := hf.re_mem_Icc_of_forall_eventually_cocompact hM hab x
  refine ⟨hax.lt_of_ne fun h ↦ hne ?_, hxb.lt_of_ne fun h ↦ hne ?_⟩
  · rw [hf.re_eq_of_mem_connectedComponent_of_eventually_le_re hM
      (forall_lt_eventually_le_re_of_mem_Icc hab) h.symm hy, h]
  · rw [hf.re_eq_of_mem_connectedComponent_of_eventually_re_le hM
      (forall_lt_eventually_re_le_of_mem_Icc hab) h hy, h]

end MDifferentiable
