/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import TauCeti.Analysis.InnerProductSpace.LinearIsometry
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.Function.Topology
import TauCeti.Analysis.Convex.SubgradientImage

/-!
# Convex-minus-convex hypersurfaces

A *`c - c` hypersurface* in a real inner product space `E` is the graph, over the orthogonal
complement `(ℝ ∙ v)ᗮ` of a unit vector `v`, of the difference `f - g` of two real convex functions
on that hyperplane: the set of points `w + (f w - g w) • v` with `w ⊥ v`
(`TauCeti.IsCMinusCHypersurface`). These are the sets of Ambrosio–Gigli's Definition 1.23. They
describe where convex functions fail to be differentiable: by their Theorem 1.24, a subset of
`ℝⁿ` lies in the non-differentiability set of some real convex function exactly when countably
many `c - c` hypersurfaces cover it. A measure giving no mass to `c - c` hypersurfaces is the
regular source of quadratic optimal transport.

This file proves the easy half of that structure theorem. A `c - c` hypersurface is the
coincidence set `{φ = ψ}` of two real convex functions on `E`, where `φ` increases with unit slope
along `v` and `ψ` is constant along `v`
(`TauCeti.IsCMinusCHypersurface.exists_convexOn_eq`). The maximum `φ ⊔ ψ` is convex and has, at
each point of the hypersurface, a subgradient of `φ` and a subgradient of `ψ`, whose components
along `v` are `1` and `0`. Summing such functions over a countable family with summable weights
gives a single real convex function which is differentiable at no point of the union
(`TauCeti.exists_convexOn_forall_not_differentiableAt_of_subset_iUnion`).

Since convex functions in finite dimension are locally Lipschitz, a `c - c` hypersurface is also a
countable union of pieces of globally Lipschitz graphs. Hence a measure vanishing on every
globally Lipschitz graph over a hyperplane vanishes on every `c - c` hypersurface
(`TauCeti.IsCMinusCHypersurface.measure_eq_zero_of_null_lipschitz_graphs`).

## Main definitions

* `TauCeti.IsCMinusCHypersurface S`: `S` is the graph over a hyperplane `(ℝ ∙ v)ᗮ` of a difference
  of two real convex functions.

## Main statements

* `TauCeti.IsCMinusCHypersurface.exists_convexOn_eq`: a `c - c` hypersurface is the coincidence
  set of two convex functions with prescribed subgradient components along `v`;
* `TauCeti.IsCMinusCHypersurface.isClosed`: in finite dimension, a `c - c` hypersurface is closed;
* `TauCeti.exists_convexOn_forall_not_differentiableAt_of_subset_iUnion`: a set covered by
  countably many `c - c` hypersurfaces lies in the non-differentiability set of a real convex
  function;
* `TauCeti.IsCMinusCHypersurface.measure_eq_zero_of_null_lipschitz_graphs`: a measure vanishing on
  globally Lipschitz graphs over hyperplanes vanishes on `c - c` hypersurfaces.

## References

* L. Ambrosio and N. Gigli, *A user's guide to optimal transport*, in *Modelling and Optimisation
  of Flows on Networks*, Lecture Notes in Mathematics 2062, Springer, 2013, Definition 1.23 and
  Theorem 1.24.
* L. Zajíček, *On the differentiation of convex functions in finite and infinite dimensional
  spaces*, Czechoslovak Mathematical Journal 29 (1979), 340–348.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : Set E}

/-- A **`c - c` hypersurface** (Ambrosio–Gigli, Definition 1.23): for some unit vector `v` and
real convex functions `f` and `g` on the hyperplane `(ℝ ∙ v)ᗮ`, the set `S` is the graph
`{w + (f w - g w) • v | w ∈ (ℝ ∙ v)ᗮ}` of the difference `f - g` over that hyperplane. -/
def IsCMinusCHypersurface (S : Set E) : Prop :=
  ∃ v : E, ‖v‖ = 1 ∧ ∃ f g : (ℝ ∙ v)ᗮ → ℝ, ConvexOn ℝ univ f ∧ ConvexOn ℝ univ g ∧
    S = range fun w : (ℝ ∙ v)ᗮ => (w : E) + (f w - g w) • v

/-- Unfolding `TauCeti.IsCMinusCHypersurface`. -/
theorem isCMinusCHypersurface_iff : IsCMinusCHypersurface S ↔
    ∃ v : E, ‖v‖ = 1 ∧ ∃ f g : (ℝ ∙ v)ᗮ → ℝ, ConvexOn ℝ univ f ∧ ConvexOn ℝ univ g ∧
      S = range fun w : (ℝ ∙ v)ᗮ => (w : E) + (f w - g w) • v :=
  Iff.rfl

/-- The graph of a difference of two convex functions over the orthogonal complement of a unit
vector is a `c - c` hypersurface. -/
theorem isCMinusCHypersurface_range {v : E} (hv : ‖v‖ = 1) {f g : (ℝ ∙ v)ᗮ → ℝ}
    (hf : ConvexOn ℝ univ f) (hg : ConvexOn ℝ univ g) :
    IsCMinusCHypersurface (range fun w : (ℝ ∙ v)ᗮ => (w : E) + (f w - g w) • v) :=
  ⟨v, hv, f, g, hf, hg, rfl⟩

/-- If `φ` increases by `c * t` along `t • v`, every subgradient of `φ` has component `c`
along `v`. -/
private theorem inner_eq_of_forall_add_inner_le {φ : E → ℝ} {x v p : E} {c : ℝ}
    (hφ : ∀ t : ℝ, φ (x + t • v) = φ x + c * t) (hp : ∀ y, φ x + ⟪y - x, p⟫ ≤ φ y) :
    ⟪p, v⟫ = c := by
  have h₁ := hp (x + (1 : ℝ) • v)
  have h₂ := hp (x + (-1 : ℝ) • v)
  rw [hφ, add_sub_cancel_left, real_inner_smul_left, real_inner_comm] at h₁ h₂
  linarith

/-- **`c - c` hypersurfaces as coincidence sets.** A `c - c` hypersurface `S` over `(ℝ ∙ v)ᗮ` is
the set `{φ = ψ}` for two real convex functions `φ` and `ψ` on `E` such that every subgradient of
`φ` has component `1` along `v` and every subgradient of `ψ` has component `0` along `v`. For
`S` the graph of `f - g`, one takes `φ x = ⟪v, x⟫ + g (P x)` and `ψ x = f (P x)`, where `P` is the
orthogonal projection onto `(ℝ ∙ v)ᗮ`. -/
theorem IsCMinusCHypersurface.exists_convexOn_eq (hS : IsCMinusCHypersurface S) :
    ∃ (v : E) (φ ψ : E → ℝ), ConvexOn ℝ univ φ ∧ ConvexOn ℝ univ ψ ∧ S = {x | φ x = ψ x} ∧
      (∀ x p, (∀ y, φ x + ⟪y - x, p⟫ ≤ φ y) → ⟪p, v⟫ = 1) ∧
      (∀ x p, (∀ y, ψ x + ⟪y - x, p⟫ ≤ ψ y) → ⟪p, v⟫ = 0) := by
  obtain ⟨v, hv, f, g, hf, hg, rfl⟩ := hS
  set Q := (orthogonalLineEquiv v hv).symm
  -- `P` is the transverse coordinate, and `⟪v, ·⟫` the longitudinal one.
  let P : E →ₗ[ℝ] (ℝ ∙ v)ᗮ := (LinearMap.fst ℝ _ ℝ).comp (Q : E →L[ℝ] (ℝ ∙ v)ᗮ × ℝ).toLinearMap
  have hP (x : E) : P x = (Q x).1 := rfl
  have hQv : Q v = (0, 1) := by
    rw [ContinuousLinearEquiv.symm_apply_eq, orthogonalLineEquiv_apply]
    simp
  have hPv (x : E) (t : ℝ) : P (x + t • v) = P x := by
    simp [hP, map_add, map_smul, hQv]
  have hinner (x : E) (t : ℝ) : ⟪v, x + t • v⟫ = ⟪v, x⟫ + t := by
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hv]
    ring
  have hfP : ConvexOn ℝ univ fun x => f (P x) := by
    have := hf.comp_linearMap P
    rwa [preimage_univ] at this
  have hgP : ConvexOn ℝ univ fun x => g (P x) := by
    have := hg.comp_linearMap P
    rwa [preimage_univ] at this
  refine ⟨v, fun x => ⟪v, x⟫ + g (P x), fun x => f (P x),
    ((innerₗ E v).convexOn convex_univ).add hgP, hfP, ?_,
    fun x p hp => inner_eq_of_forall_add_inner_le (φ := fun x => ⟪v, x⟫ + g (P x))
      (fun t => ?_) hp,
    fun x p hp => inner_eq_of_forall_add_inner_le (φ := fun x => f (P x)) (fun t => ?_) hp⟩
  · ext x
    simp only [mem_range, mem_ofPred_eq]
    constructor
    · rintro ⟨w, rfl⟩
      have hQ : Q ((w : E) + (f w - g w) • v) = (w, f w - g w) := by
        rw [ContinuousLinearEquiv.symm_apply_eq, orthogonalLineEquiv_apply]
      have hPw : P ((w : E) + (f w - g w) • v) = w := by rw [hP, hQ]
      rw [hPw, inner_add_smul v hv]
      ring
    · intro hx
      refine ⟨P x, ?_⟩
      rw [show f (P x) - g (P x) = ⟪v, x⟫ by linarith, hP, orthogonalLineEquiv_symm_fst,
        sub_add_cancel]
  · simp only [hPv, hinner]
    ring
  · simp only [hPv]
    ring

variable [FiniteDimensional ℝ E]

/-- In finite dimension, a `c - c` hypersurface is closed. -/
theorem IsCMinusCHypersurface.isClosed (hS : IsCMinusCHypersurface S) : IsClosed S := by
  obtain ⟨v, φ, ψ, hφ, hψ, rfl, -, -⟩ := hS.exists_convexOn_eq
  exact isClosed_eq (continuousOn_univ.1 (hφ.continuousOn isOpen_univ))
    (continuousOn_univ.1 (hψ.continuousOn isOpen_univ))

/-- At a point of a `c - c` hypersurface `S`, some real convex function attached to `S` has two
subgradients whose difference has component `1` along a vector `v`. -/
private theorem IsCMinusCHypersurface.exists_convexOn_forall_mem
    (hS : IsCMinusCHypersurface S) :
    ∃ (v : E) (u : E → ℝ), ConvexOn ℝ univ u ∧ ∀ x ∈ S, ∃ p q : E,
      (∀ y, u x + ⟪y - x, p⟫ ≤ u y) ∧ (∀ y, u x + ⟪y - x, q⟫ ≤ u y) ∧ ⟪p - q, v⟫ = 1 := by
  obtain ⟨v, φ, ψ, hφ, hψ, rfl, hφv, hψv⟩ := hS.exists_convexOn_eq
  refine ⟨v, φ ⊔ ψ, hφ.sup hψ, fun x hx => ?_⟩
  obtain ⟨p, hp⟩ := hφ.exists_forall_add_inner_le isOpen_univ (mem_univ x)
  obtain ⟨q, hq⟩ := hψ.exists_forall_add_inner_le isOpen_univ (mem_univ x)
  have hxS : φ x = ψ x := hx
  have hx' : (φ ⊔ ψ) x = φ x := by simp [hxS]
  have hx'' : (φ ⊔ ψ) x = ψ x := by simp [hxS]
  refine ⟨p, q, fun y => ?_, fun y => ?_, ?_⟩
  · rw [hx']
    exact (hp y (mem_univ y)).trans le_sup_left
  · rw [hx'']
    exact (hq y (mem_univ y)).trans le_sup_right
  · rw [inner_sub_left, hφv x p fun y => hp y (mem_univ y), hψv x q fun y => hq y (mem_univ y),
      sub_zero]

/-- Two subgradients of a real function at a point where it is differentiable coincide. -/
private theorem eq_of_forall_add_inner_le_of_differentiableAt {u : E → ℝ} {x p q : E}
    (hd : DifferentiableAt ℝ u x) (hp : ∀ y, u x + ⟪y - x, p⟫ ≤ u y)
    (hq : ∀ y, u x + ⟪y - x, q⟫ ≤ u y) : p = q := by
  have hmem {r : E} (hr : ∀ y, u x + ⟪y - x, r⟫ ≤ u y) :
      r ∈ subdifferential (innerₗ E) (fun x => (u x : EReal)) x :=
    (mem_subdifferential_coe_iff (innerₗ E) u).2 hr
  have hd' : DifferentiableAt ℝ (fun x' => ((u x' : EReal)).toReal) x := by
    simpa only [EReal.toReal_coe] using hd
  have hdom : ∀ᶠ x' in nhds x, (u x' : EReal) ≠ ⊤ :=
    Eventually.of_forall fun _ => EReal.coe_ne_top _
  rw [← gradient_toReal_eq_of_mem_subdifferential (hmem hp) hdom hd',
    ← gradient_toReal_eq_of_mem_subdifferential (hmem hq) hdom hd']

/-- Countably many continuous real functions on a finite-dimensional space admit positive weights
`c i` for which the series `∑' i, c i * F i x` is summable at every point `x`: weight `F i` by
`2⁻¹ ^ e i` divided by a bound of `|F i|` on the ball of radius `e i`, for an injection `e` of
the index type into `ℕ`. -/
private theorem exists_pos_forall_summable_mul {ι : Type*} [Countable ι] {F : ι → E → ℝ}
    (hF : ∀ i, Continuous (F i)) :
    ∃ c : ι → ℝ, (∀ i, 0 < c i) ∧ ∀ x, Summable fun i => c i * F i x := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  have hbound (i : ι) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Metric.closedBall (0 : E) (e i), |F i x| ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) (e i)).exists_bound_of_continuousOn
      (hF i).continuousOn
    exact ⟨max M 0, le_max_right _ _, fun x hx => by
      simpa only [Real.norm_eq_abs] using (hM x hx).trans (le_max_left _ _)⟩
  choose M hM0 hM using hbound
  set c : ι → ℝ := fun i => (1 / 2 : ℝ) ^ e i / (1 + M i)
  have hc (i : ι) : 0 < c i := div_pos (by positivity) (by linarith [hM0 i])
  refine ⟨c, hc, fun x => ?_⟩
  -- Only the finitely many indices with `e i < ‖x‖` escape the geometric bound.
  refine Summable.of_norm_bounded_eventually ((summable_geometric_two.comp_injective he)) ?_
  have hfin : {i | ¬ ‖c i * F i x‖ ≤ (1 / 2 : ℝ) ^ e i} ⊆ e ⁻¹' Iio ⌈‖x‖⌉₊ := by
    intro i hi
    by_contra hlt
    refine hi ?_
    have hx : x ∈ Metric.closedBall (0 : E) (e i) := by
      rw [mem_closedBall_zero_iff]
      exact (Nat.le_ceil _).trans (by exact_mod_cast not_lt.1 hlt)
    rw [norm_mul, Real.norm_of_nonneg (hc i).le, Real.norm_eq_abs]
    calc c i * |F i x| ≤ c i * (1 + M i) :=
          mul_le_mul_of_nonneg_left (by linarith [hM i x hx]) (hc i).le
      _ = (1 / 2 : ℝ) ^ e i := div_mul_cancel₀ _ (by linarith [hM0 i])
  exact Filter.eventually_cofinite.2 (((finite_Iio _).preimage he.injOn).subset hfin)

/-- A summable series `∑' i, c i * F i` of convex functions with nonnegative weights is not
differentiable at a point `x` where some term `F j` with `c j > 0` has two distinct subgradients:
adding a subgradient of the remaining terms gives two distinct subgradients of the sum. -/
private theorem not_differentiableAt_tsum_mul {ι : Type*} {F : ι → E → ℝ} {c : ι → ℝ}
    (hF : ∀ i, ConvexOn ℝ univ (F i)) (hc : ∀ i, 0 ≤ c i)
    (hsum : ∀ x, Summable fun i => c i * F i x) {j : ι} (hcj : 0 < c j) {x p q : E}
    (hp : ∀ y, F j x + ⟪y - x, p⟫ ≤ F j y) (hq : ∀ y, F j x + ⟪y - x, q⟫ ≤ F j y)
    (hpq : p ≠ q) : ¬ DifferentiableAt ℝ (fun x => ∑' i, c i * F i x) x := by
  classical
  intro hdiff
  -- Split off the `j`-th term; the rest is convex and has a subgradient `r` at `x`.
  set c' : ι → ℝ := Function.update c j 0
  have hc' (i : ι) : 0 ≤ c' i := by
    rcases eq_or_ne i j with rfl | hij
    · simp [c']
    · simp [c', hij, hc i]
  have hsum' (y : E) : Summable fun i => c' i * F i y :=
    ((hsum y).update j 0).congr fun i => by
      rcases eq_or_ne i j with rfl | hij <;> simp [c', *]
  have hsplit (y : E) : ∑' i, c i * F i y = c j * F j y + ∑' i, c' i * F i y := by
    rw [(hsum y).tsum_eq_add_tsum_ite j]
    congr 1
    exact tsum_congr fun i => by rcases eq_or_ne i j with rfl | hij <;> simp [c', *]
  obtain ⟨r, hr⟩ := (convexOn_tsum convex_univ (fun i => (hF i).smul (hc' i))
    fun y _ => hsum' y).exists_forall_add_inner_le isOpen_univ (mem_univ x)
  have hsubgrad {s : E} (hs : ∀ y, F j x + ⟪y - x, s⟫ ≤ F j y) (y : E) :
      ∑' i, c i * F i x + ⟪y - x, c j • s + r⟫ ≤ ∑' i, c i * F i y := by
    have hry := hr y (mem_univ y)
    simp only [smul_eq_mul] at hry
    rw [hsplit, hsplit, inner_add_right, real_inner_smul_right]
    nlinarith [hs y, hcj]
  have heq := eq_of_forall_add_inner_le_of_differentiableAt hdiff (hsubgrad hp) (hsubgrad hq)
  have h : c j • (p - q) = 0 := by
    rw [smul_sub]
    exact sub_eq_zero.2 (add_right_cancel heq)
  rw [smul_eq_zero, sub_eq_zero] at h
  exact h.elim hcj.ne' hpq

/-- **Countable unions of `c - c` hypersurfaces are non-differentiability sets** (the "if" half
of Ambrosio–Gigli's Theorem 1.24). On a finite-dimensional real inner product space, if a set `A`
is covered by countably many `c - c` hypersurfaces, then some real convex function on `E` is
differentiable at no point of `A`. -/
theorem exists_convexOn_forall_not_differentiableAt_of_subset_iUnion {ι : Type*} [Countable ι]
    {S : ι → Set E} (hS : ∀ i, IsCMinusCHypersurface (S i)) {A : Set E} (hA : A ⊆ ⋃ i, S i) :
    ∃ u : E → ℝ, ConvexOn ℝ univ u ∧ ∀ x ∈ A, ¬ DifferentiableAt ℝ u x := by
  choose v F hF hFS using fun i => (hS i).exists_convexOn_forall_mem
  obtain ⟨c, hc, hsum⟩ := exists_pos_forall_summable_mul fun i =>
    continuousOn_univ.1 ((hF i).continuousOn isOpen_univ)
  refine ⟨fun x => ∑' i, c i * F i x,
    convexOn_tsum convex_univ (fun i => (hF i).smul (hc i).le) fun x _ => hsum x,
    fun x hx => ?_⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hA hx)
  obtain ⟨p, q, hp, hq, hpq⟩ := hFS j x hj
  refine not_differentiableAt_tsum_mul hF (fun i => (hc i).le) hsum (hc j) hp hq ?_
  rintro rfl
  rw [sub_self, inner_zero_left] at hpq
  exact zero_ne_one hpq

/-- **Measures vanishing on Lipschitz graphs vanish on `c - c` hypersurfaces.** On a
finite-dimensional real inner product space, a measure giving mass `0` to every globally Lipschitz
graph `range (fun w : (ℝ ∙ v)ᗮ => (w : E) + g w • v)` over the orthogonal complement of a unit
vector `v` gives mass `0` to every `c - c` hypersurface: convex functions are locally Lipschitz, so
a `c - c` hypersurface is covered by countably many globally Lipschitz graphs. -/
theorem IsCMinusCHypersurface.measure_eq_zero_of_null_lipschitz_graphs [MeasurableSpace E]
    {μ : Measure E}
    (hμ : ∀ v : E, ‖v‖ = 1 → ∀ (K : ℝ≥0) (g : (ℝ ∙ v)ᗮ → ℝ), LipschitzWith K g →
      μ (range fun w : (ℝ ∙ v)ᗮ => (w : E) + g w • v) = 0)
    (hS : IsCMinusCHypersurface S) : μ S = 0 := by
  obtain ⟨v, hv, f, g, hf, hg, rfl⟩ := hS
  -- On each closed ball `f - g` is Lipschitz; McShane's extension makes it globally Lipschitz.
  have hext (n : ℕ) : ∃ (K : ℝ≥0) (G : (ℝ ∙ v)ᗮ → ℝ), LipschitzWith K G ∧
      EqOn (fun w => f w - g w) G (Metric.closedBall 0 n) := by
    obtain ⟨Kf, hKf⟩ := hf.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (isCompact_closedBall (0 : (ℝ ∙ v)ᗮ) n)
    obtain ⟨Kg, hKg⟩ := hg.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (isCompact_closedBall (0 : (ℝ ∙ v)ᗮ) n)
    obtain ⟨G, hG, hfg⟩ := (hKf.sub hKg).extend_real
    exact ⟨_, G, hG, hfg⟩
  choose K G hG hfg using hext
  refine measure_mono_null (fun x hx => ?_)
    (measure_iUnion_null fun n => hμ v hv (K n) (G n) (hG n))
  obtain ⟨w, rfl⟩ := hx
  refine mem_iUnion.2 ⟨⌈‖w‖⌉₊, w, ?_⟩
  dsimp only
  rw [← hfg ⌈‖w‖⌉₊ (mem_closedBall_zero_iff.2 (Nat.le_ceil _))]

end TauCeti
