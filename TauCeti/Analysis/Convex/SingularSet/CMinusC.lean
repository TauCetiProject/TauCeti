/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import TauCeti.Analysis.Convex.Subdifferential.Basic
public import TauCeti.Analysis.InnerProductSpace.LinearIsometry
import Mathlib.Analysis.Convex.Continuous
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.EpigraphOperations
import TauCeti.Analysis.Convex.Function.Topology
import TauCeti.Analysis.Convex.SingularSet
import TauCeti.Analysis.Convex.SingularSet.FiniteDimensional
import TauCeti.Analysis.Convex.Subgradient.Image
import TauCeti.Analysis.Convex.Subgradient.Lipschitz
import TauCeti.Analysis.Convex.Subgradient.Series
import TauCeti.Topology.Algebra.InfiniteSum.Real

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

This file proves that structure theorem in finite dimension
(`TauCeti.exists_convexOn_forall_not_differentiableAt_iff`). For the "if" half, a `c - c`
hypersurface is the coincidence set `{φ = ψ}` of two real convex functions on `E`, where `φ`
increases with unit slope along `v` and `ψ` is constant along `v`
(`TauCeti.IsCMinusCHypersurface.exists_convexOn_eq`). The maximum `φ ⊔ ψ` is convex and has, at
each point of the hypersurface, a subgradient of `φ` and a subgradient of `ψ`, whose components
along `v` are `1` and `0`. Summing such functions over a countable family with summable weights
gives a single real convex function which is differentiable at no point of the union
(`TauCeti.exists_convexOn_forall_not_differentiableAt_of_subset_iUnion`).

The "only if" half is Zajíček's covering. Let a real convex `h` have two subgradients `p` and `q`
at `x`, and let `a < b` lie strictly between their components along a unit vector `e`. For a
slope `c` in `[a, b]`, the line infimum `y ↦ inf_t (h (y + t • e) - c * t)` is finite and convex:
it is a partial minimization of a jointly convex function, and the two subgradients bound it from
below. On the line of `x` it is attained at `x` itself, so the line infima with slopes `a` and `b`
differ there by `(b - a)` times the height `⟪e, x⟫`. Hence `x` lies on the graph over
`(ℝ ∙ e)ᗮ` of the difference of the two line infima divided by `b - a`, a `c - c` hypersurface.
Two different subgradients differ along some vector of a dense sequence, and rational slopes
suffice, so on a separable space countably many such hypersurfaces cover the points with two
subgradients. An extended-real convex `f` is first replaced, at the points where it has two
subgradients of norm at most `k`, by its real-valued `k`-Lipschitz regularization
`infConv f (fun z => k * ‖z‖)`, which keeps them (`TauCeti.mem_subdifferential_infConv_mul_norm`).
This covers the points where a convex `f : E → EReal` has two subgradients
(`TauCeti.exists_countable_isCMinusCHypersurface_cover_not_subsingleton_subdifferential`), hence,
in finite dimension by Rockafellar's differentiability criterion, the non-differentiability points
of a real convex function, and, through the indicator of its closure, the frontier of a convex set
(`Convex.exists_countable_isCMinusCHypersurface_cover_frontier`).

The same two subgradients have different components along `v`, so by
`TauCeti.exists_lipschitzWith_graphs_cover_subdifferential_inner_ne` a `c - c` hypersurface is
covered by countably many globally Lipschitz graphs over `(ℝ ∙ v)ᗮ`. Hence a measure vanishing on
every globally Lipschitz graph over a hyperplane vanishes on every `c - c` hypersurface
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
* `TauCeti.exists_countable_isCMinusCHypersurface_cover_not_subsingleton_subdifferential`:
  Zajíček's theorem, the points where a convex function on a separable space has two subgradients
  lie in countably many `c - c` hypersurfaces;
* `TauCeti.exists_convexOn_forall_not_differentiableAt_iff`: the structure theorem, a set lies in
  the non-differentiability set of a real convex function exactly when countably many `c - c`
  hypersurfaces cover it;
* `Convex.exists_countable_isCMinusCHypersurface_cover_frontier`: the frontier of a convex set is
  covered by countably many `c - c` hypersurfaces;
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

/-- **`c - c` hypersurfaces as coincidence sets.** A `c - c` hypersurface `S` over `(ℝ ∙ v)ᗮ` is
the set `{φ = ψ}` for two real convex functions `φ` and `ψ` on `E` such that every subgradient of
`φ` has component `1` along the unit vector `v` and every subgradient of `ψ` has component `0`
along `v`. For
`S` the graph of `f - g`, one takes `φ x = ⟪v, x⟫ + g (P x)` and `ψ x = f (P x)`, where `P` is the
orthogonal projection onto `(ℝ ∙ v)ᗮ`. -/
theorem IsCMinusCHypersurface.exists_convexOn_eq (hS : IsCMinusCHypersurface S) :
    ∃ (v : E) (φ ψ : E → ℝ), ‖v‖ = 1 ∧ ConvexOn ℝ univ φ ∧ ConvexOn ℝ univ ψ ∧
      S = {x | φ x = ψ x} ∧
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
  refine ⟨v, fun x => ⟪v, x⟫ + g (P x), fun x => f (P x), hv,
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

section LineInfimum

/-! ### Infima along parallel lines -/

/-- The infimum of `t ↦ h (y + t • e) - c * t` over the line through `y` in direction `e`, computed
in `EReal` and read as a real number. -/
private def lineInf (h : E → ℝ) (e : E) (c : ℝ) (y : E) : ℝ :=
  (⨅ t : ℝ, ((h (y + t • e) - c * t : ℝ) : EReal)).toReal

/-- Two subgradients `p` and `q` of `h` at `x` whose components along `e` bracket the slope `c`
bound `h (z + t • e) - c * t` from below, uniformly in `t`. -/
private theorem add_min_add_mul_le {h : E → ℝ} {x p q e : E} {c : ℝ}
    (hp : ∀ y, h x + ⟪y - x, p⟫ ≤ h y) (hq : ∀ y, h x + ⟪y - x, q⟫ ≤ h y)
    (hpc : ⟪p, e⟫ ≤ c) (hcq : c ≤ ⟪q, e⟫) (z : E) (t : ℝ) :
    h x + min ⟪z - x, p⟫ ⟪z - x, q⟫ + c * t ≤ h (z + t • e) := by
  have hz (r : E) : ⟪z + t • e - x, r⟫ = ⟪z - x, r⟫ + t * ⟪r, e⟫ := by
    rw [show z + t • e - x = (z - x) + t • e by abel, inner_add_left, real_inner_smul_left,
      real_inner_comm r e]
  rcases le_total 0 t with ht | ht
  · have := hq (z + t • e)
    rw [hz] at this
    linarith [min_le_right ⟪z - x, p⟫ ⟪z - x, q⟫, mul_le_mul_of_nonneg_left hcq ht]
  · have := hp (z + t • e)
    rw [hz] at this
    linarith [min_le_left ⟪z - x, p⟫ ⟪z - x, q⟫, mul_le_mul_of_nonpos_left hpc ht]

/-- If the convex `h` has two subgradients at `x` whose components along `e` bracket the slope `c`,
then the line infimum with slope `c` is a real convex function, and on the line of `x` it is the
affine function `x + τ • e ↦ h x + c * τ`. -/
private theorem convexOn_lineInf_and_lineInf_add_smul {h : E → ℝ} (hh : ConvexOn ℝ univ h)
    {x p q e : E} {c : ℝ} (hp : ∀ y, h x + ⟪y - x, p⟫ ≤ h y)
    (hq : ∀ y, h x + ⟪y - x, q⟫ ≤ h y) (hpc : ⟪p, e⟫ ≤ c) (hcq : c ≤ ⟪q, e⟫) :
    ConvexOn ℝ univ (lineInf h e c) ∧ ∀ τ : ℝ, lineInf h e c (x + τ • e) = h x + c * τ := by
  -- `(t, y) ↦ h (y + t • e) - c * t` is jointly convex, so its partial infimum is convex.
  have hF : ConvexOn ℝ univ fun r : ℝ × E => h (r.2 + r.1 • e) - c * r.1 := by
    have hL := hh.comp_linearMap (LinearMap.snd ℝ ℝ E + (LinearMap.fst ℝ ℝ E).smulRight e)
    rw [preimage_univ] at hL
    convert hL.sub ((c • LinearMap.fst ℝ ℝ E).concaveOn convex_univ) using 1
    ext r
    simp
  have hconv : Convex ℝ {r : E × ℝ | ⨅ t : ℝ, ((h (r.1 + t • e) - c * t : ℝ) : EReal) ≤ r.2} :=
    convex_epigraph_iInf_prod (h := fun r : ℝ × E => ((h (r.2 + r.1 • e) - c * r.1 : ℝ) : EReal))
      (by simpa only [mem_univ, ite_true] using convexOn_iff_convex_epigraph_ite.1 hF)
  have hbot (y : E) : ⨅ t : ℝ, ((h (y + t • e) - c * t : ℝ) : EReal) ≠ ⊥ :=
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot (h x + min ⟪y - x, p⟫ ⟪y - x, q⟫))
      (le_iInf fun t => EReal.coe_le_coe_iff.2 (by
        linarith [add_min_add_mul_le hp hq hpc hcq y t]))
  have htop (y : E) : ⨅ t : ℝ, ((h (y + t • e) - c * t : ℝ) : EReal) ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top _) (iInf_le _ 0)
  refine ⟨?_, fun τ => ?_⟩
  · have hU : {y | ⨅ t : ℝ, ((h (y + t • e) - c * t : ℝ) : EReal) ≠ ⊤} = univ :=
      eq_univ_of_forall htop
    have := convexOn_toReal hconv hbot
    rw [hU] at this
    unfold lineInf
    exact this
  · -- On the line of `x` the infimum is attained at `x` itself, that is at `t = -τ`.
    have hval : ⨅ t : ℝ, ((h (x + τ • e + t • e) - c * t : ℝ) : EReal) = ((h x + c * τ : ℝ) :
        EReal) := by
      refine le_antisymm ((iInf_le _ (-τ)).trans_eq ?_) (le_iInf fun t => ?_)
      · rw [neg_smul, add_neg_cancel_right, mul_neg, sub_neg_eq_add]
      · rw [EReal.coe_le_coe_iff]
        have := add_min_add_mul_le hp hq hpc hcq x (τ + t)
        rw [sub_self, inner_zero_left, inner_zero_left, min_self, add_zero, add_smul,
          ← add_assoc] at this
        linarith
    unfold lineInf
    rw [hval, EReal.toReal_coe]

/-- The graph over `(ℝ ∙ e)ᗮ` of the difference of the line infima of `h` with slopes `a` and `b`,
divided by `b - a`. -/
private def lineInfGraph (h : E → ℝ) (e : E) (a b : ℝ) : Set E :=
  range fun w : (ℝ ∙ e)ᗮ =>
    (w : E) + ((b - a)⁻¹ * lineInf h e a w - (b - a)⁻¹ * lineInf h e b w) • e

/-- **Zajíček's construction.** Let the real convex `h` have two subgradients `p` and `q` at `x`,
and let `a < b` lie between their components along a unit vector `e`. Then the graph over
`(ℝ ∙ e)ᗮ` of the difference of the line infima of `h` with slopes `a` and `b`, divided by
`b - a`, is a `c - c` hypersurface through `x`. -/
private theorem isCMinusCHypersurface_lineInfGraph {h : E → ℝ} (hh : ConvexOn ℝ univ h)
    {x p q e : E} (he : ‖e‖ = 1) {a b : ℝ} (hab : a < b) (hp : ∀ y, h x + ⟪y - x, p⟫ ≤ h y)
    (hq : ∀ y, h x + ⟪y - x, q⟫ ≤ h y) (hpa : ⟪p, e⟫ ≤ a) (hbq : b ≤ ⟪q, e⟫) :
    IsCMinusCHypersurface (lineInfGraph h e a b) ∧ x ∈ lineInfGraph h e a b := by
  obtain ⟨ha, hxa⟩ := convexOn_lineInf_and_lineInf_add_smul hh hp hq hpa (hab.le.trans hbq)
  obtain ⟨hb, hxb⟩ := convexOn_lineInf_and_lineInf_add_smul hh hp hq (hpa.trans hab.le) hbq
  have hW {g : E → ℝ} (hg : ConvexOn ℝ univ g) :
      ConvexOn ℝ univ fun w : (ℝ ∙ e)ᗮ => (b - a)⁻¹ * g w := by
    have := (hg.comp_linearMap (Submodule.subtype (ℝ ∙ e)ᗮ)).smul
      (inv_nonneg.2 (sub_nonneg.2 hab.le))
    simpa only [preimage_univ, smul_eq_mul, Function.comp_apply, Submodule.coe_subtype] using this
  refine ⟨isCMinusCHypersurface_range he (hW ha) (hW hb),
    ((orthogonalLineEquiv e he).symm x).1, ?_⟩
  -- `x` lies at height `⟪e, x⟫` above its foot `x - ⟪e, x⟫ • e` on the hyperplane.
  have hfoot : x - ⟪e, x⟫ • e = x + (-⟪e, x⟫) • e := by rw [neg_smul, sub_eq_add_neg]
  have hcoef : (b - a)⁻¹ * lineInf h e a (x - ⟪e, x⟫ • e) -
      (b - a)⁻¹ * lineInf h e b (x - ⟪e, x⟫ • e) = ⟪e, x⟫ := by
    rw [hfoot, hxa, hxb]
    field_simp [sub_ne_zero.2 hab.ne']
    ring
  simp only [orthogonalLineEquiv_symm_fst]
  rw [hcoef, sub_add_cancel]

end LineInfimum

/-- The real representative of the `k`-Lipschitz regularization of a convex `f : E → EReal` with a
subgradient `p` of norm at most `k` at `x` is a real convex function on `E`, and every subgradient
of `f` at `x` of norm at most `k` is a subgradient of it at `x`. -/
private theorem convexOn_toReal_infConv_mul_norm {f : E → EReal}
    (hf : Convex ℝ {r : E × ℝ | f r.1 ≤ r.2}) {k : ℝ} {x p : E}
    (hp : p ∈ subdifferential (innerₗ E) f x) (hpk : ‖p‖ ≤ k) :
    ConvexOn ℝ univ (fun y => (infConv f (fun z => ((k * ‖z‖ : ℝ) : EReal)) y).toReal) ∧
      ∀ q ∈ subdifferential (innerₗ E) f x, ‖q‖ ≤ k → ∀ y,
        (infConv f (fun z => ((k * ‖z‖ : ℝ) : EReal)) x).toReal + ⟪y - x, q⟫ ≤
          (infConv f (fun z => ((k * ‖z‖ : ℝ) : EReal)) y).toReal := by
  have hnorm : Convex ℝ {r : E × ℝ | ((k * ‖r.1‖ : ℝ) : EReal) ≤ r.2} := by
    simpa only [mem_univ, true_and, smul_eq_mul, EReal.coe_le_coe_iff] using
      ((convexOn_norm convex_univ).smul ((norm_nonneg p).trans hpk)).convex_epigraph
  have hconv := convex_epigraph_infConv (g := fun z => ((k * ‖z‖ : ℝ) : EReal)) hf hnorm
    fun _ => EReal.coe_ne_bot _
  obtain ⟨hxbot, hxtop, -⟩ := (mem_subdifferential_iff _).1 hp
  -- The regularization is finite: below `f x + k * ‖y - x‖`, above the affine minorant of `p`.
  have htop (y : E) : infConv f (fun z => ((k * ‖z‖ : ℝ) : EReal)) y ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.add_ne_top hxtop (EReal.coe_ne_top _))
      (infConv_le_add_sub f _ y x)
  have hbot (y : E) : infConv f (fun z => ((k * ‖z‖ : ℝ) : EReal)) y ≠ ⊥ :=
    ne_bot_of_le_ne_bot (EReal.add_ne_bot_iff.2 ⟨hxbot, EReal.coe_ne_bot _⟩)
      (le_infConv_mul_norm hp hpk y)
  have hU : {y | infConv f (fun z => ((k * ‖z‖ : ℝ) : EReal)) y ≠ ⊤} = univ :=
    eq_univ_of_forall htop
  refine ⟨hU ▸ convexOn_toReal hconv hbot, fun q hq hqk y => ?_⟩
  have hreal : (infConv f fun z => ((k * ‖z‖ : ℝ) : EReal)) =
      fun y => (((infConv f fun z => ((k * ‖z‖ : ℝ) : EReal)) y).toReal : EReal) :=
    funext fun y => (EReal.coe_toReal (htop y) (hbot y)).symm
  have hgq := mem_subdifferential_infConv_mul_norm hq hqk
  rw [hreal, mem_subdifferential_coe_iff] at hgq
  simpa only [innerₗ_apply_apply] using hgq y

/-- **Zajíček's covering of the multivalued locus of the subdifferential.** On a separable real
inner product space, the points where a convex `f : E → EReal` has two different subgradients are
covered by countably many `c - c` hypersurfaces. -/
theorem exists_countable_isCMinusCHypersurface_cover_not_subsingleton_subdifferential
    [TopologicalSpace.SeparableSpace E] {f : E → EReal}
    (hf : Convex ℝ {r : E × ℝ | f r.1 ≤ r.2}) :
    ∃ 𝒮 : Set (Set E), 𝒮.Countable ∧ (∀ S ∈ 𝒮, IsCMinusCHypersurface S) ∧
      {x | ¬ (subdifferential (innerₗ E) f x).Subsingleton} ⊆ ⋃₀ 𝒮 := by
  let v : ℕ → E := TopologicalSpace.denseSeq E
  -- The real representatives of the `k`-Lipschitz regularizations of `f`.
  let G : ℕ → E → ℝ := fun k y => (infConv f (fun z => ((k * ‖z‖ : ℝ) : EReal)) y).toReal
  let H : ℕ × ℕ × ℚ × ℚ → Set E := fun i =>
    lineInfGraph (G i.1) (‖v i.2.1‖⁻¹ • v i.2.1) i.2.2.1 i.2.2.2
  refine ⟨{S | IsCMinusCHypersurface S} ∩ range H, (countable_range H).mono inter_subset_right,
    fun S hS => hS.1, fun x hx => ?_⟩
  simp only [Set.Subsingleton, mem_ofPred_eq, not_forall] at hx
  obtain ⟨p, hp, q, hq, hne⟩ := hx
  -- Two different subgradients have different components along some vector of the dense sequence.
  obtain ⟨n, hn⟩ : ∃ n, ⟪p, v n⟫ < ⟪q, v n⟫ := by
    have hU : IsOpen {w : E | ⟪p, w⟫ < ⟪q, w⟫} := isOpen_lt (by fun_prop) (by fun_prop)
    refine (TopologicalSpace.denseRange_denseSeq E).exists_mem_open hU ⟨q - p, ?_⟩
    rw [mem_ofPred_eq, ← sub_pos, ← inner_sub_left, real_inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hne))) 2
  have hv : v n ≠ 0 := fun h => by simp [h] at hn
  have hpe : ⟪p, ‖v n‖⁻¹ • v n⟫ < ⟪q, ‖v n‖⁻¹ • v n⟫ := by
    simp only [real_inner_smul_right]
    exact mul_lt_mul_of_pos_left hn (inv_pos.2 (norm_pos_iff.2 hv))
  have hpk : ‖p‖ ≤ ⌈max ‖p‖ ‖q‖⌉₊ := (le_max_left _ _).trans (Nat.le_ceil _)
  have hqk : ‖q‖ ≤ ⌈max ‖p‖ ‖q‖⌉₊ := (le_max_right _ _).trans (Nat.le_ceil _)
  obtain ⟨hG, hGsub⟩ := convexOn_toReal_infConv_mul_norm hf hp hpk
  obtain ⟨a, hpa, haq⟩ := exists_rat_btwn hpe
  obtain ⟨c, hac, hcq⟩ := exists_rat_btwn haq
  obtain ⟨hS, hxS⟩ := isCMinusCHypersurface_lineInfGraph hG (norm_smul_inv_norm hv) hac
    (hGsub p hp hpk) (hGsub q hq hqk) hpa.le hcq.le
  exact mem_sUnion.2 ⟨_, ⟨hS, (⌈max ‖p‖ ‖q‖⌉₊, n, a, c), rfl⟩, hxS⟩

variable [FiniteDimensional ℝ E]

/-- In finite dimension, a `c - c` hypersurface is closed. -/
theorem IsCMinusCHypersurface.isClosed (hS : IsCMinusCHypersurface S) : IsClosed S := by
  obtain ⟨v, φ, ψ, -, hφ, hψ, rfl, -, -⟩ := hS.exists_convexOn_eq
  exact isClosed_eq (continuousOn_univ.1 (hφ.continuousOn isOpen_univ))
    (continuousOn_univ.1 (hψ.continuousOn isOpen_univ))

/-- At a point of a `c - c` hypersurface `S`, some real convex function attached to `S` has two
subgradients whose difference has component `1` along a unit vector `v`. -/
private theorem IsCMinusCHypersurface.exists_convexOn_forall_mem
    (hS : IsCMinusCHypersurface S) :
    ∃ (v : E) (u : E → ℝ), ‖v‖ = 1 ∧ ConvexOn ℝ univ u ∧ ∀ x ∈ S, ∃ p q : E,
      (∀ y, u x + ⟪y - x, p⟫ ≤ u y) ∧ (∀ y, u x + ⟪y - x, q⟫ ≤ u y) ∧ ⟪p - q, v⟫ = 1 := by
  obtain ⟨v, φ, ψ, hv, hφ, hψ, rfl, hφv, hψv⟩ := hS.exists_convexOn_eq
  refine ⟨v, φ ⊔ ψ, hv, hφ.sup hψ, fun x hx => ?_⟩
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

/-- **Countable unions of `c - c` hypersurfaces are non-differentiability sets** (the "if" half
of Ambrosio–Gigli's Theorem 1.24). On a finite-dimensional real inner product space, if a set `A`
is covered by countably many `c - c` hypersurfaces, then some real convex function on `E` is
differentiable at no point of `A`. -/
theorem exists_convexOn_forall_not_differentiableAt_of_subset_iUnion {ι : Type*} [Countable ι]
    {S : ι → Set E} (hS : ∀ i, IsCMinusCHypersurface (S i)) {A : Set E} (hA : A ⊆ ⋃ i, S i) :
    ∃ u : E → ℝ, ConvexOn ℝ univ u ∧ ∀ x ∈ A, ¬ DifferentiableAt ℝ u x := by
  choose v F _ hF hFS using fun i => (hS i).exists_convexOn_forall_mem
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

/-- **Non-differentiability sets of convex functions** (Ambrosio–Gigli, Theorem 1.24). On a
finite-dimensional real inner product space, a set `A` lies in the set of points where some real
convex function is not differentiable if and only if countably many `c - c` hypersurfaces cover
it. -/
theorem exists_convexOn_forall_not_differentiableAt_iff {A : Set E} :
    (∃ u : E → ℝ, ConvexOn ℝ univ u ∧ ∀ x ∈ A, ¬ DifferentiableAt ℝ u x) ↔
      ∃ 𝒮 : Set (Set E), 𝒮.Countable ∧ (∀ S ∈ 𝒮, IsCMinusCHypersurface S) ∧ A ⊆ ⋃₀ 𝒮 := by
  refine ⟨fun ⟨u, hu, hA⟩ => ?_, fun ⟨𝒮, h𝒮, hS, hA⟩ => ?_⟩
  · -- By Rockafellar's criterion, `u` has two subgradients wherever it is not differentiable.
    have hf : Convex ℝ {r : E × ℝ | (u r.1 : EReal) ≤ r.2} := by
      simpa only [mem_univ, ite_true] using convexOn_iff_convex_epigraph_ite.1 hu
    obtain ⟨𝒮, h𝒮, hS, hcover⟩ :=
      exists_countable_isCMinusCHypersurface_cover_not_subsingleton_subdifferential
        (f := fun x => (u x : EReal)) hf
    refine ⟨𝒮, h𝒮, hS, fun x hx => hcover fun hsub => hA x hx ?_⟩
    simpa only [EReal.toReal_coe] using
      (differentiableAt_toReal_iff_subsingleton_subdifferential hf (fun _ => EReal.coe_ne_bot _)
        (by simp)).2 hsub
  · have := h𝒮.to_subtype
    exact exists_convexOn_forall_not_differentiableAt_of_subset_iUnion
      (S := fun S : 𝒮 => (S : Set E)) (fun S => hS S S.property) (by rwa [← sUnion_eq_iUnion])

open Classical in
/-- **Frontiers of convex sets lie in countably many `c - c` hypersurfaces.** On a
finite-dimensional real inner product space, the frontier of a convex set is covered by countably
many `c - c` hypersurfaces. -/
theorem _root_.Convex.exists_countable_isCMinusCHypersurface_cover_frontier {C : Set E}
    (hC : Convex ℝ C) :
    ∃ 𝒮 : Set (Set E), 𝒮.Countable ∧ (∀ S ∈ 𝒮, IsCMinusCHypersurface S) ∧
      frontier C ⊆ ⋃₀ 𝒮 := by
  have hδ : Convex ℝ {r : E × ℝ | (if r.1 ∈ closure C then (0 : EReal) else ⊤) ≤ r.2} := by
    simpa only [EReal.coe_zero] using
      convexOn_iff_convex_epigraph_ite.1 (convexOn_const (0 : ℝ) hC.closure)
  obtain ⟨𝒮, h𝒮, hS, hcover⟩ :=
    exists_countable_isCMinusCHypersurface_cover_not_subsingleton_subdifferential
      (f := fun z => if z ∈ closure C then (0 : EReal) else ⊤) hδ
  exact ⟨𝒮, h𝒮, hS, hC.frontier_subset_not_subsingleton_subdifferential_indicator.trans hcover⟩

/-- **Measures vanishing on Lipschitz graphs vanish on `c - c` hypersurfaces.** On a
finite-dimensional real inner product space, a measure giving mass `0` to every globally Lipschitz
graph `range (fun w : (ℝ ∙ v)ᗮ => (w : E) + g w • v)` over the orthogonal complement of a unit
vector `v` gives mass `0` to every `c - c` hypersurface. -/
theorem IsCMinusCHypersurface.measure_eq_zero_of_null_lipschitz_graphs [MeasurableSpace E]
    {μ : Measure E}
    (hμ : ∀ v : E, ‖v‖ = 1 → ∀ (K : ℝ≥0) (g : (ℝ ∙ v)ᗮ → ℝ), LipschitzWith K g →
      μ (range fun w : (ℝ ∙ v)ᗮ => (w : E) + g w • v) = 0)
    (hS : IsCMinusCHypersurface S) : μ S = 0 := by
  obtain ⟨v, u, hv, -, hu⟩ := hS.exists_convexOn_forall_mem
  -- At each point of `S`, `u` has two subgradients with different components along `v`.
  obtain ⟨K, g, hg, hcover⟩ :=
    exists_lipschitzWith_graphs_cover_subdifferential_inner_ne (fun x => (u x : EReal)) hv
  refine measure_mono_null (fun x hx => ?_)
    (measure_iUnion_null fun i => hμ v hv (K i) (g i) (hg i))
  obtain ⟨p, q, hp, hq, hpq⟩ := hu x hx
  refine mem_iUnion.2 (hcover x p q ((mem_subdifferential_coe_iff (innerₗ E) u).2 hp)
    ((mem_subdifferential_coe_iff (innerₗ E) u).2 hq) fun h => ?_)
  rw [inner_sub_left, h, sub_self] at hpq
  exact zero_ne_one hpq

end TauCeti
