/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Topology.Connected.LocallyPathConnected
public import TauCeti.Analysis.Normed.Module.FilledHull
import Mathlib.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.Convex.PathConnected
import TauCeti.Analysis.Convex.SimplyConnected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.DiscreteSubset

/-!
# Continuous logarithms on a set, and the Borsuk map of two points

A complex-valued function `g` **has a continuous logarithm on** a set `S` when some `h`,
continuous on `S`, satisfies `exp (h x) = g x` throughout `S`; this file introduces that predicate,
`TauCeti.HasContinuousLogOn`, and proves the two elementary facts about it that planar separation
arguments run on.

The predicate is the natural home of the classical *nonvanishing plus no winding* condition. It
implies `g` is continuous and zero-free on `S` but is strictly stronger, and unlike Mathlib's
`Complex.exists_continuousOn_eqOn_exp_comp` — which produces a logarithm on a *simply connected
open* set — it makes sense, and is genuinely restrictive, on a set with no interior at all: a
compact `K ⊆ ℂ` such as a curve. That is exactly the case the separation theory needs, so the
existence statement has to become a predicate carrying its own algebra rather than a one-off
lemma. That algebra is the one the zero-free continuous functions carry: the property is closed
under multiplication and under inversion, the witnesses adding
(`TauCeti.HasContinuousLogOn.mul`) and negating (`TauCeti.HasContinuousLogOn.inv`) accordingly; it
restricts along inclusions, and it holds outright when `g` avoids the slit `Complex.slitPlane`ᶜ,
where the principal branch works (`TauCeti.hasContinuousLogOn_of_mapsTo_slitPlane`).

## Gluing along a connected overlap

The first substantial fact is that continuous logarithms glue: if `S` and `T` are closed, their
overlap `S ∩ T` is preconnected, and `g` has a continuous logarithm on each, then it has one on
`S ∪ T` (`TauCeti.HasContinuousLogOn.union`), and likewise for two open sets
(`TauCeti.HasContinuousLogOn.union_of_isOpen`). Two logarithms of the same function differ by a
value of `Complex.exp ⁻¹' {1}`, that is by an integer multiple of `2 * π * I`; distinct such
multiples are `2 * π` apart, so that fibre is a discrete subset of `ℂ` and the difference, being
continuous on a preconnected overlap, is constant there. So one logarithm can be shifted by a
single constant to agree with the other on the overlap, and the two then define one continuous
function on the closed union. The constancy step is isolated as
`TauCeti.eq_of_isPreconnected_of_forall_exp_eq_one`.

## The Borsuk map

For `a b : ℂ` the **Borsuk map** of the pair is `z ↦ (z - a) / (z - b)`, defined and zero-free off
`{a, b}`. Its logarithms detect how a set sits between the two points: the main theorem here is
that if `b` lies in the connected component of `a` in the complement of a closed `K`, then the
Borsuk map has a continuous logarithm on `K`
(`TauCeti.hasContinuousLogOn_sub_div_sub`). Equivalently, in contrapositive form: if the Borsuk map
admits no continuous logarithm on `K`, then `b ∉ connectedComponentIn Kᶜ a` — which, once both
points are known to lie outside `K`, says that `K` *separates* `a` from `b`.

The proof is a connectedness argument on the second point, not a construction. Call `w`
*good* if `z ↦ (z - a) / (z - w)` has a continuous logarithm on `K`. The point `a` is good, its
Borsuk map being the constant `1`. Moving `w` by less than half the distance from `w` to `K`
multiplies the Borsuk map by `z ↦ (z - w) / (z - w')`, a function whose values lie within distance
`1` of `1` and hence in the slit plane, so that factor has a logarithm of its own
(`TauCeti.hasContinuousLogOn_sub_div_sub_of_norm_lt`) and goodness transfers — in both directions,
since the estimate is symmetric. So the good and the bad points of `Kᶜ` are both open, and the
component of `a` is preconnected, hence entirely good.

## What this settles, and what it does not

Only one implication of the classical criterion is proved here. Its converse — that a Borsuk map
with a continuous logarithm on a *bounded* closed `K` forces `a` and `b` into one component of
`Kᶜ` — is the deeper half, and is proved separately, in
`TauCeti/Analysis/Complex/PlaneSeparation/Basic.lean`, as
`TauCeti.mem_connectedComponentIn_of_hasContinuousLogOn`. Boundedness is essential there and is
not assumed here. Nothing below uses that converse, and no statement below is phrased so as to
presume it; in particular the naive route to it, through winding numbers of curves drawn inside
`K`, is unavailable, since a compact connected set can separate the plane while containing no arc
at all.

## Janiszewski's theorem and enclosure

The classical route to the separation theorems of the plane runs through Janiszewski's theorem,
proved as `TauCeti.janiszewski` in `TauCeti/Analysis/Complex/PlaneSeparation/Basic.lean`: if two
*bounded* closed sets `S`, `T ⊆ ℂ` have preconnected intersection and neither separates `a` from
`b`, then `S ∪ T` does not separate them either. Boundedness cannot be dropped: two opposite closed
rays from the origin meet in a point and neither separates the plane, yet their union is a line.
The proof translates "does not separate" into "the Borsuk map has a continuous logarithm" and
glues the two logarithms over the intersection. This file supplies that translation in the
direction that needs no boundedness, together with the gluing; the converse direction, which uses
boundedness of `S ∪ T`, is added in `TauCeti/Analysis/Complex/PlaneSeparation/Basic.lean`.

The criterion is also stated in terms of filled hulls, as
`TauCeti.mem_filledHull_or_mem_filledHull_of_not_hasContinuousLogOn`: a bounded closed set on
which the Borsuk map has no continuous logarithm encloses `a` or `b` in its filled hull. It reads
the criterion through `TauCeti.mem_filledHull_or_mem_filledHull_of_notMem_connectedComponentIn` of
`TauCeti/Analysis/Normed/Module/FilledHull.lean`, so a source of logarithm obstructions becomes a
source of the enclosure hypothesis `Conformal/Crosscut/Inside.lean` consumes.

## Main results

* `TauCeti.HasContinuousLogOn` — the predicate, with `TauCeti.hasContinuousLogOn_iff` exposing it,
  and its closure properties `TauCeti.HasContinuousLogOn.mul`, `.inv`, `.div`, `.pow`, `.mono`,
  `.congr`, and `TauCeti.hasContinuousLogOn_empty`.
* `IsSimplyConnected.hasContinuousLogOn` — a continuous function without zeros on a simply
  connected, locally path-connected set has a continuous logarithm there.
* `TauCeti.hasContinuousLogOn_range_of_isEmbedding` — the same on the range of an embedding of a
  simply connected, locally path-connected space.
* `Convex.hasContinuousLogOn` — a continuous function without zeros on a convex set of a real
  topological vector space, open or not, has a continuous logarithm there.
* `TauCeti.HasContinuousLogOn.of_tendstoUniformlyOn` — a uniform limit, on a compact set, of
  functions with continuous logarithms has one too if it has no zeros.
* `TauCeti.hasContinuousLogOn_of_mapsTo_slitPlane` — a function landing in the slit plane has the
  principal logarithm.
* `TauCeti.eq_of_isPreconnected_of_forall_exp_eq_one` — a preconnected set of logarithms of `1` is
  a single point.
* `TauCeti.exists_int_forall_eq_add_of_exp_eq`,
  `Continuous.exists_int_forall_eq_add_of_exp_two_pi_mul_I_eq` — on a preconnected space two
  continuous logarithms of one function differ by an integer multiple of `2πi`, or by an integer in
  the normalization `exp (2πi f)`.
* `TauCeti.sub_eq_sub_of_exp_eq_mul_exp` — on a preconnected set, continuous logarithms of two
  functions with constant quotient differ by a constant.
* `TauCeti.HasContinuousLogOn.union` — **gluing**: logarithms on two closed sets with preconnected
  overlap combine into one on the union.
* `TauCeti.hasContinuousLogOn_sub_div_sub_of_norm_lt` — the Borsuk map of two points closer to each
  other than to `K` has a logarithm on `K`.
* `TauCeti.hasContinuousLogOn_sub_div_sub` — **the criterion**: the Borsuk map of two points in one
  component of the complement of a closed set has a continuous logarithm on that set.
* `TauCeti.mem_filledHull_or_mem_filledHull_of_not_hasContinuousLogOn` — its separation-facing
  form: a bounded closed set admitting no such logarithm encloses one of the two points.

## References

* K. Borsuk, *Über Schnitte der n-dimensionalen Euklidischen Räume*, Math. Ann. **106** (1932).
* Z. Janiszewski, *O rozcinaniu płaszczyzny przez kontinua* (*Sur les coupures du plan faites par
  des continus*), Prace Mat.-Fiz. **26** (1913), Theorems A and B.
* R. B. Burckel, *An Introduction to Classical Complex Analysis I*, §4 (logarithms and separation).
* J. R. Munkres, *Topology*, §61–63 (the separation theorems of the plane).
-/

public section

namespace TauCeti

open Metric Set

open scoped Real

variable {X : Type*} [TopologicalSpace X] {g g' : X → ℂ} {S T : Set X}

/-! ## The predicate and its algebra -/

/-- `HasContinuousLogOn g S` asserts that the complex-valued function `g` admits a **continuous
logarithm** on the set `S`: some `h`, continuous on `S`, satisfies `exp (h x) = g x` for every
`x ∈ S`.

On a simply connected open set this holds for every zero-free continuous `g`, by Mathlib's
`Complex.exists_continuousOn_eqOn_exp_comp`; on a general set — a compact subset of `ℂ`, say — it
is a genuine restriction, and it is that restriction which detects separation of the plane. -/
def HasContinuousLogOn (g : X → ℂ) (S : Set X) : Prop :=
  ∃ h : X → ℂ, ContinuousOn h S ∧ EqOn (fun x => Complex.exp (h x)) g S

/-- The defining property of `TauCeti.HasContinuousLogOn`, with the equality spelled out
pointwise. -/
theorem hasContinuousLogOn_iff :
    HasContinuousLogOn g S ↔
      ∃ h : X → ℂ, ContinuousOn h S ∧ ∀ x ∈ S, Complex.exp (h x) = g x :=
  ⟨fun ⟨h, hc, he⟩ => ⟨h, hc, fun _ hx => he hx⟩, fun ⟨h, hc, he⟩ => ⟨h, hc, fun _ hx => he _ hx⟩⟩

/-- A function with a continuous logarithm has no zero, the exponential having none. -/
theorem HasContinuousLogOn.ne_zero (h : HasContinuousLogOn g S) {x : X} (hx : x ∈ S) : g x ≠ 0 := by
  obtain ⟨u, -, hu⟩ := h
  rw [← hu hx]
  exact Complex.exp_ne_zero _

/-- A function with a continuous logarithm is itself continuous, being `exp` of one. -/
theorem HasContinuousLogOn.continuousOn (h : HasContinuousLogOn g S) : ContinuousOn g S := by
  obtain ⟨u, hc, hu⟩ := h
  exact (Complex.continuous_exp.comp_continuousOn hc).congr fun _ hx => (hu hx).symm

/-- Continuous logarithms restrict to subsets. -/
theorem HasContinuousLogOn.mono (h : HasContinuousLogOn g S) (hTS : T ⊆ S) :
    HasContinuousLogOn g T :=
  let ⟨u, hc, hu⟩ := h
  ⟨u, hc.mono hTS, hu.mono hTS⟩

/-- Having a continuous logarithm depends only on the values on the set. -/
theorem HasContinuousLogOn.congr (h : HasContinuousLogOn g S) (hg : EqOn g g' S) :
    HasContinuousLogOn g' S :=
  let ⟨u, hc, hu⟩ := h
  ⟨u, hc, hu.trans hg⟩

/-- A nonzero constant has a continuous logarithm, namely the constant principal logarithm. -/
theorem hasContinuousLogOn_const {c : ℂ} (hc : c ≠ 0) : HasContinuousLogOn (fun _ : X => c) S :=
  ⟨fun _ => Complex.log c, continuousOn_const, fun _ _ => Complex.exp_log hc⟩

/-- Every function has a continuous logarithm on the empty set. -/
@[simp]
theorem hasContinuousLogOn_empty : HasContinuousLogOn g ∅ :=
  ⟨0, continuousOn_empty _, fun _ hx => hx.elim⟩

/-- **Logarithms add under multiplication.** -/
theorem HasContinuousLogOn.mul (h : HasContinuousLogOn g S) (h' : HasContinuousLogOn g' S) :
    HasContinuousLogOn (fun x => g x * g' x) S := by
  obtain ⟨u, hc, hu⟩ := h
  obtain ⟨u', hc', hu'⟩ := h'
  exact ⟨fun x => u x + u' x, hc.add hc', fun x hx => by
    simp only [Complex.exp_add, hu hx, hu' hx]⟩

/-- **Logarithms negate under inversion.** -/
theorem HasContinuousLogOn.inv (h : HasContinuousLogOn g S) :
    HasContinuousLogOn (fun x => (g x)⁻¹) S := by
  obtain ⟨u, hc, hu⟩ := h
  exact ⟨fun x => -u x, hc.neg, fun x hx => by simp only [Complex.exp_neg, hu hx]⟩

/-- **Logarithms subtract under division.** -/
theorem HasContinuousLogOn.div (h : HasContinuousLogOn g S) (h' : HasContinuousLogOn g' S) :
    HasContinuousLogOn (fun x => g x / g' x) S :=
  (h.mul h'.inv).congr fun x _ => (div_eq_mul_inv (g x) (g' x)).symm

/-- **Logarithms scale under powers.** -/
theorem HasContinuousLogOn.pow (h : HasContinuousLogOn g S) (k : ℕ) :
    HasContinuousLogOn (fun x => g x ^ k) S := by
  obtain ⟨u, hc, hu⟩ := h
  exact ⟨fun x => k * u x, continuousOn_const.mul hc, fun x hx => by
    simp only [Complex.exp_natCast_mul, hu hx]⟩

/-- **A function landing in the slit plane has the principal logarithm.** This is the only source
of logarithms that does not come from another logarithm, and everything below is built on it. -/
theorem hasContinuousLogOn_of_mapsTo_slitPlane (hg : ContinuousOn g S)
    (hS : ∀ x ∈ S, g x ∈ Complex.slitPlane) : HasContinuousLogOn g S :=
  ⟨fun x => Complex.log (g x), hg.clog hS, fun _ hx =>
    Complex.exp_log (Complex.slitPlane_ne_zero (hS _ hx))⟩

/-! ## Gluing along a connected overlap -/

/-- **A preconnected set of logarithms of `1` is a single point.** Every such logarithm is an
integer multiple of `2 * π * I`, and two distinct multiples are at distance at least `2 * π`, so
`Complex.exp ⁻¹' {1}` is a discrete subset of `ℂ`; a preconnected set inside it is therefore a
single point, by `IsPreconnected.constant_of_mapsTo` applied to the identity. -/
theorem eq_of_isPreconnected_of_forall_exp_eq_one {P : Set ℂ} (hP : IsPreconnected P)
    (h : ∀ w ∈ P, Complex.exp w = 1) {w₁ w₂ : ℂ} (h₁ : w₁ ∈ P) (h₂ : w₂ ∈ P) : w₁ = w₂ := by
  -- the fibre of `1` is discrete: two of its points differ by an integer multiple of `2 * π * I`,
  -- so the ball of radius `π` about one of them meets it only there
  have hdisc : IsDiscrete (Complex.exp ⁻¹' {1}) := by
    refine isDiscrete_iff_forall_mem_exists_isOpen.mpr fun y hy => ⟨ball y π, isOpen_ball, ?_⟩
    have hy1 : Complex.exp y = 1 := Set.mem_singleton_iff.mp hy
    refine subset_antisymm (fun z hz => ?_) ?_
    · have hz1 : Complex.exp z = 1 := hz.2
      have hsub : Complex.exp (z - y) = 1 := by rw [Complex.exp_sub, hz1, hy1, div_one]
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hsub
      have hlt : ‖z - y‖ < π := by
        rw [← dist_eq_norm]
        exact mem_ball.mp hz.1
      have him : |(z - y).im| ≤ ‖z - y‖ := Complex.abs_im_le_norm _
      have hval : (z - y).im = 2 * π * n := by
        rw [hn]
        simp [mul_comm]
      have hn0 : n = 0 := by
        by_contra hne
        have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
          exact_mod_cast Int.one_le_abs (by exact_mod_cast hne)
        rw [hval, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at him
        nlinarith [Real.pi_pos]
      have hzy : z - y = 0 := by rw [hn, hn0]; simp
      simpa [sub_eq_zero] using hzy
    · rintro z hz
      rw [Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨mem_ball_self Real.pi_pos, hy⟩
  exact hP.constant_of_mapsTo hdisc continuousOn_id (fun w hw => h w hw) h₁ h₂

/-- **Continuous logarithms of functions with constant quotient differ by a constant.** If `f` and
`g` are continuous on a preconnected set `K` and `exp ∘ f` is a constant multiple of `exp ∘ g`
there, then `f - g` is constant on `K`. -/
theorem sub_eq_sub_of_exp_eq_mul_exp {K : Set X} (hK : IsPreconnected K) {f g : X → ℂ}
    (hf : ContinuousOn f K) (hg : ContinuousOn g K) {c : ℂ}
    (h : ∀ z ∈ K, Complex.exp (f z) = c * Complex.exp (g z)) {z w : X} (hz : z ∈ K) (hw : w ∈ K) :
    f z - g z = f w - g w := by
  have hc : c ≠ 0 := by
    rintro rfl
    exact Complex.exp_ne_zero (f z) (by simpa using h z hz)
  have hP := hK.image (fun z ↦ f z - g z - Complex.log c) ((hf.sub hg).sub continuousOn_const)
  refine sub_left_injective (eq_of_isPreconnected_of_forall_exp_eq_one hP ?_
    (mem_image_of_mem _ hz) (mem_image_of_mem _ hw))
  rintro _ ⟨z, hz, rfl⟩
  rw [Complex.exp_sub, Complex.exp_sub, h z hz, Complex.exp_log hc,
    mul_div_cancel_right₀ _ (Complex.exp_ne_zero _), div_self hc]

/-- **Two continuous logarithms differ by a constant multiple of `2πi`.** On a preconnected space,
two continuous functions with the same exponential differ by `k * (2 * π * I)` for a single
integer `k`. -/
theorem exists_int_forall_eq_add_of_exp_eq [PreconnectedSpace X] {u v : X → ℂ}
    (hu : Continuous u) (hv : Continuous v) (h : ∀ x, Complex.exp (u x) = Complex.exp (v x)) :
    ∃ k : ℤ, ∀ x, v x = u x + k * (2 * π * Complex.I) := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact ⟨0, fun x => isEmptyElim x⟩
  have h1 (x : X) : Complex.exp (v x - u x) = 1 := by
    rw [Complex.exp_sub, h x, div_self (Complex.exp_ne_zero _)]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 (h1 x₀)
  refine ⟨k, fun x => ?_⟩
  have := eq_of_isPreconnected_of_forall_exp_eq_one (isPreconnected_range (hv.sub hu))
    (by rintro _ ⟨y, rfl⟩; exact h1 y) (mem_range_self x) (mem_range_self x₀)
  simp only [Pi.sub_apply] at this
  linear_combination this + hk

/-- Two continuous functions on a preconnected space with the same exponential `exp (2πi f)` differ
by an integer. -/
theorem _root_.Continuous.exists_int_forall_eq_add_of_exp_two_pi_mul_I_eq [PreconnectedSpace X]
    {f g : X → ℂ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, Complex.exp (2 * π * Complex.I * f x) = Complex.exp (2 * π * Complex.I * g x)) :
    ∃ n : ℤ, ∀ x, g x = f x + n := by
  obtain ⟨n, hn⟩ := exists_int_forall_eq_add_of_exp_eq (u := fun x ↦ 2 * π * Complex.I * f x)
    (v := fun x ↦ 2 * π * Complex.I * g x) (by fun_prop) (by fun_prop) h
  refine ⟨n, fun x ↦ mul_left_cancel₀ Complex.two_pi_I_ne_zero ?_⟩
  rw [hn x]
  ring

/-- Two logarithms of `g` on `S` and on `T` with preconnected overlap combine into one function that
is a logarithm of `g` on `S ∪ T` and is continuous on each of the two pieces. Two logarithms of `g`
differ, on the overlap, by a logarithm of `1`; that difference is constant there by
`TauCeti.eq_of_isPreconnected_of_forall_exp_eq_one`, so shifting one logarithm by the constant
makes the two agree on `S ∩ T`. -/
private theorem HasContinuousLogOn.exists_continuousOn_continuousOn
    (hST : IsPreconnected (S ∩ T)) (h : HasContinuousLogOn g S) (h' : HasContinuousLogOn g T) :
    ∃ L : X → ℂ, ContinuousOn L S ∧ ContinuousOn L T ∧
      ∀ x ∈ S ∪ T, Complex.exp (L x) = g x := by
  classical
  obtain ⟨u, hu, hue⟩ := h
  obtain ⟨v, hv, hve⟩ := h'
  -- on the overlap the two logarithms differ by a logarithm of `1`
  have hdiff : ∀ x ∈ S ∩ T, Complex.exp (u x - v x) = 1 := by
    rintro x ⟨hxS, hxT⟩
    have h₁ : Complex.exp (u x) = g x := hue hxS
    have h₂ : Complex.exp (v x) = g x := hve hxT
    rw [Complex.exp_sub, h₁, h₂, div_self]
    rw [← h₂]
    exact Complex.exp_ne_zero _
  -- and that difference is a single constant
  obtain ⟨c, hc, hc1⟩ :
      ∃ c : ℂ, (∀ x ∈ S ∩ T, u x - v x = c) ∧ Complex.exp c = 1 := by
    rcases (S ∩ T).eq_empty_or_nonempty with hempty | ⟨x₀, hx₀⟩
    · exact ⟨0, fun x hx => absurd hx (by simp [hempty]), Complex.exp_zero⟩
    refine ⟨u x₀ - v x₀, fun x hx => ?_, hdiff x₀ hx₀⟩
    refine eq_of_isPreconnected_of_forall_exp_eq_one
      (hST.image _ ((hu.mono inter_subset_left).sub (hv.mono inter_subset_right)))
      ?_ (mem_image_of_mem _ hx) (mem_image_of_mem _ hx₀)
    rintro w ⟨y, hy, rfl⟩
    exact hdiff y hy
  refine ⟨S.piecewise u fun x => v x + c, ?_, ?_, fun x hx => ?_⟩
  · exact hu.congr fun x hx => S.piecewise_eq_of_mem _ _ hx
  · have hvc : ContinuousOn (fun x => v x + c) T := hv.add continuousOn_const
    refine hvc.congr fun x hx => ?_
    by_cases hxS : x ∈ S
    · rw [S.piecewise_eq_of_mem _ _ hxS]
      have := hc x ⟨hxS, hx⟩
      linear_combination this
    · exact S.piecewise_eq_of_notMem _ _ hxS
  · rcases hx with hx | hx
    · rw [S.piecewise_eq_of_mem _ _ hx]
      exact hue hx
    · by_cases hxS : x ∈ S
      · rw [S.piecewise_eq_of_mem _ _ hxS]
        exact hue hxS
      · rw [S.piecewise_eq_of_notMem _ _ hxS, Complex.exp_add, hc1, mul_one]
        exact hve hx

/-- **Continuous logarithms glue along a preconnected overlap.** Two logarithms of `g` differ, on
the overlap, by a logarithm of `1`; that difference is constant there by
`TauCeti.eq_of_isPreconnected_of_forall_exp_eq_one`, so shifting one logarithm by the constant
makes the two agree on `S ∩ T` and define a single function, continuous on the union because both
pieces are closed.

The overlap is only asked to be preconnected, so the disjoint case is allowed: there the two
logarithms are glued unchanged. The same holds for two open pieces,
`TauCeti.HasContinuousLogOn.union_of_isOpen`. -/
theorem HasContinuousLogOn.union (hS : IsClosed S) (hT : IsClosed T)
    (hST : IsPreconnected (S ∩ T)) (h : HasContinuousLogOn g S) (h' : HasContinuousLogOn g T) :
    HasContinuousLogOn g (S ∪ T) := by
  obtain ⟨L, hLS, hLT, hL⟩ := h.exists_continuousOn_continuousOn hST h'
  exact hasContinuousLogOn_iff.mpr ⟨L, hLS.union_of_isClosed hLT hS hT, hL⟩

/-- **Continuous logarithms on open sets glue along a preconnected overlap.** This is the open
counterpart of `TauCeti.HasContinuousLogOn.union`. -/
theorem HasContinuousLogOn.union_of_isOpen (hS : IsOpen S) (hT : IsOpen T)
    (hST : IsPreconnected (S ∩ T)) (h : HasContinuousLogOn g S) (h' : HasContinuousLogOn g T) :
    HasContinuousLogOn g (S ∪ T) := by
  obtain ⟨L, hLS, hLT, hL⟩ := h.exists_continuousOn_continuousOn hST h'
  exact hasContinuousLogOn_iff.mpr ⟨L, hLS.union_of_isOpen hLT hS hT, hL⟩

/-! ## The Borsuk map of a pair of points -/

variable {K : Set ℂ} {a b w w' : ℂ}

/-- **The Borsuk map of two points nearer each other than the set has a logarithm there.** If every
`z ∈ K` is further from `w'` than `w` is, then `(z - w) / (z - w') = 1 + (w' - w) / (z - w')` lies
within distance `1` of `1`, hence in the slit plane, where the principal logarithm is available. -/
theorem hasContinuousLogOn_sub_div_sub_of_norm_lt (h : ∀ z ∈ K, ‖w - w'‖ < ‖z - w'‖) :
    HasContinuousLogOn (fun z => (z - w) / (z - w')) K := by
  have hne : ∀ z ∈ K, z - w' ≠ 0 := by
    intro z hz h0
    have := h z hz
    rw [h0, norm_zero] at this
    exact absurd this (not_lt.mpr (norm_nonneg _))
  refine hasContinuousLogOn_of_mapsTo_slitPlane
    ((continuousOn_id.sub continuousOn_const).div (continuousOn_id.sub continuousOn_const) hne)
    fun z hz => ?_
  have hz' : z - w' ≠ 0 := hne z hz
  have hpos : 0 < ‖z - w'‖ := norm_pos_iff.mpr hz'
  have hrw : (z - w) / (z - w') = 1 + (w' - w) / (z - w') := by
    field_simp
    ring
  rw [hrw]
  refine Complex.mem_slitPlane_of_norm_lt_one ?_
  rw [norm_div, div_lt_one hpos, norm_sub_rev]
  exact h z hz

/-- **The Borsuk-map criterion, sufficient direction.** If `b` lies in the connected component of
`a` in the complement of a closed set `K`, then the Borsuk map `z ↦ (z - a) / (z - b)` has a
continuous logarithm on `K`.

Contrapositively: if a closed set `K` carries no continuous logarithm of the Borsuk map of `a` and
`b`, then `b ∉ connectedComponentIn Kᶜ a`; for `a`, `b` outside `K` that says the two points lie in
different components of `Kᶜ`, and otherwise one of them lies in `K` itself. -/
theorem hasContinuousLogOn_sub_div_sub (hK : IsClosed K) (hb : b ∈ connectedComponentIn Kᶜ a) :
    HasContinuousLogOn (fun z => (z - a) / (z - b)) K := by
  have ha : a ∈ Kᶜ := connectedComponentIn_nonempty_iff.mp ⟨b, hb⟩
  -- displacing the second point preserves the existence of a logarithm
  have step (w w' : ℂ) (hlt : ∀ z ∈ K, ‖w - w'‖ < ‖z - w'‖)
      (hlog : HasContinuousLogOn (fun z => (z - a) / (z - w)) K) :
      HasContinuousLogOn (fun z => (z - a) / (z - w')) K := by
    refine (hlog.mul (hasContinuousLogOn_sub_div_sub_of_norm_lt hlt)).congr fun z hz => ?_
    have hzw : z - w ≠ 0 := sub_ne_zero.mpr (by rintro rfl; exact lt_irrefl _ (hlt _ hz))
    have hzw' : z - w' ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt (hlt z hz))
    field_simp
  -- the existence of a logarithm is locally constant in the second point, on the component
  refine (isPreconnected_connectedComponentIn.induction₂'
    (fun w w' => HasContinuousLogOn (fun z => (z - a) / (z - w)) K ↔
      HasContinuousLogOn (fun z => (z - a) / (z - w')) K) (fun w hw => ?_)
    (fun _ _ _ _ _ _ => Iff.trans) (mem_connectedComponentIn ha) hb).mp
    ((hasContinuousLogOn_const one_ne_zero).congr fun z hz => ?_)
  · -- displacing `w` by less than half its distance to `K` works in both directions
    obtain ⟨ε, hε, hsub⟩ :=
      Metric.isOpen_iff.mp hK.isOpen_compl w (connectedComponentIn_subset _ _ hw)
    have hfar (z) (hz : z ∈ K) : ε ≤ ‖z - w‖ :=
      le_of_not_gt fun h => hsub (by rwa [Metric.mem_ball, dist_eq_norm]) hz
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds w (half_pos hε))] with w' hw'
    rw [Metric.mem_ball, dist_eq_norm] at hw'
    have h1 (z) (hz : z ∈ K) : ‖w - w'‖ < ‖z - w'‖ := by
      linarith [hfar z hz, norm_sub_le_norm_sub_add_norm_sub z w' w, norm_sub_rev w w']
    have h2 (z) (hz : z ∈ K) : ‖w' - w‖ < ‖z - w‖ := by linarith [hfar z hz]
    exact ⟨⟨step w w' h1, step w' w h2⟩, step w' w h2, step w w' h1⟩
  · have : z - a ≠ 0 := sub_ne_zero.mpr fun hzeq => ha (hzeq ▸ hz)
    simp [div_self this]

/-- **A bounded closed set with no continuous logarithm of a Borsuk map encloses one of the two
points.** This is `TauCeti.hasContinuousLogOn_sub_div_sub` read through
`TauCeti.mem_filledHull_or_mem_filledHull_of_notMem_connectedComponentIn`: failure of the logarithm
gives `b ∉ connectedComponentIn Kᶜ a`, so either one of the two points lies in `K`, and hence in the
filled hull outright, or they lie in different components of `Kᶜ`, of which at most one can be the
unbounded component of a bounded set's complement.

It is the form in which an obstruction to a logarithm delivers the enclosure hypothesis of
`TauCeti.image_inter_ball_subset_filledHull_of_diam_lt_of_isPreconnected_sdiff_singleton`. -/
theorem mem_filledHull_or_mem_filledHull_of_not_hasContinuousLogOn (hK : IsClosed K)
    (hKb : Bornology.IsBounded K)
    (h : ¬ HasContinuousLogOn (fun z => (z - a) / (z - b)) K) :
    a ∈ filledHull K ∨ b ∈ filledHull K :=
  mem_filledHull_or_mem_filledHull_of_notMem_connectedComponentIn
    (by rw [Complex.rank_real_complex]; norm_num) hKb fun hb =>
      h (hasContinuousLogOn_sub_div_sub hK hb)

/-! ## Uniform limits -/

/-- **Continuous logarithms pass to uniform limits without zeros.** Let `F i` converge uniformly
on a compact set `K` to a function `φ` without zeros on `K`. If `F i` has a continuous logarithm on
`K` for infinitely many `i` (frequently along `l`), then so does `φ`: `φ` is continuous as a uniform
limit of continuous functions, and for such `i` close enough to `φ`, the quotient `F i / φ` lies in
the disc of radius one about `1`, where the principal logarithm is continuous. -/
theorem HasContinuousLogOn.of_tendstoUniformlyOn {ι : Type*} {l : Filter ι} {K : Set X}
    {F : ι → X → ℂ} {φ : X → ℂ} (hK : IsCompact K) (hφ₀ : ∀ x ∈ K, φ x ≠ 0)
    (hF : TendstoUniformlyOn F φ l K) (hlog : ∃ᶠ i in l, HasContinuousLogOn (F i) K) :
    HasContinuousLogOn φ K := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact hasContinuousLogOn_empty
  have hφ : ContinuousOn φ K := hF.continuousOn (hlog.mono fun _ h ↦ h.continuousOn)
  obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne hφ.norm
  have hδ : 0 < ‖φ x₀‖ := norm_pos_iff.2 (hφ₀ x₀ hx₀)
  obtain ⟨i, hi, hlogi⟩ := ((Metric.tendstoUniformlyOn_iff.1 hF _ hδ).and_frequently hlog).exists
  have hq : HasContinuousLogOn (fun x ↦ F i x / φ x) K := by
    refine hasContinuousLogOn_of_mapsTo_slitPlane (hlogi.continuousOn.div hφ hφ₀) fun x hx ↦ ?_
    refine div_mem_slitPlane_of_norm_sub_lt_add ?_
    rw [← dist_eq_norm]
    exact (hi x hx).trans_le ((hmin hx).trans (le_add_of_nonneg_right (norm_nonneg _)))
  exact (hlogi.div hq).congr fun x hx ↦ div_div_cancel₀ (hlogi.ne_zero hx)

end TauCeti

/-- **A function without zeros on a simply connected set has a continuous logarithm**, provided
the set is locally path connected in the subspace topology. The set need not be open. This is
Mathlib's `Complex.exists_continuousOn_eqOn_exp_comp`, applied on the space `S` itself. -/
theorem IsSimplyConnected.hasContinuousLogOn {X : Type*} [TopologicalSpace X] {S : Set X}
    [LocallyPathConnectedSpace S] (hS : IsSimplyConnected S) {g : X → ℂ} (hg : ContinuousOn g S)
    (hg₀ : ∀ x ∈ S, g x ≠ 0) : TauCeti.HasContinuousLogOn g S := by
  have hsc : IsSimplyConnected (Set.univ : Set S) := by
    rwa [← Topology.IsEmbedding.subtypeVal.isSimplyConnected_image, Set.image_univ,
      Subtype.range_coe]
  obtain ⟨L, hLc, hL⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc isOpen_univ
    (g := g ∘ Subtype.val) (hg.comp_continuous continuous_subtypeVal Subtype.prop).continuousOn
    (by rintro ⟨x, -, hx⟩; exact hg₀ x x.property hx)
  -- Extend the logarithm on `S` by `0` outside it.
  refine TauCeti.hasContinuousLogOn_iff.2 ⟨Function.extend Subtype.val L fun _ ↦ 0, ?_,
    fun x hx ↦ ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict, Set.domRestrict_eq,
      Function.extend_comp Subtype.val_injective]
    exact continuousOn_univ.1 hLc
  · rw [Function.extend_val_apply hx]
    exact hL (Set.mem_univ (⟨x, hx⟩ : S))

/-- **A function without zeros on an embedded simply connected space has a continuous
logarithm.** Let `f` be an embedding of a simply connected, locally path-connected space. If `g` is
continuous and nonzero on `range f`, then there is a function continuous on `range f` whose
exponential is `g` there. -/
theorem TauCeti.hasContinuousLogOn_range_of_isEmbedding {X Z : Type*} [TopologicalSpace X]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] [TopologicalSpace Z] {f : X → Z}
    {g : Z → ℂ} (hf : Topology.IsEmbedding f) (hg : ContinuousOn g (Set.range f))
    (hg₀ : ∀ z ∈ Set.range f, g z ≠ 0) : TauCeti.HasContinuousLogOn g (Set.range f) := by
  have : LocallyPathConnectedSpace (Set.range f) := hf.toHomeomorph.locallyPathConnectedSpace
  have hsc : IsSimplyConnected (Set.range f) :=
    hf.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace_iff.1 inferInstance
  exact hsc.hasContinuousLogOn hg hg₀

/-- **A function without zeros on a convex set has a continuous logarithm.** The set lies in a
real topological vector space, which need not be locally convex, and need not be open. -/
theorem Convex.hasContinuousLogOn {E : Type*} [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] {S : Set E} (hS : Convex ℝ S)
    {g : E → ℂ} (hg : ContinuousOn g S) (hg₀ : ∀ x ∈ S, g x ≠ 0) :
    TauCeti.HasContinuousLogOn g S := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact TauCeti.hasContinuousLogOn_empty
  have := hS.locallyPathConnectedSpace'
  exact (hS.isSimplyConnected hne).hasContinuousLogOn hg hg₀

end
