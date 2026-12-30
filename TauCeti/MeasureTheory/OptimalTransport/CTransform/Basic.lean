/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Order
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Order.GaloisConnection.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import TauCeti.Data.EReal.Operations
public import TauCeti.Topology.Instances.EReal.Affine
import TauCeti.Data.Real.Supremum

/-!
# The infimal `c`-transform, `c`-concavity, and contact sets

The Kantorovich dual constraint on a pair of potentials `φ : X → EReal` and `ψ : Y → EReal`
against a cost `c : X × Y → ℝ` is the pointwise inequality `φ x + ψ y ≤ c (x, y)`. With `φ`
fixed, the largest `ψ` satisfying it is the *infimal `c`-transform*
`cTransform c φ y = ⨅ x, (c (x, y) - φ x)`, and symmetrically with `ψ` fixed. This file builds
that transform, the two closure operations it generates, the `c`-concave potentials they fix,
and the contact set on which the dual constraint is an equality, for a finite real cost. The
analytic-sublevel interface lives in `TauCeti.MeasureTheory.OptimalTransport.CTransform.Analytic`,
the compact attainment and lower-semicontinuity interface in
`TauCeti.MeasureTheory.OptimalTransport.CTransform.Compact`, and the transform for an extended
cost in `TauCeti.MeasureTheory.OptimalTransport.CTransform.Extended`. The elementary
upper-semicontinuity result for infimal transforms, the Borel measurability it gives with no
hypothesis on the opposite factor, and continuity results for real-valued transforms are
included here.

Even for a finite real cost and a finite real potential the infimum defining the transform can
be `-∞`, so the transform must have an extended-real codomain; and once the codomain is
extended, iterating the transform forces extended-real potentials. The cost is therefore taken
finite here, and that is exactly what makes the subtraction safe: `(c (x, y) : EReal) - φ x`
subtracts an arbitrary extended real from a real one, so it is never of the form `∞ - ∞`, and no
statement below hides such a term. Concretely, Mathlib's `EReal.le_sub_iff_add_le` applies with
no side condition, which gives the adjunction `ψ ≤ cTransform c φ ↔ φ ≤ cTransformSymm c ψ`
recorded as `TauCeti.cTransform_galoisConnection`. For an extended-valued cost the same formula
is *not* the right one: with `c ≡ ⊤` and `φ ≡ 0`, `EReal` subtraction gives `⊤ - ⊤ = ⊥`, so the
double transform of `φ` is `⊥` on nonempty factors and the inequality `φ ≤ φᶜᶜ` fails. The
extended-cost transform needs its own conventions; `TauCeti.cTransformExtended` replaces the
subtraction by additive residuation.

Apart from the upper-semicontinuity, Borel measurability and closed-section results, and the
continuity results for real-valued transforms, the two factors are bare types and the results are
order-theoretic identities about the transform. They are the algebraic and topological halves of
the Kantorovich dual problem, to be combined with the integrability conditions that make the two
marginal integrals of a dual pair meaningful.

## Main definitions

* `TauCeti.cTransform c φ` — the infimal `c`-transform `y ↦ ⨅ x, (c (x, y) - φ x)` of a
  potential on the source, and `TauCeti.cTransformSymm c ψ`, the symmetric transform
  `x ↦ ⨅ y, (c (x, y) - ψ y)` of a potential on the target;
* `TauCeti.IsCConcave c φ` and `TauCeti.IsCConcaveSymm c ψ` — the potentials that arise as a
  transform, equivalently those fixed by the corresponding double transform;
* `TauCeti.contactSet c φ ψ` — the set where the dual constraint holds with equality, and
  `TauCeti.cSuperdifferential c φ`, its instance at the canonical partner `cTransform c φ`.

## Main statements

* `TauCeti.add_cTransform_le` — the transform is dual feasible against its own source potential,
  and `TauCeti.le_cTransform_iff` — it is the largest such partner; together these give
  `TauCeti.cTransform_galoisConnection`, the antitone Galois connection between the potentials
  on the two factors, and with it the order reversal `TauCeti.cTransform_antitone`;
* `TauCeti.le_cTransformSymm_cTransform` — a potential is dominated by its double transform, so
  transforming a dual feasible pair improves it, and
  `TauCeti.cTransform_cTransformSymm_cTransform` — a transform is unchanged by a further double
  transform;
* `TauCeti.isCConcave_iff` — `c`-concavity is exactly being fixed by the double transform;
* `TauCeti.upperSemicontinuous_cTransform` — an infimal transform of upper-semicontinuous
  sections is upper semicontinuous, and `TauCeti.measurable_cTransform_of_upperSemicontinuous` —
  it is then Borel measurable, while `TauCeti.uniformContinuous_iInf_sub` shows that a
  real-valued infimal transform is uniformly continuous when the target-variable sections of the
  cost are uniformly equicontinuous, and `TauCeti.continuous_iInf_sub` that it is continuous when
  the cost is continuous and the source is compact;
* `TauCeti.cTransform_add_const` — the transform turns an additive real constant into its
  negative, which is the normalisation freedom of the dual problem, and
  `TauCeti.cTransform_add_add`, `TauCeti.cSuperdifferential_add_add`,
  `TauCeti.isCConcave_add_add_iff`, `TauCeti.isCConcaveSymm_add_add_iff` — adding a split cost
  `a x + b y` shifts the transform and the potentials by the split terms without changing the
  `c`-superdifferential;
* `TauCeti.cTransform_coe` and `TauCeti.cTransformSymm_coe` — the extended-real transforms of
  coerced real potentials agree with the corresponding real infima whenever those infima are
  bounded below;
* `TauCeti.contactSet_subset_contactSet_cTransformSymm_cTransform` — sequentially transforming a
  feasible pair gives a dominating feasible pair with a larger contact set, and
  `TauCeti.cTransformSymm_cTransform_eq_of_mem_cSuperdifferential` — a potential agrees with its
  double transform at every point of its `c`-superdifferential;
* `TauCeti.mk_mem_cSuperdifferential_iff_forall_sub_le` characterises contact at a finite
  source value by minimisation, and `TauCeti.mk_mem_cSuperdifferential_coe_iff` gives the real
  form for coerced real potentials. This gives closed sections for continuous target sections
  of the cost (`TauCeti.isClosed_setOf_mk_mem_cSuperdifferential`) and a strict two-point
  comparison off a section (`TauCeti.exists_add_lt_add_of_notMem_cSuperdifferential`).
* `TauCeti.IsCConcave.of_comp_right` and `TauCeti.IsCConcaveSymm.of_comp_left` — `c`-concavity
  is preserved when enlarging the opposite parameter space along any map, and
  `TauCeti.IsCConcave.exists_forall_sub_le_sub_add` — a real `c`-concave potential has approximate
  contact points in the target space.
* `TauCeti.IsCConcave.exists_real_conjugate` — for a bounded cost, a `c`-concave potential with a
  finite value and its transform are bounded real potentials, each the real
  infimal transform of the other.
* `TauCeti.exists_boundedContinuousFunction_of_eq_iInf_sub` — for a bounded uniformly continuous
  cost, two real potentials each the infimal transform of the other are bounded and uniformly
  continuous.

## References

* C. Villani, *Topics in Optimal Transportation*, Graduate Studies in Mathematics 58, 2003,
  §2.4, where the `c`-transform, `c`-concavity and the `c`-superdifferential are introduced for
  a real cost;
* C. Villani, *Optimal Transport: Old and New*, Grundlehren 338, 2009, Chapter 5, in particular
  the discussion of `c`-convexity preceding Theorem 5.10, and Chapter 12, (12.7);
* F. Santambrogio, *Optimal Transport for Applied Mathematicians*, Progress in Nonlinear
  Differential Equations and their Applications 87, 2015, §1.6.
-/

public section

noncomputable section

open scoped BoundedContinuousFunction

namespace TauCeti

universe u v

variable {X : Type u} {Y : Type v}

/-- The infimal `c`-transform of a potential `φ` on the source: the largest potential on the
target that is dual feasible against `φ` for the cost `c`, namely
`cTransform c φ y = ⨅ x, (c (x, y) - φ x)`. The cost is real and the potential is extended real,
so the subtraction is always defined; the infimum can be `-∞`, and it is `⊤` when `X` is
empty. -/
def cTransform (c : X × Y → ℝ) (φ : X → EReal) (y : Y) : EReal :=
  ⨅ x, ((c (x, y) : EReal) - φ x)

/-- The infimal `c`-transform of a potential `ψ` on the target: the largest potential on the
source that is dual feasible against `ψ` for the cost `c`, namely
`cTransformSymm c ψ x = ⨅ y, (c (x, y) - ψ y)`. It is `TauCeti.cTransform` for the transposed
cost, and is provided so that no user has to transpose a product by hand. -/
def cTransformSymm (c : X × Y → ℝ) (ψ : Y → EReal) (x : X) : EReal :=
  ⨅ y, ((c (x, y) : EReal) - ψ y)

variable {c c' : X × Y → ℝ} {φ φ' : X → EReal} {ψ ψ' : Y → EReal} {a : EReal} {x : X} {y : Y}

/-- The defining formula for the `c`-transform. -/
theorem cTransform_apply (c : X × Y → ℝ) (φ : X → EReal) (y : Y) :
    cTransform c φ y = ⨅ x, ((c (x, y) : EReal) - φ x) := (rfl)

/-- The defining formula for the symmetric `c`-transform. -/
theorem cTransformSymm_apply (c : X × Y → ℝ) (ψ : Y → EReal) (x : X) :
    cTransformSymm c ψ x = ⨅ y, ((c (x, y) : EReal) - ψ y) := (rfl)

/-- The symmetric transform is the transform of the transposed cost. -/
theorem cTransformSymm_eq_cTransform (c : X × Y → ℝ) (ψ : Y → EReal) :
    cTransformSymm c ψ = cTransform (fun p : Y × X => c (p.2, p.1)) ψ := (rfl)

/-- Each source point bounds the `c`-transform at each target point. -/
theorem cTransform_le (c : X × Y → ℝ) (φ : X → EReal) (x : X) (y : Y) :
    cTransform c φ y ≤ (c (x, y) : EReal) - φ x :=
  iInf_le _ x

/-- Each target point bounds the symmetric `c`-transform at each source point. -/
theorem cTransformSymm_le (c : X × Y → ℝ) (ψ : Y → EReal) (x : X) (y : Y) :
    cTransformSymm c ψ x ≤ (c (x, y) : EReal) - ψ y := by
  simpa only [cTransformSymm_eq_cTransform] using
    cTransform_le (fun p : Y × X => c (p.2, p.1)) ψ y x

/-- A lower bound valid at every source point is a lower bound for the `c`-transform. -/
theorem le_cTransform (h : ∀ x, a ≤ (c (x, y) : EReal) - φ x) : a ≤ cTransform c φ y :=
  le_iInf h

/-- A lower bound valid at every target point is a lower bound for the symmetric
`c`-transform. -/
theorem le_cTransformSymm (h : ∀ y, a ≤ (c (x, y) : EReal) - ψ y) : a ≤ cTransformSymm c ψ x :=
  by simpa only [cTransformSymm_eq_cTransform] using
    le_cTransform (c := fun p : Y × X => c (p.2, p.1)) h

/-- The `c`-transform at `y` is strictly below `a` if and only if some source point witnesses the
strict bound. -/
theorem cTransform_lt_iff :
    cTransform c φ y < a ↔ ∃ x, (c (x, y) : EReal) - φ x < a :=
  iInf_lt_iff

/-- The symmetric `c`-transform at `x` is strictly below `a` if and only if some target point
witnesses the strict bound. -/
theorem cTransformSymm_lt_iff :
    cTransformSymm c ψ x < a ↔ ∃ y, (c (x, y) : EReal) - ψ y < a :=
  iInf_lt_iff

/-- The `c`-transform of `φ` is dual feasible against `φ`. -/
theorem add_cTransform_le (c : X × Y → ℝ) (φ : X → EReal) (x : X) (y : Y) :
    φ x + cTransform c φ y ≤ (c (x, y) : EReal) := by
  rw [add_comm]
  exact EReal.add_le_of_le_sub (cTransform_le c φ x y)

/-- The symmetric `c`-transform of `ψ` is dual feasible against `ψ`. -/
theorem cTransformSymm_add_le (c : X × Y → ℝ) (ψ : Y → EReal) (x : X) (y : Y) :
    cTransformSymm c ψ x + ψ y ≤ (c (x, y) : EReal) := by
  simpa only [cTransformSymm_eq_cTransform, add_comm] using
    add_cTransform_le (fun p : Y × X => c (p.2, p.1)) ψ y x

/-- The `c`-transform of `φ` is the *largest* potential on the target that is dual feasible
against `φ`. -/
theorem le_cTransform_iff : ψ ≤ cTransform c φ ↔ ∀ x y, φ x + ψ y ≤ (c (x, y) : EReal) := by
  refine ⟨fun h x y => (add_le_add le_rfl (h y)).trans (add_cTransform_le c φ x y), fun h y => ?_⟩
  refine le_cTransform fun x => ?_
  rw [EReal.le_sub_iff_add_le (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _)), add_comm]
  exact h x y

/-- The symmetric `c`-transform of `ψ` is the *largest* potential on the source that is dual
feasible against `ψ`. -/
theorem le_cTransformSymm_iff :
    φ ≤ cTransformSymm c ψ ↔ ∀ x y, φ x + ψ y ≤ (c (x, y) : EReal) := by
  rw [cTransformSymm_eq_cTransform]
  constructor
  · intro h x y
    simpa only [add_comm] using (le_cTransform_iff.1 h y x)
  · intro h
    exact le_cTransform_iff.2 fun y x => by simpa only [add_comm] using h x y

/-- The two `c`-transforms form an antitone Galois connection between the potentials on the two
factors: `ψ ≤ cTransform c φ` and `φ ≤ cTransformSymm c ψ` each say that the pair `(φ, ψ)` is
dual feasible. Order reversal, the double-transform inequalities and the triple-transform
identities below are its standard consequences. -/
theorem cTransform_galoisConnection (c : X × Y → ℝ) :
    GaloisConnection (fun φ : X → EReal => OrderDual.toDual (cTransform c φ))
      (fun ψ : (Y → EReal)ᵒᵈ => cTransformSymm c (OrderDual.ofDual ψ)) := fun _ _ =>
  le_cTransform_iff.trans le_cTransformSymm_iff.symm

/-- The `c`-transform reverses the order of potentials. -/
theorem cTransform_antitone (c : X × Y → ℝ) : Antitone (cTransform c) := fun _ _ h y =>
  (cTransform_galoisConnection c).monotone_l h y

/-- The symmetric `c`-transform reverses the order of potentials. -/
theorem cTransformSymm_antitone (c : X × Y → ℝ) : Antitone (cTransformSymm c) := fun _ _ h x =>
  (cTransform_galoisConnection c).monotone_u h x

/-- A potential is dominated by its double `c`-transform. Transforming a dual feasible pair
twice therefore improves it. -/
theorem le_cTransformSymm_cTransform (c : X × Y → ℝ) (φ : X → EReal) :
    φ ≤ cTransformSymm c (cTransform c φ) :=
  (cTransform_galoisConnection c).le_u_l φ

/-- A potential on the target is dominated by its double `c`-transform. -/
theorem le_cTransform_cTransformSymm (c : X × Y → ℝ) (ψ : Y → EReal) :
    ψ ≤ cTransform c (cTransformSymm c ψ) :=
  (cTransform_galoisConnection c).l_u_le ψ

/-- A `c`-transform is unchanged by a further double transform: three transforms are one. -/
@[simp]
theorem cTransform_cTransformSymm_cTransform (c : X × Y → ℝ) (φ : X → EReal) :
    cTransform c (cTransformSymm c (cTransform c φ)) = cTransform c φ :=
  (cTransform_galoisConnection c).l_u_l_eq_l φ

/-- A symmetric `c`-transform is unchanged by a further double transform. -/
@[simp]
theorem cTransformSymm_cTransform_cTransformSymm (c : X × Y → ℝ) (ψ : Y → EReal) :
    cTransformSymm c (cTransform c (cTransformSymm c ψ)) = cTransformSymm c ψ :=
  (cTransform_galoisConnection c).u_l_u_eq_u ψ

/-- The `c`-transform is monotone in the cost. -/
theorem cTransform_mono_cost (h : c ≤ c') (φ : X → EReal) :
    cTransform c φ ≤ cTransform c' φ := fun y =>
  le_cTransform fun x =>
    (cTransform_le c φ x y).trans (EReal.sub_le_sub (EReal.coe_le_coe_iff.2 (h (x, y))) le_rfl)

/-- The symmetric `c`-transform is monotone in the cost. -/
theorem cTransformSymm_mono_cost (h : c ≤ c') (ψ : Y → EReal) :
    cTransformSymm c ψ ≤ cTransformSymm c' ψ := by
  simpa only [cTransformSymm_eq_cTransform] using
    cTransform_mono_cost (c := fun p : Y × X => c (p.2, p.1))
      (c' := fun p : Y × X => c' (p.2, p.1)) (fun p => h (p.2, p.1)) ψ

/-- If the potential avoids `-∞` at one source point, its `c`-transform avoids `⊤`. In
particular a real potential on a nonempty source has a transform valued in `[-∞, ∞)`. -/
theorem cTransform_lt_top_of_ne_bot (c : X × Y → ℝ) (hx : φ x ≠ ⊥) (y : Y) :
    cTransform c φ y < ⊤ := by
  refine lt_of_le_of_lt (cTransform_le c φ x y) ?_
  rcases eq_or_ne (φ x) ⊤ with h | h
  · simp [h]
  · rw [← EReal.coe_toReal h hx, ← EReal.coe_sub]
    exact EReal.coe_lt_top _

/-- The `c`-transform of a potential on an empty source is `⊤`. -/
@[simp]
theorem cTransform_of_isEmpty [IsEmpty X] (c : X × Y → ℝ) (φ : X → EReal) (y : Y) :
    cTransform c φ y = ⊤ := by
  simp [cTransform_apply]

/-- If the potential avoids `-∞` at one target point, its symmetric `c`-transform avoids `⊤`. -/
theorem cTransformSymm_lt_top_of_ne_bot (c : X × Y → ℝ) (hy : ψ y ≠ ⊥) (x : X) :
    cTransformSymm c ψ x < ⊤ := by
  simpa only [cTransformSymm_eq_cTransform] using
    cTransform_lt_top_of_ne_bot (fun p : Y × X => c (p.2, p.1)) hy x

/-- If the `c`-transform avoids `-∞` at one target point, the source potential avoids `⊤`
everywhere. -/
theorem ne_top_of_cTransform_ne_bot (hy : cTransform c φ y ≠ ⊥) (x : X) : φ x ≠ ⊤ := fun hx =>
  hy <| eq_bot_iff.2 <| by simpa [hx] using cTransform_le c φ x y

/-- If the symmetric `c`-transform avoids `-∞` at one source point, the target potential avoids `⊤`
everywhere. -/
theorem ne_top_of_cTransformSymm_ne_bot (hx : cTransformSymm c ψ x ≠ ⊥) (y : Y) : ψ y ≠ ⊤ :=
  ne_top_of_cTransform_ne_bot (c := fun p : Y × X => c (p.2, p.1)) hx y

/-- The symmetric `c`-transform of a potential on an empty target is `⊤`. -/
@[simp]
theorem cTransformSymm_of_isEmpty [IsEmpty Y] (c : X × Y → ℝ) (ψ : Y → EReal) (x : X) :
    cTransformSymm c ψ x = ⊤ := by
  simpa only [cTransformSymm_eq_cTransform] using
    cTransform_of_isEmpty (fun p : Y × X => c (p.2, p.1)) ψ x

/-- The `EReal`-valued infimal transform `TauCeti.cTransform` of a real potential is a
real-valued infimum whenever that infimum is bounded below. -/
theorem cTransform_coe [Nonempty X] (c : X × Y → ℝ) (φ : X → ℝ) (y : Y)
    (hbdd : BddBelow (Set.range fun x ↦ c (x, y) - φ x)) :
    cTransform c (fun x ↦ (φ x : EReal)) y = ((⨅ x, (c (x, y) - φ x) : ℝ) : EReal) := by
  rw [cTransform_apply]
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_) (le_iInf fun x ↦ ?_)
  · rcases eq_top_or_lt_top b with rfl | hbt
    · exact le_top
    · have hbot : b ≠ ⊥ := ((EReal.bot_lt_coe _).trans hb).ne'
      have hbr : ((b.toReal : ℝ) : EReal) = b := EReal.coe_toReal hbt.ne hbot
      have hlt : (⨅ x, (c (x, y) - φ x)) < b.toReal := by
        rw [← EReal.coe_lt_coe_iff, hbr]
        exact hb
      obtain ⟨x, hx⟩ := exists_lt_of_ciInf_lt hlt
      refine (iInf_le _ x).trans ?_
      rw [← hbr]
      simpa only [EReal.coe_sub] using EReal.coe_le_coe_iff.2 hx.le
  · simpa only [EReal.coe_sub] using EReal.coe_le_coe_iff.2 (ciInf_le hbdd x)

/-- The `EReal`-valued symmetric infimal transform `TauCeti.cTransformSymm` of a real potential is
a real-valued infimum whenever that infimum is bounded below. -/
theorem cTransformSymm_coe [Nonempty Y] (c : X × Y → ℝ) (ψ : Y → ℝ) (x : X)
    (hbdd : BddBelow (Set.range fun y ↦ c (x, y) - ψ y)) :
    cTransformSymm c (fun y ↦ (ψ y : EReal)) x =
      ((⨅ y, (c (x, y) - ψ y) : ℝ) : EReal) := by
  simpa only [cTransformSymm_eq_cTransform] using
    cTransform_coe (fun p : Y × X ↦ c (p.2, p.1)) ψ x hbdd

/-- The infimal `c`-transform of a real potential is uniformly continuous when the target-variable
sections of the cost are uniformly equicontinuous.

The infima are taken in `ℝ`, where an unbounded infimum takes the junk value `0`. The infima at two
points where the sections are uniformly close are both bounded or both unbounded. -/
theorem uniformContinuous_iInf_sub [UniformSpace Y]
    {c : X × Y → ℝ} {φ : X → ℝ} (hc : UniformEquicontinuous fun x y ↦ c (x, y)) :
    UniformContinuous fun y ↦ ⨅ x, (c (x, y) - φ x) := by
  refine Metric.uniformity_basis_dist.tendsto_right_iff.2 fun ε hε ↦ ?_
  filter_upwards [hc _ (Metric.dist_mem_uniformity (half_pos hε))] with p hp
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  simpa only [Real.dist_eq, Set.image_univ, sInf_range] using
    Real.abs_sInf_image_sub_sInf_image_le_of_abs_le (U := Set.univ)
      (F := fun x ↦ c (x, p.1) - φ x) (G := fun x ↦ c (x, p.2) - φ x) (half_pos hε).le
      fun x _ ↦ by simpa only [sub_sub_sub_cancel_right, Real.dist_eq] using (hp x).le

/-- The infimal `c`-transform of a real potential is uniformly continuous when the cost is. -/
theorem uniformContinuous_iInf_sub_of_uniformContinuous [UniformSpace X]
    [UniformSpace Y] {c : X × Y → ℝ} {φ : X → ℝ} (hc : UniformContinuous c) :
    UniformContinuous fun y ↦ ⨅ x, (c (x, y) - φ x) :=
  uniformContinuous_iInf_sub fun U hU ↦ by
    obtain ⟨V, hV, W, hW, h⟩ := entourageProd_subset (hc hU)
    filter_upwards [hW] with p hp x
    exact @h ((x, p.1), (x, p.2)) ⟨refl_mem_uniformity hV, hp⟩

/-- The infimal `c`-transform of a real potential is continuous when the cost is continuous and the
source is compact. -/
theorem continuous_iInf_sub [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y]
    {c : X × Y → ℝ} {φ : X → ℝ} (hc : Continuous c) :
    Continuous fun y ↦ ⨅ x, (c (x, y) - φ x) := by
  -- The transform is uniformly continuous in the section `c (·, y)`, an element of `C(X, ℝ)`.
  have h : UniformEquicontinuous fun (x : X) (f : C(X, ℝ)) ↦ f x :=
    fun U hU ↦ (ContinuousMap.mem_compactConvergence_entourage_iff _).2
      ⟨Set.univ, U, isCompact_univ, hU, fun _ h x ↦ h x (Set.mem_univ x)⟩
  exact (uniformContinuous_iInf_sub (c := fun z : X × C(X, ℝ) ↦ z.2 z.1) h).continuous.comp
    (ContinuousMap.curry ⟨fun z : Y × X ↦ c (z.2, z.1), by fun_prop⟩).continuous

/-- **Regularity of conjugate potentials.** Let `c` be a bounded uniformly continuous cost on a
product of uniform spaces, and let `φ`, `ψ` be real potentials each of which is the real infimal
transform of the other: `φ x = ⨅ y, (c (x, y) - ψ y)` and `ψ y = ⨅ x, (c (x, y) - φ x)`. Then both
are bounded and uniformly continuous, so they are bounded continuous functions.

The infima are taken in `ℝ`, where an empty or unbounded infimum takes the junk value `0`. The
bounds on `c` rule out unbounded infima; if one factor is empty, the potential on the other is
`0`. -/
theorem exists_boundedContinuousFunction_of_eq_iInf_sub [UniformSpace X]
    [UniformSpace Y] {c : X × Y → ℝ} (hc : UniformContinuous c)
    {m M : ℝ} (hcm : ∀ z, m ≤ c z) (hcM : ∀ z, c z ≤ M) {φ : X → ℝ} {ψ : Y → ℝ}
    (hφ : ∀ x, φ x = ⨅ y, (c (x, y) - ψ y)) (hψ : ∀ y, ψ y = ⨅ x, (c (x, y) - φ x)) :
    ∃ (φ' : X →ᵇ ℝ) (ψ' : Y →ᵇ ℝ),
      ⇑φ' = φ ∧ ⇑ψ' = ψ ∧ UniformContinuous φ ∧ UniformContinuous ψ := by
  -- If one factor is empty, the potential on the other is the empty infimum, which is `0`.
  rcases isEmpty_or_nonempty X with _ | _
  · obtain rfl : ψ = 0 := funext fun y ↦ by rw [hψ, Real.iInf_of_isEmpty, Pi.zero_apply]
    exact ⟨0, 0, Subsingleton.elim _ _, rfl, uniformContinuous_of_const isEmptyElim,
      uniformContinuous_const⟩
  rcases isEmpty_or_nonempty Y with _ | _
  · obtain rfl : φ = 0 := funext fun x ↦ by rw [hφ, Real.iInf_of_isEmpty, Pi.zero_apply]
    exact ⟨0, 0, rfl, Subsingleton.elim _ _, uniformContinuous_const,
      uniformContinuous_of_const isEmptyElim⟩
  have x₀ : X := Classical.arbitrary X
  have y₀ : Y := Classical.arbitrary Y
  -- An infimum is bounded by its value at `y₀`, or is the junk value `0` if it is unbounded.
  have hφle (x : X) : φ x ≤ max (M - ψ y₀) 0 := by
    rw [hφ x]
    by_cases hb : BddBelow (Set.range fun y ↦ c (x, y) - ψ y)
    · exact (ciInf_le hb y₀).trans ((sub_le_sub_right (hcM _) _).trans (le_max_left _ _))
    · rw [Real.iInf_of_not_bddBelow hb]
      exact le_max_right _ _
  have hψle (y : Y) : ψ y ≤ max (M - φ x₀) 0 := by
    rw [hψ y]
    by_cases hb : BddBelow (Set.range fun x ↦ c (x, y) - φ x)
    · exact (ciInf_le hb x₀).trans ((sub_le_sub_right (hcM _) _).trans (le_max_left _ _))
    · rw [Real.iInf_of_not_bddBelow hb]
      exact le_max_right _ _
  have hφge (x : X) : m - max (M - φ x₀) 0 ≤ φ x := by
    rw [hφ x]
    exact le_ciInf fun y ↦ by linarith [hcm (x, y), hψle y]
  have hψge (y : Y) : m - max (M - ψ y₀) 0 ≤ ψ y := by
    rw [hψ y]
    exact le_ciInf fun x ↦ by linarith [hcm (x, y), hφle x]
  have hψu : UniformContinuous ψ := by
    have h := uniformContinuous_iInf_sub_of_uniformContinuous (φ := φ) hc
    rwa [← funext hψ] at h
  have hφu : UniformContinuous φ := by
    have h := uniformContinuous_iInf_sub_of_uniformContinuous (c := fun z : Y × X ↦ c (z.2, z.1))
      (φ := ψ) (hc.comp uniformContinuous_swap)
    rwa [← funext hφ] at h
  set C := |m| + max (M - φ x₀) 0 + max (M - ψ y₀) 0
  exact ⟨.ofNormedAddCommGroup φ hφu.continuous C fun x ↦ abs_le.2
      ⟨by linarith [hφge x, neg_abs_le m, le_max_right (M - ψ y₀) 0],
        by linarith [hφle x, abs_nonneg m, le_max_right (M - φ x₀) 0]⟩,
    .ofNormedAddCommGroup ψ hψu.continuous C fun y ↦ abs_le.2
      ⟨by linarith [hψge y, neg_abs_le m, le_max_right (M - φ x₀) 0],
        by linarith [hψle y, abs_nonneg m, le_max_right (M - ψ y₀) 0]⟩, rfl, rfl, hφu, hψu⟩

/-- A `c`-transform is upper semicontinuous when each function in its defining infimum is upper
semicontinuous. -/
theorem upperSemicontinuous_cTransform [TopologicalSpace Y]
    (h : ∀ x, UpperSemicontinuous fun y => (c (x, y) : EReal) - φ x) :
    UpperSemicontinuous (cTransform c φ) := by
  unfold cTransform
  exact upperSemicontinuous_iInf h

/-- A symmetric `c`-transform is upper semicontinuous when each function in its defining infimum
is upper semicontinuous. -/
theorem upperSemicontinuous_cTransformSymm [TopologicalSpace X]
    (h : ∀ y, UpperSemicontinuous fun x => (c (x, y) : EReal) - ψ y) :
    UpperSemicontinuous (cTransformSymm c ψ) := by
  rw [cTransformSymm_eq_cTransform]
  exact upperSemicontinuous_cTransform h

/-- If every section `y ↦ c (x, y)` of the cost is upper semicontinuous, the `c`-transform is
upper semicontinuous. No finiteness of the potential is needed. -/
theorem upperSemicontinuous_cTransform_of_upperSemicontinuous [TopologicalSpace Y]
    (hc : ∀ x, UpperSemicontinuous fun y => c (x, y)) (φ : X → EReal) :
    UpperSemicontinuous (cTransform c φ) := by
  refine upperSemicontinuous_cTransform fun x => ?_
  rcases eq_or_ne (φ x) ⊥ with h | h
  · simp only [h, EReal.coe_sub_bot]
    exact upperSemicontinuous_const
  rcases eq_or_ne (φ x) ⊤ with h' | h'
  · simp only [h', EReal.sub_top]
    exact upperSemicontinuous_const
  obtain ⟨b, hb⟩ : ∃ b : ℝ, φ x = (b : EReal) := ⟨_, (EReal.coe_toReal h' h).symm⟩
  simp only [hb, ← EReal.coe_sub]
  exact continuous_coe_real_ereal.comp_upperSemicontinuous
    (by simpa only [sub_eq_add_neg] using (hc x).add upperSemicontinuous_const)
    EReal.coe_strictMono.monotone

/-- If every section `y ↦ c (x, y)` of the cost is continuous, the `c`-transform is upper
semicontinuous. -/
theorem upperSemicontinuous_cTransform_of_continuous [TopologicalSpace Y]
    (hc : ∀ x, Continuous fun y => c (x, y)) (φ : X → EReal) :
    UpperSemicontinuous (cTransform c φ) :=
  upperSemicontinuous_cTransform_of_upperSemicontinuous (fun x => (hc x).upperSemicontinuous) φ

/-- If every section `x ↦ c (x, y)` of the cost is upper semicontinuous, the symmetric
`c`-transform is upper semicontinuous. -/
theorem upperSemicontinuous_cTransformSymm_of_upperSemicontinuous [TopologicalSpace X]
    (hc : ∀ y, UpperSemicontinuous fun x => c (x, y)) (ψ : Y → EReal) :
    UpperSemicontinuous (cTransformSymm c ψ) := by
  rw [cTransformSymm_eq_cTransform]
  exact upperSemicontinuous_cTransform_of_upperSemicontinuous hc ψ

/-- If every section `x ↦ c (x, y)` of the cost is continuous, the symmetric `c`-transform is
upper semicontinuous. -/
theorem upperSemicontinuous_cTransformSymm_of_continuous [TopologicalSpace X]
    (hc : ∀ y, Continuous fun x => c (x, y)) (ψ : Y → EReal) :
    UpperSemicontinuous (cTransformSymm c ψ) :=
  upperSemicontinuous_cTransformSymm_of_upperSemicontinuous
    (fun y => (hc y).upperSemicontinuous) ψ

/-- A `c`-transform is Borel measurable whenever every section `y ↦ c (x, y)` of the cost is
upper semicontinuous. No hypothesis on the source is needed in this regime. -/
theorem measurable_cTransform_of_upperSemicontinuous [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] (hc : ∀ x, UpperSemicontinuous fun y => c (x, y)) (φ : X → EReal) :
    Measurable (cTransform c φ) :=
  (upperSemicontinuous_cTransform_of_upperSemicontinuous hc φ).measurable

/-- A symmetric `c`-transform is Borel measurable whenever every section `x ↦ c (x, y)` of the
cost is upper semicontinuous. -/
theorem measurable_cTransformSymm_of_upperSemicontinuous [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (hc : ∀ y, UpperSemicontinuous fun x => c (x, y)) (ψ : Y → EReal) :
    Measurable (cTransformSymm c ψ) :=
  (upperSemicontinuous_cTransformSymm_of_upperSemicontinuous hc ψ).measurable

/-- Shifting a potential by a real constant shifts its `c`-transform by the opposite constant.
This is the normalisation freedom of the Kantorovich dual problem: the pair `(φ + a, φᶜ - a)`
satisfies the same dual constraint as `(φ, φᶜ)`. -/
theorem cTransform_add_const (c : X × Y → ℝ) (φ : X → EReal) (a : ℝ) (y : Y) :
    cTransform c (fun x => φ x + (a : EReal)) y = cTransform c φ y - (a : EReal) := by
  simp only [cTransform_apply]
  rw [← EReal.iInf_sub_coe]
  exact iInf_congr fun x => EReal.coe_sub_add_coe (φ x) (c (x, y)) a

/-- Shifting a potential on the target by a real constant shifts its symmetric `c`-transform by
the opposite constant. -/
theorem cTransformSymm_add_const (c : X × Y → ℝ) (ψ : Y → EReal) (a : ℝ) (x : X) :
    cTransformSymm c (fun y => ψ y + (a : EReal)) x =
      cTransformSymm c ψ x - (a : EReal) := by
  simpa only [cTransformSymm_eq_cTransform] using
    cTransform_add_const (fun p : Y × X => c (p.2, p.1)) ψ a x

/-! ### Split shifts of the cost -/

/-- Adding a split cost `a x + b y` to the cost shifts the `c`-transform: the source term is
absorbed into the potential and the target term is added to the result. -/
@[simp]
theorem cTransform_add_add (c : X × Y → ℝ) (a : X → ℝ) (b : Y → ℝ) (φ : X → EReal) (y : Y) :
    cTransform (fun p => c p + a p.1 + b p.2) φ y =
      (b y : EReal) + cTransform c (fun x => φ x - (a x : EReal)) y := by
  have hb : ∀ z : EReal, z - ((-b y : ℝ) : EReal) = (b y : EReal) + z := fun z => by
    rw [EReal.coe_neg, sub_eq_add_neg, neg_neg, add_comm]
  have h := EReal.iInf_sub_coe (fun x => (c (x, y) : EReal) - (φ x - (a x : EReal))) (-b y)
  simp only [hb] at h
  rw [cTransform_apply, cTransform_apply, ← h]
  refine iInf_congr fun x => ?_
  rw [EReal.sub_sub_coe_eq_add_coe_sub, ← add_sub_assoc, ← EReal.coe_add, ← EReal.coe_add,
    add_comm (b y)]

/-- Adding a split cost `a x + b y` to the cost shifts the symmetric `c`-transform: the target
term is absorbed into the potential and the source term is added to the result. -/
@[simp]
theorem cTransformSymm_add_add (c : X × Y → ℝ) (a : X → ℝ) (b : Y → ℝ) (ψ : Y → EReal)
    (x : X) :
    cTransformSymm (fun p => c p + a p.1 + b p.2) ψ x =
      (a x : EReal) + cTransformSymm c (fun y => ψ y - (b y : EReal)) x := by
  have hcost : (fun p : Y × X => c (p.2, p.1) + a p.2 + b p.1) =
      fun p : Y × X => c (p.2, p.1) + b p.1 + a p.2 := funext fun p => add_right_comm _ _ _
  simp only [cTransformSymm_eq_cTransform]
  rw [hcost, cTransform_add_add (fun p : Y × X => c (p.2, p.1)) b a ψ x]

/-! ### `c`-concave potentials -/

/-- A potential on the source is `c`-concave when it is the symmetric `c`-transform of some
potential on the target. By `TauCeti.isCConcave_iff` this happens exactly when it is fixed by
the double transform. -/
def IsCConcave (c : X × Y → ℝ) (φ : X → EReal) : Prop :=
  ∃ ψ : Y → EReal, φ = cTransformSymm c ψ

/-- A potential on the target is `c`-concave when it is the `c`-transform of some potential on
the source. By `TauCeti.isCConcaveSymm_iff` this happens exactly when it is fixed by the double
transform. -/
def IsCConcaveSymm (c : X × Y → ℝ) (ψ : Y → EReal) : Prop :=
  ∃ φ : X → EReal, ψ = cTransform c φ

/-- Every symmetric `c`-transform is `c`-concave. -/
theorem isCConcave_cTransformSymm (c : X × Y → ℝ) (ψ : Y → EReal) :
    IsCConcave c (cTransformSymm c ψ) := ⟨ψ, rfl⟩

/-- Every `c`-transform is `c`-concave. -/
theorem isCConcaveSymm_cTransform (c : X × Y → ℝ) (φ : X → EReal) :
    IsCConcaveSymm c (cTransform c φ) := ⟨φ, rfl⟩

/-- A potential on the target is `c`-concave exactly when it is `c`-concave, as a potential on
the source, for the transposed cost. -/
theorem isCConcaveSymm_iff_isCConcave :
    IsCConcaveSymm c ψ ↔ IsCConcave (fun p : Y × X => c (p.2, p.1)) ψ :=
  Iff.rfl

/-- A potential on the source is `c`-concave exactly when it is fixed by the double
`c`-transform. -/
theorem isCConcave_iff : IsCConcave c φ ↔ cTransformSymm c (cTransform c φ) = φ := by
  refine ⟨?_, fun h => ⟨cTransform c φ, h.symm⟩⟩
  rintro ⟨ψ, rfl⟩
  exact cTransformSymm_cTransform_cTransformSymm c ψ

/-- A potential on the target is `c`-concave exactly when it is fixed by the double
`c`-transform. -/
theorem isCConcaveSymm_iff : IsCConcaveSymm c ψ ↔ cTransform c (cTransformSymm c ψ) = ψ := by
  simpa only [IsCConcaveSymm, IsCConcave, cTransformSymm_eq_cTransform] using
    (isCConcave_iff (c := fun p : Y × X => c (p.2, p.1)) (φ := ψ))

/-- A `c`-concave potential is fixed by the double `c`-transform. -/
alias ⟨IsCConcave.cTransformSymm_cTransform, _⟩ := isCConcave_iff

/-- A `c`-concave potential on the target is fixed by the double `c`-transform. -/
alias ⟨IsCConcaveSymm.cTransform_cTransformSymm, _⟩ := isCConcaveSymm_iff

/-! ### Contact sets and `c`-superdifferentials -/

/-- The contact set of a pair of potentials: the set where the dual constraint
`φ x + ψ y ≤ c (x, y)` holds with equality. For a dual feasible pair this is the set that a
complementary slackness condition refers to. -/
def contactSet (c : X × Y → ℝ) (φ : X → EReal) (ψ : Y → EReal) : Set (X × Y) :=
  {z | φ z.1 + ψ z.2 = (c z : EReal)}

/-- The `c`-superdifferential of a potential: its contact set against its own `c`-transform. -/
def cSuperdifferential (c : X × Y → ℝ) (φ : X → EReal) : Set (X × Y) :=
  contactSet c φ (cTransform c φ)

/-- Membership in the contact set, for a point of the product. -/
@[simp]
theorem mem_contactSet_iff {z : X × Y} :
    z ∈ contactSet c φ ψ ↔ φ z.1 + ψ z.2 = (c z : EReal) := Iff.rfl

/-- Membership in the contact set, for an explicit pair. -/
theorem mk_mem_contactSet_iff :
    (x, y) ∈ contactSet c φ ψ ↔ φ x + ψ y = (c (x, y) : EReal) :=
  mem_contactSet_iff

/-- Membership in the contact set of two real-valued potentials, with all coercions to
`EReal` eliminated. -/
theorem mk_mem_contactSet_coe_iff (c : X × Y → ℝ) (φ : X → ℝ) (ψ : Y → ℝ) (x : X) (y : Y) :
    (x, y) ∈ contactSet c (fun x ↦ (φ x : EReal)) (fun y ↦ (ψ y : EReal)) ↔
      φ x + ψ y = c (x, y) := by
  rw [mk_mem_contactSet_iff, ← EReal.coe_add, EReal.coe_eq_coe_iff]

/-- The `c`-superdifferential is the contact set against the `c`-transform. -/
theorem cSuperdifferential_def (c : X × Y → ℝ) (φ : X → EReal) :
    cSuperdifferential c φ = contactSet c φ (cTransform c φ) := (rfl)

/-- Membership in the `c`-superdifferential, for a point of the product. -/
@[simp]
theorem mem_cSuperdifferential_iff {z : X × Y} :
    z ∈ cSuperdifferential c φ ↔
      φ z.1 + cTransform c φ z.2 = (c z : EReal) := Iff.rfl

/-- Membership in the `c`-superdifferential, for an explicit pair. -/
theorem mk_mem_cSuperdifferential_iff :
    (x, y) ∈ cSuperdifferential c φ ↔ φ x + cTransform c φ y = (c (x, y) : EReal) :=
  mem_cSuperdifferential_iff

/-- The contact set is invariant under swapping the cost factors and the potentials. -/
theorem mk_mem_contactSet_swap_iff :
    (y, x) ∈ contactSet (fun p : Y × X => c (p.2, p.1)) ψ φ ↔ (x, y) ∈ contactSet c φ ψ := by
  rw [mk_mem_contactSet_iff, mk_mem_contactSet_iff, add_comm]

/-- Both potentials are finite at a contact point: the dual constraint cannot hold with equality
at an infinite value, because the cost is real. -/
theorem exists_coe_of_mem_contactSet (hz : (x, y) ∈ contactSet c φ ψ) :
    ∃ b b' : ℝ, φ x = (b : EReal) ∧ ψ y = (b' : EReal) ∧ b + b' = c (x, y) := by
  rw [mk_mem_contactSet_iff] at hz
  have hbot : φ x + ψ y ≠ ⊥ := hz ▸ EReal.coe_ne_bot _
  have hbot₁ : φ x ≠ ⊥ := fun h => hbot (by simp [h])
  have hbot₂ : ψ y ≠ ⊥ := fun h => hbot (by simp [h])
  have htop : φ x + ψ y ≠ ⊤ := hz ▸ EReal.coe_ne_top _
  obtain ⟨htop₁, htop₂⟩ := (EReal.add_ne_top_iff_ne_top₂ hbot₁ hbot₂).1 htop
  refine ⟨(φ x).toReal, (ψ y).toReal, (EReal.coe_toReal htop₁ hbot₁).symm,
    (EReal.coe_toReal htop₂ hbot₂).symm, ?_⟩
  rw [← EReal.coe_eq_coe_iff, EReal.coe_add, EReal.coe_toReal htop₁ hbot₁,
    EReal.coe_toReal htop₂ hbot₂]
  exact hz

/-- The source potential avoids `-∞` at a contact point. -/
theorem ne_bot_left_of_mem_contactSet (hz : (x, y) ∈ contactSet c φ ψ) : φ x ≠ ⊥ := by
  obtain ⟨b, -, hb, -, -⟩ := exists_coe_of_mem_contactSet hz
  simp [hb]

/-- The source potential avoids `⊤` at a contact point. -/
theorem ne_top_left_of_mem_contactSet (hz : (x, y) ∈ contactSet c φ ψ) : φ x ≠ ⊤ := by
  obtain ⟨b, -, hb, -, -⟩ := exists_coe_of_mem_contactSet hz
  simp [hb]

/-- The target potential avoids `-∞` at a contact point. -/
theorem ne_bot_right_of_mem_contactSet (hz : (x, y) ∈ contactSet c φ ψ) : ψ y ≠ ⊥ := by
  obtain ⟨-, b', -, hb', -⟩ := exists_coe_of_mem_contactSet hz
  simp [hb']

/-- The target potential avoids `⊤` at a contact point. -/
theorem ne_top_right_of_mem_contactSet (hz : (x, y) ∈ contactSet c φ ψ) : ψ y ≠ ⊤ := by
  obtain ⟨-, b', -, hb', -⟩ := exists_coe_of_mem_contactSet hz
  simp [hb']

/-- At a contact point, if dual feasibility holds along the corresponding target section, the
second potential already agrees with the `c`-transform of the first: the infimum defining that
transform is attained there. -/
theorem cTransform_eq_of_mem_contactSet
    (hfeas : ∀ x', φ x' + ψ y ≤ (c (x', y) : EReal))
    (hz : (x, y) ∈ contactSet c φ ψ) : cTransform c φ y = ψ y := by
  obtain ⟨b, b', hb, hb', -⟩ := exists_coe_of_mem_contactSet hz
  refine le_antisymm ?_ ?_
  · have h := cTransform_le c φ x y
    rw [mk_mem_contactSet_iff, hb] at hz
    rwa [hb, ← hz, EReal.add_sub_cancel_left] at h
  · refine le_cTransform fun x' => ?_
    rw [EReal.le_sub_iff_add_le (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _)),
      add_comm]
    exact hfeas x'

/-- At a contact point, if dual feasibility holds along the corresponding source section, the
first potential already agrees with the symmetric `c`-transform of the second. -/
theorem cTransformSymm_eq_of_mem_contactSet
    (hfeas : ∀ y', φ x + ψ y' ≤ (c (x, y') : EReal))
    (hz : (x, y) ∈ contactSet c φ ψ) : cTransformSymm c ψ x = φ x := by
  rw [cTransformSymm_eq_cTransform]
  exact cTransform_eq_of_mem_contactSet (c := fun p : Y × X => c (p.2, p.1))
    (fun y' => by rw [add_comm]; exact hfeas y') (mk_mem_contactSet_swap_iff.2 hz)

/-- Replacing first the target potential by the transform of the source and then the source by
the symmetric transform of that new target only enlarges the contact set. -/
theorem contactSet_subset_contactSet_cTransformSymm_cTransform
    (hfeas : ∀ x y, φ x + ψ y ≤ (c (x, y) : EReal)) :
    contactSet c φ ψ ⊆
      contactSet c (cTransformSymm c (cTransform c φ)) (cTransform c φ) := by
  rintro ⟨x, y⟩ hz
  have htarget := cTransform_eq_of_mem_contactSet (fun x' => hfeas x' y) hz
  have hz' : (x, y) ∈ contactSet c φ (cTransform c φ) := by
    rw [mk_mem_contactSet_iff, htarget]
    exact hz
  rw [mk_mem_contactSet_iff,
    cTransformSymm_eq_of_mem_contactSet (fun y' => add_cTransform_le c φ x y') hz', htarget]
  exact hz

/-- The contact set of a potential against its own `c`-transform is the largest one available:
every dual feasible pair with the same source potential has a smaller contact set. -/
theorem contactSet_subset_cSuperdifferential (hfeas : ∀ x y, φ x + ψ y ≤ (c (x, y) : EReal)) :
    contactSet c φ ψ ⊆ cSuperdifferential c φ := by
  rintro ⟨x, y⟩ hz
  rw [mk_mem_cSuperdifferential_iff,
    cTransform_eq_of_mem_contactSet (fun x' => hfeas x' y) hz]
  exact hz

/-- On its `c`-superdifferential, the infimum defining the `c`-transform is attained. -/
theorem cTransform_eq_of_mem_cSuperdifferential (hz : (x, y) ∈ cSuperdifferential c φ) :
    cTransform c φ y = (c (x, y) : EReal) - φ x := by
  rw [cSuperdifferential_def] at hz
  obtain ⟨b, -, hb, -, -⟩ := exists_coe_of_mem_contactSet hz
  rw [mk_mem_contactSet_iff, hb] at hz
  rw [hb, ← hz, EReal.add_sub_cancel_left]

/-- A point where the infimum defining the `c`-transform is attained belongs to the
`c`-superdifferential, provided the source potential is real at that point. -/
theorem mem_cSuperdifferential_of_cTransform_eq {b : ℝ} (hb : φ x = (b : EReal))
    (h : cTransform c φ y = (c (x, y) : EReal) - φ x) :
    (x, y) ∈ cSuperdifferential c φ := by
  rw [mk_mem_cSuperdifferential_iff, h, hb, add_comm, EReal.sub_add_cancel]

/-- When `φ x` is finite, `(x, y)` lies in the `c`-superdifferential exactly when `x` minimises
`z ↦ c (z, y) - φ z`. -/
theorem mk_mem_cSuperdifferential_iff_forall_sub_le {b : ℝ} (hb : φ x = b) :
    (x, y) ∈ cSuperdifferential c φ ↔
      ∀ z, (c (x, y) : EReal) - φ x ≤ (c (z, y) : EReal) - φ z :=
  ⟨fun h z ↦ (cTransform_eq_of_mem_cSuperdifferential h).ge.trans (cTransform_le c φ z y),
    fun h ↦ mem_cSuperdifferential_of_cTransform_eq hb
      (le_antisymm (cTransform_le c φ x y) (le_cTransform h))⟩

/-- For a real potential `φ`, a pair `(x, y)` lies in the `c`-superdifferential exactly when
`φ - c (·, y)` attains its maximum at `x`. -/
theorem mk_mem_cSuperdifferential_coe_iff {φ : X → ℝ} :
    (x, y) ∈ cSuperdifferential c (fun x ↦ (φ x : EReal)) ↔
      ∀ z, φ z - c (z, y) ≤ φ x - c (x, y) := by
  rw [mk_mem_cSuperdifferential_iff_forall_sub_le (φ := fun x ↦ (φ x : EReal)) (b := φ x) rfl]
  refine forall_congr' fun z ↦ ?_
  rw [← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- A source potential that is `c`-concave for the pulled-back cost `fun z ↦ c (z.1, f z.2)` along
any map `f : Y' → Y` is `c`-concave for `c`. -/
theorem IsCConcave.of_comp_right {Y' : Type*} (f : Y' → Y) {φ : X → EReal}
    (hφ : IsCConcave (fun z : X × Y' ↦ c (z.1, f z.2)) φ) : IsCConcave c φ := by
  rw [isCConcave_iff]
  refine le_antisymm (fun x ↦ ?_) (le_cTransformSymm_cTransform c φ)
  rw [← congrFun hφ.cTransformSymm_cTransform x]
  exact le_cTransformSymm fun y' ↦ cTransformSymm_le c (cTransform c φ) x (f y')

/-- A target potential that is `c`-concave for the pulled-back cost `fun z ↦ c (f z.1, z.2)` along
any map `f : X' → X` is `c`-concave for `c`. -/
theorem IsCConcaveSymm.of_comp_left {X' : Type*} (f : X' → X) {ψ : Y → EReal}
    (hψ : IsCConcaveSymm (fun z : X' × Y ↦ c (f z.1, z.2)) ψ) : IsCConcaveSymm c ψ := by
  rw [isCConcaveSymm_iff_isCConcave] at hψ ⊢
  exact hψ.of_comp_right (c := fun p : Y × X ↦ c (p.2, p.1)) f

/-- **Approximate contact points of a `c`-concave potential.** If a real potential `φ` is
`c`-concave, then at every `x` and for every `ε > 0`, some `y` makes `φ - c (·, y)` maximal at `x`
up to `ε`. -/
theorem IsCConcave.exists_forall_sub_le_sub_add {φ : X → ℝ}
    (hφ : IsCConcave c fun x ↦ (φ x : EReal)) (x : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : Y, ∀ z : X, φ z - c (z, y) ≤ φ x - c (x, y) + ε := by
  obtain ⟨a, ha⟩ := hφ
  have hlt : cTransformSymm c a x < ((φ x + ε : ℝ) : EReal) := by
    rw [← congrFun ha x]
    exact EReal.coe_lt_coe_iff.2 (by linarith)
  obtain ⟨y, hy⟩ := cTransformSymm_lt_iff.1 hlt
  refine ⟨y, fun z ↦ ?_⟩
  have hz := cTransformSymm_le c a z y
  rw [← congrFun ha z] at hz
  cases har : a y using EReal.rec with
  | bot => simp [har] at hy
  | coe r =>
    rw [har, ← EReal.coe_sub, EReal.coe_lt_coe_iff] at hy
    rw [har, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hz
    linarith
  | top => simp [har] at hz

/-- Continuity of the cost in the target variable makes each section of the
`c`-superdifferential closed. For finite `φ x` the section is cut out by the inequalities
`c (x, y) - φ x ≤ c (z, y) - φ z` for all `z`. For infinite `φ x` it is empty. -/
theorem isClosed_setOf_mk_mem_cSuperdifferential [TopologicalSpace Y]
    (hc : ∀ z, Continuous fun y ↦ c (z, y)) (φ : X → EReal) (x : X) :
    IsClosed {y | (x, y) ∈ cSuperdifferential c φ} := by
  rcases Set.eq_empty_or_nonempty {y | (x, y) ∈ cSuperdifferential c φ} with h | ⟨y, hy⟩
  · rw [h]
    exact isClosed_empty
  rw [Set.mem_ofPred, cSuperdifferential_def] at hy
  obtain ⟨b, -, hb, -⟩ := exists_coe_of_mem_contactSet hy
  simp_rw [mk_mem_cSuperdifferential_iff_forall_sub_le hb, Set.ofPred_forall]
  exact isClosed_iInter fun z ↦ isClosed_le ((EReal.continuous_coe_sub_const _).comp (hc x))
    ((EReal.continuous_coe_sub_const _).comp (hc z))

/-- Off the `c`-superdifferential section at `x`, one source point `z` makes swapping
the targets of `(x, y)` and `(z, y')` strictly cheaper for every `y'` in the section
(Villani, (12.7)). If the section is empty, the comparison is vacuous. -/
theorem exists_add_lt_add_of_notMem_cSuperdifferential (h : (x, y) ∉ cSuperdifferential c φ) :
    ∃ z, ∀ y', (x, y') ∈ cSuperdifferential c φ → c (z, y) + c (x, y') < c (x, y) + c (z, y') := by
  by_contra! hrev
  -- Failure even at z = x supplies a contact point and hence a finite value of φ x.
  obtain ⟨y₀, h₀, -⟩ := hrev x
  rw [cSuperdifferential_def] at h₀
  obtain ⟨b, -, hb, -⟩ := exists_coe_of_mem_contactSet h₀
  obtain ⟨z, hz⟩ : ∃ z, (c (z, y) : EReal) - φ z < (c (x, y) : EReal) - φ x := by
    simpa [mk_mem_cSuperdifferential_iff_forall_sub_le hb] using h
  obtain ⟨y', hy', hrev'⟩ := hrev z
  have hle := (mk_mem_cSuperdifferential_iff_forall_sub_le hb).1 hy' z
  have htop := ne_top_of_cTransform_ne_bot (ne_bot_right_of_mem_contactSet h₀) z
  have hbot : φ z ≠ ⊥ := fun hbot ↦ by simp [hbot] at hz
  lift φ z to ℝ using ⟨htop, hbot⟩ with b'
  simp only [hb, ← EReal.coe_sub, EReal.coe_lt_coe_iff, EReal.coe_le_coe_iff] at hz hle
  linarith only [hz, hle, hrev']

/-- A potential agrees with its double `c`-transform at every point of its
`c`-superdifferential, whether or not it is `c`-concave elsewhere. -/
theorem cTransformSymm_cTransform_eq_of_mem_cSuperdifferential
    (hz : (x, y) ∈ cSuperdifferential c φ) : cTransformSymm c (cTransform c φ) x = φ x := by
  rw [cSuperdifferential_def] at hz
  exact cTransformSymm_eq_of_mem_contactSet (fun y' => add_cTransform_le c φ x y') hz

/-! ### Split shifts, continued -/

/-- A potential is `c`-concave for the cost shifted by a split cost `a x + b y` exactly when the
potential with the source term absorbed is `c`-concave for the original cost. -/
@[simp]
theorem isCConcave_add_add_iff (c : X × Y → ℝ) (a : X → ℝ) (b : Y → ℝ) (φ : X → EReal) :
    IsCConcave (fun p => c p + a p.1 + b p.2) φ ↔
      IsCConcave c (fun x => φ x - (a x : EReal)) := by
  constructor
  · rintro ⟨ψ, rfl⟩
    exact ⟨fun y => ψ y - (b y : EReal), funext fun x => by
      rw [cTransformSymm_add_add, EReal.add_sub_cancel_left]⟩
  · rintro ⟨ψ, hψ⟩
    refine ⟨fun y => ψ y + (b y : EReal), funext fun x => ?_⟩
    have hx : φ x - (a x : EReal) = cTransformSymm c ψ x := congr_fun hψ x
    rw [cTransformSymm_add_add]
    simp only [EReal.add_sub_cancel_right]
    rw [← hx, add_comm, EReal.sub_add_cancel]

/-- A potential on the target is `c`-concave for the cost shifted by a split cost `a x + b y`
exactly when the potential with the target term absorbed is `c`-concave for the original cost. -/
@[simp]
theorem isCConcaveSymm_add_add_iff (c : X × Y → ℝ) (a : X → ℝ) (b : Y → ℝ) (ψ : Y → EReal) :
    IsCConcaveSymm (fun p => c p + a p.1 + b p.2) ψ ↔
      IsCConcaveSymm c (fun y => ψ y - (b y : EReal)) := by
  have hcost : (fun p : Y × X => c (p.2, p.1) + b p.1 + a p.2) =
      fun p : Y × X => c (p.2, p.1) + a p.2 + b p.1 := funext fun p => add_right_comm _ _ _
  have h := isCConcave_add_add_iff (fun p : Y × X => c (p.2, p.1)) b a ψ
  rw [hcost] at h
  simpa only [IsCConcaveSymm, IsCConcave, cTransformSymm_eq_cTransform] using h

/-- Adding a split cost `a x + b y` to the cost does not change the `c`-superdifferential, once
the source term is absorbed into the potential. -/
@[simp]
theorem cSuperdifferential_add_add (c : X × Y → ℝ) (a : X → ℝ) (b : Y → ℝ) (φ : X → EReal) :
    cSuperdifferential (fun p => c p + a p.1 + b p.2) φ =
      cSuperdifferential c (fun x => φ x - (a x : EReal)) := by
  ext ⟨x, y⟩
  rw [mk_mem_cSuperdifferential_iff, mk_mem_cSuperdifferential_iff, cTransform_add_add,
    add_left_comm, EReal.coe_add, EReal.coe_add, add_comm _ ((b y : ℝ) : EReal),
    (EReal.addLECancellable_coe _).inj_right, EReal.sub_coe_add_eq_add_sub,
    EReal.sub_coe_eq_iff_eq_add_coe]

/-! ### Bounded costs -/

section Bounded

variable {c : X × Y → ℝ} {φ : X → EReal}

/-- **Upper bounds for `c`-concave potentials of a bounded-above cost.** If `φ` is `c`-concave and
takes a finite value `a` somewhere, then its `c`-transform is bounded above by `M - a`, it is finite
at some point `y₀`, and `φ` is bounded above by `M - b` where `b` is that finite value. -/
private theorem IsCConcave.exists_transform_eq_coe_and_le (hφ : IsCConcave c φ) {M : ℝ}
    (hM' : ∀ z, c z ≤ M) {x₀ : X} {a : ℝ} (ha : φ x₀ = a) :
    ∃ (y₀ : Y) (b : ℝ), cTransform c φ y₀ = b ∧
      (∀ y, cTransform c φ y ≤ ((M - a : ℝ) : EReal)) ∧ ∀ x, φ x ≤ ((M - b : ℝ) : EReal) := by
  set ψ := cTransform c φ
  have hφψ : cTransformSymm c ψ = φ := hφ.cTransformSymm_cTransform
  -- The finite value of `φ` bounds its transform from above.
  have hψ_le (y : Y) : ψ y ≤ ((M - a : ℝ) : EReal) := by
    refine (cTransform_le c φ x₀ y).trans ?_
    rw [ha, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    linarith [hM' (x₀, y)]
  -- Since `φ x₀` is finite, the transform is not identically `⊥`, so it is finite somewhere.
  obtain ⟨y₀, hy₀⟩ : ∃ y, ψ y ≠ ⊥ := by
    by_contra! h
    have htop : φ x₀ = ⊤ := by
      rw [← hφψ, cTransformSymm]
      simp [h]
    rw [ha] at htop
    exact EReal.coe_ne_top a htop
  obtain ⟨b, hb⟩ : ∃ b : ℝ, ψ y₀ = b :=
    ⟨(ψ y₀).toReal, (EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) (hψ_le y₀))
      hy₀).symm⟩
  -- That finite value of the transform bounds `φ` from above.
  have hφ_le (x : X) : φ x ≤ ((M - b : ℝ) : EReal) := by
    rw [← hφψ]
    refine (cTransformSymm_le c ψ x y₀).trans ?_
    rw [hb, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    linarith [hM' (x, y₀)]
  exact ⟨y₀, b, hb, hψ_le, hφ_le⟩

/-- **`c`-concave potentials of a bounded cost are bounded and real.** If the cost is bounded
and the `c`-concave potential `φ` takes a finite value somewhere, then `φ` and its
`c`-transform take only finite values, given by two bounded real potentials `f` and `g`, and
each of these is the real infimal transform of the other. The pair `(f, g)` is therefore a
bounded real dual pair with the same contact set as `(φ, φᶜ)`. -/
theorem IsCConcave.exists_real_conjugate (hφ : IsCConcave c φ)
    (hcb : BddBelow (Set.range c)) (hca : BddAbove (Set.range c))
    (hfin : ∃ (x : X) (a : ℝ), φ x = a) :
    ∃ (f : X → ℝ) (g : Y → ℝ), (∀ x, φ x = f x) ∧ (∀ y, cTransform c φ y = g y) ∧
      Bornology.IsBounded (Set.range f) ∧ Bornology.IsBounded (Set.range g) ∧
      (∀ x, f x = ⨅ y, (c (x, y) - g y)) ∧ ∀ y, g y = ⨅ x, (c (x, y) - f x) := by
  obtain ⟨m, hm⟩ := hcb
  obtain ⟨M, hM⟩ := hca
  have hm' : ∀ z, m ≤ c z := fun z ↦ hm (Set.mem_range_self z)
  have hM' : ∀ z, c z ≤ M := fun z ↦ hM (Set.mem_range_self z)
  obtain ⟨x₀, a, ha⟩ := hfin
  set ψ := cTransform c φ
  have hφψ : cTransformSymm c ψ = φ := hφ.cTransformSymm_cTransform
  obtain ⟨y₀, b, _, hψ_le, hφ_le⟩ := hφ.exists_transform_eq_coe_and_le hM' ha
  have : Nonempty X := ⟨x₀⟩
  have : Nonempty Y := ⟨y₀⟩
  -- Each transform is an infimum of the cost minus a potential bounded above, hence bounded
  -- below.
  have hφ_ge (x : X) : ((m - (M - a) : ℝ) : EReal) ≤ φ x := by
    rw [← hφψ]
    refine le_cTransformSymm fun y ↦ ?_
    refine le_trans ?_ (EReal.sub_le_sub le_rfl (hψ_le y))
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
    linarith [hm' (x, y)]
  have hψ_ge (y : Y) : ((m - (M - b) : ℝ) : EReal) ≤ ψ y := by
    refine le_cTransform fun x ↦ ?_
    refine le_trans ?_ (EReal.sub_le_sub le_rfl (hφ_le x))
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
    linarith [hm' (x, y)]
  have hf (x : X) : φ x = ((φ x).toReal : EReal) :=
    (EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) (hφ_le x))
      (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (hφ_ge x))).symm
  have hg (y : Y) : ψ y = ((ψ y).toReal : EReal) :=
    (EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) (hψ_le y))
      (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (hψ_ge y))).symm
  have hf_mem (x : X) : (φ x).toReal ∈ Set.Icc (m - (M - a)) (M - b) := by
    rw [Set.mem_Icc, ← EReal.coe_le_coe_iff, ← EReal.coe_le_coe_iff, ← hf]
    exact ⟨hφ_ge x, hφ_le x⟩
  have hg_mem (y : Y) : (ψ y).toReal ∈ Set.Icc (m - (M - b)) (M - a) := by
    rw [Set.mem_Icc, ← EReal.coe_le_coe_iff, ← EReal.coe_le_coe_iff, ← hg]
    exact ⟨hψ_ge y, hψ_le y⟩
  refine ⟨fun x ↦ (φ x).toReal, fun y ↦ (ψ y).toReal, hf, hg,
    (Metric.isBounded_Icc _ _).subset (Set.range_subset_iff.2 hf_mem),
    (Metric.isBounded_Icc _ _).subset (Set.range_subset_iff.2 hg_mem), fun x ↦ ?_, fun y ↦ ?_⟩
  · have hbdd : BddBelow (Set.range fun y ↦ c (x, y) - (ψ y).toReal) :=
      ⟨m - (M - a), Set.forall_mem_range.2 fun y ↦ by linarith [hm' (x, y), (hg_mem y).2]⟩
    rw [← EReal.coe_eq_coe_iff, ← hf, ← cTransformSymm_coe c _ x hbdd, ← funext hg, hφψ]
  · have hbdd : BddBelow (Set.range fun x ↦ c (x, y) - (φ x).toReal) :=
      ⟨m - (M - b), Set.forall_mem_range.2 fun x ↦ by linarith [hm' (x, y), (hf_mem x).2]⟩
    rw [← EReal.coe_eq_coe_iff, ← hg, ← cTransform_coe c _ y hbdd, ← funext hf]

end Bounded

end TauCeti

end

end
