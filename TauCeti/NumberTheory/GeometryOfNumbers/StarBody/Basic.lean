/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Body
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Algebra.Module.ZLattice.Basic
import TauCeti.Algebra.Module.ZLattice.Basic
import TauCeti.Algebra.Module.ZLattice.Scaling
import TauCeti.Analysis.Convex.Body
import TauCeti.Analysis.Normed.Module.Homogeneous

/-!
# Star bodies and admissible lattices

A *star body* in a finite-dimensional real normed space `E`, in the sense of Mahler, is given by
its *distance function* or gauge: a continuous function `p : E → ℝ` with `p ≥ 0` and
`p (t • x) = t * p x` for `t ≥ 0`. The body itself is the closed sublevel set `{x | p x ≤ 1}`.
Neither convexity, nor boundedness, nor definiteness (`p x = 0` only for `x = 0`) is assumed, so
star bodies include the non-convex body `(√|x| + √|y|)² ≤ 1` and the unbounded hyperbolic region
`|x y| ≤ 1` of the plane. They are the bodies of Mahler's theory of critical lattices, the natural
domain of the geometry of numbers of non-convex regions such as the values of indefinite forms.

A lattice `L` is *admissible* for a star body `K` when no nonzero point of `L` lies in the open
sublevel set `{x | p x < 1}`, and `K` is *of finite type* when it has an admissible full lattice.

The body determines its gauge: the Minkowski functional (Mathlib's `gauge`) of `{x | p x ≤ 1}` is
`p` itself (`TauCeti.StarBody.gauge_coe`), so star bodies form a `SetLike` family of subsets of
`E`, and the inclusion `K ≤ H` of bodies means `H.gauge ≤ K.gauge` pointwise. A convex body with
`0` in its interior is a star body through its Minkowski functional, and a star body whose body is
convex and bounded is a convex body.

## Main definitions

* `TauCeti.StarBody`: a star body, given by a continuous nonnegative positively homogeneous gauge.
* `TauCeti.StarBody.IsAdmissible K L`: every nonzero vector of `L` has gauge at least `1`.
* `TauCeti.StarBody.IsFiniteType K`: some discrete full lattice is admissible for `K`.
* `a • K`: the dilate of a star body by `a : ℝ`, with gauge `x ↦ K.gauge (a⁻¹ • x)`; dilation is a
  `MulAction` of `ℝ`.
* `ConvexBody.toStarBody`: the star body of a convex body with `0` in its interior.
* `TauCeti.StarBody.toConvexBody`: the convex body of a star body with convex bounded body.

## Main statements

* `TauCeti.StarBody.interior_coe`: the interior of the body is `{x | p x < 1}`.
* `TauCeti.StarBody.exists_ball_subset`: some ball around `0` lies in `{x | p x < 1}`.
* `TauCeti.StarBody.exists_pos_forall_le_norm_of_isAdmissible`: the nonzero vectors of all
  admissible lattices are uniformly bounded away from `0`.
* `TauCeti.StarBody.isBounded_iff`: the body is bounded exactly when the gauge is definite.
* `TauCeti.StarBody.isFiniteType_of_isBounded`: every bounded star body is of finite type.
* `TauCeti.StarBody.isAdmissible_span_of_tendsto`: if the integer spans of families `b m`
  converging to `b₀` are admissible, so is the integer span of `b₀`.

## References

* K. Mahler, *On lattice points in n-dimensional star bodies I. Existence theorems*, Proc. Roy.
  Soc. London Ser. A 187 (1946), 151–187, §§4–7.
* J. W. S. Cassels, *An Introduction to the Geometry of Numbers*, Springer, 1959, Chapter IV.
-/

public section

open Filter Metric Module Set Submodule Topology
open scoped Pointwise

namespace TauCeti

/-- A *star body* in a real normed space `E`, given by its gauge (Mahler's distance function): a
continuous function `E → ℝ` that is nonnegative and positively homogeneous. The body is the closed
sublevel set `{x | K.gauge x ≤ 1}`, the coercion of `K` to `Set E`. Convexity, boundedness and
definiteness of the gauge are not assumed. -/
@[ext]
structure StarBody (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- The gauge, or distance function, of the star body. -/
  gauge : E → ℝ
  continuous_gauge : Continuous gauge
  gauge_nonneg (x : E) : 0 ≤ gauge x
  gauge_smul_of_nonneg {a : ℝ} (ha : 0 ≤ a) (x : E) : gauge (a • x) = a * gauge x

namespace StarBody

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (K : StarBody E)

/-! ### The gauge and the body -/

/-- The gauge of a star body vanishes at the origin. -/
@[simp]
theorem gauge_zero : K.gauge 0 = 0 := by
  simpa using K.gauge_smul_of_nonneg le_rfl 0

/-- The open sublevel set `{x | K.gauge x < 1}` is open. -/
theorem isOpen_setOf_gauge_lt_one : IsOpen {x | K.gauge x < 1} :=
  isOpen_lt K.continuous_gauge continuous_const

/-- The gauge of `x` is at most `r > 0` exactly when `r⁻¹ • x` lies in the closed sublevel set. -/
theorem gauge_le_iff_inv_smul {r : ℝ} (hr : 0 < r) (x : E) :
    K.gauge x ≤ r ↔ K.gauge (r⁻¹ • x) ≤ 1 := by
  rw [K.gauge_smul_of_nonneg (inv_nonneg.2 hr.le), inv_mul_le_iff₀ hr, mul_one]

/-- The Minkowski functional of the closed sublevel set `{x | K.gauge x ≤ 1}` is `K.gauge`. This is
`TauCeti.StarBody.gauge_coe`, stated before the coercion to `Set E` is available. -/
private theorem gauge_setOf_gauge_le_one : _root_.gauge {x | K.gauge x ≤ 1} = K.gauge := by
  ext x
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) ?_
  · -- `x` lies in `(K.gauge x + ε) • K` for every `ε > 0`.
    have hr : 0 < K.gauge x + ε := add_pos_of_nonneg_of_pos (K.gauge_nonneg x) hε
    refine gauge_le_of_mem hr.le ?_
    rw [mem_smul_set_iff_inv_smul_mem₀ hr.ne', mem_ofPred_eq, ← K.gauge_le_iff_inv_smul hr]
    linarith
  · rw [gauge_def']
    refine le_csInf ⟨K.gauge x + 1, add_pos_of_nonneg_of_pos (K.gauge_nonneg x) one_pos, ?_⟩ ?_
    · rw [mem_ofPred_eq, ← K.gauge_le_iff_inv_smul (add_pos_of_nonneg_of_pos (K.gauge_nonneg x)
        one_pos)]
      linarith
    · rintro r ⟨hr, hrx⟩
      exact (K.gauge_le_iff_inv_smul hr x).2 hrx

/-- A star body is identified with its body, the closed sublevel set `{x | K.gauge x ≤ 1}`. -/
instance : SetLike (StarBody E) E where
  coe K := {x | K.gauge x ≤ 1}
  coe_injective K H h := by
    ext1
    rw [← K.gauge_setOf_gauge_le_one, ← H.gauge_setOf_gauge_le_one]
    exact congrArg _root_.gauge h

/-- Star bodies are ordered by inclusion of their bodies. -/
instance : PartialOrder (StarBody E) := .ofSetLike (StarBody E)

/-- A point lies in a star body exactly when its gauge is at most `1`. -/
@[simp]
theorem mem_iff {x : E} : x ∈ K ↔ K.gauge x ≤ 1 := Iff.rfl

/-- The body of a star body is the closed sublevel set of its gauge at level `1`. -/
theorem coe_def : (K : Set E) = {x | K.gauge x ≤ 1} := rfl

/-- The Minkowski functional of the body of a star body is its gauge. -/
@[simp]
theorem gauge_coe : _root_.gauge (K : Set E) = K.gauge :=
  K.gauge_setOf_gauge_le_one

/-- The origin lies in every star body. -/
theorem zero_mem : (0 : E) ∈ K := by simp

/-- The body of a star body is closed. -/
theorem isClosed_coe : IsClosed (K : Set E) :=
  isClosed_le K.continuous_gauge continuous_const

/-- The interior of the body of a star body is the open sublevel set `{x | K.gauge x < 1}`. -/
theorem interior_coe : interior (K : Set E) = {x | K.gauge x < 1} := by
  refine (K.isOpen_setOf_gauge_lt_one.subset_interior_iff.2 fun _ hx ↦
    (mem_iff K).2 (le_of_lt hx)).antisymm' ?_
  simpa only [gauge_coe] using interior_subset_gauge_lt_one (K : Set E)

/-- A point lies in the interior of a star body exactly when its gauge is less than `1`. -/
theorem mem_interior_iff {x : E} : x ∈ interior (K : Set E) ↔ K.gauge x < 1 := by
  rw [interior_coe, mem_ofPred_eq]

/-- The body of a star body is a neighbourhood of the origin. -/
theorem coe_mem_nhds_zero : (K : Set E) ∈ 𝓝 0 :=
  mem_interior_iff_mem_nhds.1 <| (mem_interior_iff K).2 (by simp)

/-- The body of a star body is absorbent. -/
theorem absorbent_coe : Absorbent ℝ (K : Set E) :=
  absorbent_nhds_zero K.coe_mem_nhds_zero

/-- The body of `K` is contained in the body of `H` exactly when `H.gauge ≤ K.gauge`. -/
theorem le_iff_forall_gauge_le {H : StarBody E} : K ≤ H ↔ ∀ x, H.gauge x ≤ K.gauge x := by
  refine ⟨fun h x ↦ ?_, fun h x hx ↦ (mem_iff H).2 ((h x).trans hx)⟩
  rw [← K.gauge_coe, ← H.gauge_coe]
  exact gauge_mono K.absorbent_coe h x

/-- **A ball inside a star body.** Some open ball around `0` lies in the open sublevel set
`{x | K.gauge x < 1}`. -/
theorem exists_ball_subset : ∃ ρ > 0, ball (0 : E) ρ ⊆ {x | K.gauge x < 1} :=
  Metric.isOpen_iff.1 K.isOpen_setOf_gauge_lt_one 0 (by simp)

/-- The gauge of a star body grows at most linearly with the norm. -/
theorem exists_pos_forall_mul_gauge_le_norm : ∃ ρ > 0, ∀ x, ρ * K.gauge x ≤ ‖x‖ := by
  obtain ⟨ρ, hρ, hball⟩ := K.exists_ball_subset
  refine ⟨ρ, hρ, fun x ↦ ?_⟩
  rw [← K.gauge_coe]
  exact mul_gauge_le_norm (hball.trans fun y hy ↦ (mem_iff K).2 (le_of_lt hy))

/-! ### Dilation -/

/-- The dilate `a • K` of a star body, with gauge `x ↦ K.gauge (a⁻¹ • x)`. For `a ≠ 0` its body is
`a • K` (`TauCeti.StarBody.coe_smul`); for `a = 0` its gauge vanishes, so its body is the whole
space. -/
noncomputable instance : SMul ℝ (StarBody E) where
  smul a K :=
    { gauge x := K.gauge (a⁻¹ • x)
      continuous_gauge := K.continuous_gauge.comp (continuous_const_smul _)
      gauge_nonneg x := K.gauge_nonneg _
      gauge_smul_of_nonneg ha x := by rw [smul_comm, K.gauge_smul_of_nonneg ha] }

/-- The gauge of the dilate `a • K` at `x` is the gauge of `K` at `a⁻¹ • x`. -/
@[simp]
theorem gauge_smul_left_apply (a : ℝ) (x : E) : (a • K).gauge x = K.gauge (a⁻¹ • x) := rfl

/-- Dilation of star bodies is an action of the multiplicative monoid of `ℝ`. -/
noncomputable instance : MulAction ℝ (StarBody E) where
  one_smul K := by ext x; rw [gauge_smul_left_apply, inv_one, one_smul]
  mul_smul a b K := by ext x; simp only [gauge_smul_left_apply, mul_inv_rev, mul_smul]

/-- For `a ≥ 0` the dilate `a • K` has gauge `a⁻¹ * K.gauge`. -/
theorem gauge_smul_left_of_nonneg {a : ℝ} (ha : 0 ≤ a) (x : E) :
    (a • K).gauge x = a⁻¹ * K.gauge x := by
  rw [gauge_smul_left_apply, K.gauge_smul_of_nonneg (inv_nonneg.2 ha)]

/-- For `a ≠ 0` the body of the dilate `a • K` is the dilate of the body of `K`. -/
@[simp]
theorem coe_smul {a : ℝ} (ha : a ≠ 0) : ((a • K : StarBody E) : Set E) = a • (K : Set E) := by
  ext x
  simp only [mem_smul_set_iff_inv_smul_mem₀ ha, SetLike.mem_coe, mem_iff, gauge_smul_left_apply]

/-! ### Admissible lattices -/

/-- A lattice `L` is *admissible* for the star body `K` when no nonzero vector of `L` lies in the
open sublevel set `{x | K.gauge x < 1}`, that is, every nonzero vector of `L` has gauge at
least `1`. -/
def IsAdmissible (L : Submodule ℤ E) : Prop :=
  ∀ x ∈ L, x ≠ 0 → 1 ≤ K.gauge x

/-- A star body is *of finite type* when some discrete full lattice is admissible for it. -/
def IsFiniteType : Prop :=
  ∃ (L : Submodule ℤ E) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L), K.IsAdmissible L

variable {K}

/-- Unfolding `TauCeti.StarBody.IsAdmissible`. -/
theorem isAdmissible_iff {L : Submodule ℤ E} :
    K.IsAdmissible L ↔ ∀ x ∈ L, x ≠ 0 → 1 ≤ K.gauge x := Iff.rfl

/-- A lattice is admissible exactly when its nonzero points avoid the open sublevel set
`{x | K.gauge x < 1}`. -/
theorem isAdmissible_iff_disjoint {L : Submodule ℤ E} :
    K.IsAdmissible L ↔ Disjoint ((L : Set E) \ {0}) {x | K.gauge x < 1} := by
  simp only [isAdmissible_iff, Set.disjoint_left, Set.mem_sdiff, SetLike.mem_coe,
    mem_singleton_iff, mem_ofPred_eq, not_lt, and_imp]

/-- Every nonzero vector of an admissible lattice has gauge at least `1`. -/
theorem IsAdmissible.one_le_gauge {L : Submodule ℤ E} (hL : K.IsAdmissible L) {x : E}
    (hx : x ∈ L) (hx0 : x ≠ 0) : 1 ≤ K.gauge x :=
  hL x hx hx0

/-- Unfolding `TauCeti.StarBody.IsFiniteType`. -/
theorem isFiniteType_iff : K.IsFiniteType ↔
    ∃ (L : Submodule ℤ E) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L), K.IsAdmissible L :=
  Iff.rfl

/-- A lattice admissible for a body is admissible for every smaller body. -/
theorem IsAdmissible.mono {H : StarBody E} (hKH : K ≤ H) {L : Submodule ℤ E}
    (hL : H.IsAdmissible L) : K.IsAdmissible L := fun x hx hx0 ↦
  (hL x hx hx0).trans ((le_iff_forall_gauge_le K).1 hKH x)

/-- A star body contained in a star body of finite type is of finite type. -/
theorem IsFiniteType.mono {H : StarBody E} (hKH : K ≤ H) (hH : H.IsFiniteType) :
    K.IsFiniteType :=
  let ⟨L, hd, hz, hL⟩ := hH
  ⟨L, hd, hz, hL.mono hKH⟩

/-- A lattice admissible for a body is admissible for every smaller lattice. -/
theorem IsAdmissible.of_le {L M : Submodule ℤ E} (hLM : L ≤ M) (hM : K.IsAdmissible M) :
    K.IsAdmissible L := fun x hx hx0 ↦
  hM x (hLM hx) hx0

/-- Dilation transports admissible lattices: `a • L` is admissible for `a • K` exactly when `L` is
admissible for `K`. -/
theorem isAdmissible_smul_iff {a : ℝ} (ha : a ≠ 0) {L : Submodule ℤ E} :
    (a • K).IsAdmissible (a • L) ↔ K.IsAdmissible L := by
  simp only [isAdmissible_iff, mem_smul_pointwise_iff_exists, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, gauge_smul_left_apply, inv_smul_smul₀ ha, ne_eq, smul_eq_zero, ha,
    false_or]

/-- For `a ≠ 0`, the dilate `a • K` is of finite type exactly when `K` is. -/
theorem isFiniteType_smul_iff {a : ℝ} (ha : a ≠ 0) : (a • K).IsFiniteType ↔ K.IsFiniteType := by
  have : NeZero a := ⟨ha⟩
  have : NeZero a⁻¹ := ⟨inv_ne_zero ha⟩
  refine ⟨fun ⟨L, _, _, hL⟩ ↦ ⟨a⁻¹ • L, inferInstance, inferInstance, ?_⟩,
    fun ⟨L, _, _, hL⟩ ↦ ⟨a • L, inferInstance, inferInstance, (isAdmissible_smul_iff ha).2 hL⟩⟩
  rw [← isAdmissible_smul_iff ha, smul_inv_smul₀ ha]
  exact hL

/-- In a nontrivial space, the dilate `(0 : ℝ) • K`, whose gauge vanishes, has no admissible full
lattice. -/
theorem not_isFiniteType_zero_smul [Nontrivial E] (K : StarBody E) :
    ¬((0 : ℝ) • K).IsFiniteType := by
  rintro ⟨L, _, _, hL⟩
  obtain ⟨x, hx, hx0⟩ := L.ne_bot_iff.1 (IsZLattice.ne_bot ℝ L)
  have h1 := hL.one_le_gauge hx hx0
  rw [gauge_smul_left_apply, inv_zero, zero_smul, gauge_zero] at h1
  exact zero_lt_one.not_ge h1

/-- The nonzero vectors of the lattices admissible for a star body are uniformly bounded away
from `0`. -/
theorem exists_pos_forall_le_norm_of_isAdmissible (K : StarBody E) :
    ∃ ρ > 0, ∀ L : Submodule ℤ E, K.IsAdmissible L → ∀ x ∈ L, x ≠ 0 → ρ ≤ ‖x‖ := by
  obtain ⟨ρ, hρ, h⟩ := K.exists_pos_forall_mul_gauge_le_norm
  exact ⟨ρ, hρ, fun L hL x hx hx0 ↦ (le_mul_of_one_le_right hρ.le (hL x hx hx0)).trans (h x)⟩

/-- **Admissibility passes to limits of generating families.** If the families `b m` tend to `b₀`
and, eventually, the integer span of `b m` is admissible for `K`, then the integer span of `b₀` is
admissible for `K`. No linear independence is needed. -/
theorem isAdmissible_span_of_tendsto {α ι : Type*} {l : Filter α} [l.NeBot]
    {b : α → ι → E} {b₀ : ι → E} (hb : Tendsto b l (𝓝 b₀))
    (h : ∀ᶠ m in l, K.IsAdmissible (span ℤ (range (b m)))) :
    K.IsAdmissible (span ℤ (range b₀)) := by
  intro x hx hx0
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hx
  -- The vectors `∑ i ∈ c.support, c i • b m i` of the approximating lattices tend to `x`.
  have hlim : Tendsto (fun m ↦ c.sum fun i a ↦ a • b m i) l (𝓝 (c.sum fun i a ↦ a • b₀ i)) :=
    tendsto_finsetSum _ fun i _ ↦ ((continuous_apply i).tendsto _ |>.comp hb).const_smul (c i)
  refine ge_of_tendsto ((K.continuous_gauge.tendsto _).comp hlim) ?_
  filter_upwards [h, hlim.eventually_ne hx0] with m hm hm0
  exact hm _ (Finsupp.mem_span_range_iff_exists_finsupp.2 ⟨c, rfl⟩) hm0

/-! ### Bounded star bodies -/

variable [FiniteDimensional ℝ E]

/-- The body of a star body is bounded exactly when its gauge is definite. -/
theorem isBounded_iff (K : StarBody E) :
    Bornology.IsBounded (K : Set E) ↔ ∀ x, x ≠ 0 → 0 < K.gauge x := by
  refine ⟨fun h x hx ↦ ?_, fun h ↦ ?_⟩
  · rw [← K.gauge_coe]
    exact (gauge_pos K.absorbent_coe (NormedSpace.isVonNBounded_iff ℝ |>.2 h)).2 hx
  -- A definite gauge is at least `m * ‖x‖` for some `m > 0`, so the body lies in the ball of
  -- radius `m⁻¹`.
  obtain ⟨m, hm, hmK⟩ := K.continuous_gauge.exists_pos_mul_norm_le (fun x hx ↦ (h x hx).ne')
    fun c hc x ↦ K.gauge_smul_of_nonneg hc x
  refine (isBounded_closedBall (x := (0 : E)) (r := m⁻¹)).subset fun x hx ↦ ?_
  rw [mem_closedBall_zero_iff, ← one_div, le_div_iff₀' hm]
  exact (hmK x).trans ((Real.norm_of_nonneg (K.gauge_nonneg x)).trans_le hx)

/-- **Bounded star bodies are of finite type.** A star body with bounded body has an admissible
discrete full lattice. -/
theorem isFiniteType_of_isBounded (h : Bornology.IsBounded (K : Set E)) : K.IsFiniteType := by
  obtain ⟨R, hR⟩ := h.subset_closedBall 0
  obtain ⟨L, hd, hz, hL⟩ := ZLattice.exists_forall_ne_zero_lt_norm (E := E) R
  refine ⟨L, hd, hz, fun x hx hx0 ↦ le_of_lt (not_le.1 fun hle ↦ ?_)⟩
  have := hR ((mem_iff K).2 hle)
  rw [mem_closedBall_zero_iff] at this
  exact (hL x hx hx0).not_ge this

/-- A star body with definite gauge is of finite type. -/
theorem isFiniteType_of_gauge_pos (h : ∀ x, x ≠ 0 → 0 < K.gauge x) : K.IsFiniteType :=
  isFiniteType_of_isBounded ((isBounded_iff K).2 h)

/-! ### Comparison with convex bodies -/

/-- A star body with convex bounded body is a convex body. -/
noncomputable def toConvexBody (K : StarBody E) (hc : Convex ℝ (K : Set E))
    (hb : Bornology.IsBounded (K : Set E)) : ConvexBody E where
  carrier := K
  convex' := hc
  isCompact' := Metric.isCompact_of_isClosed_isBounded K.isClosed_coe hb
  nonempty' := ⟨0, K.zero_mem⟩

/-- The convex body of a star body has the same underlying set. -/
@[simp]
theorem coe_toConvexBody (K : StarBody E) (hc : Convex ℝ (K : Set E))
    (hb : Bornology.IsBounded (K : Set E)) : (K.toConvexBody hc hb : Set E) = K := by
  rw [toConvexBody]
  rfl

/-- A point lies in the convex body of a star body exactly when it lies in the star body. -/
@[simp]
theorem mem_toConvexBody (K : StarBody E) (hc : Convex ℝ (K : Set E))
    (hb : Bornology.IsBounded (K : Set E)) {x : E} : x ∈ K.toConvexBody hc hb ↔ x ∈ K := by
  rw [← SetLike.mem_coe, coe_toConvexBody, SetLike.mem_coe]

end StarBody

end TauCeti

namespace ConvexBody

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The star body of a convex body with `0` in its interior: its gauge is the Minkowski
functional of the convex body. -/
noncomputable def toStarBody (K : ConvexBody E) (h : (0 : E) ∈ interior (K : Set E)) :
    StarBody E where
  gauge := gauge (K : Set E)
  continuous_gauge := continuous_gauge K.convex (mem_interior_iff_mem_nhds.1 h)
  gauge_nonneg := gauge_nonneg
  gauge_smul_of_nonneg ha x := by rw [gauge_smul_of_nonneg ha, smul_eq_mul]

variable (K : ConvexBody E) (h : (0 : E) ∈ interior (K : Set E))

/-- The gauge of the star body of a convex body is its Minkowski functional. -/
@[simp]
theorem toStarBody_gauge : (K.toStarBody h).gauge = gauge (K : Set E) := by
  rw [toStarBody]

/-- The body of the star body of a convex body is the convex body itself. -/
@[simp]
theorem coe_toStarBody : ((K.toStarBody h : StarBody E) : Set E) = K := by
  ext x
  rw [StarBody.coe_def, mem_ofPred_eq, toStarBody_gauge,
    gauge_le_one_iff_mem_closure K.convex (mem_interior_iff_mem_nhds.1 h),
    K.isCompact.isClosed.closure_eq]

/-- A point lies in the star body of a convex body exactly when it lies in the convex body. -/
@[simp high]
theorem mem_toStarBody {x : E} : x ∈ K.toStarBody h ↔ x ∈ K := by
  rw [← SetLike.mem_coe, coe_toStarBody, SetLike.mem_coe]

/-- The star body of a convex body, viewed again as a convex body, is the original convex body. -/
@[simp]
theorem toConvexBody_toStarBody [FiniteDimensional ℝ E]
    (hc : Convex ℝ ((K.toStarBody h : StarBody E) : Set E))
    (hb : Bornology.IsBounded ((K.toStarBody h : StarBody E) : Set E)) :
    (K.toStarBody h).toConvexBody hc hb = K :=
  SetLike.coe_injective (by simp)

/-- The star body of a convex body with `0` in its interior is of finite type. -/
theorem isFiniteType_toStarBody : (K.toStarBody h).IsFiniteType := by
  have := ConvexBody.finiteDimensional_of_zero_mem_interior h
  exact StarBody.isFiniteType_of_isBounded (by rw [coe_toStarBody]; exact K.isCompact.isBounded)

end ConvexBody

namespace TauCeti.StarBody

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The convex body of a star body, viewed again as a star body, is the original star body. -/
@[simp]
theorem toStarBody_toConvexBody (K : StarBody E) (hc : Convex ℝ (K : Set E))
    (hb : Bornology.IsBounded (K : Set E))
    (h : (0 : E) ∈ interior ((K.toConvexBody hc hb) : Set E)) :
    (K.toConvexBody hc hb).toStarBody h = K :=
  SetLike.coe_injective (by simp)

end TauCeti.StarBody
