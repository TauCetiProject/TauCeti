/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.CircleTimesSphere.Torus.Basic
public import TauCeti.LowDimTopology.Heegaard.Trefoil
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Topology.Circle.AddCircle

/-!
# The genus-one diagram of the trefoil drawn on the torus

On the torus `T² = ℝ² / ℤ²` let `α` be the straight circle `y = 0` of direction `(1, 0)`, and let
`β` be the image of the curve `t ↦ (t, t - sin (2π t) / 4)` (`TauCeti.trefoilBetaMap`), both
oriented by increasing `t`. The second coordinate of `β` increases by one along a turn, so `β` is a
graph over `α` of degree one, an embedded circle of class `(1, 1)`. This is the genus-one doubly
pointed diagram of the trefoil recorded combinatorially by
`TauCeti.HeegaardRegionSystem.trefoil`, and this file draws it.

* **Three arcs.** Write `h(t) = t - sin (2π t) / 4` for the lifted height of `β`
  (`t + TauCeti.circleTimesSphereHeight (-1 / 4) t`, the height function of the `S¹ × S²` diagram
  with `ε = -1/4`). Cutting the torus along `α` leaves an annulus, which `β` meets in three arcs
  (`TauCeti.add_circleTimesSphereHeight_neg_quarter_mem_Ioo_of_mem_Ioo_zero_quarter`,
  `TauCeti.add_circleTimesSphereHeight_neg_quarter_mem_Ioo_of_mem_Ioo_quarter_threeQuarters`,
  `TauCeti.add_circleTimesSphereHeight_neg_quarter_mem_Ioo_of_mem_Ioo_threeQuarters_one`): over
  `0 < t < 1/4` the height lies in `(-1/4, 0)`, a rainbow just below `α` from `(0, 0)` to
  `(1/4, 0)`; over `1/4 < t < 3/4` it runs across the annulus from `0` to `1`, the vertical arc
  from `(1/4, 0)` to `(3/4, 0)`; over `3/4 < t < 1` it lies in `(1, 5/4)`, a rainbow just above
  `α` from `(3/4, 0)` to `(0, 0)`. This is the shape of the diagram described in
  `TauCeti.LowDimTopology.Heegaard.Trefoil`, with the rainbows bounding the bigons `B_z` below `α`
  and `B_w` above it.
* **Three generators.** The circles meet in exactly the three points `x₀ = (1/4, 0)`,
  `x₁ = (3/4, 0)` and `x₂ = (0, 0)` (`TauCeti.trefoilTorusPoint`,
  `TauCeti.range_trefoilBetaMap_inter_straightCircle`,
  `TauCeti.ncard_range_trefoilBetaMap_inter_straightCircle`). The heights are `0`, `1` and `0`
  there and the slopes of `h` are `1`, `1` and `1 - π / 2 < 0`
  (`TauCeti.hasDerivAt_add_circleTimesSphereHeight_neg_quarter_trefoilCrossing`), so `β` crosses
  `α` transversally, upwards at `x₀` and `x₁` and downwards at `x₂`: the algebraic intersection
  number is one.
* **First homology.** The circles `α` and `β` have classes `(1, 0)` and `(1, 1)` in
  `H₁(T²; ℤ) = ℤ²` (`TauCeti.torusFirstHomologyEquiv_trefoilBetaLoop`), which span it
  (`TauCeti.span_classes_trefoil`). So `H₁(T²) / ⟨[α], [β]⟩ = 0`, as for any genus-one diagram
  whose curves meet algebraically once. The identification of this quotient with the first
  homology of the represented manifold `S³` is not formalized here.

The comparison with the incidence data `TauCeti.HeegaardRegionSystem.trefoil b` reads its generators
and successor maps off the drawing. The generator at the intersection point `a` is the point `x_a`
(`TauCeti.trefoilTorusGeneratorEquiv`, `TauCeti.coe_trefoilTorusGeneratorEquiv`). Moving from `x_a`
along `α` or along `β` by the length `ℓ_a` of the arc starting there (`1/2`, `1/4` and `1/4`,
`TauCeti.trefoilArcLength`) reaches the successor `alphaNext a = betaNext a = a + 1`
(`TauCeti.trefoilTorusPoint_add_alphaNext`, `TauCeti.trefoilBetaMap_betaNext`), and the arcs in
between contain no other intersection point (`TauCeti.trefoilTorusPoint_add_notMem`,
`TauCeti.trefoilBetaMap_add_notMem`). The comparison of the complementary regions with the region
labels, and with it the placement of the basepoints `w ∈ B_w` and `z ∈ B_z`, is in
`TauCeti.LowDimTopology.Heegaard.Trefoil.Torus.Region` (`TauCeti.trefoilTorusRegionEquiv`, the
lemmas `TauCeti.HeegaardRegionSystem.eventually_mem_trefoilTorusRegion_alphaLeft` and its
companions, and `TauCeti.trefoilTorusRegionEquiv_symm_mk` for basepoints). The identification of
the knot is not treated here.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and knot invariants*, Adv. Math. **186** (2004),
  [arXiv:math/0209056](https://arxiv.org/abs/math/0209056), for doubly pointed diagrams and the
  trefoil.
* H. Goda, H. Matsuda and T. Morifuji, *Knot Floer homology of (1,1)-knots*, Geom. Dedicata
  **112** (2005), 197–214, for genus-one doubly pointed diagrams built from one vertical arc and
  rainbows.
-/

public section

noncomputable section

open Real Set

namespace TauCeti

/-! ### The lifted height of the attaching circle `β`

The attaching circle `β` is the curve `θ ↦ (θ, θ + circleTimesSphereHeight (-1 / 4) θ)`
(`TauCeti.trefoilBetaMap`), with the height `-sin (2π θ) / 4` of the `S¹ × S²` diagram for
`ε = -1/4`. -/

/-- **The rainbow below `α`.** For `0 < t < 1/4` the lifted height of `β` lies in `(-1/4, 0)`. -/
theorem add_circleTimesSphereHeight_neg_quarter_mem_Ioo_of_mem_Ioo_zero_quarter {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) (1 / 4)) :
    t + circleTimesSphereHeight (-1 / 4) t ∈ Ioo (-1 / 4 : ℝ) 0 := by
  rw [circleTimesSphereHeight_coe]
  -- Jordan's inequality `2 x / π < sin x` on `(0, π / 2)` gives `4 t < sin (2π t)`.
  have h := mul_lt_sin (x := 2 * π * t) (by nlinarith [pi_pos, ht.1])
    (by nlinarith [pi_pos, ht.2])
  have h4 : 2 / π * (2 * π * t) = 4 * t := by field_simp; ring
  have h₁ := sin_le_one (2 * π * t)
  constructor <;> linarith [ht.1]

/-- For `1/4 < t ≤ 1/2` the lifted height of `β` lies in `(0, 3/4]`. -/
private theorem add_circleTimesSphereHeight_neg_quarter_mem_Ioc_of_mem_Ioc {t : ℝ}
    (ht : t ∈ Ioc (1 / 4 : ℝ) (1 / 2)) :
    t + circleTimesSphereHeight (-1 / 4) t ∈ Ioc (0 : ℝ) (3 / 4) := by
  rw [circleTimesSphereHeight_coe]
  have h₁ := sin_le_one (2 * π * t)
  have h₂ := neg_one_le_sin (2 * π * t)
  constructor <;> linarith [ht.1, ht.2]

/-- **The vertical arc.** For `1/4 < t < 3/4` the lifted height of `β` lies in `(0, 1)`: this arc
of `β` crosses the annulus obtained by cutting the torus along `α`. -/
theorem add_circleTimesSphereHeight_neg_quarter_mem_Ioo_of_mem_Ioo_quarter_threeQuarters {t : ℝ}
    (ht : t ∈ Ioo (1 / 4 : ℝ) (3 / 4)) :
    t + circleTimesSphereHeight (-1 / 4) t ∈ Ioo (0 : ℝ) 1 := by
  rcases le_or_gt t (1 / 2) with h | h
  · have h' := add_circleTimesSphereHeight_neg_quarter_mem_Ioc_of_mem_Ioc ⟨ht.1, h⟩
    exact ⟨h'.1, by linarith [h'.2]⟩
  · have h' := add_circleTimesSphereHeight_neg_quarter_mem_Ioc_of_mem_Ioc (t := 1 - t)
      ⟨by linarith [ht.2], by linarith⟩
    rw [circleTimesSphereHeight_coe_one_sub] at h'
    exact ⟨by linarith [h'.2], by linarith [h'.1]⟩

/-- **The rainbow above `α`.** For `3/4 < t < 1` the lifted height of `β` lies in `(1, 5/4)`. -/
theorem add_circleTimesSphereHeight_neg_quarter_mem_Ioo_of_mem_Ioo_threeQuarters_one {t : ℝ}
    (ht : t ∈ Ioo (3 / 4 : ℝ) 1) :
    t + circleTimesSphereHeight (-1 / 4) t ∈ Ioo (1 : ℝ) (5 / 4) := by
  have h' := add_circleTimesSphereHeight_neg_quarter_mem_Ioo_of_mem_Ioo_zero_quarter (t := 1 - t)
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [circleTimesSphereHeight_coe_one_sub] at h'
  exact ⟨by linarith [h'.2], by linarith [h'.1]⟩

/-- The lifted height of `β` increases by one over a period: `h (t + 1) = h t + 1`. -/
theorem add_one_add_circleTimesSphereHeight_neg_quarter (t : ℝ) :
    t + 1 + circleTimesSphereHeight (-1 / 4) ((t + 1 : ℝ) : UnitAddCircle) =
      t + circleTimesSphereHeight (-1 / 4) t + 1 := by
  rw [AddCircle.coe_add_period]
  ring

/-- The lifted height of `β` decreases by one over a period backwards: `h (t - 1) = h t - 1`. -/
theorem sub_one_add_circleTimesSphereHeight_neg_quarter (t : ℝ) :
    t - 1 + circleTimesSphereHeight (-1 / 4) ((t - 1 : ℝ) : UnitAddCircle) =
      t + circleTimesSphereHeight (-1 / 4) t - 1 := by
  have h := add_one_add_circleTimesSphereHeight_neg_quarter (t - 1)
  rw [sub_add_cancel] at h
  linarith

/-- **The vertical arc, translated by `(-1, -1)`.** For `-3/4 < t < -1/4` the lifted height of `β`
lies in `(-1, 0)`. -/
theorem add_circleTimesSphereHeight_neg_quarter_mem_Ioo_of_mem_Ioo_neg_threeQuarters_neg_quarter
    {t : ℝ} (ht : t ∈ Ioo (-3 / 4 : ℝ) (-1 / 4)) :
    t + circleTimesSphereHeight (-1 / 4) t ∈ Ioo (-1 : ℝ) 0 := by
  have h := add_circleTimesSphereHeight_neg_quarter_mem_Ioo_of_mem_Ioo_quarter_threeQuarters
    (t := t + 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [add_one_add_circleTimesSphereHeight_neg_quarter] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- **The rainbow above `α`, translated by `(-1, -1)`.** For `-1/4 < t < 0` the lifted height of
`β` lies in `(0, 1/4)`. -/
theorem add_circleTimesSphereHeight_neg_quarter_mem_Ioo_of_mem_Ioo_neg_quarter_zero {t : ℝ}
    (ht : t ∈ Ioo (-1 / 4 : ℝ) 0) :
    t + circleTimesSphereHeight (-1 / 4) t ∈ Ioo (0 : ℝ) (1 / 4) := by
  have h := add_circleTimesSphereHeight_neg_quarter_mem_Ioo_of_mem_Ioo_threeQuarters_one
    (t := t + 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [add_one_add_circleTimesSphereHeight_neg_quarter] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-! ### The three intersection points -/

/-- The parameters `1/4`, `3/4` and `0` of the intersection points `x₀`, `x₁` and `x₂` of the
attaching circles of the genus-one diagram of the trefoil, in this order along both circles. -/
def trefoilCrossing : Fin 3 → ℝ :=
  ![1 / 4, 3 / 4, 0]

@[simp]
theorem trefoilCrossing_zero : trefoilCrossing 0 = 1 / 4 :=
  (rfl)

@[simp]
theorem trefoilCrossing_one : trefoilCrossing 1 = 3 / 4 :=
  (rfl)

@[simp]
theorem trefoilCrossing_two : trefoilCrossing 2 = 0 :=
  (rfl)

theorem trefoilCrossing_mem_Ico (a : Fin 3) : trefoilCrossing a ∈ Ico (0 : ℝ) 1 := by
  fin_cases a <;> norm_num

/-- The lifted height of `β` at the intersection points `x₀`, `x₁`, `x₂` is `0`, `1`, `0`. -/
theorem add_circleTimesSphereHeight_neg_quarter_trefoilCrossing (a : Fin 3) :
    trefoilCrossing a + circleTimesSphereHeight (-1 / 4) (trefoilCrossing a) = ![0, 1, 0] a := by
  match a with
  | 0 =>
    -- Rewrite the angle `2π · 1/4` as `π / 2`, the form `sin_pi_div_two` evaluates.
    rw [trefoilCrossing_zero, circleTimesSphereHeight_coe, show 2 * π * (1 / 4) = π / 2 by ring,
      sin_pi_div_two]
    norm_num
  | 1 =>
    -- Rewrite the angle `2π · 3/4` as `π / 2 + π`, so that `sin_add_pi` reduces it to `π / 2`.
    rw [trefoilCrossing_one, circleTimesSphereHeight_coe, show 2 * π * (3 / 4) = π / 2 + π by ring,
      sin_add_pi, sin_pi_div_two]
    norm_num
  | 2 => simp

/-- For `-3/4 < t < 3/4` the lifted height of `β` lies in `(-1, 1)`: over this interval `β` runs
from the intersection point `x₀` translated by `(-1, -1)` to `x₁` translated by `(0, 1)` without
meeting the lines
`y = -1` and `y = 1`. -/
theorem add_circleTimesSphereHeight_neg_quarter_mem_Ioo_of_mem_Ioo_neg_threeQuarters_threeQuarters
    {t : ℝ} (ht : t ∈ Ioo (-3 / 4 : ℝ) (3 / 4)) :
    t + circleTimesSphereHeight (-1 / 4) t ∈ Ioo (-1 : ℝ) 1 := by
  -- Walk through the arcs of `β` over `(-3/4, -1/4)`, `(-1/4, 0)`, `(0, 1/4)` and `(1/4, 3/4)`
  -- and the parameters between them, where the height is `0`.
  rcases lt_trichotomy t (-1 / 4) with h₁ | h₁ | h₁
  · have h :=
      add_circleTimesSphereHeight_neg_quarter_mem_Ioo_of_mem_Ioo_neg_threeQuarters_neg_quarter
        ⟨ht.1, h₁⟩
    exact ⟨h.1, by linarith [h.2]⟩
  · have h := sub_one_add_circleTimesSphereHeight_neg_quarter (trefoilCrossing 1)
    rw [add_circleTimesSphereHeight_neg_quarter_trefoilCrossing, trefoilCrossing_one,
      show (3 / 4 - 1 : ℝ) = t by linarith] at h
    rw [h]
    norm_num
  rcases lt_trichotomy t 0 with h₂ | rfl | h₂
  · have h := add_circleTimesSphereHeight_neg_quarter_mem_Ioo_of_mem_Ioo_neg_quarter_zero ⟨h₁, h₂⟩
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · norm_num
  rcases lt_trichotomy t (1 / 4) with h₃ | rfl | h₃
  · have h := add_circleTimesSphereHeight_neg_quarter_mem_Ioo_of_mem_Ioo_zero_quarter ⟨h₂, h₃⟩
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · rw [← trefoilCrossing_zero, add_circleTimesSphereHeight_neg_quarter_trefoilCrossing]
    norm_num
  · have h :=
      add_circleTimesSphereHeight_neg_quarter_mem_Ioo_of_mem_Ioo_quarter_threeQuarters ⟨h₃, ht.2⟩
    exact ⟨by linarith [h.1], h.2⟩

/-- A parameter `s ∈ [0, 1)` represents the same point of the circle as the parameter of `x_a`
exactly when it equals it. -/
private theorem coe_eq_coe_trefoilCrossing_iff {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (a : Fin 3) :
    (s : UnitAddCircle) = (trefoilCrossing a : UnitAddCircle) ↔ s = trefoilCrossing a :=
  AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0) (by rw [zero_add]; exact hs)
    (by rw [zero_add]; exact trefoilCrossing_mem_Ico a)

/-- **The intersection parameters.** For `0 ≤ t < 1`, the lifted height `t - sin (2π t) / 4` of
`β` is an integer exactly when `t` is one of the parameters `1/4`, `3/4`, `0` of the intersection
points. -/
theorem exists_add_circleTimesSphereHeight_neg_quarter_eq_int_iff {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) :
    (∃ n : ℤ, t + circleTimesSphereHeight (-1 / 4) t = n) ↔ ∃ a, t = trefoilCrossing a := by
  refine ⟨fun ⟨n, hn⟩ ↦ ?_, ?_⟩
  · -- Away from the three parameters the lifted height lies strictly between two consecutive
    -- integers, by the descriptions of the three arcs of `β`.
    have key (k : ℤ) (h₁ : (k : ℝ) < n) (h₂ : (n : ℝ) < k + 1) : False := by
      have := Int.cast_lt.1 h₁
      have : n < k + 1 := by exact_mod_cast h₂
      omega
    rcases ht.1.eq_or_lt with h0 | h0
    · exact ⟨2, h0.symm⟩
    rcases lt_trichotomy t (1 / 4) with h₁ | h₁ | h₁
    · have h := add_circleTimesSphereHeight_neg_quarter_mem_Ioo_of_mem_Ioo_zero_quarter ⟨h0, h₁⟩
      rw [hn] at h
      exact (key (-1) (by push_cast; linarith [h.1]) (by push_cast; linarith [h.2])).elim
    · exact ⟨0, h₁⟩
    rcases lt_trichotomy t (3 / 4) with h₂ | h₂ | h₂
    · have h :=
        add_circleTimesSphereHeight_neg_quarter_mem_Ioo_of_mem_Ioo_quarter_threeQuarters ⟨h₁, h₂⟩
      rw [hn] at h
      exact (key 0 (by push_cast; linarith [h.1]) (by push_cast; linarith [h.2])).elim
    · exact ⟨1, h₂⟩
    · have h :=
        add_circleTimesSphereHeight_neg_quarter_mem_Ioo_of_mem_Ioo_threeQuarters_one ⟨h₂, ht.2⟩
      rw [hn] at h
      exact (key 1 (by push_cast; linarith [h.1]) (by push_cast; linarith [h.2])).elim
  · rintro ⟨a, rfl⟩
    rw [add_circleTimesSphereHeight_neg_quarter_trefoilCrossing]
    fin_cases a
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩

/-- **Transversality.** The lifted height `t - sin (2π t) / 4` of `β` has slope `1`, `1` and
`1 - π / 2 < 0` at the intersection points `x₀`, `x₁` and `x₂`, so `β` crosses the horizontal
circle `α` transversally there, upwards at `x₀` and `x₁` and downwards at `x₂`. -/
theorem hasDerivAt_add_circleTimesSphereHeight_neg_quarter_trefoilCrossing (a : Fin 3) :
    HasDerivAt (fun t : ℝ ↦ t + circleTimesSphereHeight (-1 / 4) t) (![1, 1, 1 - π / 2] a)
      (trefoilCrossing a) := by
  have hf : (fun t : ℝ ↦ t + circleTimesSphereHeight (-1 / 4) t) =
      fun t ↦ t + -1 / 4 * sin (2 * π * t) :=
    funext fun t ↦ by rw [circleTimesSphereHeight_coe]
  have h := (hasDerivAt_id' (trefoilCrossing a)).add
    (((hasDerivAt_id' (trefoilCrossing a)).const_mul (2 * π)).sin.const_mul (-1 / 4))
  rw [hf]
  convert h using 1
  match a with
  | 0 =>
    -- Rewrite the angle `2π · 1/4` as `π / 2`, the form `cos_pi_div_two` evaluates.
    rw [trefoilCrossing_zero, show 2 * π * (1 / 4) = π / 2 by ring, cos_pi_div_two]
    simp
  | 1 =>
    -- Rewrite the angle `2π · 3/4` as `π / 2 + π`, so that `cos_add_pi` reduces it to `π / 2`.
    rw [trefoilCrossing_one, show 2 * π * (3 / 4) = π / 2 + π by ring, cos_add_pi,
      cos_pi_div_two]
    simp
  | 2 =>
    rw [trefoilCrossing_two, mul_zero, cos_zero]
    simp only [Matrix.cons_val]
    ring

/-! ### The attaching circle `β` -/

/-- The attaching circle `β` of the genus-one diagram of the trefoil: the curve
`θ ↦ (θ, θ - sin (2π θ) / 4)` in the torus `T² = ℝ² / ℤ²`, a graph over the first coordinate of
degree one. -/
def trefoilBetaMap (θ : UnitAddCircle) : UnitAddTorus (Fin 2) :=
  ![θ, θ + (circleTimesSphereHeight (-1 / 4) θ : UnitAddCircle)]

@[simp]
theorem trefoilBetaMap_apply_zero (θ : UnitAddCircle) : trefoilBetaMap θ 0 = θ :=
  (rfl)

@[simp]
theorem trefoilBetaMap_apply_one (θ : UnitAddCircle) :
    trefoilBetaMap θ 1 = θ + (circleTimesSphereHeight (-1 / 4) θ : UnitAddCircle) :=
  (rfl)

/-- **The equation of `β`.** A point `x` of the torus lies on `β` exactly when its second coordinate
is its first coordinate `θ = x 0` moved up by the height `-sin (2π θ) / 4`, that is, the point of
`β` over `θ`. -/
theorem mem_range_trefoilBetaMap_iff {x : UnitAddTorus (Fin 2)} :
    x ∈ range trefoilBetaMap ↔
      x 1 = x 0 + (circleTimesSphereHeight (-1 / 4) (x 0) : UnitAddCircle) := by
  refine ⟨?_, fun h ↦ ⟨x 0, ?_⟩⟩
  · rintro ⟨θ, rfl⟩
    rw [trefoilBetaMap_apply_zero, trefoilBetaMap_apply_one]
  · ext i
    fin_cases i
    · exact trefoilBetaMap_apply_zero _
    · exact (trefoilBetaMap_apply_one _).trans h.symm

/-- The map `β` is injective: its first coordinate is the identity of the circle. -/
theorem trefoilBetaMap_injective : Function.Injective trefoilBetaMap :=
  fun θ θ' h ↦ by simpa using congrFun h 0

theorem continuous_trefoilBetaMap : Continuous trefoilBetaMap := by
  have : Continuous fun θ : UnitAddCircle ↦ (circleTimesSphereHeight (-1 / 4) θ : UnitAddCircle) :=
    AddCircle.continuous_mk' 1 |>.comp (circleTimesSphereHeight (-1 / 4)).continuous
  unfold trefoilBetaMap
  fun_prop

/-- **`β` is an embedded circle.** -/
theorem isClosedEmbedding_trefoilBetaMap : Topology.IsClosedEmbedding trefoilBetaMap :=
  continuous_trefoilBetaMap.isClosedEmbedding trefoilBetaMap_injective

/-- The point of `β` over the class of `t` lies on `α = {y = 0}` exactly when the lifted height
`t - sin (2π t) / 4` is an integer. -/
theorem trefoilBetaMap_coe_mem_straightCircle_iff {t : ℝ} :
    trefoilBetaMap t ∈ straightCircle UnitAddCircle ![1, 0] ↔
      ∃ n : ℤ, t + circleTimesSphereHeight (-1 / 4) t = n := by
  rw [mem_straightCircle_one_zero_iff, trefoilBetaMap_apply_one, ← AddCircle.coe_add,
    UnitAddCircle.coe_eq_zero_iff]

/-- **The intersection points on `β`.** A point of `β` lies on `α` exactly when it lies over one of
the parameters `1/4`, `3/4`, `0`. -/
theorem trefoilBetaMap_mem_straightCircle_iff {θ : UnitAddCircle} :
    trefoilBetaMap θ ∈ straightCircle UnitAddCircle ![1, 0] ↔
      ∃ a, θ = (trefoilCrossing a : UnitAddCircle) := by
  induction θ using QuotientAddGroup.induction_on with | H t => ?_
  -- Replace `t` by its representative `Int.fract t` in `[0, 1)`.
  have hfract := (AddCircle.coe_fract t).symm
  have hmem : Int.fract t ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
  simp only [hfract, trefoilBetaMap_coe_mem_straightCircle_iff,
    exists_add_circleTimesSphereHeight_neg_quarter_eq_int_iff hmem,
    coe_eq_coe_trefoilCrossing_iff hmem]

/-- The intersection points `x₀ = (1/4, 0)`, `x₁ = (3/4, 0)` and `x₂ = (0, 0)` of the attaching
circles of the genus-one diagram of the trefoil. -/
def trefoilTorusPoint (a : Fin 3) : UnitAddTorus (Fin 2) :=
  ![(trefoilCrossing a : UnitAddCircle), 0]

@[simp]
theorem trefoilTorusPoint_apply_zero (a : Fin 3) :
    trefoilTorusPoint a 0 = (trefoilCrossing a : UnitAddCircle) :=
  (rfl)

@[simp]
theorem trefoilTorusPoint_apply_one (a : Fin 3) : trefoilTorusPoint a 1 = 0 :=
  (rfl)

theorem trefoilTorusPoint_injective : Function.Injective trefoilTorusPoint := by
  intro a b h
  have h₀ := (coe_eq_coe_trefoilCrossing_iff (trefoilCrossing_mem_Ico a) b).1
    (by simpa using congrFun h 0)
  fin_cases a <;> fin_cases b <;> first | rfl | norm_num at h₀

/-- The point `x_a` is the point of `β` over the parameter of `x_a`. -/
theorem trefoilBetaMap_trefoilCrossing (a : Fin 3) :
    trefoilBetaMap (trefoilCrossing a) = trefoilTorusPoint a := by
  ext i
  match i with
  | 0 => rfl
  | 1 =>
    rw [trefoilBetaMap_apply_one, trefoilTorusPoint_apply_one, ← AddCircle.coe_add,
      UnitAddCircle.coe_eq_zero_iff]
    exact (exists_add_circleTimesSphereHeight_neg_quarter_eq_int_iff
      (trefoilCrossing_mem_Ico a)).2 ⟨a, rfl⟩

/-- **The generators of the diagram of the trefoil.** The attaching circle `β` meets the straight
circle `α = {y = 0}` exactly in the three points `(1/4, 0)`, `(3/4, 0)` and `(0, 0)`. -/
theorem range_trefoilBetaMap_inter_straightCircle :
    range trefoilBetaMap ∩ straightCircle UnitAddCircle ![1, 0] = range trefoilTorusPoint := by
  ext x
  constructor
  · rintro ⟨⟨θ, rfl⟩, hx⟩
    obtain ⟨a, rfl⟩ := trefoilBetaMap_mem_straightCircle_iff.1 hx
    exact ⟨a, (trefoilBetaMap_trefoilCrossing a).symm⟩
  · rintro ⟨a, rfl⟩
    rw [← trefoilBetaMap_trefoilCrossing]
    exact ⟨mem_range_self _, trefoilBetaMap_mem_straightCircle_iff.2 ⟨a, rfl⟩⟩

/-- The attaching circles of the diagram of the trefoil meet in three points. -/
theorem ncard_range_trefoilBetaMap_inter_straightCircle :
    (range trefoilBetaMap ∩ straightCircle UnitAddCircle ![1, 0]).ncard = 3 := by
  rw [range_trefoilBetaMap_inter_straightCircle,
    ncard_range_of_injective trefoilTorusPoint_injective, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-! ### First homology -/

/-- The attaching circle `β` as a loop at `0` in the torus: at the time `t ∈ [0, 1]` it is the
point `(t, t - sin (2π t) / 4)`. -/
def trefoilBetaLoop : Path (0 : UnitAddTorus (Fin 2)) 0 where
  toFun t := trefoilBetaMap ((t : ℝ) : UnitAddCircle)
  continuous_toFun := continuous_trefoilBetaMap.comp (by fun_prop)
  source' := by
    ext i
    fin_cases i <;> simp
  target' := by
    ext i
    fin_cases i <;> simp [AddCircle.coe_period]

@[simp]
theorem trefoilBetaLoop_apply (t : unitInterval) :
    trefoilBetaLoop t = trefoilBetaMap ((t : ℝ) : UnitAddCircle) :=
  (rfl)

/-- The lift of the loop `TauCeti.trefoilBetaLoop` to `ℝ²`: the path `t ↦ (t, t - sin (2π t) / 4)`
from `0` to `(1, 1)`. -/
private def trefoilBetaLift : Path (0 : Fin 2 → ℝ) fun i ↦ ((![1, 1] : Fin 2 → ℤ) i : ℝ) * 1 where
  toFun t := ![(t : ℝ), (t : ℝ) + circleTimesSphereHeight (-1 / 4) ((t : ℝ) : UnitAddCircle)]
  continuous_toFun := by
    have : Continuous fun t : unitInterval ↦
        circleTimesSphereHeight (-1 / 4) ((t : ℝ) : UnitAddCircle) :=
      (circleTimesSphereHeight (-1 / 4)).continuous.comp (by fun_prop)
    fun_prop
  source' := by
    ext i
    fin_cases i <;> simp
  target' := by
    ext i
    fin_cases i <;> simp

/-- **The class of `β`.** The attaching circle `β` has class `(1, 1)` in `H₁(T²; ℤ) = ℤ²`. -/
theorem torusFirstHomologyEquiv_trefoilBetaLoop :
    torusFirstHomologyEquiv (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ one_ne_zero)
        (HurewiczOne.H₁AddEquivHomology ℤ _ (HurewiczOne.loopClass ℤ
          (X := TopCat.of (UnitAddTorus (Fin 2))) trefoilBetaLoop)) = ![1, 1] := by
  rw [loopClass_eq_loopClass_torusLoop_of_lift (p := fun _ ↦ 1) ℤ trefoilBetaLift,
    torusFirstHomologyEquiv_loopClass]
  intro s
  ext i
  fin_cases i <;> simp [trefoilBetaLift, trefoilBetaMap]

/-- **The classes of `α` and `β` span `H₁(T²; ℤ)`.** The classes `(1, 0)` of `α` and `(1, 1)` of
`β` span `H₁(T²; ℤ) = ℤ²`, so `H₁(T²) / ⟨[α], [β]⟩ = 0`. The comparison of this quotient with the
first homology of the represented manifold is not formalized here. -/
theorem span_classes_trefoil :
    Submodule.span ℤ
        {torusFirstHomologyEquiv (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ one_ne_zero)
          (HurewiczOne.H₁AddEquivHomology ℤ _ (HurewiczOne.loopClass ℤ
            (X := TopCat.of (UnitAddTorus (Fin 2))) (torusLoop (fun _ ↦ (1 : ℝ)) ![1, 0]))),
        torusFirstHomologyEquiv (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ one_ne_zero)
          (HurewiczOne.H₁AddEquivHomology ℤ _ (HurewiczOne.loopClass ℤ
            (X := TopCat.of (UnitAddTorus (Fin 2))) trefoilBetaLoop))} = ⊤ := by
  rw [torusFirstHomologyEquiv_loopClass, torusFirstHomologyEquiv_trefoilBetaLoop, eq_top_iff]
  intro v _
  rw [Submodule.mem_span_pair]
  exact ⟨v 0 - v 1, v 1, by ext i; fin_cases i <;> simp⟩

/-! ### Comparison with the incidence data -/

/-- **The generators of the incidence data are the intersection points.** The generator of
`TauCeti.HeegaardRegionSystem.trefoil b` at the intersection point `a` corresponds to the point
`x_a` of the drawn diagram. -/
def trefoilTorusGeneratorEquiv {B : Type*} (b : B → Fin 3) :
    (HeegaardRegionSystem.trefoil b).Generator ≃
      ↥(range trefoilBetaMap ∩ straightCircle UnitAddCircle ![1, 0]) :=
  (HeegaardRegionSystem.trefoilGeneratorEquiv b).symm.trans
    ((Equiv.ofInjective _ trefoilTorusPoint_injective).trans
      (Set.equivOfEq range_trefoilBetaMap_inter_straightCircle.symm))

/-- The equivalence `TauCeti.trefoilTorusGeneratorEquiv` sends the generator at the intersection
point `a` to the point `x_a`. -/
theorem coe_trefoilTorusGeneratorEquiv {B : Type*} (b : B → Fin 3) (a : Fin 3) :
    (trefoilTorusGeneratorEquiv b (HeegaardRegionSystem.trefoilGenerator b a) :
      UnitAddTorus (Fin 2)) = trefoilTorusPoint a := by
  simp only [trefoilTorusGeneratorEquiv, Equiv.trans_apply,
    ← HeegaardRegionSystem.trefoilGeneratorEquiv_apply, Equiv.symm_apply_apply,
    Set.equivOfEq_apply, Equiv.ofInjective_apply]

/-- The lengths `1/2`, `1/4` and `1/4` of the arcs of `α`, and of `β`, from `x₀` to `x₁`, from `x₁`
to `x₂` and from `x₂` to `x₀`, measured in the first coordinate. -/
def trefoilArcLength : Fin 3 → ℝ :=
  ![1 / 2, 1 / 4, 1 / 4]

@[simp]
theorem trefoilArcLength_zero : trefoilArcLength 0 = 1 / 2 :=
  (rfl)

@[simp]
theorem trefoilArcLength_one : trefoilArcLength 1 = 1 / 4 :=
  (rfl)

@[simp]
theorem trefoilArcLength_two : trefoilArcLength 2 = 1 / 4 :=
  (rfl)

/-- The arc starting at `x_a` ends at `x_{a + 1}`. -/
theorem coe_trefoilCrossing_add_trefoilArcLength (a : Fin 3) :
    ((trefoilCrossing a + trefoilArcLength a : ℝ) : UnitAddCircle) = trefoilCrossing (a + 1) := by
  fin_cases a
  · norm_num
  · norm_num [AddCircle.coe_period]
  · norm_num

/-- **The successor along `α`.** Moving from `x_a` by `ℓ_a` along `α` reaches the successor
`alphaNext a` of `a` in the incidence data. -/
theorem trefoilTorusPoint_add_alphaNext {B : Type*} (b : B → Fin 3) (a : Fin 3) :
    trefoilTorusPoint a + ![(trefoilArcLength a : UnitAddCircle), 0] =
      trefoilTorusPoint ((HeegaardRegionSystem.trefoil b).alphaNext a) := by
  rw [HeegaardRegionSystem.trefoil_alphaNext_apply]
  ext i
  fin_cases i
  · simp [← coe_trefoilCrossing_add_trefoilArcLength]
  · simp

/-- **The successor along `β`.** Moving from `x_a` by `ℓ_a` along `β` reaches the successor
`betaNext a` of `a` in the incidence data. -/
theorem trefoilBetaMap_betaNext {B : Type*} (b : B → Fin 3) (a : Fin 3) :
    trefoilBetaMap ((trefoilCrossing a + trefoilArcLength a : ℝ) : UnitAddCircle) =
      trefoilTorusPoint ((HeegaardRegionSystem.trefoil b).betaNext a) := by
  rw [HeegaardRegionSystem.trefoil_betaNext_apply, coe_trefoilCrossing_add_trefoilArcLength,
    trefoilBetaMap_trefoilCrossing]

/-- The points strictly inside the arc of length `ℓ_a` starting at `x_a` have parameters in `[0, 1)`
different from those of the intersection points. -/
private theorem trefoilCrossing_add_mem_Ico_and_ne {a : Fin 3} {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) (trefoilArcLength a)) :
    trefoilCrossing a + t ∈ Ico (0 : ℝ) 1 ∧ ∀ c, trefoilCrossing a + t ≠ trefoilCrossing c := by
  obtain ⟨h₀, h₁⟩ := ht
  match a with
  | 0 | 1 | 2 =>
    simp only [trefoilCrossing_zero, trefoilCrossing_one, trefoilCrossing_two,
      trefoilArcLength_zero, trefoilArcLength_one, trefoilArcLength_two] at h₁ ⊢
    refine ⟨⟨by linarith, by linarith⟩, fun c h ↦ ?_⟩
    match c with
    | 0 | 1 | 2 =>
      simp only [trefoilCrossing_zero, trefoilCrossing_one, trefoilCrossing_two] at h
      linarith

/-- **No intersection point inside the arcs of `β`.** For `0 < t < ℓ_a`, the point of `β` over the
parameter of `x_a` plus `t`, strictly between `x_a` and its successor, is not on `α`. -/
theorem trefoilBetaMap_add_notMem (a : Fin 3) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (trefoilArcLength a)) :
    trefoilBetaMap ((trefoilCrossing a + t : ℝ) : UnitAddCircle) ∉
      straightCircle UnitAddCircle ![1, 0] := by
  obtain ⟨hmem, hne⟩ := trefoilCrossing_add_mem_Ico_and_ne ht
  rw [trefoilBetaMap_coe_mem_straightCircle_iff,
    exists_add_circleTimesSphereHeight_neg_quarter_eq_int_iff hmem]
  rintro ⟨c, hc⟩
  exact hne c hc

/-- **No intersection point inside the arcs of `α`.** For `0 < t < ℓ_a`, the point `x_a + (t, 0)`
of `α`, strictly between `x_a` and its successor, is not on `β`. -/
theorem trefoilTorusPoint_add_notMem (a : Fin 3) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) (trefoilArcLength a)) :
    trefoilTorusPoint a + ![(t : UnitAddCircle), 0] ∉ range trefoilBetaMap := by
  rintro ⟨θ, hθ⟩
  have h₀ : θ = ((trefoilCrossing a + t : ℝ) : UnitAddCircle) := by
    simpa using congrFun hθ 0
  refine trefoilBetaMap_add_notMem a ht ?_
  rw [← h₀, hθ, mem_straightCircle_one_zero_iff, Pi.add_apply, trefoilTorusPoint_apply_one]
  simp

end TauCeti
