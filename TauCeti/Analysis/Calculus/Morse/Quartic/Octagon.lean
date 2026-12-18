/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.Quartic.UnstableCell
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp

/-!
# The compactified unstable cell of the quartic on the plane is an octagon

The origin is the critical point of index two of the Euclidean quartic
`(y₀² - 1)² / 4 + (y₁² - 1)² / 4` on the plane `Fin 2 → ℝ`. Its compactified unstable cell
`TauCeti.quarticCompactifiedCell (Fin 2)` is the closure, in
`(Fin 2 → ℝ) × (Fin 2 → Fin 2 → EReal)`, of the points `(y, D)` of the open square `(-1, 1)²`
together with the separation matrix `D` of the arrival times of their coordinates. Over a point
of the closed square with at most one coordinate at `±1` it has a single point, and over each of
the four vertices its points are parametrized by the entry `D 0 1 ∈ [-∞, ∞]`, which records the
order and the time separation with which the two coordinates arrived
(`TauCeti.quarticCompactifiedCellFiberHomeomorphEReal`). This file shows that it is homeomorphic
to the **vertex-truncated square**
`TauCeti.truncatedSquare = {a | |a₀| ≤ 1, |a₁| ≤ 1, |a₀| + |a₁| ≤ 3 / 2}`, an octagon
(`TauCeti.quarticCompactifiedCellHomeomorphTruncatedSquare`), with its faces labelled by the
strata of the compactification.

**The map.** Write `s = |y₀| + |y₁|`, so that `2 - s` is the `ℓ¹` distance from `(|y₀|, |y₁|)`
to the vertex `(1, 1)`. The vertex weights `w₀ = (1 - |y₀|) / (2 - s)` and `w₁ = 1 - w₀`
(`TauCeti.quarticCellWeight`) are the shares of the two coordinates in this distance. Away from
the vertex they are functions of `y`; since `D 0 1 = ψ(y₀) - ψ(y₁)` for the arrival time
`ψ(x) = -log (1 - x²) / 2`, they are also `w₀ = 1 / (1 + e^{2 D₀₁} (1 + |y₀|) / (1 + |y₁|))`,
and this formula extends them continuously over the vertex fibres
(`TauCeti.one_sub_abs_eq_quarticCellWeight_mul`). The octagon map
`TauCeti.quarticOctagonMap` pushes each corner region `s > 1` of the square towards its corner
along the vertex weights: in polar terms it keeps the signs of the coordinates and the weights, and
replaces the distance `2 - s` to the vertex by `2 - s + max 0 ((s - 1) / 2) ≥ 1 / 2`
(`TauCeti.abs_quarticOctagonMap`, `TauCeti.sign_quarticOctagonMap`). It is the identity where
`s ≤ 1` (`TauCeti.quarticOctagonMap_of_abs_add_abs_le_one`), and it blows each vertex up to the
segment of the line `|a₀| + |a₁| = 3 / 2` which truncates it.

**The homeomorphism.** The octagon map is continuous (`TauCeti.continuous_quarticOctagonMap`),
injective on the compactified cell (`TauCeti.injOn_quarticOctagonMap`), and maps it onto the
truncated square (`TauCeti.image_quarticOctagonMap_quarticCompactifiedCell`). Since the
compactified cell is compact, it is a homeomorphism onto the truncated square.

**The faces.** The eight edges of the octagon are the closures of the eight strata of dimension one
of the compactification:

* the original side `a₀ = ±1` is where `D 0 1 = ⊤`, the first coordinate having arrived at `±1`
  infinitely earlier than the second, and the side `a₁ = ±1` is where `D 0 1 = ⊥`
  (`TauCeti.abs_quarticOctagonMap_zero_eq_one_iff`,
  `TauCeti.abs_quarticOctagonMap_one_eq_one_iff`);
* the truncation edge `|a₀| + |a₁| = 3 / 2` in the quadrant of a vertex is the fibre over that
  vertex, the broken half-trajectories through it
  (`TauCeti.abs_add_abs_quarticOctagonMap_eq_iff`);
* the open cell is the part of the octagon off its eight edges
  (`TauCeti.abs_quarticOctagonMap_lt_one_and_abs_add_abs_lt_iff`).

The eight vertices of the octagon, where an original side meets a truncation edge, are the eight
twice-broken half-trajectories: over a vertex of the square, `D 0 1 = ±∞`. This matches the counts
of chains of critical points in `TauCeti.card_quarticCellChains_fin_two`.

## Main definitions

* `TauCeti.truncatedSquare`: the square `[-1, 1]²` truncated at its vertices, an octagon.
* `TauCeti.quarticCellWeight`: the vertex weights of a point of the compactified cell.
* `TauCeti.quarticOctagonMap`: the octagon map.
* `TauCeti.quarticCompactifiedCellHomeomorphTruncatedSquare`: the compactified unstable cell of
  the quartic on the plane is homeomorphic to the truncated square.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §3 (compactified unstable manifolds, whose strata are products
  of trajectory spaces with an unstable manifold).
* K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and associative
  gluing*, Geom. Topol. Monogr. 18 (2012), 369–450, arXiv:1205.0713 (compactified trajectory and
  half-trajectory spaces with their broken ends).
-/

public section

noncomputable section

open Filter Set Topology

namespace TauCeti

/-! ### The truncated square -/

/-- The **vertex-truncated square**: the square `[-1, 1]²` with its four vertices cut off along
the lines `|a₀| + |a₁| = 3 / 2`. It is an octagon, with the four original sides `|aᵢ| = 1` and
four truncation edges. -/
def truncatedSquare : Set (Fin 2 → ℝ) := {a | |a 0| ≤ 1 ∧ |a 1| ≤ 1 ∧ |a 0| + |a 1| ≤ 3 / 2}

@[simp]
theorem mem_truncatedSquare_iff {a : Fin 2 → ℝ} :
    a ∈ truncatedSquare ↔ |a 0| ≤ 1 ∧ |a 1| ≤ 1 ∧ |a 0| + |a 1| ≤ 3 / 2 :=
  Iff.rfl

/-! ### The share of an extended real -/

/-- The share `1 / (1 + e^{2 d} c)` of an extended real `d`, for a factor `c > 0`. It is `0` at
`d = ⊤` and `1` at `d = ⊥`. -/
private def share (d : EReal) (c : ℝ) : ℝ :=
  ((1 + EReal.exp d ^ 2 * ENNReal.ofReal c)⁻¹).toReal

private theorem share_top {c : ℝ} (hc : 0 < c) : share ⊤ c = 0 := by
  simp [share, hc]

private theorem share_bot (c : ℝ) : share ⊥ c = 1 := by
  simp [share]

private theorem share_coe (t : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    share t c = (1 + Real.exp t ^ 2 * c)⁻¹ := by
  simp [share, ENNReal.toReal_add, ENNReal.mul_eq_top, ENNReal.toReal_ofReal hc, Real.exp_nonneg]

private theorem share_mem_Icc (d : EReal) (c : ℝ) : share d c ∈ Icc 0 1 :=
  ⟨ENNReal.toReal_nonneg, (ENNReal.toReal_mono ENNReal.one_ne_top
    (ENNReal.inv_le_one.2 le_self_add)).trans_eq ENNReal.toReal_one⟩

private theorem share_eq_zero_iff {d : EReal} {c : ℝ} (hc : 0 < c) : share d c = 0 ↔ d = ⊤ := by
  induction d using EReal.rec with
  | bot => simp [share_bot]
  | top => simp [share_top hc]
  | coe t =>
    rw [share_coe t hc.le]
    simpa using (by positivity : 0 < 1 + Real.exp t ^ 2 * c).ne'

private theorem share_eq_one_iff {d : EReal} {c : ℝ} (hc : 0 < c) : share d c = 1 ↔ d = ⊥ := by
  induction d using EReal.rec with
  | bot => simp [share_bot]
  | top => simp [share_top hc]
  | coe t =>
    rw [share_coe t hc.le, inv_eq_one]
    simpa using (by positivity : 0 < Real.exp t ^ 2 * c).ne'

private theorem share_one (d : EReal) : share d 1 = ((1 + EReal.exp d ^ 2)⁻¹).toReal := by
  simp [share]

/-- For the factor `1`, the share is injective. -/
private theorem share_one_injective : Function.Injective fun d ↦ share d 1 := by
  intro d d' h
  simp only [share_one] at h
  have hne (d : EReal) : (1 + EReal.exp d ^ 2)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (by simp)
  rw [ENNReal.toReal_eq_toReal_iff' (hne d) (hne d'), inv_inj,
    ENNReal.add_right_inj ENNReal.one_ne_top] at h
  exact EReal.exp_strictMono.injective ((ENNReal.pow_right_strictMono two_ne_zero).injective h)

private theorem continuousAt_share {p : EReal × ℝ} (hp : 0 < p.2) :
    ContinuousAt (fun p : EReal × ℝ ↦ share p.1 p.2) p := by
  have hX : Tendsto (fun q : EReal × ℝ ↦ EReal.exp q.1 ^ 2 * ENNReal.ofReal q.2) (𝓝 p)
      (𝓝 (EReal.exp p.1 ^ 2 * ENNReal.ofReal p.2)) :=
    ENNReal.Tendsto.mul
      ((ENNReal.continuous_pow 2).comp (ENNReal.continuous_exp.comp continuous_fst)).continuousAt
      (.inr ENNReal.ofReal_ne_top) (ENNReal.continuous_ofReal.comp continuous_snd).continuousAt
      (.inl (by simpa using hp))
  exact (ENNReal.tendsto_toReal (ENNReal.inv_ne_top.2 (by simp))).comp
    (tendsto_const_nhds.add hX).inv

/-! ### The vertex weights -/

/-- The factor `(1 + |y₀|) / (1 + |y₁|)` of the vertex weights. -/
private def weightFactor (y : Fin 2 → ℝ) : ℝ := (1 + |y 0|) / (1 + |y 1|)

private theorem weightFactor_pos (y : Fin 2 → ℝ) : 0 < weightFactor y := by
  unfold weightFactor
  positivity

private theorem continuous_weightFactor : Continuous weightFactor := by
  unfold weightFactor
  exact (continuous_const.add (continuous_apply 0).abs).div
    (continuous_const.add (continuous_apply 1).abs) fun y ↦ by positivity

/-- The **vertex weights** `(w₀, w₁)` of a point `(y, D)` of the compactified unstable cell of the
quartic on the plane: `w₀ = 1 / (1 + e^{2 D₀₁} (1 + |y₀|) / (1 + |y₁|))` and `w₁ = 1 - w₀`.
On the compactified cell, `wᵢ` is the share `(1 - |yᵢ|) / (2 - |y₀| - |y₁|)` of the coordinate
`i` in the `ℓ¹` distance of `(|y₀|, |y₁|)` to the vertex `(1, 1)`
(`TauCeti.one_sub_abs_eq_quarticCellWeight_mul`), and over a vertex of the square it reads the
entry `D 0 1 ∈ [-∞, ∞]` of the fibre. -/
def quarticCellWeight (x : (Fin 2 → ℝ) × (Fin 2 → Fin 2 → EReal)) : Fin 2 → ℝ :=
  ![share (x.2 0 1) (weightFactor x.1), 1 - share (x.2 0 1) (weightFactor x.1)]

private theorem quarticCellWeight_zero_eq_share (x : (Fin 2 → ℝ) × (Fin 2 → Fin 2 → EReal)) :
    quarticCellWeight x 0 = share (x.2 0 1) (weightFactor x.1) :=
  (rfl)

theorem quarticCellWeight_zero (x : (Fin 2 → ℝ) × (Fin 2 → Fin 2 → EReal)) :
    quarticCellWeight x 0 = ((1 + EReal.exp (x.2 0 1) ^ 2 *
      ENNReal.ofReal ((1 + |x.1 0|) / (1 + |x.1 1|)))⁻¹).toReal :=
  (rfl)

theorem quarticCellWeight_one (x : (Fin 2 → ℝ) × (Fin 2 → Fin 2 → EReal)) :
    quarticCellWeight x 1 = 1 - quarticCellWeight x 0 :=
  (rfl)

@[simp]
theorem quarticCellWeight_zero_add_one (x : (Fin 2 → ℝ) × (Fin 2 → Fin 2 → EReal)) :
    quarticCellWeight x 0 + quarticCellWeight x 1 = 1 := by
  rw [quarticCellWeight_one, add_sub_cancel]

/-- The vertex weights lie in `[0, 1]`. -/
theorem quarticCellWeight_mem_Icc (x : (Fin 2 → ℝ) × (Fin 2 → Fin 2 → EReal)) (k : Fin 2) :
    quarticCellWeight x k ∈ Icc 0 1 := by
  have h := share_mem_Icc (x.2 0 1) (weightFactor x.1)
  fin_cases k
  · exact h
  · exact ⟨by simp [quarticCellWeight_one, quarticCellWeight_zero_eq_share, h.2],
      by simp [quarticCellWeight_one, quarticCellWeight_zero_eq_share, h.1]⟩

theorem continuous_quarticCellWeight (k : Fin 2) :
    Continuous fun x : (Fin 2 → ℝ) × (Fin 2 → Fin 2 → EReal) ↦ quarticCellWeight x k := by
  have h : Continuous fun x : (Fin 2 → ℝ) × (Fin 2 → Fin 2 → EReal) ↦ quarticCellWeight x 0 :=
    continuous_iff_continuousAt.2 fun x ↦
      (continuousAt_share (p := (x.2 0 1, weightFactor x.1)) (weightFactor_pos x.1)).comp
        (f := fun x : (Fin 2 → ℝ) × (Fin 2 → Fin 2 → EReal) ↦ (x.2 0 1, weightFactor x.1))
        (((continuous_apply_apply 0 1).comp continuous_snd).prodMk
          (continuous_weightFactor.comp continuous_fst)).continuousAt
  fin_cases k
  · exact h
  · simp only [Fin.mk_one, quarticCellWeight_one]
    exact continuous_const.sub h

/-- The first vertex weight vanishes exactly where `D 0 1 = ⊤`: the first coordinate has arrived
at `±1` infinitely earlier than the second. -/
theorem quarticCellWeight_zero_eq_zero_iff {x : (Fin 2 → ℝ) × (Fin 2 → Fin 2 → EReal)} :
    quarticCellWeight x 0 = 0 ↔ x.2 0 1 = ⊤ :=
  share_eq_zero_iff (weightFactor_pos x.1)

/-- The second vertex weight vanishes exactly where `D 0 1 = ⊥`: the second coordinate has arrived
at `±1` infinitely earlier than the first. -/
theorem quarticCellWeight_one_eq_zero_iff {x : (Fin 2 → ℝ) × (Fin 2 → Fin 2 → EReal)} :
    quarticCellWeight x 1 = 0 ↔ x.2 0 1 = ⊥ := by
  rw [quarticCellWeight_one, sub_eq_zero, eq_comm, quarticCellWeight_zero_eq_share,
    share_eq_one_iff (weightFactor_pos x.1)]

/-- Where `|y₀| = 1` and `|y₁| ≠ 1`, the entry `D 0 1` of a point of the compactified cell is
`⊤`. -/
private theorem apply_zero_one_eq_top_of_mem {x : (Fin 2 → ℝ) × (Fin 2 → Fin 2 → EReal)}
    (hx : x ∈ quarticCompactifiedCell (Fin 2)) (h₀ : |x.1 0| = 1) (h₁ : |x.1 1| ≠ 1) :
    x.2 0 1 = ⊤ := by
  rw [apply_eq_quarticCellTimeEReal_sub_of_mem_quarticCompactifiedCell hx (.inr h₁),
    quarticCellTimeEReal_of_abs_eq_one h₀, quarticCellTimeEReal_of_abs_ne_one h₁,
    EReal.top_sub_coe]

/-- Where `|y₀| ≠ 1` and `|y₁| = 1`, the entry `D 0 1` of a point of the compactified cell is
`⊥`. -/
private theorem apply_zero_one_eq_bot_of_mem {x : (Fin 2 → ℝ) × (Fin 2 → Fin 2 → EReal)}
    (hx : x ∈ quarticCompactifiedCell (Fin 2)) (h₀ : |x.1 0| ≠ 1) (h₁ : |x.1 1| = 1) :
    x.2 0 1 = ⊥ := by
  rw [apply_eq_quarticCellTimeEReal_sub_of_mem_quarticCompactifiedCell hx (.inl h₀),
    quarticCellTimeEReal_of_abs_eq_one h₁, EReal.sub_top]

/-- Where `|y₀| ≠ 1` and `|y₁| ≠ 1`, the entry `D 0 1` of a point of the compactified cell is the
difference `ψ(y₀) - ψ(y₁)` of the arrival times. -/
private theorem apply_zero_one_eq_coe_of_mem {x : (Fin 2 → ℝ) × (Fin 2 → Fin 2 → EReal)}
    (hx : x ∈ quarticCompactifiedCell (Fin 2)) (h₀ : |x.1 0| ≠ 1) (h₁ : |x.1 1| ≠ 1) :
    x.2 0 1 = ((quarticCellTime (x.1 0) - quarticCellTime (x.1 1) : ℝ) : EReal) := by
  rw [apply_eq_quarticCellTimeEReal_sub_of_mem_quarticCompactifiedCell hx (.inl h₀),
    quarticCellTimeEReal_of_abs_ne_one h₀, quarticCellTimeEReal_of_abs_ne_one h₁, EReal.coe_sub]

/-- On the open square, `e^{2 (ψ(y₀) - ψ(y₁))}` times the weight factor is the ratio
`(1 - |y₁|) / (1 - |y₀|)` of the distances to the sides. -/
private theorem exp_sub_quarticCellTime_sq_mul_weightFactor {y : Fin 2 → ℝ} (h₀ : |y 0| < 1)
    (h₁ : |y 1| < 1) :
    Real.exp (quarticCellTime (y 0) - quarticCellTime (y 1)) ^ 2 * weightFactor y =
      (1 - |y 1|) / (1 - |y 0|) := by
  rw [Real.exp_sub, div_pow, exp_quarticCellTime_sq h₀, exp_quarticCellTime_sq h₁, weightFactor,
    ← sq_abs (y 0), ← sq_abs (y 1)]
  have h0 : 1 - |y 0| ≠ 0 := by linarith
  have h1 : 1 + |y 1| ≠ 0 := by linarith [abs_nonneg (y 1)]
  have h0' : 1 - |y 0| ^ 2 ≠ 0 := by nlinarith [abs_nonneg (y 0)]
  field_simp
  ring

/-- The first vertex weight of a point of the open cell. -/
private theorem one_sub_abs_eq_quarticCellWeight_zero_mul_of_lt
    {x : (Fin 2 → ℝ) × (Fin 2 → Fin 2 → EReal)} (hx : x ∈ quarticCompactifiedCell (Fin 2))
    (h₀ : |x.1 0| < 1) (h₁ : |x.1 1| < 1) :
    1 - |x.1 0| = quarticCellWeight x 0 * (2 - (|x.1 0| + |x.1 1|)) := by
  obtain ⟨y, D⟩ := x
  dsimp only at h₀ h₁ ⊢
  have hD : D 0 1 = ((quarticCellTime (y 0) - quarticCellTime (y 1) : ℝ) : EReal) :=
    apply_zero_one_eq_coe_of_mem hx h₀.ne h₁.ne
  rw [quarticCellWeight_zero_eq_share]
  dsimp only
  rw [hD, share_coe _ (weightFactor_pos y).le,
    exp_sub_quarticCellTime_sq_mul_weightFactor h₀ h₁]
  have h0 : 1 - |y 0| ≠ 0 := by linarith
  field_simp
  ring

/-- **The vertex weights split the distance to the vertex.** At a point `(y, D)` of the
compactified cell, `1 - |yᵢ| = wᵢ (2 - |y₀| - |y₁|)`. -/
theorem one_sub_abs_eq_quarticCellWeight_mul {x : (Fin 2 → ℝ) × (Fin 2 → Fin 2 → EReal)}
    (hx : x ∈ quarticCompactifiedCell (Fin 2)) (k : Fin 2) :
    1 - |x.1 k| = quarticCellWeight x k * (2 - (|x.1 0| + |x.1 1|)) := by
  have h₀ := abs_le_one_of_mem_quarticCompactifiedCell hx 0
  have h₁ := abs_le_one_of_mem_quarticCompactifiedCell hx 1
  suffices h : 1 - |x.1 0| = quarticCellWeight x 0 * (2 - (|x.1 0| + |x.1 1|)) by
    fin_cases k
    · exact h
    · simp only [Fin.mk_one, quarticCellWeight_one]
      linarith
  rcases h₀.lt_or_eq with h₀ | h₀ <;> rcases h₁.lt_or_eq with h₁ | h₁
  · exact one_sub_abs_eq_quarticCellWeight_zero_mul_of_lt hx h₀ h₁
  · rw [quarticCellWeight_zero_eq_share, apply_zero_one_eq_bot_of_mem hx h₀.ne h₁, share_bot, h₁]
    ring
  · rw [quarticCellWeight_zero_eq_share, apply_zero_one_eq_top_of_mem hx h₀ h₁.ne,
      share_top (weightFactor_pos _), h₀]
    ring
  · rw [h₀, h₁]
    ring

/-! ### The octagon map -/

/-- The **octagon map** of the compactified unstable cell of the quartic on the plane. Writing
`s = |y₀| + |y₁|` and `m = max 0 ((s - 1) / 2)`, it sends `(y, D)` to the point with coordinates
`yᵢ - wᵢ clamp_{[-m, m]}(yᵢ)` for the vertex weights `wᵢ` (`TauCeti.quarticCellWeight`). On the
compactified cell, this point has the signs of `y` (`TauCeti.sign_quarticOctagonMap`) and the
absolute values `1 - wᵢ (2 - s + m)` (`TauCeti.abs_quarticOctagonMap`): the distance `2 - s` to
the vertex is replaced by `2 - s + m ≥ 1 / 2`, along the vertex weights. -/
def quarticOctagonMap (x : (Fin 2 → ℝ) × (Fin 2 → Fin 2 → EReal)) : Fin 2 → ℝ := fun k ↦
  x.1 k - quarticCellWeight x k *
    max (-max 0 ((|x.1 0| + |x.1 1| - 1) / 2)) (min (max 0 ((|x.1 0| + |x.1 1| - 1) / 2)) (x.1 k))

theorem quarticOctagonMap_apply (x : (Fin 2 → ℝ) × (Fin 2 → Fin 2 → EReal)) (k : Fin 2) :
    quarticOctagonMap x k = x.1 k - quarticCellWeight x k *
      max (-max 0 ((|x.1 0| + |x.1 1| - 1) / 2))
        (min (max 0 ((|x.1 0| + |x.1 1| - 1) / 2)) (x.1 k)) :=
  (rfl)

theorem continuous_quarticOctagonMap : Continuous quarticOctagonMap := by
  refine continuous_pi fun k ↦ ?_
  simp only [quarticOctagonMap_apply]
  have hy (i : Fin 2) : Continuous fun x : (Fin 2 → ℝ) × (Fin 2 → Fin 2 → EReal) ↦ x.1 i :=
    (continuous_apply i).comp continuous_fst
  have hm : Continuous fun x : (Fin 2 → ℝ) × (Fin 2 → Fin 2 → EReal) ↦
      max 0 ((|x.1 0| + |x.1 1| - 1) / 2) :=
    continuous_const.max ((((hy 0).abs.add (hy 1).abs).sub continuous_const).div_const 2)
  exact (hy k).sub ((continuous_quarticCellWeight k).mul (hm.neg.max (hm.min (hy k))))

/-- **The octagon map is the identity away from the corners**: where `|y₀| + |y₁| ≤ 1`. -/
theorem quarticOctagonMap_of_abs_add_abs_le_one {x : (Fin 2 → ℝ) × (Fin 2 → Fin 2 → EReal)}
    (h : |x.1 0| + |x.1 1| ≤ 1) : quarticOctagonMap x = x.1 := by
  have hm : max 0 ((|x.1 0| + |x.1 1| - 1) / 2) = 0 := max_eq_left (by linarith)
  funext k
  rw [quarticOctagonMap_apply, hm, neg_zero]
  rcases le_total 0 (x.1 k) with hk | hk
  · simp [hk]
  · simp [hk]

/-- Clamping `t` to `[-m, m]` and removing the fraction `w ∈ [0, 1]` of the result keeps the
sign of `t` and lowers its absolute value by `w m`, provided `m < |t|` unless `m = 0`. -/
private theorem abs_and_sign_sub_mul_clamp {t w m : ℝ} (hw₁ : w ≤ 1)
    (hm₀ : 0 ≤ m) (hm : m = 0 ∨ m < |t|) :
    |t - w * max (-m) (min m t)| = |t| - w * m ∧
      SignType.sign (t - w * max (-m) (min m t)) = SignType.sign t := by
  rcases hm with rfl | hm
  · rcases le_total 0 t with ht | ht <;> simp [ht]
  have hwm : w * m ≤ m := mul_le_of_le_one_left hm₀ hw₁
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht] at hm
    have hpos : 0 < t - w * m := by linarith
    rw [min_eq_left hm.le, max_eq_right (by linarith), abs_of_pos hpos, abs_of_nonneg ht,
      sign_pos hpos, sign_pos (by linarith)]
    exact ⟨rfl, rfl⟩
  · rw [abs_of_nonpos ht] at hm
    have hneg : t - w * -m < 0 := by linarith
    rw [min_eq_right (by linarith), max_eq_left (by linarith), abs_of_neg hneg, abs_of_nonpos ht,
      sign_neg hneg, sign_neg (by linarith)]
    exact ⟨by ring, rfl⟩

/-- On the compactified cell, the clamping bound `m = max 0 ((s - 1) / 2)` of the octagon map is
`0` or less than the absolute value of each coordinate. -/
private theorem max_eq_zero_or_lt_abs {x : (Fin 2 → ℝ) × (Fin 2 → Fin 2 → EReal)}
    (hx : x ∈ quarticCompactifiedCell (Fin 2)) (k : Fin 2) :
    max 0 ((|x.1 0| + |x.1 1| - 1) / 2) = 0 ∨ max 0 ((|x.1 0| + |x.1 1| - 1) / 2) < |x.1 k| := by
  have h₀ := abs_le_one_of_mem_quarticCompactifiedCell hx 0
  have h₁ := abs_le_one_of_mem_quarticCompactifiedCell hx 1
  rcases le_or_gt ((|x.1 0| + |x.1 1| - 1) / 2) 0 with h | h
  · exact .inl (max_eq_left h)
  · right
    rw [max_eq_right h.le]
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith

private theorem abs_and_sign_quarticOctagonMap {x : (Fin 2 → ℝ) × (Fin 2 → Fin 2 → EReal)}
    (hx : x ∈ quarticCompactifiedCell (Fin 2)) (k : Fin 2) :
    |quarticOctagonMap x k| = |x.1 k| - quarticCellWeight x k *
        max 0 ((|x.1 0| + |x.1 1| - 1) / 2) ∧
      SignType.sign (quarticOctagonMap x k) = SignType.sign (x.1 k) :=
  abs_and_sign_sub_mul_clamp (quarticCellWeight_mem_Icc x k).2
    (le_max_left _ _) (max_eq_zero_or_lt_abs hx k)

/-- On the compactified cell, the octagon map keeps the signs of the coordinates. -/
theorem sign_quarticOctagonMap {x : (Fin 2 → ℝ) × (Fin 2 → Fin 2 → EReal)}
    (hx : x ∈ quarticCompactifiedCell (Fin 2)) (k : Fin 2) :
    SignType.sign (quarticOctagonMap x k) = SignType.sign (x.1 k) :=
  (abs_and_sign_quarticOctagonMap hx k).2

/-- **The octagon map in polar terms.** At a point of the compactified cell, with
`s = |y₀| + |y₁|`, the coordinates of the octagon map have absolute values
`1 - wᵢ (2 - s + max 0 ((s - 1) / 2))`: the distance `2 - s` to the vertex is replaced by
`2 - s + max 0 ((s - 1) / 2)`, along the vertex weights `wᵢ`. -/
theorem abs_quarticOctagonMap {x : (Fin 2 → ℝ) × (Fin 2 → Fin 2 → EReal)}
    (hx : x ∈ quarticCompactifiedCell (Fin 2)) (k : Fin 2) :
    |quarticOctagonMap x k| = 1 - quarticCellWeight x k *
      (2 - (|x.1 0| + |x.1 1|) + max 0 ((|x.1 0| + |x.1 1| - 1) / 2)) := by
  rw [(abs_and_sign_quarticOctagonMap hx k).1, mul_add,
    ← one_sub_abs_eq_quarticCellWeight_mul hx k]
  ring

/-- At a point of the compactified cell, with `s = |y₀| + |y₁|`, the coordinates of the octagon
map have absolute values summing to `min s ((s + 1) / 2)`. -/
theorem abs_add_abs_quarticOctagonMap {x : (Fin 2 → ℝ) × (Fin 2 → Fin 2 → EReal)}
    (hx : x ∈ quarticCompactifiedCell (Fin 2)) :
    |quarticOctagonMap x 0| + |quarticOctagonMap x 1| =
      min (|x.1 0| + |x.1 1|) ((|x.1 0| + |x.1 1| + 1) / 2) := by
  rw [abs_quarticOctagonMap hx 0, abs_quarticOctagonMap hx 1, quarticCellWeight_one]
  rcases le_total ((|x.1 0| + |x.1 1| - 1) / 2) 0 with h | h
  · rw [max_eq_left h, min_eq_left (by linarith)]
    ring
  · rw [max_eq_right h, min_eq_right (by linarith)]
    ring

/-- The positive distance `2 - s + max 0 ((s - 1) / 2) ≥ 1 / 2` of the octagon map, where
`s = |y₀| + |y₁| ≤ 2`. -/
private theorem one_half_le_two_sub_add_max {x : (Fin 2 → ℝ) × (Fin 2 → Fin 2 → EReal)}
    (hx : x ∈ quarticCompactifiedCell (Fin 2)) :
    1 / 2 ≤ 2 - (|x.1 0| + |x.1 1|) + max 0 ((|x.1 0| + |x.1 1| - 1) / 2) := by
  have h₀ := abs_le_one_of_mem_quarticCompactifiedCell hx 0
  have h₁ := abs_le_one_of_mem_quarticCompactifiedCell hx 1
  rcases le_total ((|x.1 0| + |x.1 1| - 1) / 2) 0 with h | h
  · rw [max_eq_left h]
    linarith
  · rw [max_eq_right h]
    linarith

/-- The octagon map sends the compactified cell into the truncated square. -/
theorem quarticOctagonMap_mem_truncatedSquare {x : (Fin 2 → ℝ) × (Fin 2 → Fin 2 → EReal)}
    (hx : x ∈ quarticCompactifiedCell (Fin 2)) : quarticOctagonMap x ∈ truncatedSquare := by
  have hρ : 0 ≤ 2 - (|x.1 0| + |x.1 1|) + max 0 ((|x.1 0| + |x.1 1| - 1) / 2) := by
    linarith [one_half_le_two_sub_add_max hx]
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_quarticOctagonMap hx 0]
    linarith [mul_nonneg (quarticCellWeight_mem_Icc x 0).1 hρ]
  · rw [abs_quarticOctagonMap hx 1]
    linarith [mul_nonneg (quarticCellWeight_mem_Icc x 1).1 hρ]
  · rw [abs_add_abs_quarticOctagonMap hx]
    exact (min_le_right _ _).trans (by linarith [abs_le_one_of_mem_quarticCompactifiedCell hx 0,
      abs_le_one_of_mem_quarticCompactifiedCell hx 1])

/-! ### Injectivity -/

/-- The sum `min s ((s + 1) / 2)` determines `s`. -/
private theorem eq_of_min_eq {s s' : ℝ} (h : min s ((s + 1) / 2) = min s' ((s' + 1) / 2)) :
    s = s' := by
  rcases le_total s 1 with hs | hs <;> rcases le_total s' 1 with hs' | hs'
  · rwa [min_eq_left (by linarith), min_eq_left (by linarith)] at h
  · rw [min_eq_left (by linarith), min_eq_right (by linarith)] at h
    linarith
  · rw [min_eq_right (by linarith), min_eq_left (by linarith)] at h
    linarith
  · rw [min_eq_right (by linarith), min_eq_right (by linarith)] at h
    linarith

/-- Over a point of the square with at most one coordinate at `±1`, the fibre of the compactified
cell is a single point. -/
private theorem subsingleton_of_not_and {y : Fin 2 → ℝ} (h : ¬(|y 0| = 1 ∧ |y 1| = 1)) :
    Subsingleton {i // |y i| = 1} := by
  refine ⟨fun ⟨i, hi⟩ ⟨j, hj⟩ ↦ Subtype.ext ?_⟩
  fin_cases i <;> fin_cases j
  · rfl
  · exact (h ⟨hi, hj⟩).elim
  · exact (h ⟨hj, hi⟩).elim
  · rfl

/-- Over a vertex of the square, exactly the two coordinates are at `±1`. -/
private theorem abs_eq_one_iff_of_vertex {y : Fin 2 → ℝ} (hv : |y 0| = 1 ∧ |y 1| = 1)
    (k : Fin 2) : |y k| = 1 ↔ k = 0 ∨ k = 1 := by
  fin_cases k <;> simp [hv.1, hv.2]

/-- Over a vertex of the square, the first vertex weight reads the entry `D 0 1` of the fibre. -/
private theorem quarticCellWeight_zero_eq_share_one_of_vertex {y : Fin 2 → ℝ}
    (hv : |y 0| = 1 ∧ |y 1| = 1) (D : Fin 2 → Fin 2 → EReal) :
    quarticCellWeight (y, D) 0 = share (D 0 1) 1 := by
  rw [quarticCellWeight_zero_eq_share]
  dsimp only
  rw [weightFactor, hv.1, hv.2, div_self (by norm_num)]

/-- Points of the compactified cell with the same octagon image have the same coordinates. -/
private theorem fst_eq_of_quarticOctagonMap_eq {x x' : (Fin 2 → ℝ) × (Fin 2 → Fin 2 → EReal)}
    (hx : x ∈ quarticCompactifiedCell (Fin 2)) (hx' : x' ∈ quarticCompactifiedCell (Fin 2))
    (h : quarticOctagonMap x = quarticOctagonMap x') :
    x.1 = x'.1 ∧ quarticCellWeight x 0 = quarticCellWeight x' 0 := by
  have hs : |x.1 0| + |x.1 1| = |x'.1 0| + |x'.1 1| :=
    eq_of_min_eq ((abs_add_abs_quarticOctagonMap hx).symm.trans
      (h ▸ abs_add_abs_quarticOctagonMap hx'))
  have hρ : 0 < 2 - (|x.1 0| + |x.1 1|) + max 0 ((|x.1 0| + |x.1 1| - 1) / 2) := by
    linarith [one_half_le_two_sub_add_max hx]
  have hw : quarticCellWeight x 0 = quarticCellWeight x' 0 := by
    have h₀ := (abs_quarticOctagonMap hx 0).symm.trans (h ▸ abs_quarticOctagonMap hx' 0)
    rw [← hs] at h₀
    exact mul_right_cancel₀ hρ.ne' (by linarith)
  have hw₁ : quarticCellWeight x 1 = quarticCellWeight x' 1 := by
    rw [quarticCellWeight_one, quarticCellWeight_one, hw]
  refine ⟨funext fun k ↦ ?_, hw⟩
  have habs : |x.1 k| = |x'.1 k| := by
    have h₁ := one_sub_abs_eq_quarticCellWeight_mul hx k
    have h₂ := one_sub_abs_eq_quarticCellWeight_mul hx' k
    rw [← hs] at h₂
    fin_cases k
    · simp only [Fin.zero_eta] at h₁ h₂ ⊢
      rw [hw] at h₁
      linarith
    · simp only [Fin.mk_one] at h₁ h₂ ⊢
      rw [hw₁] at h₁
      linarith
  have hsign : SignType.sign (x.1 k) = SignType.sign (x'.1 k) := by
    rw [← sign_quarticOctagonMap hx, ← sign_quarticOctagonMap hx', h]
  rw [← sign_mul_abs (x.1 k), ← sign_mul_abs (x'.1 k), hsign, habs]

/-- **The octagon map is injective on the compactified cell.** -/
theorem injOn_quarticOctagonMap : InjOn quarticOctagonMap (quarticCompactifiedCell (Fin 2)) := by
  rintro ⟨y, D⟩ hx ⟨y', D'⟩ hx' h
  obtain ⟨rfl, hw⟩ := fst_eq_of_quarticOctagonMap_eq hx hx' h
  have hy := mem_Icc_of_mem_quarticCompactifiedCell hx
  refine Prod.ext rfl ?_
  dsimp only
  by_cases hv : |y 0| = 1 ∧ |y 1| = 1
  · -- Over a vertex the vertex weight reads the entry `D 0 1` of the fibre.
    have hD : D 0 1 = D' 0 1 := by
      rw [quarticCellWeight_zero_eq_share_one_of_vertex hv,
        quarticCellWeight_zero_eq_share_one_of_vertex hv] at hw
      exact share_one_injective hw
    have := (quarticCompactifiedCellFiberHomeomorphEReal hy (i := 0) (j := 1) (by decide)
      (abs_eq_one_iff_of_vertex hv)).injective (a₁ := ⟨D, hx⟩) (a₂ := ⟨D', hx'⟩)
      (by simpa using hD)
    exact congrArg Subtype.val this
  · have := subsingleton_of_not_and hv
    exact (existsUnique_mem_quarticCompactifiedCell hy this).unique hx hx'

/-! ### Surjectivity -/

/-- A point of the compactified cell over `y` with first vertex weight `w`, when `1 - |y₀|` is
`w` times the distance `2 - |y₀| - |y₁|` to the vertex and `w ∈ [0, 1]`. -/
private theorem exists_mem_quarticCompactifiedCell_quarticCellWeight_eq {y : Fin 2 → ℝ}
    (hy : y ∈ Icc (-1) 1) {w : ℝ} (hw : w ∈ Icc 0 1)
    (h : 1 - |y 0| = w * (2 - (|y 0| + |y 1|))) :
    ∃ D, (y, D) ∈ quarticCompactifiedCell (Fin 2) ∧ quarticCellWeight (y, D) 0 = w := by
  by_cases hv : |y 0| = 1 ∧ |y 1| = 1
  · -- Over a vertex, choose the entry `D 0 1` by the intermediate value theorem.
    have hA := abs_eq_one_iff_of_vertex hv
    have hcont : Continuous fun d : EReal ↦ share d 1 :=
      continuous_iff_continuousAt.2 fun d ↦
        (continuousAt_share (p := (d, 1)) one_pos).comp (f := fun d : EReal ↦ (d, (1 : ℝ)))
          (continuous_id.prodMk continuous_const).continuousAt
    obtain ⟨d, hd⟩ := intermediate_value_univ ⊤ ⊥ hcont
      (by rwa [share_top one_pos, share_bot])
    set e := quarticCompactifiedCellFiberHomeomorphEReal hy (i := 0) (j := 1) (by decide) hA
    refine ⟨(e.symm d).val, (e.symm d).property, ?_⟩
    have hD : (e.symm d).val 0 1 = d := by
      rw [← quarticCompactifiedCellFiberHomeomorphEReal_apply hy (by decide) hA, e.apply_symm_apply]
    rw [quarticCellWeight_zero_eq_share_one_of_vertex hv, hD]
    exact hd
  · obtain ⟨D, hD, -⟩ := @existsUnique_mem_quarticCompactifiedCell (Fin 2) y hy
      (subsingleton_of_not_and hv)
    refine ⟨D, hD, ?_⟩
    have hr : 0 < 2 - (|y 0| + |y 1|) := by
      have h₀ := abs_le_one_of_mem_quarticCompactifiedCell hD 0
      have h₁ := abs_le_one_of_mem_quarticCompactifiedCell hD 1
      by_contra hr
      exact hv ⟨by linarith, by linarith⟩
    exact mul_right_cancel₀ hr.ne' ((one_sub_abs_eq_quarticCellWeight_mul hD 0).symm.trans h)

/-- The distance `2 - s + max 0 ((s - 1) / 2)` of the octagon map takes every value `2 - S` with
`S ≤ 3 / 2`, at some `s ≥ S`, equal to `S` when `S ≤ 1`. -/
private theorem exists_two_sub_add_max_eq {S : ℝ} (hS : S ≤ 3 / 2) :
    ∃ s, 2 - s + max 0 ((s - 1) / 2) = 2 - S ∧ 2 - s ≤ 2 - S ∧ 0 ≤ 2 - s ∧ (S ≤ 1 → s = S) := by
  by_cases h : S ≤ 1
  · exact ⟨S, by rw [max_eq_left (by linarith)]; ring, le_rfl, by linarith, fun _ ↦ rfl⟩
  · exact ⟨2 * S - 1, by rw [max_eq_right (by linarith)]; ring, by linarith, by linarith,
      fun h' ↦ absurd h' h⟩

/-- The real number with the sign of `a` and the absolute value `t ≥ 0`, when `t > 0` unless
`a = 0`, in which case `t = 0`. -/
private theorem abs_and_sign_sign_mul {a t : ℝ} (ht : 0 ≤ t) (hpos : a ≠ 0 → 0 < t)
    (hzero : a = 0 → t = 0) :
    |(SignType.sign a : ℝ) * t| = t ∧
      SignType.sign ((SignType.sign a : ℝ) * t) = SignType.sign a := by
  rcases lt_trichotomy a 0 with h | h | h
  · simp [h, abs_of_nonneg ht, sign_neg (neg_lt_zero.2 (hpos h.ne))]
  · simp [h, hzero h]
  · simp [h, abs_of_nonneg ht, sign_pos (hpos h.ne')]

/-- Every point `a` of the truncated square has a preimage candidate: a point `y` of the square
and weights `w` splitting its distance to the vertex, with the signs of `a`, whose octagon
coordinates in polar terms have the absolute values of `a`. -/
private theorem exists_of_mem_truncatedSquare {a : Fin 2 → ℝ} (ha : a ∈ truncatedSquare) :
    ∃ y w : Fin 2 → ℝ, y ∈ Icc (-1) 1 ∧ w 0 ∈ Icc 0 1 ∧ w 1 = 1 - w 0 ∧
      (∀ k, 1 - |y k| = w k * (2 - (|y 0| + |y 1|))) ∧
      (∀ k, SignType.sign (y k) = SignType.sign (a k)) ∧
      ∀ k, |a k| = 1 - w k * (2 - (|y 0| + |y 1|) + max 0 ((|y 0| + |y 1| - 1) / 2)) := by
  obtain ⟨ha₀, ha₁, ha⟩ := ha
  -- The target sum `S = |a₀| + |a₁|` is `min s ((s + 1) / 2)` for `s = |y₀| + |y₁|`.
  set S := |a 0| + |a 1| with hS_def
  obtain ⟨s, hρ, hSs, hs2, hsS⟩ := exists_two_sub_add_max_eq ha
  -- The vertex weights split `1 - |aᵢ|` along the distance `2 - S`.
  set w : Fin 2 → ℝ := fun k ↦ (1 - |a k|) / (2 - S) with hw_def
  have hwS (k : Fin 2) : w k * (2 - S) = 1 - |a k| := by
    simp only [hw_def]
    field_simp [show 2 - S ≠ 0 by linarith]
  have hw1 : w 1 = 1 - w 0 := by
    simp only [hw_def]
    field_simp [show 2 - S ≠ 0 by linarith]
    ring
  have hw (k : Fin 2) : w k ∈ Icc 0 1 := by
    fin_cases k <;> simp only [hw_def, Fin.zero_eta, Fin.mk_one] <;>
      exact ⟨div_nonneg (by linarith) (by linarith),
        (div_le_one (by linarith)).2 (by linarith [abs_nonneg (a 0), abs_nonneg (a 1)])⟩
  have hy (k : Fin 2) := abs_and_sign_sign_mul (a := a k) (t := 1 - w k * (2 - s))
    (by linarith [mul_le_mul_of_nonneg_left hSs (hw k).1, hwS k, abs_nonneg (a k)])
    (fun hk ↦ by linarith [mul_le_mul_of_nonneg_left hSs (hw k).1, hwS k, abs_pos.2 hk])
    (fun hk ↦ by
      -- With `a k = 0`, the sum `S` is the other `|a j| ≤ 1`.
      have hS1 : S ≤ 1 := by
        fin_cases k
        · simp only [Fin.zero_eta] at hk
          rw [hS_def, hk, abs_zero, zero_add]
          exact ha₁
        · simp only [Fin.mk_one] at hk
          rw [hS_def, hk, abs_zero, add_zero]
          exact ha₀
      rw [hsS hS1, hwS k, hk, abs_zero]
      ring)
  set y : Fin 2 → ℝ := fun k ↦ SignType.sign (a k) * (1 - w k * (2 - s))
  have hys : |y 0| + |y 1| = s := by
    rw [(hy 0).1, (hy 1).1, hw1]
    ring
  have hyk (k : Fin 2) : |y k| ≤ 1 := by
    rw [(hy k).1]
    linarith [mul_nonneg (hw k).1 hs2]
  refine ⟨y, w, ⟨fun k ↦ by simpa using (abs_le.1 (hyk k)).1,
    fun k ↦ by simpa using (abs_le.1 (hyk k)).2⟩, hw 0, hw1, fun k ↦ ?_, fun k ↦ (hy k).2,
    fun k ↦ ?_⟩
  · rw [hys, (hy k).1]
    ring
  · rw [hys, hρ, hwS]
    ring

/-- **The octagon map sends the compactified cell onto the truncated square.** -/
theorem image_quarticOctagonMap_quarticCompactifiedCell :
    quarticOctagonMap '' quarticCompactifiedCell (Fin 2) = truncatedSquare := by
  refine Subset.antisymm (image_subset_iff.2 fun x hx ↦ quarticOctagonMap_mem_truncatedSquare hx)
    fun a ha ↦ ?_
  obtain ⟨y, w, hyIcc, hw0, hw1, hyw, hsign, habs⟩ := exists_of_mem_truncatedSquare ha
  obtain ⟨D, hD, hDw⟩ := exists_mem_quarticCompactifiedCell_quarticCellWeight_eq hyIcc hw0
    (hyw 0)
  refine ⟨(y, D), hD, funext fun k ↦ ?_⟩
  have hwk : quarticCellWeight (y, D) k = w k := by
    fin_cases k
    · exact hDw
    · simp only [Fin.mk_one, quarticCellWeight_one, hDw, hw1]
  rw [← sign_mul_abs (quarticOctagonMap (y, D) k), sign_quarticOctagonMap hD,
    abs_quarticOctagonMap hD, hwk]
  dsimp only
  rw [hsign, ← habs, sign_mul_abs]

/-! ### The homeomorphism -/

/-- The octagon map, as a map from the compactified cell to the truncated square. -/
private def quarticOctagonMapRestrict :
    quarticCompactifiedCell (Fin 2) → truncatedSquare := fun x ↦
  ⟨quarticOctagonMap x, quarticOctagonMap_mem_truncatedSquare x.property⟩

private theorem bijective_quarticOctagonMapRestrict :
    Function.Bijective quarticOctagonMapRestrict := by
  refine ⟨fun x x' h ↦ Subtype.ext (injOn_quarticOctagonMap x.property x'.property
    (congrArg Subtype.val h)), fun a ↦ ?_⟩
  obtain ⟨x, hx, hxa⟩ : (a : Fin 2 → ℝ) ∈ quarticOctagonMap '' quarticCompactifiedCell (Fin 2) := by
    rw [image_quarticOctagonMap_quarticCompactifiedCell]
    exact a.property
  exact ⟨⟨x, hx⟩, Subtype.ext hxa⟩

/-- **The compactified unstable cell of the quartic on the plane is an octagon.** The octagon map
is a homeomorphism from the compactified unstable cell of the origin onto the vertex-truncated
square. -/
def quarticCompactifiedCellHomeomorphTruncatedSquare :
    quarticCompactifiedCell (Fin 2) ≃ₜ truncatedSquare :=
  have := isCompact_iff_compactSpace.1 (isCompact_quarticCompactifiedCell (ι := Fin 2))
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ bijective_quarticOctagonMapRestrict)
    ((continuous_quarticOctagonMap.comp continuous_subtypeVal).subtype_mk _)

@[simp]
theorem coe_quarticCompactifiedCellHomeomorphTruncatedSquare_apply
    (x : quarticCompactifiedCell (Fin 2)) :
    (quarticCompactifiedCellHomeomorphTruncatedSquare x : Fin 2 → ℝ) = quarticOctagonMap x :=
  (rfl)

/-! ### The faces -/

/-- **The original sides `a₀ = ±1`** of the octagon are the points of the compactified cell with
`D 0 1 = ⊤`: the first coordinate has arrived at `±1`, infinitely earlier than the second. -/
theorem abs_quarticOctagonMap_zero_eq_one_iff {x : (Fin 2 → ℝ) × (Fin 2 → Fin 2 → EReal)}
    (hx : x ∈ quarticCompactifiedCell (Fin 2)) : |quarticOctagonMap x 0| = 1 ↔ x.2 0 1 = ⊤ := by
  rw [abs_quarticOctagonMap hx, sub_eq_self, mul_eq_zero,
    or_iff_left (by linarith [one_half_le_two_sub_add_max hx]), quarticCellWeight_zero_eq_zero_iff]

/-- **The original sides `a₁ = ±1`** of the octagon are the points of the compactified cell with
`D 0 1 = ⊥`: the second coordinate has arrived at `±1`, infinitely earlier than the first. -/
theorem abs_quarticOctagonMap_one_eq_one_iff {x : (Fin 2 → ℝ) × (Fin 2 → Fin 2 → EReal)}
    (hx : x ∈ quarticCompactifiedCell (Fin 2)) : |quarticOctagonMap x 1| = 1 ↔ x.2 0 1 = ⊥ := by
  rw [abs_quarticOctagonMap hx, sub_eq_self, mul_eq_zero,
    or_iff_left (by linarith [one_half_le_two_sub_add_max hx]), quarticCellWeight_one_eq_zero_iff]

/-- **The truncation edges** `|a₀| + |a₁| = 3 / 2` of the octagon are the fibres of the
compactified cell over the four vertices of the square. -/
theorem abs_add_abs_quarticOctagonMap_eq_iff {x : (Fin 2 → ℝ) × (Fin 2 → Fin 2 → EReal)}
    (hx : x ∈ quarticCompactifiedCell (Fin 2)) :
    |quarticOctagonMap x 0| + |quarticOctagonMap x 1| = 3 / 2 ↔ |x.1 0| = 1 ∧ |x.1 1| = 1 := by
  have h₀ := abs_le_one_of_mem_quarticCompactifiedCell hx 0
  have h₁ := abs_le_one_of_mem_quarticCompactifiedCell hx 1
  rw [abs_add_abs_quarticOctagonMap hx]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := min_le_right (|x.1 0| + |x.1 1|) ((|x.1 0| + |x.1 1| + 1) / 2)
    have := min_le_left (|x.1 0| + |x.1 1|) ((|x.1 0| + |x.1 1| + 1) / 2)
    exact ⟨by linarith, by linarith⟩
  · rw [h.1, h.2, min_eq_right (by norm_num)]
    norm_num

/-- **The open cell is the part of the octagon off its edges.** A point of the compactified cell
lies over the open square exactly when its image lies off the eight edges of the octagon. -/
theorem abs_quarticOctagonMap_lt_one_and_abs_add_abs_lt_iff
    {x : (Fin 2 → ℝ) × (Fin 2 → Fin 2 → EReal)} (hx : x ∈ quarticCompactifiedCell (Fin 2)) :
    (|quarticOctagonMap x 0| < 1 ∧ |quarticOctagonMap x 1| < 1 ∧
      |quarticOctagonMap x 0| + |quarticOctagonMap x 1| < 3 / 2) ↔ |x.1 0| < 1 ∧ |x.1 1| < 1 := by
  obtain ⟨hle₀, hle₁, hle⟩ := quarticOctagonMap_mem_truncatedSquare hx
  have h₀ := abs_le_one_of_mem_quarticCompactifiedCell hx 0
  have h₁ := abs_le_one_of_mem_quarticCompactifiedCell hx 1
  simp only [lt_iff_le_and_ne, hle₀, hle₁, hle, h₀, h₁, true_and, ne_eq,
    abs_quarticOctagonMap_zero_eq_one_iff hx, abs_quarticOctagonMap_one_eq_one_iff hx,
    abs_add_abs_quarticOctagonMap_eq_iff hx]
  -- Off the vertices, the entry `D 0 1` is infinite exactly when one coordinate is at `±1`.
  refine ⟨fun ⟨hD₀, hD₁, hv⟩ ↦ ⟨fun hy₀ ↦ ?_, fun hy₁ ↦ ?_⟩, fun ⟨hy₀, hy₁⟩ ↦ ⟨?_, ?_, ?_⟩⟩
  · have hy₁ : |x.1 1| ≠ 1 := fun hy₁ ↦ hv ⟨hy₀, hy₁⟩
    exact hD₀ (apply_zero_one_eq_top_of_mem hx hy₀ hy₁)
  · have hy₀ : |x.1 0| ≠ 1 := fun hy₀ ↦ hv ⟨hy₀, hy₁⟩
    exact hD₁ (apply_zero_one_eq_bot_of_mem hx hy₀ hy₁)
  · rw [apply_zero_one_eq_coe_of_mem hx hy₀ hy₁]
    exact EReal.coe_ne_top _
  · rw [apply_zero_one_eq_coe_of_mem hx hy₀ hy₁]
    exact EReal.coe_ne_bot _
  · exact fun h ↦ hy₀ h.1

end TauCeti
