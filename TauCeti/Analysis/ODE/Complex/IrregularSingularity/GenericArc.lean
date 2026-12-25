/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Anti-Stokes directions and generic arcs

Let `z^(r+1) Y′ = A(z) Y` be a linear system with an irregular singular point of Poincaré rank `r`
at `0`, and let `ev i`, `i ∈ ι`, be the eigenvalues of `A(0)`. The quotients of the exponentials of
its formal solutions are, to leading order, `exp (-(ev i - ev j) / (r z^r))`. Such an exponential
decays fastest, as `z → 0`, in the directions `α` with `r α ≡ arg (ev i - ev j)` modulo `2π`, the
anti-Stokes directions, and it is flat in the open arc of length `π / r` bisected by `α`. The closed
arc is the Stokes arc of `α`. An open arc is generic when it contains no Stokes arc.

On a generic arc, one can glue sectorial solutions asymptotic to the same formal solution
even when the arc is longer than `π / r`. For a family of systems, a common margin at both
ends of the arc allows the anti-Stokes directions to move with the parameter while the arc
remains generic. Constant leading eigenvalues fix these directions, so no margin is needed.

Directions are real numbers, not classes modulo `2π`, so that arcs may be longer than a full turn.
Statements without a hypothesis on `r` hold for `r = 0` as well, with the convention `π / 0 = 0`; in
that case a Stokes arc is a single point.

## Main definitions

* `TauCeti.IsAntiStokes r ev α`: `α` is an anti-Stokes direction of the family `ev` at rank `r`.
* `TauCeti.IsGenericArc r ev a b`: the open arc `(a, b)` contains no Stokes arc.
* `TauCeti.IsUniformlyGenericArc r ev U a b`: the arc `(a, b)` is generic for the families `ev u`,
  uniformly in the parameter `u ∈ U`.

## Main results

* `TauCeti.isAntiStokes_iff_im_eq_zero`: `α` is an anti-Stokes direction if and only if
  `(ev i - ev j) exp (-i r α)` is real for some `ev i ≠ ev j`.
* `TauCeti.periodic_isAntiStokes`: the anti-Stokes directions are periodic with period `π / r`.
* `TauCeti.exists_isAntiStokes_mem_Ioc`: if `ev` is not constant and `r ≠ 0`, then every half-open
  interval of length `π / r` contains an anti-Stokes direction.
* `TauCeti.isGenericArc_iff_forall_not_isAntiStokes`: `(a, b)` is generic if and only if there is no
  anti-Stokes direction in `(a + π / (2r), b - π / (2r))`.
* `TauCeti.isGenericArc_of_sub_le`: arcs of length at most `π / r` are generic.
* `TauCeti.isGenericArc_sub_add_iff`: `(α - π / (2r), β + π / (2r))` is generic if and only if no
  anti-Stokes direction lies strictly between `α` and `β`; in particular it is for consecutive
  anti-Stokes directions `α < β`.
* `TauCeti.IsGenericArc.sub_le`: if `ev` is not constant and `r ≠ 0`, then generic arcs have length
  at most `2π / r`.
* `TauCeti.exists_mem_nhds_isUniformlyGenericArc`: for a continuous family, an arc that is generic
  with a margin at one parameter is uniformly generic near that parameter, if eigenvalues that
  coincide there coincide nearby.
* `TauCeti.isUniformlyGenericArc_noCollision`, `TauCeti.not_isUniformlyGenericArc_collision`: two
  examples on the unit disc of parameters, without and with a collision of the eigenvalues.

## References

* M. Loday-Richaud, *Divergent Series, Summability and Resurgence II: Simple and Multiple
  Summability*, Lecture Notes in Mathematics 2154, Springer, 2016: Definitions 3.3.5 and 3.3.6,
  pp. 77-78, Definition 3.3.9, p. 79, and the proof of Corollary 3.4.2 (iii), p. 88.
-/

public section

open Complex Filter Set Topology
open scoped Real

namespace TauCeti

variable {ι P : Type*} {r : ℕ} {ev : ι → ℂ} {a b : ℝ}

/-! ### Anti-Stokes directions -/

/-- `α` is an **anti-Stokes direction** of the leading eigenvalues `ev` at rank `r`: for some
`ev i ≠ ev j`, `r α` is an argument of `ev i - ev j`. If `r ≠ 0`, then `arg z = α` is a direction in
which `exp (-(ev i - ev j) / (r z^r))` decays fastest as `z → 0`. -/
def IsAntiStokes (r : ℕ) (ev : ι → ℂ) (α : ℝ) : Prop :=
  ∃ i j, ev i ≠ ev j ∧ ∃ k : ℤ, (r : ℝ) * α = arg (ev i - ev j) + 2 * π * k

/-- The integer witness counts full turns from the principal argument to `r α`. -/
theorem isAntiStokes_def {α : ℝ} : IsAntiStokes r ev α ↔
    ∃ i j, ev i ≠ ev j ∧ ∃ k : ℤ, (r : ℝ) * α = arg (ev i - ev j) + 2 * π * k :=
  Iff.rfl

/-- For nonzero rank, dividing the argument of a nonzero eigenvalue difference by the rank
gives an anti-Stokes direction. -/
theorem isAntiStokes_arg_div (hr : r ≠ 0) {i j : ι} (hij : ev i ≠ ev j) :
    IsAntiStokes r ev (arg (ev i - ev j) / r) :=
  isAntiStokes_def.2 ⟨i, j, hij, 0, by simp [mul_div_cancel₀, hr]⟩

/-- `α` is an anti-Stokes direction exactly when, for some `ev i ≠ ev j`, the angle `r α` is the
argument of `ev i - ev j` modulo `2π`. -/
theorem isAntiStokes_iff {α : ℝ} : IsAntiStokes r ev α ↔
    ∃ i j, ev i ≠ ev j ∧ ((r * α : ℝ) : Real.Angle) = arg (ev i - ev j) := by
  simp only [IsAntiStokes, Real.Angle.angle_eq_iff_two_pi_dvd_sub, sub_eq_iff_eq_add']

/-- `α` is an anti-Stokes direction exactly when `(ev i - ev j) exp (-i r α)` is real for some
`ev i ≠ ev j`. Its sign is immaterial, since `i` and `j` can be exchanged. -/
theorem isAntiStokes_iff_im_eq_zero {α : ℝ} : IsAntiStokes r ev α ↔
    ∃ i j, ev i ≠ ev j ∧ ((ev i - ev j) * cexp (-(r * α * I))).im = 0 := by
  have key (w : ℂ) (hw : w ≠ 0) : (w * cexp (-(r * α * I))).im = 0 ↔
      ((r * α : ℝ) : Real.Angle) = arg w ∨ ((r * α : ℝ) : Real.Angle) = arg (-w) := by
    have h : w * cexp (-(r * α * I)) = ‖w‖ * cexp ((arg w - r * α : ℝ) * I) := by
      conv_lhs => rw [← norm_mul_exp_arg_mul_I w]
      rw [mul_assoc, ← Complex.exp_add]
      push_cast
      ring_nf
    calc
      _ ↔ Real.Angle.sin ((arg w - r * α : ℝ) : Real.Angle) = 0 := by
        simp only [h, im_ofReal_mul, exp_ofReal_mul_I_im, mul_eq_zero, norm_eq_zero,
          or_iff_right hw, Real.Angle.sin_coe]
      _ ↔ _ := by
        rw [Real.Angle.sin_eq_zero_iff, Real.Angle.coe_sub, sub_eq_zero, arg_neg_coe_angle hw]
        refine or_congr eq_comm ?_
        rw [sub_eq_iff_eq_add', ← sub_eq_iff_eq_add, Real.Angle.sub_coe_pi_eq_add_coe_pi]
        exact eq_comm
  rw [isAntiStokes_iff]
  constructor
  · rintro ⟨i, j, hij, h⟩
    exact ⟨i, j, hij, (key _ (sub_ne_zero.2 hij)).2 (.inl h)⟩
  · rintro ⟨i, j, hij, h⟩
    obtain h | h := (key _ (sub_ne_zero.2 hij)).1 h
    · exact ⟨i, j, hij, h⟩
    · exact ⟨j, i, hij.symm, by rwa [neg_sub] at h⟩

/-- The anti-Stokes directions are invariant under translation by `π / r`. -/
theorem periodic_isAntiStokes (r : ℕ) (ev : ι → ℂ) :
    Function.Periodic (IsAntiStokes r ev) (π / r) := fun α ↦ by
  obtain rfl | hr := eq_or_ne r 0
  · simp
  have h : cexp (-(r * (α + π / r : ℝ) * I)) = -cexp (-(r * α * I)) := by
    rw [← exp_sub_pi_mul_I]
    push_cast
    field_simp
    ring_nf
  simp only [isAntiStokes_iff_im_eq_zero, h, mul_neg, neg_im, neg_eq_zero]

/-- A constant family has no anti-Stokes direction. -/
theorem not_isAntiStokes_of_forall_eq (h : ∀ i j, ev i = ev j) (α : ℝ) :
    ¬ IsAntiStokes r ev α :=
  fun ⟨i, j, hij, _⟩ ↦ hij (h i j)

/-- If `r ≠ 0` and `ev` takes two different values, then every half-open interval of length `π / r`
contains an anti-Stokes direction. -/
theorem exists_isAntiStokes_mem_Ioc (hr : r ≠ 0) {i j : ι} (hij : ev i ≠ ev j) (a : ℝ) :
    ∃ α ∈ Ioc a (a + π / r), IsAntiStokes r ev α := by
  obtain ⟨α, hα, h⟩ := (periodic_isAntiStokes r ev).exists_mem_Ioc (by positivity)
    (arg (ev i - ev j) / r) a
  exact ⟨α, hα, h ▸ isAntiStokes_arg_div hr hij⟩

/-! ### Generic arcs -/

/-- The open arc `(a, b)` is **generic**: it contains no Stokes arc, that is, no closed arc of
length `π / r` bisected by an anti-Stokes direction. -/
def IsGenericArc (r : ℕ) (ev : ι → ℂ) (a b : ℝ) : Prop :=
  ∀ α, IsAntiStokes r ev α → ¬ Icc (α - π / (2 * r)) (α + π / (2 * r)) ⊆ Ioo a b

/-- An open arc is generic exactly when it contains no Stokes arc. -/
theorem isGenericArc_iff : IsGenericArc r ev a b ↔
    ∀ α, IsAntiStokes r ev α → ¬ Icc (α - π / (2 * r)) (α + π / (2 * r)) ⊆ Ioo a b :=
  Iff.rfl

/-- The open arc `(a, b)` is generic exactly when no anti-Stokes direction lies in
`(a + π / (2r), b - π / (2r))`. -/
theorem isGenericArc_iff_forall_not_isAntiStokes : IsGenericArc r ev a b ↔
    ∀ α ∈ Ioo (a + π / (2 * r)) (b - π / (2 * r)), ¬ IsAntiStokes r ev α := by
  refine forall_congr' fun α ↦ ?_
  have h : (0 : ℝ) ≤ π / (2 * r) := by positivity
  rw [Icc_subset_Ioo_iff (by linarith), lt_sub_iff_add_lt, ← lt_sub_iff_add_lt (a := α), ← mem_Ioo,
    imp_not_comm]

/-- An open arc contained in a generic arc is generic. -/
theorem IsGenericArc.mono {a' b' : ℝ} (h : IsGenericArc r ev a b) (ha : a ≤ a') (hb : b' ≤ b) :
    IsGenericArc r ev a' b' :=
  fun α hα hsub ↦ h α hα (hsub.trans (Ioo_subset_Ioo ha hb))

/-- Every arc is generic for a constant family. -/
theorem isGenericArc_of_forall_eq (h : ∀ i j, ev i = ev j) (a b : ℝ) : IsGenericArc r ev a b :=
  fun α hα ↦ absurd hα (not_isAntiStokes_of_forall_eq h α)

/-- Every open arc of length at most `π / r` is generic. -/
theorem isGenericArc_of_sub_le (ev : ι → ℂ) (h : b - a ≤ π / r) : IsGenericArc r ev a b := by
  refine isGenericArc_iff_forall_not_isAntiStokes.2 fun α hα ↦ ?_
  have : π / (2 * r) + π / (2 * r) = π / r := by ring
  linarith [hα.1, hα.2]

/-- The arc `(α - π / (2r), β + π / (2r))` is generic exactly when no anti-Stokes direction lies
strictly between `α` and `β`. If `α < β` are consecutive anti-Stokes directions, this is a
generic arc of length `β - α + π / r`, larger than `π / r`. -/
theorem isGenericArc_sub_add_iff {α β : ℝ} :
    IsGenericArc r ev (α - π / (2 * r)) (β + π / (2 * r)) ↔
      ∀ γ ∈ Ioo α β, ¬ IsAntiStokes r ev γ := by
  rw [isGenericArc_iff_forall_not_isAntiStokes, sub_add_cancel, add_sub_cancel_right]

/-- If `ev` takes two different values and `r ≠ 0`, then every generic arc has length at most
`2π / r`. -/
theorem IsGenericArc.sub_le (h : IsGenericArc r ev a b) (hr : r ≠ 0) {i j : ι}
    (hij : ev i ≠ ev j) : b - a ≤ 2 * π / r := by
  by_contra! hlt
  obtain ⟨α, hα, hst⟩ := exists_isAntiStokes_mem_Ioc hr hij (a + π / (2 * r))
  have h₁ : π / (2 * r) + π / (2 * r) = π / r := by ring
  have h₂ : 2 * π / r = π / r + π / r := by ring
  exact isGenericArc_iff_forall_not_isAntiStokes.1 h α ⟨hα.1, by linarith [hα.2]⟩ hst

/-! ### Uniformly generic arcs -/

/-- The open arc `(a, b)` is **uniformly generic** for the leading eigenvalues `ev u`, `u ∈ U`:
either the arc enlarged by some `ε > 0` on both sides is generic for every `u ∈ U`, or the leading
eigenvalues do not depend on `u ∈ U` and the arc is generic for them. -/
def IsUniformlyGenericArc (r : ℕ) (ev : P → ι → ℂ) (U : Set P) (a b : ℝ) : Prop :=
  (∃ ε > (0 : ℝ), ∀ u ∈ U, IsGenericArc r (ev u) (a - ε) (b + ε)) ∨
    ((∀ u ∈ U, ∀ v ∈ U, ev u = ev v) ∧ ∀ u ∈ U, IsGenericArc r (ev u) a b)

section Uniform

variable {ev : P → ι → ℂ} {U : Set P}

/-- The two ways in which an arc can be uniformly generic: with a margin, or for a family that is
constant on `U`. -/
theorem isUniformlyGenericArc_iff : IsUniformlyGenericArc r ev U a b ↔
    (∃ ε > (0 : ℝ), ∀ u ∈ U, IsGenericArc r (ev u) (a - ε) (b + ε)) ∨
      ((∀ u ∈ U, ∀ v ∈ U, ev u = ev v) ∧ ∀ u ∈ U, IsGenericArc r (ev u) a b) :=
  Iff.rfl

/-- A uniformly generic arc is generic for every parameter. -/
theorem IsUniformlyGenericArc.isGenericArc (h : IsUniformlyGenericArc r ev U a b) {u : P}
    (hu : u ∈ U) : IsGenericArc r (ev u) a b := by
  obtain ⟨ε, hε, h⟩ | ⟨-, h⟩ := h
  · exact (h u hu).mono (by linarith) (by linarith)
  · exact h u hu

/-- Uniform genericity passes to smaller arcs and smaller parameter sets. -/
theorem IsUniformlyGenericArc.mono {V : Set P} {a' b' : ℝ} (h : IsUniformlyGenericArc r ev U a b)
    (hV : V ⊆ U) (ha : a ≤ a') (hb : b' ≤ b) : IsUniformlyGenericArc r ev V a' b' := by
  obtain ⟨ε, hε, h⟩ | ⟨hc, h⟩ := h
  · exact .inl ⟨ε, hε, fun u hu ↦ (h u (hV hu)).mono (by linarith) (by linarith)⟩
  · exact .inr ⟨fun u hu v hv ↦ hc u (hV hu) v (hV hv), fun u hu ↦ (h u (hV hu)).mono ha hb⟩

/-- For a family that does not depend on the parameter, over a nonempty parameter set, uniformly
generic means generic. -/
@[simp]
theorem isUniformlyGenericArc_const_iff {ev : ι → ℂ} (hU : U.Nonempty) :
    IsUniformlyGenericArc r (fun _ ↦ ev) U a b ↔ IsGenericArc r ev a b :=
  ⟨fun h ↦ h.isGenericArc hU.some_mem, fun h ↦ .inr ⟨fun _ _ _ _ ↦ rfl, fun _ _ ↦ h⟩⟩

/-- Let the leading eigenvalues `ev u` be finitely many functions of `u`, continuous at `u₀`, and
suppose that eigenvalues that coincide at `u₀` coincide near `u₀`; this holds in particular when the
eigenvalues at `u₀` are distinct. If an arc is generic for `ev u₀`, then every arc `(a, b)` whose
ends lie strictly inside it is uniformly generic on a neighbourhood of `u₀`. -/
theorem exists_mem_nhds_isUniformlyGenericArc [Finite ι] [TopologicalSpace P] {u₀ : P}
    (hev : ∀ i, ContinuousAt (ev · i) u₀)
    (hcoll : ∀ i j, ev u₀ i = ev u₀ j → ∀ᶠ u in 𝓝 u₀, ev u i = ev u j) {a' b' : ℝ}
    (hgen : IsGenericArc r (ev u₀) a' b') (ha : a' < a) (hb : b < b') :
    ∃ V ∈ 𝓝 u₀, IsUniformlyGenericArc r ev V a b := by
  obtain ⟨ε, hε, hεa, hεb⟩ : ∃ ε > 0, a' < a - ε ∧ b + ε < b' :=
    ⟨min (a - a') (b' - b) / 2, half_pos (lt_min (sub_pos.2 ha) (sub_pos.2 hb)),
      by linarith [min_le_left (a - a') (b' - b)], by linarith [min_le_right (a - a') (b' - b)]⟩
  set K : Set ℝ := Icc (a - ε + π / (2 * r)) (b + ε - π / (2 * r))
  -- near `u₀`, no direction of the compact arc `K` is anti-Stokes for the pair `(i, j)`
  have key (i j : ι) : ∀ᶠ u in 𝓝 u₀, ∀ α ∈ K, ev u i ≠ ev u j →
      ((ev u i - ev u j) * cexp (-(r * α * I))).im ≠ 0 := by
    by_cases hij : ev u₀ i = ev u₀ j
    · exact (hcoll i j hij).mono fun u hu α _ h ↦ absurd hu h
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun α hα ↦ ?_
    have hne : ((ev u₀ i - ev u₀ j) * cexp (-(r * α * I))).im ≠ 0 := fun h ↦
      isGenericArc_iff_forall_not_isAntiStokes.1 hgen α ⟨by linarith [hα.1], by linarith [hα.2]⟩
        (isAntiStokes_iff_im_eq_zero.2 ⟨i, j, hij, h⟩)
    have : ContinuousAt (fun p : P × ℝ ↦ ev p.1 i) (u₀, α) :=
      ContinuousAt.fst'' (f := (ev · i)) (hev i)
    have : ContinuousAt (fun p : P × ℝ ↦ ev p.1 j) (u₀, α) :=
      ContinuousAt.fst'' (f := (ev · j)) (hev j)
    have hcont : ContinuousAt
        (fun p : P × ℝ ↦ ((ev p.1 i - ev p.1 j) * cexp (-(r * p.2 * I))).im) (u₀, α) := by
      fun_prop
    exact (hcont.eventually_ne hne).mono fun p hp _ ↦ hp
  refine ⟨_, eventually_all.2 fun i ↦ eventually_all.2 (key i), .inl ⟨ε, hε, fun u hu ↦ ?_⟩⟩
  refine isGenericArc_iff_forall_not_isAntiStokes.2 fun α hα hst ↦ ?_
  obtain ⟨i, j, hij, h⟩ := isAntiStokes_iff_im_eq_zero.1 hst
  exact hu i j α (Ioo_subset_Icc_self hα) hij h

end Uniform

/-! ### Two examples -/

/-- For the eigenvalues `(0, 1 + u / 2)`, which do not collide on the unit disc of parameters, the
arc `(-π / 6, 7π / 6)`, of length `4π / 3`, is uniformly generic. -/
theorem isUniformlyGenericArc_noCollision :
    IsUniformlyGenericArc 1 (fun u : ℂ ↦ ![0, 1 + u / 2]) (Metric.ball 0 1) (-(π / 6))
      (7 * π / 6) := by
  -- the anti-Stokes directions are at distance less than `π / 6` from `ℤπ`, so `ε = π / 6` works
  refine .inl ⟨π / 6, by positivity, fun u hu ↦ ?_⟩
  refine isGenericArc_iff_forall_not_isAntiStokes.2 fun α hα hst ↦ ?_
  have hsin : 1 / 2 < Real.sin α := by
    rw [← Real.cos_pi_div_three, ← Real.cos_sub_pi_div_two, ← Real.cos_abs (α - π / 2)]
    push_cast at hα
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
      (abs_lt.2 ⟨by linarith [hα.1], by linarith [hα.2]⟩)
  have him : (1 + u.re / 2) * Real.sin α = u.im / 2 * Real.cos α := by
    obtain ⟨i, j, hij, h⟩ := isAntiStokes_iff_im_eq_zero.1 hst
    have he : cexp (-(α * I)) = Real.cos α - Real.sin α * I := by
      rw [← neg_mul, exp_mul_I, Complex.cos_neg, Complex.sin_neg, ofReal_cos, ofReal_sin]
      ring
    fin_cases i <;> fin_cases j <;> simp [he, -ofReal_cos, -ofReal_sin] at hij h <;> linarith
  have hnorm : u.re ^ 2 + u.im ^ 2 < 1 := by
    rw [sq, sq, ← normSq_apply, ← Complex.sq_norm]
    exact pow_lt_one₀ (norm_nonneg u) (by simpa using hu) two_ne_zero
  have hsq : Real.sin α ^ 2 * ((2 + u.re) ^ 2 + u.im ^ 2) = u.im ^ 2 := by
    linear_combination (4 * (1 + u.re / 2) * Real.sin α + 2 * u.im * Real.cos α) * him +
      u.im ^ 2 * Real.sin_sq_add_cos_sq α
  have hpos : 0 < (2 + u.re) ^ 2 + u.im ^ 2 := by nlinarith [sq_nonneg u.im]
  have hsin' : 1 / 4 < Real.sin α ^ 2 := by nlinarith
  nlinarith [mul_lt_mul_of_pos_right hsin' hpos, sq_nonneg (2 * u.re + 1)]

/-- For the eigenvalues `(0, u)`, which collide at `u = 0`, the arc `(-π / 6, 7π / 6)` is not
uniformly generic on the unit disc of parameters: at `u = -i / 2` it contains the Stokes arc
`[0, π]` of the anti-Stokes direction `π / 2`. -/
theorem not_isUniformlyGenericArc_collision :
    ¬ IsUniformlyGenericArc 1 (fun u : ℂ ↦ ![0, u]) (Metric.ball 0 1) (-(π / 6)) (7 * π / 6) := by
  intro h
  have hu : (-I / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by norm_num
  refine isGenericArc_iff_forall_not_isAntiStokes.1 (h.isGenericArc hu) (π / 2) ?_
    (isAntiStokes_iff_im_eq_zero.2 ⟨1, 0, ?_, ?_⟩)
  · constructor <;> push_cast <;> linarith [Real.pi_pos]
  · simp
  · simp [Complex.exp_neg, exp_pi_div_two_mul_I]

end TauCeti
