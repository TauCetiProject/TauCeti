/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import TauCeti.Topology.EMetricSpace.RVariation.Basic
import TauCeti.Analysis.MeanInequalities
import TauCeti.Topology.EMetricSpace.RVariation.Continuity

/-!
# Controls

A *control* on a set `s` of a partially ordered topological space is a function
`ω : α → α → ℝ≥0`, superadditive (`ω a b + ω b c ≤ ω a c` for `a ≤ b ≤ c` in `s`), vanishing on
the diagonal and continuous on the ordered pairs of `s` (P. Friz and N. Victoir, *Multidimensional
Stochastic Processes as Rough Paths*, CUP 2010, Definition 1.6, p. 22; T. Lyons, M. Caruana and
T. Lévy, *Differential Equations Driven by Rough Paths*, LNM 1908, Definition 1.9, p. 7).

Controls measure the regularity of paths: a control `ω` controls the `p`-variation of a path `X`
in a metric space when `d(X s, X t) ^ p ≤ ω s t` for all `s ≤ t`. By superadditivity, this bound
on increments bounds the `p`-th power of the `p`-variation of `X` on every interval `[s, t]` by
`ω s t`, which is how `p`-variation regularity enters the estimates for Young integrals and rough
paths. The basic example is `(s, t) ↦ ‖X‖_{p, [s, t]} ^ p`, the `p`-th power of the `p`-variation
of a continuous path `X` of finite `p`-variation.

The structure `ControlOn` and the power `ControlOn.rpow` follow the shape of Mathlib PR
[#38053](https://github.com/leanprover-community/mathlib4/pull/38053) by Nikolas Tapia.

## Main definitions

* `TauCeti.ControlOn α s`: the controls on `s`.
* `TauCeti.ControlOn.length s`: the control `(a, b) ↦ b - a` on a set of reals.
* `TauCeti.ControlOn.rpow ω θ`: the power `ω ^ θ`, `θ ≥ 1`, of a control.
* `TauCeti.ControlOn.rpowMulRpow ω₁ ω₂ a b`: the product `ω₁ ^ a * ω₂ ^ b`, `a, b ≥ 0`,
  `a + b ≥ 1`, of two controls.
* the sum `ω₁ + ω₂` of two controls.
* `TauCeti.ControlOn.rEVariationOn`: the control
  `(s, t) ↦ (rEVariationOn r X (Icc s t) ^ r.toReal).toNNReal` associated to a continuous path of
  finite `r`-variation on `[a, b]`, `0 < r < ∞`.

## Main results

* `TauCeti.ControlOn.toFun_le_toFun_right`, `TauCeti.ControlOn.toFun_le_toFun_left`,
  `TauCeti.ControlOn.toFun_le_toFun_of_le`: a control is monotone under enlarging the interval.
* `TauCeti.ControlOn.sum_toFun_le`: along a monotone sequence in `s`, the control of the pieces
  sums to at most the control of the whole.
* `TauCeti.rEVariationOn_inv_le_of_controlOn`: if `d(f x, f y) ≤ C ω(x, y) ^ α` on `[a, b]`, then
  the `1/α`-variation of `f` on `[a, b]` is at most `C ω(a, b) ^ α`.
  `TauCeti.rEVariationOn_inv_le_of_norm_sub_le_controlOn` is the version for a real-valued norm
  bound in a seminormed group.
* `TauCeti.rEVariationOn_inv_le_of_holderOnWith`: an `α`-Hölder path with constant `C` on
  `[a, b]`, `α > 0`, has `1/α`-variation at most `C (b - a) ^ α`.
* `TauCeti.ControlOn.coe_rEVariationOn_toFun` and `TauCeti.exists_controlOn_rEVariationOn`: the
  `p`-th power of the `p`-variation of a continuous path of finite `p`-variation on `[a, b]`,
  `0 < p`, is a control (Friz–Victoir, Proposition 5.8, p. 80).

The powers with exponent `≥ 1`, the sums, the products `ω₁ ^ a * ω₂ ^ b` with `a + b ≥ 1` and the
length `(s, t) ↦ t - s` follow Friz–Victoir, Exercise 1.9, p. 22; the product is superadditive by
Hölder's inequality for two terms. The variation control `ControlOn.rEVariationOn` is
Friz–Victoir, Proposition 5.8, p. 80.
-/

public section

noncomputable section

namespace TauCeti

open Set Topology
open scoped NNReal ENNReal

/-- A control on `s`: a function of two variables, continuous on the ordered pairs of `s`,
vanishing on the diagonal and superadditive on `s`. -/
@[ext]
structure ControlOn (α : Type*) [PartialOrder α] [TopologicalSpace α] (s : Set α) where
  /-- The underlying two-variable function. -/
  toFun : α → α → ℝ≥0
  /-- Superadditivity on `s`. -/
  superadd ⦃a⦄ (_ : a ∈ s) ⦃b⦄ (_ : b ∈ s) ⦃c⦄ (_ : c ∈ s) :
    a ≤ b → b ≤ c → toFun a b + toFun b c ≤ toFun a c
  /-- The diagonal vanishes. -/
  zero_diag ⦃a⦄ : toFun a a = 0
  /-- Continuity on the ordered pairs of `s`. -/
  continuous : ContinuousOn (fun p : α × α ↦ toFun p.1 p.2) {p | p ∈ s ×ˢ s ∧ p.1 ≤ p.2}

namespace ControlOn

variable {α : Type*} [PartialOrder α] [TopologicalSpace α] {s : Set α}

/-- A control grows when the right endpoint moves to the right. -/
theorem toFun_le_toFun_right (ω : ControlOn α s) {a b c : α} (ha : a ∈ s) (hb : b ∈ s)
    (hc : c ∈ s) (hab : a ≤ b) (hbc : b ≤ c) : ω.toFun a b ≤ ω.toFun a c :=
  le_self_add.trans (ω.superadd ha hb hc hab hbc)

/-- A control grows when the left endpoint moves to the left. -/
theorem toFun_le_toFun_left (ω : ControlOn α s) {a b c : α} (ha : a ∈ s) (hb : b ∈ s)
    (hc : c ∈ s) (hab : a ≤ b) (hbc : b ≤ c) : ω.toFun b c ≤ ω.toFun a c :=
  le_add_self.trans (ω.superadd ha hb hc hab hbc)

/-- A control on a subinterval is at most the control on the whole interval: for `a ≤ x ≤ y ≤ b`
in `s`, `ω(x, y) ≤ ω(a, b)`. -/
theorem toFun_le_toFun_of_le (ω : ControlOn α s) {a x y b : α} (ha : a ∈ s) (hx : x ∈ s)
    (hy : y ∈ s) (hb : b ∈ s) (hax : a ≤ x) (hxy : x ≤ y) (hyb : y ≤ b) :
    ω.toFun x y ≤ ω.toFun a b :=
  (ω.toFun_le_toFun_left ha hx hy hax hxy).trans
    (ω.toFun_le_toFun_right ha hy hb (hax.trans hxy) hyb)

/-- Along a monotone sequence `u` in `s`, the sum of the control over the pieces
`[u i, u (i + 1)]`, `i < n`, is at most the control over `[u 0, u n]`. -/
theorem sum_toFun_le (ω : ControlOn α s) {u : ℕ → α} (hu : Monotone u) (us : ∀ i, u i ∈ s)
    (n : ℕ) : ∑ i ∈ Finset.range n, ω.toFun (u i) (u (i + 1)) ≤ ω.toFun (u 0) (u n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact (add_le_add_left ih _).trans
      (ω.superadd (us 0) (us n) (us (n + 1)) (hu n.zero_le) (hu n.le_succ))

/-- The sum of two controls is a control. -/
instance : Add (ControlOn α s) where
  add ω₁ ω₂ :=
    { toFun := fun a b ↦ ω₁.toFun a b + ω₂.toFun a b
      superadd := fun _ ha _ hb _ hc hab hbc ↦ by
        rw [add_add_add_comm]
        exact add_le_add (ω₁.superadd ha hb hc hab hbc) (ω₂.superadd ha hb hc hab hbc)
      zero_diag := fun a ↦ by rw [ω₁.zero_diag, ω₂.zero_diag, add_zero]
      continuous := ω₁.continuous.add ω₂.continuous }

@[simp]
theorem add_toFun (ω₁ ω₂ : ControlOn α s) (a b : α) :
    (ω₁ + ω₂).toFun a b = ω₁.toFun a b + ω₂.toFun a b :=
  rfl

/-- The power `ω ^ θ` of a control `ω` with exponent `θ ≥ 1` is a control. -/
def rpow (ω : ControlOn α s) (θ : ℝ) (hθ : 1 ≤ θ) : ControlOn α s where
  toFun a b := ω.toFun a b ^ θ
  superadd _ ha _ hb _ hc hab hbc := (NNReal.add_rpow_le_rpow_add _ _ hθ).trans
    (NNReal.rpow_le_rpow (ω.superadd ha hb hc hab hbc) (by linarith))
  zero_diag a := by rw [ω.zero_diag, NNReal.zero_rpow (by linarith)]
  continuous := (NNReal.continuous_rpow_const (by linarith)).comp_continuousOn ω.continuous

@[simp]
theorem rpow_toFun (ω : ControlOn α s) (θ : ℝ) (hθ : 1 ≤ θ) (a b : α) :
    (ω.rpow θ hθ).toFun a b = ω.toFun a b ^ θ :=
  (rfl)

/-- The product `ω₁ ^ a * ω₂ ^ b` of two controls with exponents `a, b ≥ 0`, `a + b ≥ 1`, is a
control. -/
def rpowMulRpow (ω₁ ω₂ : ControlOn α s) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 1 ≤ a + b) : ControlOn α s where
  toFun x y := ω₁.toFun x y ^ a * ω₂.toFun x y ^ b
  superadd x hx y hy z hz hxy hyz := by
    have hθ : 0 < a + b := by linarith
    have hpow (u v : ℝ≥0) :
        u ^ a * v ^ b = (u ^ (a / (a + b)) * v ^ (b / (a + b))) ^ (a + b) := by
      rw [NNReal.mul_rpow, ← NNReal.rpow_mul, ← NNReal.rpow_mul, div_mul_cancel₀ _ hθ.ne',
        div_mul_cancel₀ _ hθ.ne']
    rw [hpow, hpow, hpow]
    refine (NNReal.add_rpow_le_rpow_add _ _ hab).trans (NNReal.rpow_le_rpow ?_ hθ.le)
    have hmean :
        ω₁.toFun x y ^ (a / (a + b)) * ω₂.toFun x y ^ (b / (a + b)) +
          ω₁.toFun y z ^ (a / (a + b)) * ω₂.toFun y z ^ (b / (a + b)) ≤
        (ω₁.toFun x y + ω₁.toFun y z) ^ (a / (a + b)) *
          (ω₂.toFun x y + ω₂.toFun y z) ^ (b / (a + b)) := by
      rw [← NNReal.coe_le_coe]
      push_cast
      simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using
        Real.prod_rpow_add_prod_rpow_le_prod_add_rpow Finset.univ
          (w := ![a / (a + b), b / (a + b)])
          (a := ![(ω₁.toFun x y : ℝ), (ω₂.toFun x y : ℝ)])
          (b := ![(ω₁.toFun y z : ℝ), (ω₂.toFun y z : ℝ)])
          (by intro i _; fin_cases i <;> simp [div_nonneg ha hθ.le, div_nonneg hb hθ.le])
          (by simp [Fin.sum_univ_two, ← add_div, hθ.ne'])
          (by intro i _; fin_cases i <;> simp)
          (by intro i _; fin_cases i <;> simp)
    refine hmean.trans ?_
    gcongr
    · exact ω₁.superadd hx hy hz hxy hyz
    · exact ω₂.superadd hx hy hz hxy hyz
  zero_diag x := by
    rcases ha.eq_or_lt with rfl | ha
    · rw [ω₂.zero_diag, NNReal.zero_rpow (by linarith), mul_zero]
    · rw [ω₁.zero_diag, NNReal.zero_rpow ha.ne', zero_mul]
  continuous := ((NNReal.continuous_rpow_const ha).comp_continuousOn ω₁.continuous).mul
    ((NNReal.continuous_rpow_const hb).comp_continuousOn ω₂.continuous)

@[simp]
theorem rpowMulRpow_toFun (ω₁ ω₂ : ControlOn α s) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 1 ≤ a + b) (x y : α) :
    (ω₁.rpowMulRpow ω₂ ha hb hab).toFun x y = ω₁.toFun x y ^ a * ω₂.toFun x y ^ b :=
  (rfl)

/-- The length control `(a, b) ↦ b - a` on a set of reals. -/
def length (s : Set ℝ) : ControlOn ℝ s where
  toFun a b := Real.toNNReal (b - a)
  superadd _ _ _ _ _ _ hab hbc := by
    rw [← Real.toNNReal_add (sub_nonneg.2 hab) (sub_nonneg.2 hbc)]
    exact (congrArg Real.toNNReal (by ring)).le
  zero_diag a := by simp
  continuous := (continuous_real_toNNReal.comp (continuous_snd.sub continuous_fst)).continuousOn

@[simp]
theorem length_toFun (s : Set ℝ) (a b : ℝ) : (length s).toFun a b = Real.toNNReal (b - a) :=
  (rfl)

section RVariation

variable {α E : Type*} [LinearOrder α] [TopologicalSpace α] [OrderTopology α] [DenselyOrdered α]
  [TopologicalSpace E] [WeakPseudoEMetricSpace E]

/-- The control `(s, t) ↦ (rEVariationOn r X (Icc s t) ^ r.toReal).toNNReal` associated to a
continuous path `X` of finite `r`-variation on `[a, b]` with `0 < r < ∞` (Friz–Victoir,
Proposition 5.8, p. 80). -/
def rEVariationOn {a b : α} {r : ℝ≥0∞} (hr : r ≠ 0) (hr' : r ≠ ⊤) {X : α → E}
    (hX : ContinuousOn X (Icc a b)) (hfin : TauCeti.rEVariationOn r X (Icc a b) ≠ ⊤) :
    ControlOn α (Icc a b) where
  toFun s t := (TauCeti.rEVariationOn r X (Icc s t) ^ r.toReal).toNNReal
  superadd x hx y hy z hz hxy hyz := by
    have hrpos : 0 < r.toReal := ENNReal.toReal_pos hr hr'
    have hfin' {u v : α} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) :
        TauCeti.rEVariationOn r X (Icc u v) ^ r.toReal ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg hrpos.le
        (ne_top_of_le_ne_top hfin (rEVariationOn.mono r X (Icc_subset_Icc hu.1 hv.2)))
    rw [← ENNReal.toNNReal_add (hfin' hx hy) (hfin' hy hz)]
    exact ENNReal.toNNReal_mono (hfin' hx hz) (rEVariationOn.rpow_Icc_add_Icc_le hr hr' X hxy hyz)
  zero_diag x := by
    simp [ENNReal.zero_rpow_of_pos (ENNReal.toReal_pos hr hr')]
  continuous := by
    have hrpos : 0 < r.toReal := ENNReal.toReal_pos hr hr'
    refine ENNReal.continuousOn_toNNReal.comp
      (continuousOn_rEVariationOn_rpow_Icc hr hr' hX hfin) ?_
    rintro ⟨s, t⟩ ⟨⟨hs, ht⟩, _⟩
    exact ENNReal.rpow_ne_top_of_nonneg hrpos.le
      (ne_top_of_le_ne_top hfin (rEVariationOn.mono r X (Icc_subset_Icc hs.1 ht.2)))

@[simp]
theorem rEVariationOn_toFun {a b : α} {r : ℝ≥0∞} (hr : r ≠ 0) (hr' : r ≠ ⊤) {X : α → E}
    (hX : ContinuousOn X (Icc a b)) (hfin : TauCeti.rEVariationOn r X (Icc a b) ≠ ⊤) (s t : α) :
    (ControlOn.rEVariationOn hr hr' hX hfin).toFun s t =
      (TauCeti.rEVariationOn r X (Icc s t) ^ r.toReal).toNNReal :=
  (rfl)

/-- On `[a, b]`, the `ℝ≥0∞`-cast value of `ControlOn.rEVariationOn` equals
`rEVariationOn r X (Icc s t) ^ r.toReal`. -/
theorem coe_rEVariationOn_toFun {a b : α} {r : ℝ≥0∞} (hr : r ≠ 0) (hr' : r ≠ ⊤) {X : α → E}
    (hX : ContinuousOn X (Icc a b)) (hfin : TauCeti.rEVariationOn r X (Icc a b) ≠ ⊤)
    {s t : α} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    (((ControlOn.rEVariationOn hr hr' hX hfin).toFun s t : ℝ≥0) : ℝ≥0∞) =
      TauCeti.rEVariationOn r X (Icc s t) ^ r.toReal := by
  have hrpos : 0 < r.toReal := ENNReal.toReal_pos hr hr'
  rw [rEVariationOn_toFun, ENNReal.coe_toNNReal]
  exact ENNReal.rpow_ne_top_of_nonneg hrpos.le
    (ne_top_of_le_ne_top hfin (rEVariationOn.mono r X (Icc_subset_Icc hs.1 ht.2)))

end RVariation

end ControlOn

/-- **A path controlled by a control has finite variation.** Let `ω` be a control on `[a, b]`,
`α > 0` and `C ∈ [0, ∞]`. If `edist (f y) (f x) ≤ C ω(x, y) ^ α` for `a ≤ x ≤ y ≤ b`, then the
`1/α`-variation of `f` on `[a, b]` is at most `C ω(a, b) ^ α`. With `ω` the length control this
is the bound for Hölder paths; with `C = 1` and `α = 1/p` it says that a path whose increments
satisfy `d(f x, f y) ^ p ≤ ω(x, y)` has `p`-th power of its `p`-variation at most `ω(a, b)`. -/
theorem rEVariationOn_inv_le_of_controlOn {ι E : Type*} [LinearOrder ι] [TopologicalSpace ι]
    [EDist E] {a b : ι} (ω : ControlOn ι (Icc a b)) {α : ℝ≥0} (hα : 0 < α) {C : ℝ≥0∞}
    {f : ι → E}
    (hf : ∀ x y, a ≤ x → x ≤ y → y ≤ b →
      edist (f y) (f x) ≤ C * (ω.toFun x y : ℝ≥0∞) ^ (α : ℝ)) :
    rEVariationOn ((α⁻¹ : ℝ≥0) : ℝ≥0∞) f (Icc a b) ≤ C * (ω.toFun a b : ℝ≥0∞) ^ (α : ℝ) := by
  have hα' : (0 : ℝ) < α := hα
  have hr0 : ((α⁻¹ : ℝ≥0) : ℝ≥0∞) ≠ 0 := by simpa using hα.ne'
  rw [rEVariationOn_le_iff hr0 ENNReal.coe_ne_top]
  intro n u hu us
  rw [ENNReal.coe_toReal, NNReal.coe_inv, inv_inv]
  -- Each increment contributes at most `C ^ (1/α) ω(u i, u (i + 1))`.
  have hterm (i : ℕ) : edist (f (u (i + 1))) (f (u i)) ^ (α : ℝ)⁻¹ ≤
      C ^ (α : ℝ)⁻¹ * (ω.toFun (u i) (u (i + 1)) : ℝ≥0∞) := by
    calc edist (f (u (i + 1))) (f (u i)) ^ (α : ℝ)⁻¹
        ≤ (C * (ω.toFun (u i) (u (i + 1)) : ℝ≥0∞) ^ (α : ℝ)) ^ (α : ℝ)⁻¹ := by
          exact ENNReal.rpow_le_rpow (hf _ _ (us i).1 (hu i.le_succ) (us (i + 1)).2)
            (inv_nonneg.2 hα'.le)
      _ = C ^ (α : ℝ)⁻¹ * (ω.toFun (u i) (u (i + 1)) : ℝ≥0∞) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hα'.le), ← ENNReal.rpow_mul,
            mul_inv_cancel₀ hα'.ne', ENNReal.rpow_one]
  -- By superadditivity, the pieces sum to at most `ω(a, b)`.
  have hsum : ∑ i ∈ Finset.range n, (ω.toFun (u i) (u (i + 1)) : ℝ≥0∞) ≤ ω.toFun a b := by
    rw [← ENNReal.ofNNReal_finsetSum, ENNReal.coe_le_coe]
    have hab : a ≤ b := (us 0).1.trans (us 0).2
    exact (ω.sum_toFun_le hu us n).trans (ω.toFun_le_toFun_of_le (left_mem_Icc.2 hab) (us 0)
      (us n) (right_mem_Icc.2 hab) (us 0).1 (hu n.zero_le) (us n).2)
  calc (∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) ^ (α : ℝ)⁻¹) ^ (α : ℝ)
      ≤ (C ^ (α : ℝ)⁻¹ * (ω.toFun a b : ℝ≥0∞)) ^ (α : ℝ) := by
        refine ENNReal.rpow_le_rpow ?_ hα'.le
        refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans ?_
        rw [← Finset.mul_sum]
        gcongr
    _ = C * (ω.toFun a b : ℝ≥0∞) ^ (α : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hα'.le, ← ENNReal.rpow_mul, inv_mul_cancel₀ hα'.ne',
          ENNReal.rpow_one]


/-- **A path controlled in norm has finite variation.** Let `ω` be a control on `[a, b]`, `α > 0`
and `C ∈ ℝ`. If `‖f y - f x‖ ≤ C ω(x, y) ^ α` for `a ≤ x ≤ y ≤ b`, then the `1/α`-variation of
`f` on `[a, b]` is at most `C ω(a, b) ^ α`. This is `TauCeti.rEVariationOn_inv_le_of_controlOn`
for a real-valued bound in a seminormed group. -/
theorem rEVariationOn_inv_le_of_norm_sub_le_controlOn {ι E : Type*} [LinearOrder ι]
    [TopologicalSpace ι] [SeminormedAddCommGroup E] {a b : ι} (ω : ControlOn ι (Icc a b))
    {α : ℝ≥0} (hα : 0 < α) {C : ℝ} {f : ι → E}
    (hf : ∀ x y, a ≤ x → x ≤ y → y ≤ b → ‖f y - f x‖ ≤ C * (ω.toFun x y : ℝ) ^ (α : ℝ)) :
    rEVariationOn ((α⁻¹ : ℝ≥0) : ℝ≥0∞) f (Icc a b) ≤
      ENNReal.ofReal C * (ω.toFun a b : ℝ≥0∞) ^ (α : ℝ) := by
  refine rEVariationOn_inv_le_of_controlOn ω hα fun x y hx hxy hy ↦ ?_
  rw [edist_dist, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_rpow_of_nonneg (ω.toFun x y).coe_nonneg α.coe_nonneg,
    ← ENNReal.ofReal_mul' (by positivity)]
  exact ENNReal.ofReal_le_ofReal (hf x y hx hxy hy)

/-- **Hölder paths have finite variation.** An `α`-Hölder path `X` with constant `C` on `[a, b]`,
`α > 0`, has `1/α`-variation on `[a, b]` at most `C (b - a) ^ α`. This is
`TauCeti.rEVariationOn_inv_le_of_controlOn` for the length control. -/
theorem rEVariationOn_inv_le_of_holderOnWith {E : Type*} [PseudoEMetricSpace E] {a b : ℝ}
    {C α : ℝ≥0} (hα : 0 < α) {X : ℝ → E} (hX : HolderOnWith C α X (Icc a b)) :
    rEVariationOn ((α⁻¹ : ℝ≥0) : ℝ≥0∞) X (Icc a b) ≤ C * ENNReal.ofReal ((b - a) ^ (α : ℝ)) := by
  refine (rEVariationOn_inv_le_of_controlOn (ControlOn.length (Icc a b)) hα (C := C)
    fun x y hx hxy hy ↦ ?_).trans ?_
  · have h := hX y ⟨hx.trans hxy, hy⟩ x ⟨hx, hxy.trans hy⟩
    rw [edist_dist, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hxy)] at h
    rwa [ControlOn.length_toFun, ENNReal.ofNNReal_toNNReal]
  · rcases le_or_gt a b with hab | hab
    · rw [ControlOn.length_toFun, ENNReal.ofNNReal_toNNReal,
        ENNReal.ofReal_rpow_of_nonneg (sub_nonneg.2 hab) α.coe_nonneg]
    · rw [ControlOn.length_toFun, Real.toNNReal_of_nonpos (sub_nonpos.2 hab.le),
        ENNReal.coe_zero, ENNReal.zero_rpow_of_pos (by exact_mod_cast hα), mul_zero]
      exact zero_le

/-- **Variation is a control** (Friz–Victoir, Proposition 5.8, p. 80): for `0 < p` and a
continuous path `X` of finite `p`-variation on `[a, b]`, there is a control `ω` on `[a, b]`
whose values on `[a, b]` coincide with `rEVariationOn (ENNReal.ofReal p) X (Icc s t) ^ p`. -/
theorem exists_controlOn_rEVariationOn {α E : Type*} [LinearOrder α] [TopologicalSpace α]
    [OrderTopology α] [DenselyOrdered α] [TopologicalSpace E] [WeakPseudoEMetricSpace E]
    {a b : α} {p : ℝ} (hp : 0 < p)
    {X : α → E} (hX : ContinuousOn X (Icc a b))
    (hfin : rEVariationOn (ENNReal.ofReal p) X (Icc a b) ≠ ⊤) :
    ∃ ω : ControlOn α (Icc a b), ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      ((ω.toFun s t : ℝ≥0) : ℝ≥0∞) = rEVariationOn (ENNReal.ofReal p) X (Icc s t) ^ p := by
  have hr : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  refine ⟨ControlOn.rEVariationOn hr ENNReal.ofReal_ne_top hX hfin, fun s hs t ht ↦ ?_⟩
  simpa [ENNReal.toReal_ofReal hp.le] using
    ControlOn.coe_rEVariationOn_toFun hr ENNReal.ofReal_ne_top hX hfin hs ht

end TauCeti
