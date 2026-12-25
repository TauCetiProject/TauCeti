/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import TauCeti.Data.Matrix.BirkhoffContraction
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.Log.BirkhoffCrossRatio
import TauCeti.Geometry.Convex.Cone.Basic
import Mathlib.Tactic.Module

/-!
# Hilbert's projective metric on a cone and Birkhoff's contraction theorem

Let `C` be a pointed convex cone in a real vector space `V`, ordering `V` by `f ≤ g` when
`g - f ∈ C`. Two vectors `f` and `g` are *comparable* when `a • f ≤ g ≤ b • f` for some
`0 < a ≤ b`, and **Hilbert's projective metric** of `C` is
`PointedCone.hilbertProjectiveDist C f g = inf log (b / a)` over all such pairs, with value `⊤`
when `f` and `g` are incomparable. For a closed cone without lines and comparable `f ≠ 0` in `C`
the infimum is attained (`PointedCone.exists_eq_hilbertProjectiveDist`). An attaining pair is
then necessarily `a = α(f, g) = sup {a | a • f ≤ g}` and `b = β(f, g) = inf {b | g ≤ b • f}`,
since every comparison has `a ≤ α(f, g)` and `β(f, g) ≤ b`; so the distance is the classical
`log (β / α)`.

The distance is symmetric, satisfies the triangle inequality, and is unchanged when either
argument is multiplied by a positive scalar, so it is a distance between rays. For a closed cone
without lines it vanishes exactly on pairs lying on one ray
(`PointedCone.hilbertProjectiveDist_eq_zero_iff`). On strictly positive vectors of `ι → ℝ` with
the nonnegative orthant as cone it is the classical
`log (max_i (g i / f i) / min_i (g i / f i))`, that is `TauCeti.hilbertProjectiveDist f g`
(`PointedCone.nonneg_hilbertProjectiveDist_eq_ofReal`).

**Birkhoff's contraction theorem** (`PointedCone.birkhoff_contraction`) says that a linear map `T`
sending a cone `C₁` into a cone `C₂` without lines, whose images of nonzero elements of `C₁` lie
within Hilbert distance `Δ` of one another, contracts the distance by `tanh (Δ / 4)`. It is proved
in the order form of Liverani, which uses no topology: if `a • f ≤ g ≤ b • f` with `a > 0` and
`f ∈ C₁`, then `a' • T f ≤ T g ≤ b' • T f` with `a' > 0` and
`log (b' / a') ≤ tanh (Δ / 4) * log (b / a)`. The proof applies the order bound to the two
elements `g - a • f` and `b • f - g` of `C₁`, which reduces the claim to the two-dimensional
cross-ratio inequality `TauCeti.log_birkhoff_cross_ratio_le`. Taking infima gives the metric form
`PointedCone.hilbertProjectiveDist_map_le`. Cones of this kind, such as cones of positive functions
with a bounded logarithmic derivative, are how the spectral gap of a positive transfer operator is
proved.

## Main definitions

* `PointedCone.hilbertProjectiveDist C f g`: Hilbert's projective metric of a cone, valued in
  `ℝ≥0∞`.

## Main results

* `PointedCone.hilbertProjectiveDist_comm`, `PointedCone.hilbertProjectiveDist_triangle`,
  `PointedCone.hilbertProjectiveDist_smul_left` and `PointedCone.hilbertProjectiveDist_smul_right`:
  symmetry, the triangle inequality and invariance under positive scaling.
* `PointedCone.exists_eq_hilbertProjectiveDist`: in a closed cone without lines the defining
  infimum is attained.
* `PointedCone.hilbertProjectiveDist_eq_zero_iff`: in a closed cone without lines the distance
  from `f` to `g` vanishes exactly when `g` is a positive multiple of `f`.
* `PointedCone.nonneg_hilbertProjectiveDist_eq_ofReal`: agreement with
  `TauCeti.hilbertProjectiveDist` on strictly positive vectors.
* `PointedCone.birkhoff_contraction`: Birkhoff's contraction theorem in order form.
* `PointedCone.hilbertProjectiveDist_map_le`: Birkhoff's contraction theorem in metric form.

## References

* G. Birkhoff, *Extensions of Jentzsch's theorem*, Trans. Amer. Math. Soc. 85 (1957), 219--227.
* C. Liverani, *Decay of correlations*, Ann. of Math. 142 (1995), 239--301, §1: the projective
  metric and Theorem 1.1, with its footnote on the absence of topology.
* P. J. Bushell, *Hilbert's metric and positive contraction mappings in a Banach space*,
  Arch. Rational Mech. Anal. 52 (1973), 330--338.
-/

public section

open Real Filter Topology
open scoped ENNReal

namespace PointedCone

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-! ### Hilbert's projective metric -/

/-- **Hilbert's projective metric** of a cone `C`: the infimum of `log (b / a)` over all
`0 < a ≤ b` with `g - a • f ∈ C` and `b • f - g ∈ C`, that is `a • f ≤ g ≤ b • f` in the order
of `C`. Its value is `⊤` when no such pair exists, that is when `f` and `g` are incomparable. -/
noncomputable def hilbertProjectiveDist (C : PointedCone ℝ V) (f g : V) : ℝ≥0∞ :=
  ⨅ (a : ℝ) (b : ℝ) (_ : 0 < a ∧ a ≤ b ∧ g - a • f ∈ C ∧ b • f - g ∈ C),
    ENNReal.ofReal (log (b / a))

variable {C : PointedCone ℝ V} {f g h : V}

/-- The defining formula of Hilbert's projective metric of a cone. -/
theorem hilbertProjectiveDist_def (C : PointedCone ℝ V) (f g : V) :
    C.hilbertProjectiveDist f g =
      ⨅ (a : ℝ) (b : ℝ) (_ : 0 < a ∧ a ≤ b ∧ g - a • f ∈ C ∧ b • f - g ∈ C),
        ENNReal.ofReal (log (b / a)) :=
  -- `(rfl)` rather than `rfl`: this lemma is the supported unfolding interface, so the body of
  -- `hilbertProjectiveDist` need not be exposed.
  (rfl)

/-- Each comparison `a • f ≤ g ≤ b • f` with `0 < a ≤ b` bounds the distance by `log (b / a)`. -/
theorem hilbertProjectiveDist_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hga : g - a • f ∈ C)
    (hgb : b • f - g ∈ C) : C.hilbertProjectiveDist f g ≤ ENNReal.ofReal (log (b / a)) :=
  (iInf₂_le a b).trans (iInf_le_of_le ⟨ha, hab, hga, hgb⟩ le_rfl)

/-- A lower bound for Hilbert's projective metric is a lower bound for `log (b / a)` over every
comparison `a • f ≤ g ≤ b • f` with `0 < a ≤ b`. -/
theorem le_hilbertProjectiveDist_iff {r : ℝ≥0∞} :
    r ≤ C.hilbertProjectiveDist f g ↔ ∀ a b : ℝ, 0 < a → a ≤ b → g - a • f ∈ C →
      b • f - g ∈ C → r ≤ ENNReal.ofReal (log (b / a)) := by
  simp only [hilbertProjectiveDist_def, le_iInf_iff, and_imp]

/-- Hilbert's projective metric is below `r` exactly when some comparison
`a • f ≤ g ≤ b • f` with `0 < a ≤ b` has `log (b / a)` below `r`. -/
theorem hilbertProjectiveDist_lt_iff {r : ℝ≥0∞} :
    C.hilbertProjectiveDist f g < r ↔ ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ g - a • f ∈ C ∧
      b • f - g ∈ C ∧ ENNReal.ofReal (log (b / a)) < r := by
  simp only [hilbertProjectiveDist_def, iInf_lt_iff, exists_prop, and_assoc]

/-- Hilbert's projective metric is finite exactly on comparable pairs. -/
theorem hilbertProjectiveDist_lt_top_iff :
    C.hilbertProjectiveDist f g < ⊤ ↔
      ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ g - a • f ∈ C ∧ b • f - g ∈ C := by
  simp [hilbertProjectiveDist_lt_iff]

/-- Every vector is at Hilbert distance `0` from itself. -/
@[simp]
theorem hilbertProjectiveDist_self (C : PointedCone ℝ V) (f : V) :
    C.hilbertProjectiveDist f f = 0 :=
  nonpos_iff_eq_zero.1 <| (hilbertProjectiveDist_le one_pos le_rfl (by simp) (by simp)).trans
    (by simp)

/-- Hilbert's projective metric is symmetric. -/
theorem hilbertProjectiveDist_comm (C : PointedCone ℝ V) (f g : V) :
    C.hilbertProjectiveDist f g = C.hilbertProjectiveDist g f := by
  suffices h : ∀ f g : V, C.hilbertProjectiveDist g f ≤ C.hilbertProjectiveDist f g from
    le_antisymm (h g f) (h f g)
  intro f g
  refine le_hilbertProjectiveDist_iff.2 fun a b ha hab hga hgb ↦ ?_
  -- `a • f ≤ g ≤ b • f` gives `b⁻¹ • g ≤ f ≤ a⁻¹ • g`
  have hb := ha.trans_le hab
  refine (hilbertProjectiveDist_le (inv_pos.2 hb) (inv_anti₀ ha hab) ?_ ?_).trans_eq ?_
  · convert C.smul_mem (inv_pos.2 hb).le hgb using 1
    rw [smul_sub, inv_smul_smul₀ hb.ne']
  · convert C.smul_mem (inv_pos.2 ha).le hga using 1
    rw [smul_sub, inv_smul_smul₀ ha.ne']
  · rw [inv_div_inv]

/-- **The triangle inequality** for Hilbert's projective metric. -/
theorem hilbertProjectiveDist_triangle (C : PointedCone ℝ V) (f g h : V) :
    C.hilbertProjectiveDist f h ≤ C.hilbertProjectiveDist f g + C.hilbertProjectiveDist g h := by
  rw [hilbertProjectiveDist_def C f g, hilbertProjectiveDist_def C g h]
  simp only [ENNReal.iInf_add, ENNReal.add_iInf, le_iInf_iff, and_imp]
  intro a₂ b₂ ha₂ hab₂ h₂ h₂' a₁ b₁ ha₁ hab₁ h₁ h₁'
  -- `a₁ • f ≤ g ≤ b₁ • f` and `a₂ • g ≤ h ≤ b₂ • g` give `(a₁ * a₂) • f ≤ h ≤ (b₁ * b₂) • f`
  have hb₁ := ha₁.trans_le hab₁
  have hb₂ := ha₂.trans_le hab₂
  refine (hilbertProjectiveDist_le (mul_pos ha₁ ha₂)
    (mul_le_mul hab₁ hab₂ ha₂.le hb₁.le) ?_ ?_).trans ?_
  · convert C.add_mem h₂ (C.smul_mem ha₂.le h₁) using 1
    module
  · convert C.add_mem (C.smul_mem hb₂.le h₁') h₂' using 1
    module
  · rw [mul_div_mul_comm, log_mul (by positivity) (by positivity)]
    exact ENNReal.ofReal_add_le

/-- Multiplying the first argument by a positive scalar can only decrease the distance; see
`PointedCone.hilbertProjectiveDist_smul_left` for the equality. -/
private theorem hilbertProjectiveDist_smul_left_le {c : ℝ} (hc : 0 < c) (C : PointedCone ℝ V)
    (f g : V) : C.hilbertProjectiveDist (c • f) g ≤ C.hilbertProjectiveDist f g := by
  refine le_hilbertProjectiveDist_iff.2 fun a b ha hab hga hgb ↦ ?_
  refine (hilbertProjectiveDist_le (div_pos ha hc) (div_le_div_of_nonneg_right hab hc.le) ?_
    ?_).trans_eq ?_
  · rwa [smul_smul, div_mul_cancel₀ _ hc.ne']
  · rwa [smul_smul, div_mul_cancel₀ _ hc.ne']
  · rw [div_div_div_cancel_right₀ hc.ne']

/-- Hilbert's projective metric is unchanged when the first argument is multiplied by a positive
scalar. -/
@[simp]
theorem hilbertProjectiveDist_smul_left {c : ℝ} (hc : 0 < c) (C : PointedCone ℝ V) (f g : V) :
    C.hilbertProjectiveDist (c • f) g = C.hilbertProjectiveDist f g := by
  refine le_antisymm (hilbertProjectiveDist_smul_left_le hc C f g) ?_
  simpa [smul_smul, inv_mul_cancel₀ hc.ne'] using
    hilbertProjectiveDist_smul_left_le (inv_pos.2 hc) C (c • f) g

/-- Hilbert's projective metric is unchanged when the second argument is multiplied by a positive
scalar. -/
@[simp]
theorem hilbertProjectiveDist_smul_right {c : ℝ} (hc : 0 < c) (C : PointedCone ℝ V) (f g : V) :
    C.hilbertProjectiveDist f (c • g) = C.hilbertProjectiveDist f g := by
  rw [hilbertProjectiveDist_comm, hilbertProjectiveDist_smul_left hc, hilbertProjectiveDist_comm]

/-- In a cone without lines, `a • f ≤ g ≤ a • f` forces `g = a • f`. -/
theorem eq_smul_of_sub_mem_of_sub_mem (hCs : (C : ConvexCone ℝ V).Salient) {a : ℝ}
    (h₁ : g - a • f ∈ C) (h₂ : a • f - g ∈ C) : g = a • f := by
  by_contra hne
  exact hCs _ h₁ (sub_ne_zero.2 hne) (by rwa [neg_sub])

/-- In a cone without lines, `a • f ≤ g ≤ b • f` with `f ∈ C ∖ {0}` forces `a ≤ b`: the lower
constant of a comparison never exceeds the upper one. -/
theorem le_of_sub_mem_of_sub_mem (hCs : (C : ConvexCone ℝ V).Salient) (hf : f ∈ C)
    (hf₀ : f ≠ 0) {a b : ℝ} (h₁ : g - a • f ∈ C) (h₂ : b • f - g ∈ C) : a ≤ b := by
  have h : (b - a) • f ∈ C := by
    convert C.add_mem h₁ h₂ using 1
    module
  exact sub_nonneg.1 (ConvexCone.Salient.nonneg_of_smul_mem hCs hf hf₀ h)

/-- In a closed cone without lines, the infimum defining Hilbert's projective metric between
comparable vectors is attained: some comparison `a • f ≤ g ≤ b • f` with `0 < a ≤ b` has
`log (b / a)` equal to the distance. -/
theorem exists_eq_hilbertProjectiveDist [TopologicalSpace V] [ContinuousSub V]
    [ContinuousSMul ℝ V] (hC : IsClosed (C : Set V)) (hCs : (C : ConvexCone ℝ V).Salient)
    (hfg : C.hilbertProjectiveDist f g ≠ ⊤) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ g - a • f ∈ C ∧ b • f - g ∈ C ∧
      C.hilbertProjectiveDist f g = ENNReal.ofReal (log (b / a)) := by
  obtain ⟨a₀, b₀, ha₀, hab₀, hga₀, hgb₀⟩ := hilbertProjectiveDist_lt_top_iff.1 hfg.lt_top
  by_cases hf : f ∈ C ∧ f ≠ 0
  swap
  · -- if `f ∉ C ∖ {0}`, then `g = a₀ • f`, and `a = b = a₀` attains the distance `0`
    have hg : g = a₀ • f := by
      refine eq_smul_of_sub_mem_of_sub_mem hCs hga₀ ?_
      rcases hab₀.lt_or_eq with hlt | rfl
      · have hfC : f ∈ C := by
          have := C.smul_mem (inv_pos.2 (sub_pos.2 hlt)).le (C.add_mem hga₀ hgb₀)
          rwa [show g - a₀ • f + (b₀ • f - g) = (b₀ - a₀) • f by module,
            inv_smul_smul₀ (sub_pos.2 hlt).ne'] at this
        obtain rfl : f = 0 := not_ne_iff.1 fun hf₀ ↦ hf ⟨hfC, hf₀⟩
        simpa using hgb₀
      · exact hgb₀
    refine ⟨a₀, a₀, ha₀, le_rfl, by simp [hg], by simp [hg], ?_⟩
    rw [hg, hilbertProjectiveDist_smul_right ha₀, hilbertProjectiveDist_self, div_self ha₀.ne',
      log_one, ENNReal.ofReal_zero]
  obtain ⟨hf, hf₀⟩ := hf
  -- the sets of admissible lower and upper constants, closed since `C` is
  set A := {a : ℝ | g - a • f ∈ C}
  set B := {b : ℝ | b • f - g ∈ C}
  have hAc : IsClosed A := hC.preimage (continuous_const.sub (continuous_id.smul continuous_const))
  have hBc : IsClosed B := hC.preimage ((continuous_id.smul continuous_const).sub continuous_const)
  have hAB : ∀ a ∈ A, ∀ b ∈ B, a ≤ b := fun a ha b hb ↦ le_of_sub_mem_of_sub_mem hCs hf hf₀ ha hb
  have hAbdd : BddAbove A := ⟨b₀, fun a ha ↦ hAB a ha b₀ hgb₀⟩
  have hBbdd : BddBelow B := ⟨a₀, fun b hb ↦ hAB a₀ hga₀ b hb⟩
  have hαA : sSup A ∈ A := hAc.csSup_mem ⟨a₀, hga₀⟩ hAbdd
  have hβB : sInf B ∈ B := hBc.csInf_mem ⟨b₀, hgb₀⟩ hBbdd
  have hα : 0 < sSup A := ha₀.trans_le (le_csSup hAbdd hga₀)
  refine ⟨sSup A, sInf B, hα, hAB _ hαA _ hβB, hαA, hβB,
    le_antisymm (hilbertProjectiveDist_le hα (hAB _ hαA _ hβB) hαA hβB) ?_⟩
  -- every comparison `a • f ≤ g ≤ b • f` has `a ≤ sSup A` and `sInf B ≤ b`
  refine le_hilbertProjectiveDist_iff.2 fun a b ha hab hga hgb ↦ ENNReal.ofReal_le_ofReal <|
    log_le_log (div_pos (hα.trans_le (hAB _ hαA _ hβB)) hα) ?_
  exact div_le_div₀ (ha.trans_le hab).le (csInf_le hBbdd hgb) ha (le_csSup hAbdd hga)

/-- In a closed cone without lines, Hilbert's projective metric from `f` to `g` vanishes exactly
when `g` is a positive multiple of `f`. -/
theorem hilbertProjectiveDist_eq_zero_iff [TopologicalSpace V] [ContinuousSub V]
    [ContinuousSMul ℝ V] (hC : IsClosed (C : Set V)) (hCs : (C : ConvexCone ℝ V).Salient) :
    C.hilbertProjectiveDist f g = 0 ↔ ∃ c : ℝ, 0 < c ∧ g = c • f := by
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · obtain ⟨a, b, ha, hab, hga, hgb, hd⟩ :=
      exists_eq_hilbertProjectiveDist hC hCs (h0 ▸ ENNReal.zero_ne_top)
    rw [h0, eq_comm, ENNReal.ofReal_eq_zero,
      log_nonpos_iff (div_pos (ha.trans_le hab) ha).le, div_le_one ha] at hd
    obtain rfl := le_antisymm hab hd
    exact ⟨a, ha, eq_smul_of_sub_mem_of_sub_mem hCs hga hgb⟩
  · rintro ⟨c, hc, rfl⟩
    rw [hilbertProjectiveDist_smul_right hc, hilbertProjectiveDist_self]

/-- On strictly positive vectors, Hilbert's projective metric of the nonnegative orthant is
`TauCeti.hilbertProjectiveDist`, the classical `log (max_i (y i / x i) / min_i (y i / x i))`. -/
theorem nonneg_hilbertProjectiveDist_eq_ofReal {ι : Type*} [Finite ι] {x y : ι → ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    (nonneg ℝ (ι → ℝ)).hilbertProjectiveDist x y =
      ENNReal.ofReal (TauCeti.hilbertProjectiveDist x y) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · obtain rfl : x = y := Subsingleton.elim _ _
    simp
  refine le_antisymm ?_ ?_
  · -- the extreme ratios `min_i (y i / x i)` and `max_i (y i / x i)` give a comparison
    obtain ⟨i₁, hi₁⟩ := Finite.exists_max fun i ↦ y i / x i
    obtain ⟨i₂, hi₂⟩ := Finite.exists_min fun i ↦ y i / x i
    refine (hilbertProjectiveDist_le (div_pos (hy i₂) (hx i₂)) (hi₂ i₁) ?_ ?_).trans
      (ENNReal.ofReal_le_ofReal ?_)
    · refine (mem_nonneg _ _).2 (Pi.le_def.2 fun i ↦ ?_)
      simpa [sub_nonneg] using (le_div_iff₀ (hx i)).1 (hi₂ i)
    · refine (mem_nonneg _ _).2 (Pi.le_def.2 fun i ↦ ?_)
      simpa [sub_nonneg] using (div_le_iff₀ (hx i)).1 (hi₁ i)
    · convert TauCeti.log_le_hilbertProjectiveDist x y i₂ i₁ using 2
      have := hx i₁
      have := hx i₂
      have := hy i₂
      field_simp
  · refine le_hilbertProjectiveDist_iff.2 fun a b ha hab hya hyb ↦ ENNReal.ofReal_le_ofReal ?_
    have h₁ : ∀ i, a * x i ≤ y i := fun i ↦ by
      simpa [sub_nonneg] using Pi.le_def.1 ((mem_nonneg _ _).1 hya) i
    have h₂ : ∀ i, y i ≤ b * x i := fun i ↦ by
      simpa [sub_nonneg] using Pi.le_def.1 ((mem_nonneg _ _).1 hyb) i
    refine TauCeti.hilbertProjectiveDist_le (fun i j ↦ ?_) (log_nonneg ((one_le_div ha).2 hab))
    have := hx i
    have := hx j
    have := hy i
    have := hy j
    refine log_le_log (by positivity) ?_
    rw [div_le_div_iff₀ (by positivity) ha]
    calc x i * y j * a = a * x i * y j := by ring
      _ ≤ y i * y j := mul_le_mul_of_nonneg_right (h₁ i) (hy j).le
      _ ≤ b * (y i * x j) := by nlinarith [h₂ j]

/-! ### Birkhoff's contraction theorem -/

/-- The scalar core of Birkhoff's theorem: for `0 < a ≤ b`, `0 < α ≤ β` and `log (β / α) ≤ Δ`,
the constants `a' = (b + β * a) / (1 + β)` and `b' = (b + α * a) / (1 + α)` satisfy
`log (b' / a') ≤ tanh (Δ / 4) * log (b / a)`. This is the two-dimensional cross-ratio inequality
`TauCeti.log_birkhoff_cross_ratio_le` for `R = b / a` and `l = exp (Δ / 2)`. -/
private theorem log_div_le_tanh_mul_log {a b α β Δ : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hα : 0 < α) (hαβ : α ≤ β) (hl : log (β / α) ≤ Δ) :
    log ((b + α * a) / (1 + α) / ((b + β * a) / (1 + β))) ≤ tanh (Δ / 4) * log (b / a) := by
  have hβ : 0 < β := hα.trans_le hαβ
  have hΔ₀ : 0 ≤ Δ := (log_nonneg ((one_le_div hα).2 hαβ)).trans hl
  have hβα : 1 * β ≤ exp (Δ / 2) ^ 2 * (α * 1) := by
    rw [sq, ← exp_add, add_halves, one_mul, mul_one, ← div_le_iff₀ hα,
      ← log_le_iff_le_exp (div_pos hβ hα)]
    exact hl
  have key := TauCeti.log_birkhoff_cross_ratio_le zero_le_one hα.le hβ.le
    ((one_le_div ha).2 hab) (one_le_exp (by linarith)) hβα
  rw [← tanh_half, div_div, show (2 : ℝ) * 2 = 4 by norm_num] at key
  have : 0 < 1 + α := by linarith
  have : 0 < 1 + β := by linarith
  convert key using 2
  field_simp

/-- The main step of Birkhoff's theorem, in the target cone: if `a • F ≤ G ≤ b • F` and the
differences `U = G - a • F` and `V = b • F - G` satisfy `α • U ≤ V ≤ β • U` with
`0 < α ≤ β` and `log (β / α) ≤ Δ`, then `a' • F ≤ G ≤ b' • F` with
`a' = (b + β * a) / (1 + β) > 0`, `b' = (b + α * a) / (1 + α)` and
`log (b' / a') ≤ tanh (Δ / 4) * log (b / a)`. -/
private theorem exists_comparison_of_comparison_sub {C₂ : PointedCone ℝ W} {F G : W}
    {a b α β Δ : ℝ} (ha : 0 < a) (hab : a ≤ b) (hα : 0 < α) (hαβ : α ≤ β)
    (hl : log (β / α) ≤ Δ) (h₁ : b • F - G - α • (G - a • F) ∈ C₂)
    (h₂ : β • (G - a • F) - (b • F - G) ∈ C₂) :
    ∃ a' b' : ℝ, 0 < a' ∧ G - a' • F ∈ C₂ ∧ b' • F - G ∈ C₂ ∧
      log (b' / a') ≤ tanh (Δ / 4) * log (b / a) := by
  have hα₁ : 0 < 1 + α := by linarith
  have hβ₁ : 0 < 1 + β := by linarith
  refine ⟨(b + β * a) / (1 + β), (b + α * a) / (1 + α), div_pos (by nlinarith) hβ₁, ?_, ?_,
    log_div_le_tanh_mul_log ha hab hα hαβ hl⟩
  · -- `G - a' • F = (1 + β)⁻¹ • (β • U - V)`
    have : G - ((b + β * a) / (1 + β)) • F = (1 + β)⁻¹ • (β • (G - a • F) - (b • F - G)) := by
      rw [eq_inv_smul_iff₀ hβ₁.ne', smul_sub, smul_smul, mul_div_cancel₀ _ hβ₁.ne']
      module
    rw [this]
    exact C₂.smul_mem (inv_pos.2 hβ₁).le h₂
  · -- `b' • F - G = (1 + α)⁻¹ • (V - α • U)`
    have : ((b + α * a) / (1 + α)) • F - G = (1 + α)⁻¹ • (b • F - G - α • (G - a • F)) := by
      rw [eq_inv_smul_iff₀ hα₁.ne', smul_sub, smul_smul, mul_div_cancel₀ _ hα₁.ne']
      module
    rw [this]
    exact C₂.smul_mem (inv_pos.2 hα₁).le h₁

/-- **Birkhoff's contraction theorem**, in the order form of Liverani. Let `T` be a linear map
sending a cone `C₁` into a cone `C₂` without lines, such that any two images `T f`, `T g` of
nonzero elements of `C₁` satisfy `a • T f ≤ T g ≤ b • T f` for some `a > 0` with
`log (b / a) ≤ Δ`. If `a • f ≤ g ≤ b • f` with `f ∈ C₁` and `a > 0`, then
`a' • T f ≤ T g ≤ b' • T f` for some `a' > 0` with `log (b' / a') ≤ tanh (Δ / 4) * log (b / a)`.

When `T` sends nonzero elements of `C₁` to nonzero elements, the hypothesis on `T` is the bound
`Δ` on the Hilbert diameter of the image of `C₁ ∖ {0}`; the zero map satisfies it for every `Δ`.
No topology is involved. -/
theorem birkhoff_contraction {C₁ : PointedCone ℝ V} {C₂ : PointedCone ℝ W}
    (hC₂ : (C₂ : ConvexCone ℝ W).Salient) (T : V →ₗ[ℝ] W) (hT : ∀ f ∈ C₁, T f ∈ C₂) {Δ : ℝ}
    (hΔ : ∀ f ∈ C₁, ∀ g ∈ C₁, f ≠ 0 → g ≠ 0 → ∃ a b : ℝ, 0 < a ∧
      T g - a • T f ∈ C₂ ∧ b • T f - T g ∈ C₂ ∧ log (b / a) ≤ Δ)
    {f g : V} (hf : f ∈ C₁) {a b : ℝ} (ha : 0 < a) (hga : g - a • f ∈ C₁)
    (hgb : b • f - g ∈ C₁) :
    ∃ a' b' : ℝ, 0 < a' ∧ T g - a' • T f ∈ C₂ ∧ b' • T f - T g ∈ C₂ ∧
      log (b' / a') ≤ tanh (Δ / 4) * log (b / a) := by
  have hTf := hT f hf
  have hTu := hT _ hga
  have hTv := hT _ hgb
  rw [map_sub, map_smul] at hTu hTv
  rcases eq_or_ne (T f) 0 with hf₀ | hf₀
  · -- if `T f = 0`, then `T g = 0` and every pair `a', b'` is a comparison
    have hg₀ : T g = 0 := by
      rw [hf₀, smul_zero, sub_zero] at hTu
      rw [hf₀, smul_zero, zero_sub] at hTv
      by_contra hg
      exact hC₂ _ hTu hg hTv
    refine ⟨1, exp (tanh (Δ / 4) * log (b / a)), one_pos, by simp [hf₀, hg₀],
      by simp [hf₀, hg₀], ?_⟩
    rw [div_one, log_exp]
  -- otherwise `a ≤ b`, and `0 ≤ Δ` by the order bound for the pair `(f, f)`
  have hab : a ≤ b := le_of_sub_mem_of_sub_mem hC₂ hTf hf₀ hTu hTv
  have hΔ₀ : 0 ≤ Δ := by
    have hf' : f ≠ 0 := fun h ↦ hf₀ (by rw [h, map_zero])
    obtain ⟨a₀, b₀, ha₀, h₁, h₂, hl⟩ := hΔ f hf f hf hf' hf'
    exact (log_nonneg ((one_le_div ha₀).2 (le_of_sub_mem_of_sub_mem hC₂ hTf hf₀ h₁ h₂))).trans hl
  have hR : 0 ≤ tanh (Δ / 4) * log (b / a) :=
    mul_nonneg (tanh_nonneg_iff.2 (by linarith)) (log_nonneg ((one_le_div ha).2 hab))
  -- the degenerate cases `T g = a • T f` and `T g = b • T f`
  rcases eq_or_ne (T g - a • T f) 0 with hu₀ | hu₀
  · refine ⟨a, a, ha, by simp [hu₀], by rw [← neg_sub, hu₀, neg_zero]; exact C₂.zero_mem, ?_⟩
    rwa [div_self ha.ne', log_one]
  rcases eq_or_ne (b • T f - T g) 0 with hv₀ | hv₀
  · refine ⟨b, b, ha.trans_le hab, by rw [← neg_sub, hv₀, neg_zero]; exact C₂.zero_mem,
      by simp [hv₀], ?_⟩
    rwa [div_self (ha.trans_le hab).ne', log_one]
  -- the order bound for `u = g - a • f` and `v = b • f - g` gives `α • T u ≤ T v ≤ β • T u`
  obtain ⟨α, β, hα, h₁, h₂, hl⟩ := hΔ _ hga _ hgb
    (fun h ↦ hu₀ (by rw [← map_smul, ← map_sub, h, map_zero]))
    (fun h ↦ hv₀ (by rw [← map_smul, ← map_sub, h, map_zero]))
  simp only [map_sub, map_smul] at h₁ h₂
  exact exists_comparison_of_comparison_sub ha hab hα
    (le_of_sub_mem_of_sub_mem hC₂ (by simpa using hTu) hu₀ h₁ h₂) hl h₁ h₂

/-- Taking infima in the order form of Birkhoff's theorem: for `0 < Δ`, under the order bound
`Δ` on the images of nonzero elements, `T` contracts the Hilbert distance from `f ∈ C₁` with
`T f ≠ 0` by `tanh (Δ / 4)`. -/
private theorem hilbertProjectiveDist_map_le_of_order_bound {C₁ : PointedCone ℝ V}
    {C₂ : PointedCone ℝ W} (hC₂ : (C₂ : ConvexCone ℝ W).Salient) (T : V →ₗ[ℝ] W)
    (hT : ∀ f ∈ C₁, T f ∈ C₂) {Δ : ℝ} (hΔ₀ : 0 < Δ)
    (hΔ : ∀ f ∈ C₁, ∀ g ∈ C₁, f ≠ 0 → g ≠ 0 → ∃ a b : ℝ, 0 < a ∧
      T g - a • T f ∈ C₂ ∧ b • T f - T g ∈ C₂ ∧ log (b / a) ≤ Δ)
    {f g : V} (hf : f ∈ C₁) (hTf : T f ≠ 0) :
    C₂.hilbertProjectiveDist (T f) (T g) ≤
      ENNReal.ofReal (tanh (Δ / 4)) * C₁.hilbertProjectiveDist f g := by
  have htanh : ENNReal.ofReal (tanh (Δ / 4)) ≠ 0 := by
    simpa using tanh_pos_iff.2 (by linarith)
  rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl htanh) (Or.inl ENNReal.ofReal_ne_top)]
  refine le_hilbertProjectiveDist_iff.2 fun a b ha hab hga hgb ↦ ?_
  rw [ENNReal.div_le_iff_le_mul (Or.inl htanh) (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_mul (log_nonneg ((one_le_div ha).2 hab))]
  obtain ⟨a', b', ha', h₁, h₂, hl⟩ := birkhoff_contraction hC₂ T hT hΔ hf ha hga hgb
  refine (hilbertProjectiveDist_le ha' (le_of_sub_mem_of_sub_mem hC₂ (hT f hf) hTf h₁ h₂) h₁
    h₂).trans (ENNReal.ofReal_le_ofReal ?_)
  rwa [mul_comm]

/-- **Birkhoff's contraction theorem** for Hilbert's projective metric. Let `T` be a linear map
sending a cone `C₁` into a cone `C₂` without lines, such that the images of any two nonzero
elements of `C₁` lie within Hilbert distance `Δ` of each other. Then `T` contracts the Hilbert
distance between nonzero elements of `C₁` by the factor `tanh (Δ / 4)`, which is less than `1`. -/
theorem hilbertProjectiveDist_map_le {C₁ : PointedCone ℝ V} {C₂ : PointedCone ℝ W}
    (hC₂ : (C₂ : ConvexCone ℝ W).Salient) (T : V →ₗ[ℝ] W) (hT : ∀ f ∈ C₁, T f ∈ C₂) {Δ : ℝ}
    (hΔ : ∀ f ∈ C₁, ∀ g ∈ C₁, f ≠ 0 → g ≠ 0 →
      C₂.hilbertProjectiveDist (T f) (T g) ≤ ENNReal.ofReal Δ)
    {f g : V} (hf : f ∈ C₁) (hg : g ∈ C₁) (hf₀ : f ≠ 0) (hg₀ : g ≠ 0) :
    C₂.hilbertProjectiveDist (T f) (T g) ≤
      ENNReal.ofReal (tanh (Δ / 4)) * C₁.hilbertProjectiveDist f g := by
  rcases le_or_gt Δ 0 with hΔ₀ | hΔ₀
  · exact (hΔ f hf g hg hf₀ hg₀).trans (by simp [ENNReal.ofReal_of_nonpos hΔ₀])
  rcases eq_or_ne (C₁.hilbertProjectiveDist f g) ⊤ with htop | htop
  · rw [htop, ENNReal.mul_top (by simpa using tanh_pos_iff.2 (by linarith))]
    exact le_top
  rcases eq_or_ne (T f) 0 with hTf | hTf
  · -- if `T f = 0`, the order bound forces `T g = 0`
    obtain ⟨a, b, -, -, h₁, h₂⟩ := hilbertProjectiveDist_lt_top_iff.1
      ((hΔ f hf g hg hf₀ hg₀).trans_lt ENNReal.ofReal_lt_top)
    rw [hTf, smul_zero, sub_zero] at h₁
    rw [hTf, smul_zero, zero_sub] at h₂
    have hTg : T g = 0 := not_ne_iff.1 fun h ↦ hC₂ _ h₁ h h₂
    simp [hTf, hTg]
  -- for every `ε > 0`, the Hilbert diameter bound gives the order bound `Δ + ε`
  have key : ∀ ε > 0, C₂.hilbertProjectiveDist (T f) (T g) ≤
      ENNReal.ofReal (tanh ((Δ + ε) / 4)) * C₁.hilbertProjectiveDist f g := by
    refine fun ε hε ↦ hilbertProjectiveDist_map_le_of_order_bound hC₂ T hT (by linarith)
      (fun f hf g hg hf₀ hg₀ ↦ ?_) hf hTf
    obtain ⟨a, b, ha, -, h₁, h₂, hlt⟩ := hilbertProjectiveDist_lt_iff.1 <|
      (hΔ f hf g hg hf₀ hg₀).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2
        (lt_add_of_pos_right Δ hε))
    exact ⟨a, b, ha, h₁, h₂, ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).1 hlt).le⟩
  -- let `ε → 0`
  have hc : Continuous fun ε : ℝ ↦ ENNReal.ofReal (tanh ((Δ + ε) / 4)) :=
    ENNReal.continuous_ofReal.comp
      (continuous_tanh.comp ((continuous_const.add continuous_id).div_const 4))
  have hlim : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (tanh ((Δ + ε) / 4)) *
      C₁.hilbertProjectiveDist f g) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (tanh (Δ / 4)) * C₁.hilbertProjectiveDist f g)) :=
    ENNReal.Tendsto.mul_const (by simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds)
      (Or.inr htop)
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε ↦ key ε hε)

end PointedCone
