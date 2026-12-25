/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Seminorm.OpNorm
public import Mathlib.Analysis.Normed.Module.Alternating.Basic
public import TauCeti.LinearAlgebra.Alternating.PairedWedge
import TauCeti.Analysis.Normed.Module.Alternating.Wedge

/-!
# The comass of an alternating map for a given seminorm

For a seminorm `ν` on a vector space `V` and an alternating map `ω` on `V` with values in a
seminormed space, `ν.comass ω` is the least constant `c ≥ 0` with
`‖ω v‖ ≤ c * ∏ i, ν (v i)` for all `v`. The seminorm is an argument, not an instance, so that the
values of a differential form can be measured with norms on the tangent spaces that vary with the
point. It is the analogue for alternating maps of `Seminorm.opNorm`, and like it an infimum, equal
to `0` when no bound exists.

For the norm of a normed space it is the operator norm of a continuous alternating map
(`Seminorm.comass_normSeminorm`). `ContinuousLinearEquiv.frameComass` is the case of a norm
transported along a linear equivalence.

## Main results

* `Seminorm.norm_apply_le_comass_mul`, `Seminorm.comass_le_bound`: the bound and its optimality.
* `Seminorm.comass_compLinearMap_le`: `|A^*ω| ≤ |ω| ‖A‖^k` for a linear map `A`, and
  `Seminorm.comass_comp`: invariance under surjective linear changes of variable.
* `Seminorm.comass_compAlternatingMap_le`, `Seminorm.comass_pairedWedge_le`: the comass of a form
  after a linear map of the coefficients, and of a wedge product for a bilinear pairing.
* `Seminorm.comass_le_mul_norm`, `Seminorm.norm_le_mul_comass`: comparison with the operator norm,
  for a seminorm comparable with the given norm.
* `Seminorm.tendsto_comass`: joint continuity in the seminorm, for uniform convergence on the unit
  ball, and in the alternating map, for the operator norm.
-/

public section

open Filter Topology
open scoped NNReal

namespace Seminorm

section Algebra

variable {𝕜 V W G G' ι : Type*} [NormedField 𝕜] [AddCommGroup V] [Module 𝕜 V]
  [AddCommGroup W] [Module 𝕜 W] [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
  [SeminormedAddCommGroup G'] [NormedSpace 𝕜 G'] [Fintype ι]
  {ν : Seminorm 𝕜 V} {ν' : Seminorm 𝕜 W} {ω η : V [⋀^ι]→ₗ[𝕜] G} {a b c d : ℝ}

/-- The comass of an alternating map `ω` for the seminorm `ν`: the infimum of the `c ≥ 0` with
`‖ω v‖ ≤ c * ∏ i, ν (v i)` for all `v`. -/
noncomputable def comass (ν : Seminorm 𝕜 V) (ω : V [⋀^ι]→ₗ[𝕜] G) : ℝ :=
  sInf {c | 0 ≤ c ∧ ∀ v, ‖ω v‖ ≤ c * ∏ i, ν (v i)}

/-- Unfolding characterization of `Seminorm.comass`. -/
theorem comass_def : ν.comass ω = sInf {c | 0 ≤ c ∧ ∀ v, ‖ω v‖ ≤ c * ∏ i, ν (v i)} := by rfl

/-- The comass is nonnegative. -/
theorem comass_nonneg : 0 ≤ ν.comass ω :=
  Real.sInf_nonneg fun _ h ↦ h.1

/-- A bound for the alternating map bounds the comass. -/
theorem comass_le_bound (hc : 0 ≤ c) (h : ∀ v, ‖ω v‖ ≤ c * ∏ i, ν (v i)) : ν.comass ω ≤ c :=
  csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hc, h⟩

/-- An alternating map which is bounded for the seminorm is bounded with constant its comass. -/
theorem norm_apply_le_comass_mul (h : ∀ v, ‖ω v‖ ≤ c * ∏ i, ν (v i)) (v : ι → V) :
    ‖ω v‖ ≤ ν.comass ω * ∏ i, ν (v i) := by
  have hP (w : ι → V) : 0 ≤ ∏ i, ν (w i) := Finset.prod_nonneg fun i _ ↦ apply_nonneg ν (w i)
  rcases (hP v).eq_or_lt with hv | hv
  · simpa [← hv] using h v
  · rw [← div_le_iff₀ hv]
    exact le_csInf ⟨max c 0, le_max_right _ _, fun w ↦ (h w).trans <|
      mul_le_mul_of_nonneg_right (le_max_left _ _) (hP w)⟩ fun b hb ↦ (div_le_iff₀ hv).2 (hb.2 v)

/-- The bound with constant the comass, for vectors `v i` with `ν (v i) ≤ r * b i`. -/
private theorem norm_apply_le_pow_mul_comass_mul (h : ∀ v, ‖ω v‖ ≤ c * ∏ i, ν (v i)) {v : ι → V}
    {r : ℝ} {b : ι → ℝ} (hv : ∀ i, ν (v i) ≤ r * b i) :
    ‖ω v‖ ≤ r ^ Fintype.card ι * ν.comass ω * ∏ i, b i := by
  calc ‖ω v‖ ≤ ν.comass ω * ∏ i, ν (v i) := norm_apply_le_comass_mul h v
    _ ≤ ν.comass ω * ∏ i, r * b i := mul_le_mul_of_nonneg_left
        (Finset.prod_le_prod₀ (fun i _ ↦ apply_nonneg ν _) fun i _ ↦ hv i) comass_nonneg
    _ = r ^ Fintype.card ι * ν.comass ω * ∏ i, b i := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]; ring

/-- If no constant bounds the alternating map for the seminorm, its comass is zero. -/
theorem comass_eq_zero_of_not_bounded (h : ¬∃ c, ∀ v, ‖ω v‖ ≤ c * ∏ i, ν (v i)) :
    ν.comass ω = 0 := by
  have hS : {c | 0 ≤ c ∧ ∀ v, ‖ω v‖ ≤ c * ∏ i, ν (v i)} = ∅ :=
    Set.eq_empty_of_forall_notMem fun c hc ↦ h ⟨c, hc.2⟩
  rw [comass_def, hS, Real.sInf_empty]

/-- The comass of the zero form is zero. -/
@[simp]
theorem comass_zero : ν.comass (0 : V [⋀^ι]→ₗ[𝕜] G) = 0 :=
  (comass_le_bound le_rfl fun v ↦ by simp).antisymm comass_nonneg

/-- A form and its negative have the same comass. -/
@[simp]
theorem comass_neg : ν.comass (-ω) = ν.comass ω := by
  simp only [comass_def, neg_apply, norm_neg]

/-- Multiplying a form by a scalar `r` multiplies its comass by `‖r‖`. -/
@[simp]
theorem comass_smul (r : 𝕜) : ν.comass (r • ω) = ‖r‖ * ν.comass ω := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  have hr' : 0 < ‖r‖ := norm_pos_iff.2 hr
  rw [comass_def, comass_def, ← smul_eq_mul, ← Real.sInf_smul_of_nonneg hr'.le]
  congr 1
  ext c
  simp [Set.mem_smul_set_iff_inv_smul_mem₀ hr'.ne', norm_smul, mul_assoc, le_inv_mul_iff₀ hr']

/-- **Subadditivity**, when one of the two forms is bounded for the seminorm. -/
theorem comass_add_le (hω : ∀ v, ‖ω v‖ ≤ c * ∏ i, ν (v i)) :
    ν.comass (ω + η) ≤ ν.comass ω + ν.comass η := by
  by_cases h : ∃ d, ∀ v, ‖η v‖ ≤ d * ∏ i, ν (v i)
  swap
  · -- If `η` is unbounded, then so is `ω + η`, and its comass is zero.
    refine (comass_eq_zero_of_not_bounded ?_).trans_le (add_nonneg comass_nonneg comass_nonneg)
    rintro ⟨d, hd⟩
    refine h ⟨d + c, fun v ↦ ?_⟩
    rw [add_mul, ← add_sub_cancel_left (ω v) (η v), ← add_apply]
    exact (norm_sub_le _ _).trans (add_le_add (hd v) (hω v))
  obtain ⟨d, hη⟩ := h
  refine comass_le_bound (add_nonneg comass_nonneg comass_nonneg) fun v ↦ ?_
  rw [add_apply, add_mul]
  exact (norm_add_le _ _).trans
    (add_le_add (norm_apply_le_comass_mul hω v) (norm_apply_le_comass_mul hη v))

/-- The comasses of two bounded forms differ by at most the comass of their difference. -/
theorem abs_comass_sub_le (hω : ∀ v, ‖ω v‖ ≤ c * ∏ i, ν (v i))
    (hη : ∀ v, ‖η v‖ ≤ d * ∏ i, ν (v i)) :
    |ν.comass ω - ν.comass η| ≤ ν.comass (ω - η) := by
  have hωη (v : ι → V) : ‖(ω - η) v‖ ≤ (c + d) * ∏ i, ν (v i) := by
    rw [sub_apply, add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hω v) (hη v))
  have hηω (v : ι → V) : ‖(-(ω - η)) v‖ ≤ (c + d) * ∏ i, ν (v i) := by
    simpa only [neg_apply, norm_neg] using hωη v
  have h₁ := comass_add_le (η := η) hωη
  have h₂ := comass_add_le (η := ω) hηω
  rw [sub_add_cancel] at h₁
  rw [comass_neg, neg_sub, sub_add_cancel] at h₂
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- The comass of a form of degree zero is the norm of its value. -/
theorem comass_of_isEmpty [IsEmpty ι] (v : ι → V) : ν.comass ω = ‖ω v‖ := by
  have h (w : ι → V) : ‖ω w‖ ≤ ‖ω v‖ * ∏ i, ν (w i) := by simp [Subsingleton.elim w v]
  exact (comass_le_bound (norm_nonneg _) h).antisymm <| by
    simpa using norm_apply_le_comass_mul h v

/-- **Change of variables.** The comass does not change when a form is read through a surjective
linear map `e`, with the seminorm read through `e` as well. -/
theorem comass_comp {e : W →ₗ[𝕜] V} (he : Function.Surjective e) :
    (ν.comp e).comass (ω.compLinearMap e) = ν.comass ω := by
  simp only [comass_def, Seminorm.comp_apply, AlternatingMap.compLinearMap_apply]
  congr! 4 with c
  exact (he.comp_left.forall (p := fun v ↦ ‖ω v‖ ≤ c * ∏ i, ν (v i))).symm

/-- **Comparison.** If `ν ≤ r * ν₂`, a form bounded for `ν` has comass for `ν₂` at most `r ^ k`
times that for `ν`, where `k` is the degree. -/
theorem comass_le_pow_mul {ν₂ : Seminorm 𝕜 V} {r : ℝ} (hν : ∀ v, ν v ≤ r * ν₂ v)
    (hω : ∀ v, ‖ω v‖ ≤ c * ∏ i, ν (v i)) :
    ν₂.comass ω ≤ r ^ Fintype.card ι * ν.comass ω := by
  rcases lt_or_ge r 0 with hr | hr
  · -- If `r < 0`, then both seminorms vanish.
    have h₂ (v : V) : ν₂ v = 0 := by
      nlinarith [hν v, apply_nonneg ν v, apply_nonneg ν₂ v]
    have h₁ (v : V) : ν v = 0 := by
      nlinarith [hν v, apply_nonneg ν v, h₂ v]
    rw [Seminorm.ext fun v ↦ (h₂ v).trans (h₁ v).symm]
    cases isEmpty_or_nonempty ι
    · simp
    · have h : ν.comass ω = 0 := (comass_le_bound le_rfl fun v ↦ by
        simpa [h₁, Fintype.card_ne_zero] using hω v).antisymm comass_nonneg
      simp [h]
  exact comass_le_bound (mul_nonneg (pow_nonneg hr _) comass_nonneg) fun v ↦
    norm_apply_le_pow_mul_comass_mul hω fun i ↦ hν (v i)

/-- **Pullback.** For a bounded linear map `A` and a bounded form `ω` of degree `k`, the comass of
`ω ∘ (A, …, A)` is at most the comass of `ω` times the `k`-th power of the operator norm of `A`. -/
theorem comass_compLinearMap_le {A : W →ₗ[𝕜] V} (hω : ∀ v, ‖ω v‖ ≤ c * ∏ i, ν (v i))
    (hA : ∀ w, ν (A w) ≤ a * ν' w) :
    ν'.comass (ω.compLinearMap A) ≤ ν.comass ω * ν'.opNorm ν A ^ Fintype.card ι := by
  rw [mul_comm]
  refine comass_le_bound (mul_nonneg (pow_nonneg opNorm_nonneg _) comass_nonneg) fun w ↦ ?_
  rw [AlternatingMap.compLinearMap_apply]
  exact norm_apply_le_pow_mul_comass_mul hω fun i ↦ apply_le_opNorm_mul hA (w i)

/-- A linear map of the coefficients bounded by `a` multiplies the comass of a bounded form by at
most `a`. -/
theorem comass_compAlternatingMap_le {L : G →ₗ[𝕜] G'} (hL : ∀ g, ‖L g‖ ≤ a * ‖g‖)
    (hω : ∀ v, ‖ω v‖ ≤ c * ∏ i, ν (v i)) :
    ν.comass (L.compAlternatingMap ω) ≤ a * ν.comass ω := by
  rcases lt_or_ge a 0 with ha | ha
  · -- If `a < 0`, then the norm of `G` vanishes, and both sides are zero.
    have hG (g : G) : ‖g‖ = 0 := by nlinarith [hL g, norm_nonneg (L g), norm_nonneg g]
    have h : ν.comass ω = 0 := (comass_le_bound le_rfl fun v ↦ by simp [hG]).antisymm comass_nonneg
    rw [h, mul_zero]
    exact comass_le_bound le_rfl fun v ↦ by simpa [hG] using hL (ω v)
  refine comass_le_bound (mul_nonneg ha comass_nonneg) fun v ↦ ?_
  rw [LinearMap.compAlternatingMap_apply, mul_assoc]
  exact (hL _).trans (mul_le_mul_of_nonneg_left (norm_apply_le_comass_mul hω v) ha)

end Algebra

section Normed

variable {𝕜 V G ι : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup V]
  [NormedSpace 𝕜 V] [SeminormedAddCommGroup G] [NormedSpace 𝕜 G] [Fintype ι]
  {ν : Seminorm 𝕜 V} {ω : V [⋀^ι]→L[𝕜] G} {c C : ℝ}

/-- For the norm of a normed space, the comass of a continuous alternating map is its operator
norm. -/
@[simp]
theorem comass_normSeminorm (ω : V [⋀^ι]→L[𝕜] G) :
    (normSeminorm 𝕜 V).comass ω.toAlternatingMap = ‖ω‖ := by
  simp only [comass_def, ContinuousAlternatingMap.norm_def, coe_normSeminorm,
    ContinuousAlternatingMap.coe_toAlternatingMap]

/-- If `ν` is bounded below by a positive multiple of the norm, then a continuous alternating map is
bounded for `ν`. -/
theorem norm_apply_le_mul_norm_mul (hc : 0 < c) (hν : ∀ v, c * ‖v‖ ≤ ν v) (v : ι → V) :
    ‖ω.toAlternatingMap v‖ ≤ c⁻¹ ^ Fintype.card ι * ‖ω‖ * ∏ i, ν (v i) := by
  rw [← comass_normSeminorm]
  exact norm_apply_le_pow_mul_comass_mul (ν := normSeminorm 𝕜 V) ω.le_opNorm fun i ↦
    (le_inv_mul_iff₀ hc).2 (hν (v i))

/-- If `ν` is bounded below by a positive multiple of the norm, then the comass for `ν` is bounded
above by a multiple of the operator norm. -/
theorem comass_le_mul_norm (hc : 0 < c) (hν : ∀ v, c * ‖v‖ ≤ ν v) :
    ν.comass ω.toAlternatingMap ≤ c⁻¹ ^ Fintype.card ι * ‖ω‖ :=
  comass_le_bound (by positivity) (norm_apply_le_mul_norm_mul hc hν)

/-- If `ν` is comparable with the norm, then the operator norm of a continuous alternating map is
bounded above by a multiple of its comass for `ν`. -/
theorem norm_le_mul_comass (hc : 0 < c) (hν : ∀ v, c * ‖v‖ ≤ ν v ∧ ν v ≤ C * ‖v‖) :
    ‖ω‖ ≤ C ^ Fintype.card ι * ν.comass ω.toAlternatingMap := by
  simpa only [comass_normSeminorm] using comass_le_pow_mul (ν₂ := normSeminorm 𝕜 V)
    (fun v ↦ (hν v).2) (norm_apply_le_mul_norm_mul (ω := ω) hc fun v ↦ (hν v).1)

section Continuity

variable {X : Type*} {l : Filter X} {N : X → Seminorm 𝕜 V} {N₀ : Seminorm 𝕜 V}

/-- Seminorms that converge uniformly on the unit ball to a seminorm bounded below by `c` times the
norm are eventually bounded below by `c / 2` times the norm. -/
private theorem eventually_half_mul_norm_le (hc : 0 < c) (hN₀ : ∀ v, c * ‖v‖ ≤ N₀ v)
    (hN : ∀ ε > 0, ∀ᶠ x in l, ∀ v, |N x v - N₀ v| ≤ ε * ‖v‖) :
    ∀ᶠ x in l, ∀ v, c / 2 * ‖v‖ ≤ N x v :=
  (hN (c / 2) (half_pos hc)).mono fun x hx v ↦ by linarith [(abs_le.1 (hx v)).1, hN₀ v]

/-- Continuity of the comass of a fixed form in the seminorm. -/
private theorem tendsto_comass_left (hc : 0 < c) (hN₀ : ∀ v, c * ‖v‖ ≤ N₀ v)
    (hN : ∀ ε > 0, ∀ᶠ x in l, ∀ v, |N x v - N₀ v| ≤ ε * ‖v‖) (ω : V [⋀^ι]→L[𝕜] G) :
    Tendsto (fun x ↦ (N x).comass ω.toAlternatingMap) l (𝓝 (N₀.comass ω.toAlternatingMap)) := by
  have hlow := eventually_half_mul_norm_le hc hN₀ hN
  -- `N x` and `N₀` eventually differ by a factor as close to `1` as desired.
  have hratio : ∀ r > 1, ∀ᶠ x in l, (∀ v, N x v ≤ r * N₀ v) ∧ ∀ v, N₀ v ≤ r * N x v := by
    intro r hr
    have hr' : 0 < r - 1 := sub_pos.2 hr
    filter_upwards [hN (c / 2 * (r - 1)) (by positivity), hlow] with x hx hxl
    refine ⟨fun v ↦ ?_, fun v ↦ ?_⟩
    · have := mul_le_mul_of_nonneg_left (hN₀ v) hr'.le
      nlinarith [(abs_le.1 (hx v)).2, mul_nonneg hr'.le (mul_nonneg hc.le (norm_nonneg v))]
    · have := mul_le_mul_of_nonneg_left (hxl v) hr'.le
      nlinarith [(abs_le.1 (hx v)).1]
  -- For `b' < b` some `r > 1` has `r ^ k * b' < b`.
  have hpow {b' b : ℝ} (hb : b' < b) : ∃ r > (1 : ℝ), r ^ Fintype.card ι * b' < b := by
    have h : Continuous fun r : ℝ ↦ r ^ Fintype.card ι * b' := by fun_prop
    have h' := (h.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))
    rw [one_pow, one_mul] at h'
    exact (((h'.eventually_lt_const hb).and self_mem_nhdsWithin).exists).imp fun _ h ↦ h.symm
  refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩ <;>
    obtain ⟨r, hr, hrb⟩ := hpow hb
  · filter_upwards [hratio r hr, hlow] with x hx hxl
    exact lt_of_mul_lt_mul_left (hrb.trans_le (comass_le_pow_mul hx.1
      (norm_apply_le_mul_norm_mul (half_pos hc) hxl)))
      (pow_nonneg (zero_le_one.trans (le_of_lt hr)) _)
  · filter_upwards [hratio r hr] with x hx
    exact (comass_le_pow_mul hx.2 (norm_apply_le_mul_norm_mul hc hN₀)).trans_lt hrb

/-- **Joint continuity of the comass.** Let seminorms `N x` on `V` converge to `N₀` uniformly on the
unit ball, let `N₀` be bounded below by a positive multiple of the norm, and let continuous
alternating maps `Ω x` converge to `Ω₀`. Then the comasses of `Ω x` for `N x` converge to that of
`Ω₀` for `N₀`. -/
theorem tendsto_comass {Ω : X → V [⋀^ι]→L[𝕜] G} {Ω₀ : V [⋀^ι]→L[𝕜] G} (hc : 0 < c)
    (hN₀ : ∀ v, c * ‖v‖ ≤ N₀ v) (hN : ∀ ε > 0, ∀ᶠ x in l, ∀ v, |N x v - N₀ v| ≤ ε * ‖v‖)
    (hΩ : Tendsto Ω l (𝓝 Ω₀)) :
    Tendsto (fun x ↦ (N x).comass (Ω x).toAlternatingMap) l
      (𝓝 (N₀.comass Ω₀.toAlternatingMap)) := by
  -- The comass of `Ω x` differs from that of `Ω₀` by at most a multiple of `‖Ω x - Ω₀‖`.
  have hdiff : Tendsto (fun x ↦ (N x).comass (Ω x).toAlternatingMap -
      (N x).comass Ω₀.toAlternatingMap) l (𝓝 0) := by
    have hbound : Tendsto (fun x ↦ (c / 2)⁻¹ ^ Fintype.card ι * ‖Ω x - Ω₀‖) l (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hΩ).const_mul _
    refine squeeze_zero_norm' ((eventually_half_mul_norm_le hc hN₀ hN).mono fun x hx ↦ ?_) hbound
    have hsub : (Ω x - Ω₀).toAlternatingMap = (Ω x).toAlternatingMap - Ω₀.toAlternatingMap := by
      ext v
      simp
    have h := comass_le_mul_norm (ω := Ω x - Ω₀) (half_pos hc) hx
    rw [hsub] at h
    exact (abs_comass_sub_le (norm_apply_le_mul_norm_mul (half_pos hc) hx)
      (norm_apply_le_mul_norm_mul (half_pos hc) hx)).trans h
  simpa using hdiff.add (tendsto_comass_left hc hN₀ hN Ω₀)

end Continuity

end Normed

section Wedge

variable {V F₁ F₂ F₃ : Type*} [AddCommGroup V] [Module ℝ V]
  [SeminormedAddCommGroup F₁] [NormedSpace ℝ F₁] [SeminormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  [SeminormedAddCommGroup F₃] [NormedSpace ℝ F₃] {ν : Seminorm ℝ V} {k l : ℕ} {a b : ℝ}

/-- **Wedge products.** For a bounded bilinear pairing `μ`, the comass of the wedge product of a
bounded `k`-form and a bounded `l`-form is at most the number of `(k, l)`-shuffles times `‖μ‖` and
the comasses of the two forms. -/
theorem comass_pairedWedge_le (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) {φ : V [⋀^Fin k]→ₗ[ℝ] F₁}
    {ψ : V [⋀^Fin l]→ₗ[ℝ] F₂} (hφ : ∀ v, ‖φ v‖ ≤ a * ∏ i, ν (v i))
    (hψ : ∀ v, ‖ψ v‖ ≤ b * ∏ i, ν (v i)) :
    ν.comass (AlternatingMap.pairedWedge ((ContinuousLinearMap.coeLM ℝ).comp μ.toLinearMap) φ ψ) ≤
      (k + l).choose k * ‖μ‖ * ν.comass φ * ν.comass ψ := by
  -- Give `V` the norm `ν`. Then both forms are continuous, and the comass is the operator norm.
  let _ : SeminormedAddCommGroup V := ν.toAddGroupSeminorm.toSeminormedAddCommGroup
  let _ : NormedSpace ℝ V := ⟨fun r v ↦ (map_smul_eq_mul ν r v).le⟩
  -- The norm of this instance is `ν` by construction.
  have hν : normSeminorm ℝ V = ν := Seminorm.ext fun _ ↦ rfl
  have hφ' : (φ.mkContinuous a hφ).toAlternatingMap = φ := by
    ext v
    rw [ContinuousAlternatingMap.coe_toAlternatingMap, AlternatingMap.coe_mkContinuous]
  have hψ' : (ψ.mkContinuous b hψ).toAlternatingMap = ψ := by
    ext v
    rw [ContinuousAlternatingMap.coe_toAlternatingMap, AlternatingMap.coe_mkContinuous]
  have h := ContinuousAlternatingMap.norm_pairedWedge_le μ (φ.mkContinuous a hφ)
    (ψ.mkContinuous b hψ)
  rwa [← comass_normSeminorm, ← comass_normSeminorm, ← comass_normSeminorm,
    ContinuousAlternatingMap.pairedWedge_toAlternatingMap_eq_pairedWedge, hν, hφ', hψ'] at h

end Wedge

end Seminorm
