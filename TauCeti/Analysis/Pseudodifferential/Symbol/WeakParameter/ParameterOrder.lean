/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Sobolev
public import TauCeti.Analysis.Pseudodifferential.Symbol.Topology
public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Balakrishnan
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Weakly parameter-dependent symbols of a given parameter order

A weakly parameter-dependent symbol `a(x, ξ, r)` in the reciprocal spectral parameter `r = 1 / λ`
(`TauCeti.WeakParameterSymbol`) has a frequency order `m`, but it is only bounded as `λ → ∞`. The
calculus of Grubb and Seeley keeps track of a second, independent order: the classes

`S^{m, δ} = (-λ) ^ δ S^{m, 0}`

consist of the symbols which are `O(|λ| ^ δ)` in the parameter, together with the corresponding
statement for the derivatives in `r`. Both orders are needed for resolvents. If `p` is a
parameter-elliptic symbol of order `d`, then `(λ - p)⁻¹` has frequency order `-d` without decay in
`λ`, and it decays like `λ⁻¹` with frequency order `0`; its powers trade `d` frequency orders for
each parameter order. This is the decay which makes contour integrals of the resolvent converge.

This file defines `S^{m, δ}`, for real `m` and `δ`, as a space of functions of `(x, ξ)` and `r`:
the submodule `TauCeti.weakParameterSymbols n R V W d m δ`. The power `(-λ) ^ δ` is
`(-r) ^ (-δ)`, for the principal branch of the power; it is holomorphic in `r` as long as the
region `R` of reciprocal parameters avoids the ray `[0, ∞)`, as do the regions of resolvents of
positive operators. For an integer `δ` it is `± r ^ (-δ)`, and no branch enters.

## Main declarations

* `TauCeti.weakParameterSymbols`: the class `S^{m, δ}`.
  `TauCeti.mem_weakParameterSymbols_iff_forall_exists_bound` describes it by the estimates for the
  derivatives in `r` of `(-r) ^ δ a(x, ξ, r)`, and `TauCeti.mem_weakParameterSymbols_zero_iff` and
  `TauCeti.mem_weakParameterSymbols_intCast_iff` treat `δ = 0` and integers `δ`.
* `TauCeti.comp_mem_weakParameterSymbols`: under composition both orders add up.
* `TauCeti.weakParameterSymbols_mono`, `TauCeti.weakParameterSymbols_le_add_natCast`: the class
  grows with `m` and `d`, and, for bounded `R`, under integer steps in `δ`.
* `TauCeti.indicator_deriv_mem_sup_weakParameterSymbols`: `∂_r` maps `S^{m, δ}` to
  `S^{m, δ + 1} + S^{m + d, δ}`.
* `TauCeti.exists_norm_mixedDeriv_le_of_mem_weakParameterSymbols`,
  `TauCeti.exists_norm_mixedDeriv_le_of_forall_mem_weakParameterSymbols`: the symbol estimates
  with the factor `|r| ^ (-δ) = |λ| ^ δ`, for a symbol of frequency order `m` and for a smoothing
  one.
* `TauCeti.exists_forall_norm_quantizeSobolev_le_of_mem_weakParameterSymbols`: for a symbol in
  `S^{m, δ}` supported in a fixed compact set of positions, the operators `H^s → H^{s - m}` have
  norm `O(|λ| ^ δ)`.
* `TauCeti.exists_mem_weakParameterSymbols_forall_sub_sum_mem`: asymptotic summation in the
  frequency order, at a fixed parameter order.
* `TauCeti.WeakParameterSymbol.coefficient_resolvent_pow_mem_weakParameterSymbols`: the power
  `(λ - p)^{-(i + j)}` of the resolvent symbol lies in `S^{-i d, -j}`.
* `TauCeti.WeakParameterSymbol.hasParameterDecay_iff_coefficient_mem_weakParameterSymbols`: the
  condition under which Balakrishnan integrals are symbols says that `a` lies in `S^{m - d, 1}`.

## References

* G. Grubb and R. T. Seeley, *Weakly parametric pseudodifferential operators and Atiyah–Patodi–
  Singer boundary problems*, Invent. Math. 121 (1995), 481–529, §1.
* G. Grubb and L. Hansen, *Complex powers of resolvents of pseudodifferential operators*,
  Comm. Partial Differential Equations 27 (2002), §2.
-/

public section

noncomputable section

open Set Filter
open scoped ContDiff

namespace TauCeti

variable {n : ℕ} {R : TopologicalSpace.Opens ℂ} {U V W : Type*} [NormedAddCommGroup U]
  [NormedSpace ℂ U] [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] {d d' m m' δ δ' : ℝ}

variable (n R V W d m δ) in
/-- The weakly parameter-dependent symbols `S^{m, δ}` of frequency order `m`, parameter order `δ`
and anisotropy `d` over the region `R` of reciprocal parameters `r = 1 / λ`: the functions
`a(x, ξ, r) = (-r) ^ (-δ) b(x, ξ, r)` with `b` a weakly parameter-dependent symbol of order `m`.
In terms of `λ` the factor is `(-λ) ^ δ`. Like `b`, these functions vanish for `r ∉ R`. -/
def weakParameterSymbols :
    Submodule ℂ (CoordinateSpace n × CoordinateSpace n → ℂ → V →L[ℂ] W) where
  carrier := {a | ∃ b : WeakParameterSymbol n R V W d m,
    ∀ p r, a p r = (-r) ^ ((-δ : ℝ) : ℂ) • b.coefficient p r}
  zero_mem' := ⟨0, fun _ _ ↦ by simp⟩
  add_mem' := by
    rintro a a' ⟨b, hb⟩ ⟨b', hb'⟩
    exact ⟨b + b', fun p r ↦ by simp [hb, hb']⟩
  smul_mem' := by
    rintro c a ⟨b, hb⟩
    exact ⟨c • b, fun p r ↦ by simp [hb, smul_comm c]⟩

variable {a : CoordinateSpace n × CoordinateSpace n → ℂ → V →L[ℂ] W}

/-- The definition of `S^{m, δ}`, as a characterization of its elements. -/
theorem mem_weakParameterSymbols_iff :
    a ∈ weakParameterSymbols n R V W d m δ ↔ ∃ b : WeakParameterSymbol n R V W d m,
      ∀ p r, a p r = (-r) ^ ((-δ : ℝ) : ℂ) • b.coefficient p r :=
  Iff.rfl

/-- The elements of `S^{m, δ}` vanish outside the parameter region. -/
theorem apply_eq_zero_of_mem_weakParameterSymbols
    (ha : a ∈ weakParameterSymbols n R V W d m δ) (p : CoordinateSpace n × CoordinateSpace n)
    {r : ℂ} (hr : r ∉ R) : a p r = 0 := by
  obtain ⟨b, hb⟩ := ha
  rw [hb, b.coefficient_of_notMem p r hr, smul_zero]

/-- Membership in `S^{m, δ}` only has to be checked over the parameter region, for functions
vanishing outside it. -/
theorem mem_weakParameterSymbols_iff_forall_mem :
    a ∈ weakParameterSymbols n R V W d m δ ↔ (∀ p, ∀ r ∉ R, a p r = 0) ∧
      ∃ b : WeakParameterSymbol n R V W d m,
        ∀ p, ∀ r ∈ R, a p r = (-r) ^ ((-δ : ℝ) : ℂ) • b.coefficient p r := by
  refine ⟨fun ha ↦ ⟨fun p r hr ↦ apply_eq_zero_of_mem_weakParameterSymbols ha p hr,
    ha.imp fun b hb p r _ ↦ hb p r⟩, fun ⟨h0, b, hb⟩ ↦ ⟨b, fun p r ↦ ?_⟩⟩
  by_cases hr : r ∈ R
  · exact hb p r hr
  · rw [h0 p r hr, b.coefficient_of_notMem p r hr, smul_zero]

/-- A function `a` vanishing for `r ∉ R` lies in `S^{m, δ}` if and only if `(-r) ^ δ a` is a weakly
parameter-dependent symbol of order `m`. -/
theorem mem_weakParameterSymbols_iff_exists_eq_smul (h0 : (0 : ℂ) ∉ R) :
    a ∈ weakParameterSymbols n R V W d m δ ↔ (∀ p, ∀ r ∉ R, a p r = 0) ∧
      ∃ b : WeakParameterSymbol n R V W d m,
        ∀ p, ∀ r ∈ R, b.coefficient p r = (-r) ^ (δ : ℂ) • a p r := by
  rw [mem_weakParameterSymbols_iff_forall_mem]
  refine and_congr_right fun _ ↦ exists_congr fun b ↦ forall_congr' fun p ↦
    forall₂_congr fun r hr ↦ ?_
  have hw : (-r) ^ (δ : ℂ) ≠ 0 :=
    (Complex.cpow_ne_zero_iff.2 (.inl (neg_ne_zero.2 (ne_of_mem_of_not_mem hr h0))))
  rw [Complex.ofReal_neg, Complex.cpow_neg, eq_inv_smul_iff₀ hw, eq_comm]

/-- The class `S^{m, δ}` in terms of estimates: `a` vanishes for `r ∉ R`, the function
`(-r) ^ δ a(x, ξ, r)` is holomorphic in `r ∈ R`, its derivatives in `r` are smooth in `(x, ξ)`, and
the `j`-th one satisfies the estimates of a symbol of order `m + d j`, uniformly in `r ∈ R`. -/
theorem mem_weakParameterSymbols_iff_forall_exists_bound (h0 : (0 : ℂ) ∉ R) :
    a ∈ weakParameterSymbols n R V W d m δ ↔ (∀ p, ∀ r ∉ R, a p r = 0) ∧
      (∀ p, ContDiffOn ℂ ∞ (fun r ↦ (-r) ^ (δ : ℂ) • a p r) R) ∧
      (∀ j : ℕ, ∀ r ∈ R,
        ContDiff ℝ ∞ fun p ↦ iteratedDeriv j (fun s ↦ (-s) ^ (δ : ℂ) • a p s) r) ∧
      ∀ K : Set (CoordinateSpace n), IsCompact K → ∀ (j : ℕ) (α β : List (Fin n)),
        ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ ξ, ∀ r ∈ R,
          ‖mixedDeriv α β (fun p ↦ iteratedDeriv j (fun s ↦ (-s) ^ (δ : ℂ) • a p s) r) x ξ‖ ≤
            C * (1 + ‖ξ‖ ^ 2) ^ ((m + d * j - β.length) / 2) := by
  rw [mem_weakParameterSymbols_iff_exists_eq_smul h0]
  refine and_congr_right fun ha ↦ ⟨fun ⟨b, hb⟩ ↦ ?_, fun ⟨h1, h2, h3⟩ ↦
    ⟨⟨fun p r ↦ (-r) ^ (δ : ℂ) • a p r, h1, fun p r hr ↦ by rw [ha p r hr, smul_zero], h2, h3⟩,
      fun _ _ _ ↦ rfl⟩⟩
  have hb' (p) : b.coefficient p = fun s ↦ (-s) ^ (δ : ℂ) • a p s := by
    funext s
    by_cases hs : s ∈ R
    · exact hb p s hs
    · rw [ha p s hs, b.coefficient_of_notMem p s hs, smul_zero]
  simp only [← hb']
  exact ⟨b.contDiffOn_coefficient, b.contDiff_iteratedDeriv, b.exists_bound⟩

/-- The class `S^{m, 0}` consists of the weakly parameter-dependent symbols of order `m`. -/
@[simp]
theorem mem_weakParameterSymbols_zero_iff :
    a ∈ weakParameterSymbols n R V W d m 0 ↔
      ∃ b : WeakParameterSymbol n R V W d m, b.coefficient = a := by
  simp [mem_weakParameterSymbols_iff, funext_iff, eq_comm]

/-- A weakly parameter-dependent symbol of order `m` lies in `S^{m, 0}`. -/
theorem WeakParameterSymbol.coefficient_mem_weakParameterSymbols
    (b : WeakParameterSymbol n R V W d m) :
    b.coefficient ∈ weakParameterSymbols n R V W d m 0 :=
  mem_weakParameterSymbols_zero_iff.2 ⟨b, rfl⟩

/-- For an integer parameter order `k` the factor `(-r) ^ (-k)` can be replaced by the integer
power `r ^ (-k)`, that is `λ ^ k`. -/
theorem mem_weakParameterSymbols_intCast_iff {k : ℤ} :
    a ∈ weakParameterSymbols n R V W d m k ↔ ∃ b : WeakParameterSymbol n R V W d m,
      ∀ p r, a p r = r ^ (-k) • b.coefficient p r := by
  have h (r : ℂ) : (-r) ^ ((-k : ℝ) : ℂ) = (-1) ^ (-k) * r ^ (-k) := by
    rw [← mul_zpow, neg_one_mul, ← Complex.cpow_intCast]
    push_cast
    rfl
  have h1 : ((-1 : ℂ) ^ (-k)) * (-1) ^ (-k) = 1 := by
    rw [← mul_zpow]
    simp
  refine ⟨fun ⟨b, hb⟩ ↦ ⟨(-1 : ℂ) ^ (-k) • b, fun p r ↦ ?_⟩,
    fun ⟨b, hb⟩ ↦ ⟨(-1 : ℂ) ^ (-k) • b, fun p r ↦ ?_⟩⟩
  · rw [hb, h, WeakParameterSymbol.coefficient_smul, Pi.smul_apply, Pi.smul_apply, smul_smul,
      mul_comm]
  · rw [hb, h, WeakParameterSymbol.coefficient_smul, Pi.smul_apply, Pi.smul_apply, smul_smul,
      mul_right_comm, h1, one_mul]

/-- Multiplication with `(-r) ^ ε = (-λ) ^ (-ε)` lowers the parameter order by `ε`. -/
theorem neg_cpow_smul_mem_weakParameterSymbols (h0 : (0 : ℂ) ∉ R)
    (ha : a ∈ weakParameterSymbols n R V W d m δ) (ε : ℝ) :
    (fun p r ↦ (-r) ^ (ε : ℂ) • a p r) ∈ weakParameterSymbols n R V W d m (δ - ε) := by
  obtain ⟨h, b, hb⟩ := mem_weakParameterSymbols_iff_forall_mem.1 ha
  refine mem_weakParameterSymbols_iff_forall_mem.2
    ⟨fun p r hr ↦ by rw [h p r hr, smul_zero], b, fun p r hr ↦ ?_⟩
  rw [hb p r hr, smul_smul,
    ← Complex.cpow_add _ _ (neg_ne_zero.2 (ne_of_mem_of_not_mem hr h0))]
  push_cast
  ring_nf

/-! ### Inclusions and composition -/

/-- The class `S^{m, δ}` grows with the frequency order `m` and with the anisotropy `d`. -/
theorem weakParameterSymbols_mono (hm : m ≤ m') (hd : d ≤ d') :
    weakParameterSymbols n R V W d m δ ≤ weakParameterSymbols n R V W d' m' δ :=
  fun _ ⟨b, hb⟩ ↦ ⟨b.inclusion hm hd, by simpa using hb⟩

/-- **Composition of symbols adds both orders**: `b ∘ a` lies in `S^{m' + m, δ' + δ}` for
`b ∈ S^{m', δ'}` and `a ∈ S^{m, δ}`. -/
theorem comp_mem_weakParameterSymbols (h0 : (0 : ℂ) ∉ R)
    {b : CoordinateSpace n × CoordinateSpace n → ℂ → W →L[ℂ] U}
    (hb : b ∈ weakParameterSymbols n R W U d m' δ')
    (ha : a ∈ weakParameterSymbols n R V W d m δ) :
    (fun p r ↦ (b p r).comp (a p r)) ∈ weakParameterSymbols n R V U d (m' + m) (δ' + δ) := by
  obtain ⟨c', hc'⟩ := hb
  obtain ⟨hz, c, hc⟩ := mem_weakParameterSymbols_iff_forall_mem.1 ha
  refine mem_weakParameterSymbols_iff_forall_mem.2
    ⟨fun p r hr ↦ by rw [hz p r hr, ContinuousLinearMap.comp_zero], c'.comp c, fun p r hr ↦ ?_⟩
  rw [hc', hc p r hr, WeakParameterSymbol.coefficient_comp, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_smul, smul_smul,
    ← Complex.cpow_add _ _ (neg_ne_zero.2 (ne_of_mem_of_not_mem hr h0))]
  push_cast
  ring_nf

/-- If `λ` is bounded away from `0`, that is, if `R` is bounded, then `S^{m, δ}` is contained in
`S^{m, δ + k}` for every natural number `k`. For a step `ε > 0` which is not
an integer the corresponding factor `(-r) ^ ε` has derivatives which are unbounded near `r = 0`. -/
theorem weakParameterSymbols_le_add_natCast (hR : Bornology.IsBounded (R : Set ℂ))
    (h0 : (0 : ℂ) ∉ R) (hd : 0 ≤ d) (k : ℕ) :
    weakParameterSymbols n R V W d m δ ≤ weakParameterSymbols n R V W d m (δ + k) := by
  intro a ha
  have hg : ContDiff ℂ ∞ fun r : ℂ ↦ (-r) ^ k • ContinuousLinearMap.id ℂ W := by fun_prop
  -- The function `(-r) ^ k` has bounded derivatives on the bounded set `R`.
  have hpow : (fun _ r ↦ (R : Set ℂ).indicator (fun _ ↦ ContinuousLinearMap.id ℂ W) r) ∈
      weakParameterSymbols n R W W d 0 (k : ℝ) := by
    refine mem_weakParameterSymbols_iff_forall_mem.2 ⟨fun _ r hr ↦ indicator_of_notMem hr _,
      .ofParameter hd _ hg.contDiffOn fun j ↦ ?_, fun p r hr ↦ ?_⟩
    · obtain ⟨C, hC⟩ := hR.isCompact_closure.exists_bound_of_continuousOn
        (hg.continuous_iteratedDeriv j (mod_cast le_top)).continuousOn
      exact ⟨C, fun r hr ↦ hC r (subset_closure hr)⟩
    · have hr0 : (-r) ^ k ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 (ne_of_mem_of_not_mem hr h0))
      rw [indicator_of_mem (SetLike.mem_coe.2 hr),
        WeakParameterSymbol.coefficient_ofParameter _ _ _ _ _ hr,
        Complex.ofReal_neg, Complex.ofReal_natCast, Complex.cpow_neg, Complex.cpow_natCast,
        inv_smul_smul₀ hr0]
  have h := comp_mem_weakParameterSymbols h0 hpow ha
  rw [zero_add, add_comm] at h
  convert h using 3 with p r
  by_cases hr : r ∈ R
  · rw [indicator_of_mem (SetLike.mem_coe.2 hr), ContinuousLinearMap.id_comp]
  · rw [apply_eq_zero_of_mem_weakParameterSymbols ha p hr, ContinuousLinearMap.comp_zero]

/-! ### Derivatives -/

/-- If the parameter region avoids the ray `[0, ∞)`, the elements of `S^{m, δ}` are holomorphic in
the parameter. -/
theorem contDiffOn_of_mem_weakParameterSymbols (hR : ∀ r ∈ R, -r ∈ Complex.slitPlane)
    (ha : a ∈ weakParameterSymbols n R V W d m δ) (p : CoordinateSpace n × CoordinateSpace n) :
    ContDiffOn ℂ ∞ (a p) R := by
  obtain ⟨b, hb⟩ := ha
  rw [funext (hb p)]
  refine ContDiffOn.smul (DifferentiableOn.contDiffOn (E := ℂ) (fun r hr ↦ ?_) R.isOpen)
    (b.contDiffOn_coefficient p)
  exact (differentiableAt_id.neg.cpow_const (hR r hr)).differentiableWithinAt

/-- The parameter derivative of a symbol in `S^{m, δ}` lies in `S^{m, δ + 1} + S^{m + d, δ}`: it
either costs one parameter order or `d` frequency orders. -/
theorem indicator_deriv_mem_sup_weakParameterSymbols (hR : ∀ r ∈ R, -r ∈ Complex.slitPlane)
    (ha : a ∈ weakParameterSymbols n R V W d m δ) :
    (fun p ↦ (R : Set ℂ).indicator (deriv (a p))) ∈
      weakParameterSymbols n R V W d m (δ + 1) ⊔ weakParameterSymbols n R V W d (m + d) δ := by
  obtain ⟨b, hb⟩ := ha
  refine Submodule.mem_sup.2 ⟨_, ⟨(δ : ℂ) • b, fun _ _ ↦ rfl⟩, _,
    ⟨WeakParameterSymbol.parameterDeriv b, fun _ _ ↦ rfl⟩, ?_⟩
  funext p r
  by_cases hr : r ∈ R
  · have h1 := ((hasDerivAt_id r).neg.cpow_const (c := ((-δ : ℝ) : ℂ)) (hR r hr)).smul
      ((b.contDiffAt_coefficient p hr (N := 1)).differentiableAt (by simp)).hasDerivAt
    rw [indicator_of_mem (SetLike.mem_coe.2 hr), funext (hb p)]
    refine Eq.trans ?_ h1.deriv.symm
    simp only [Pi.add_apply, WeakParameterSymbol.coefficient_parameterDeriv _ _ hr,
      WeakParameterSymbol.coefficient_smul, Pi.smul_apply, smul_smul]
    push_cast
    rw [add_comm]
    congr 2
    simp only [Pi.neg_apply, id_eq]
    ring_nf
  · simp [hr, WeakParameterSymbol.coefficient_of_notMem]

section

variable [CompleteSpace W]

/-- The frequency derivative `∂_{ξ_l}` maps `S^{m, δ}` to `S^{m - 1, δ}`. -/
theorem coordinateDeriv_snd_mem_weakParameterSymbols
    (ha : a ∈ weakParameterSymbols n R V W d m δ) (l : Fin n) :
    (fun p r ↦ coordinateDeriv [l] (fun η ↦ a (p.1, η) r) p.2) ∈
      weakParameterSymbols n R V W d (m - 1) δ := by
  obtain ⟨b, hb⟩ := ha
  refine ⟨WeakParameterSymbol.frequencyDeriv l b, fun p r ↦ ?_⟩
  simp_rw [WeakParameterSymbol.coefficient_frequencyDeriv, hb]
  exact congrFun (coordinateDeriv_const_smul (𝕜 := ℂ) [l] (fun η ↦ b.coefficient (p.1, η) r) _) p.2

/-- The position derivative `∂_{x_l}` maps `S^{m, δ}` to itself. -/
theorem coordinateDeriv_fst_mem_weakParameterSymbols
    (ha : a ∈ weakParameterSymbols n R V W d m δ) (l : Fin n) :
    (fun p r ↦ coordinateDeriv [l] (fun y ↦ a (y, p.2) r) p.1) ∈
      weakParameterSymbols n R V W d m δ := by
  obtain ⟨b, hb⟩ := ha
  refine ⟨WeakParameterSymbol.spatialDeriv l b, fun p r ↦ ?_⟩
  simp_rw [WeakParameterSymbol.coefficient_spatialDeriv, hb]
  exact congrFun (coordinateDeriv_const_smul (𝕜 := ℂ) [l] (fun y ↦ b.coefficient (y, p.2) r) _) p.1

end

/-! ### Estimates in the parameter -/

/-- The estimates of a symbol in `S^{m, δ}`: on compact sets of positions, and uniformly in `r`,

`‖∂ₓ^α ∂_ξ^β a(x, ξ, r)‖ ≤ C |r| ^ (-δ) ⟨ξ⟩ ^ (m - |β|)`,

where `|r| ^ (-δ) = |λ| ^ δ`. -/
theorem exists_norm_mixedDeriv_le_of_mem_weakParameterSymbols
    (ha : a ∈ weakParameterSymbols n R V W d m δ) {K : Set (CoordinateSpace n)} (hK : IsCompact K)
    (α β : List (Fin n)) :
    ∃ C, 0 ≤ C ∧ ∀ r : ℂ, ∀ x ∈ K, ∀ ξ, ‖mixedDeriv α β (fun p ↦ a p r) x ξ‖ ≤
      C * ‖r‖ ^ (-δ) * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2) := by
  obtain ⟨b, hb⟩ := ha
  obtain ⟨C, hC0, hC⟩ := b.exists_bound_eval hK α β
  refine ⟨C, hC0, fun r x hx ξ ↦ ?_⟩
  have h : (fun p ↦ a p r) = (-r) ^ ((-δ : ℝ) : ℂ) • (b.eval r).coefficient :=
    funext fun p ↦ by simp [hb]
  rw [h, mixedDeriv_const_smul, norm_smul, Complex.norm_cpow_real, norm_neg, mul_comm C, mul_assoc]
  gcongr
  exact hC r x hx ξ

/-- A symbol of frequency order `-∞` and parameter order `δ` is rapidly decreasing in `ξ`, with
every derivative in `(x, ξ)`, and `O(|λ| ^ δ)` in the parameter. -/
theorem exists_norm_mixedDeriv_le_of_forall_mem_weakParameterSymbols
    (ha : ∀ m, a ∈ weakParameterSymbols n R V W d m δ) {K : Set (CoordinateSpace n)}
    (hK : IsCompact K) (α β : List (Fin n)) (N : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ r : ℂ, ∀ x ∈ K, ∀ ξ, ‖mixedDeriv α β (fun p ↦ a p r) x ξ‖ ≤
      C * ‖r‖ ^ (-δ) * (1 + ‖ξ‖ ^ 2) ^ (-N) := by
  have h := exists_norm_mixedDeriv_le_of_mem_weakParameterSymbols (ha (β.length - 2 * N)) hK α β
  rwa [show ((β.length : ℝ) - 2 * N - β.length) / 2 = -N by ring] at h

/-- At every parameter, the value of an element of `S^{m, δ}` is a symbol of order `m`. -/
theorem exists_forall_coefficient_eq_of_mem_weakParameterSymbols
    (ha : a ∈ weakParameterSymbols n R V W d m δ) :
    ∃ s : ℂ → Symbol n V W m, ∀ r p, (s r).coefficient p = a p r := by
  obtain ⟨b, hb⟩ := ha
  exact ⟨fun r ↦ (-r) ^ ((-δ : ℝ) : ℂ) • b.eval r, fun r p ↦ by simp [hb]⟩

/-- Every continuous seminorm on the symbols of order `m` is `O(|λ| ^ δ)` on the values of an
element of `S^{m, δ}`. -/
theorem exists_forall_seminorm_le_of_mem_weakParameterSymbols
    (ha : a ∈ weakParameterSymbols n R V W d m δ) {s : ℂ → Symbol n V W m}
    (hs : ∀ r p, (s r).coefficient p = a p r) {ρ : Seminorm ℂ (Symbol n V W m)}
    (hρ : Continuous ρ) :
    ∃ C, 0 ≤ C ∧ ∀ r, ρ (s r) ≤ C * ‖r‖ ^ (-δ) := by
  obtain ⟨t, D, hD, h⟩ := Symbol.exists_le_sum_seminorm_of_continuous ρ hρ
  choose B hB0 hB using fun i : TopologicalSpace.Compacts (CoordinateSpace n) × List (Fin n) ×
    List (Fin n) ↦
      exists_norm_mixedDeriv_le_of_mem_weakParameterSymbols ha i.1.isCompact i.2.1 i.2.2
  refine ⟨D * ∑ i ∈ t, B i, mul_nonneg hD (Finset.sum_nonneg fun i _ ↦ hB0 i), fun r ↦ ?_⟩
  refine (h _).trans ?_
  rw [mul_assoc, Finset.sum_mul]
  gcongr with i
  refine Symbol.seminorm_le_bound _ _ _ _ (mul_nonneg (hB0 i) (by positivity)) fun x hx ξ ↦ ?_
  rw [show (s r).coefficient = fun p ↦ a p r from funext (hs r)]
  exact hB i r x hx ξ

/-- **Operator norms in the parameter.** If an element of `S^{m, δ}`, with values in the operators
between two Hilbert spaces, vanishes at positions outside a fixed compact set, the operators
`H^t → H^{t - m}` quantizing its values have norm `O(|λ| ^ δ)`. -/
theorem exists_forall_norm_quantizeSobolev_le_of_mem_weakParameterSymbols
    {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    {a : CoordinateSpace n × CoordinateSpace n → ℂ → V →L[ℂ] W}
    (ha : a ∈ weakParameterSymbols n R V W d m δ) {s : ℂ → Symbol n V W m}
    (hs : ∀ r p, (s r).coefficient p = a p r) {K : Set (CoordinateSpace n)} (hK : IsCompact K)
    (haK : ∀ x ∉ K, ∀ ξ r, a (x, ξ) r = 0) (t : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ r, ∀ hc : (s r).HasCompactSpatialSupport,
      ‖(s r).quantizeSobolev hc t‖ ≤ C * ‖r‖ ^ (-δ) := by
  obtain ⟨T, D, hD, h⟩ := Symbol.exists_norm_quantizeSobolev_le_sum_seminorm (V := V) (W := W)
    (m := m) ⟨K, hK⟩ t
  choose B hB0 hB using fun α ↦ exists_forall_seminorm_le_of_mem_weakParameterSymbols ha hs
    (Symbol.withSeminorms.continuous_seminorm (⟨K, hK⟩, α, []))
  refine ⟨D * ∑ α ∈ T, B α, mul_nonneg hD (Finset.sum_nonneg fun α _ ↦ hB0 α), fun r hc ↦ ?_⟩
  refine (h _ hc fun x hx ξ ↦ (hs r _).trans (haK x hx ξ r)).trans ?_
  rw [mul_assoc, Finset.sum_mul]
  gcongr with α
  simpa only [Symbol.seminormFamily_apply] using hB α r

/-! ### Asymptotic summation -/

/-- **Asymptotic summation at a fixed parameter order.** For symbols `aₖ ∈ S^{m_k, δ}` with
frequency orders decreasing to `-∞` there is `b ∈ S^{m₀, δ}` with
`b - ∑_{k < N} aₖ ∈ S^{m_N, δ}` for every `N`. -/
theorem exists_mem_weakParameterSymbols_forall_sub_sum_mem {m : ℕ → ℝ} (hm : Antitone m)
    (hm' : Tendsto m atTop atBot)
    {a : ℕ → CoordinateSpace n × CoordinateSpace n → ℂ → V →L[ℂ] W}
    (ha : ∀ k, a k ∈ weakParameterSymbols n R V W d (m k) δ) :
    ∃ b ∈ weakParameterSymbols n R V W d (m 0) δ, ∀ N,
      b - ∑ k ∈ Finset.range N, a k ∈ weakParameterSymbols n R V W d (m N) δ := by
  choose c hc using ha
  obtain ⟨b, hb⟩ := WeakParameterSymbol.exists_asymptoticSum hm hm' c
  refine ⟨_, ⟨b, fun _ _ ↦ rfl⟩, fun N ↦ ?_⟩
  refine (WeakParameterSymbol.isAsymptoticSum_iff.1 hb N).imp fun e he p r ↦ ?_
  simp [← he, hc, smul_sub, Finset.smul_sum]

/-! ### Powers and resolvents -/

/-- The pointwise power `b ^ k`, for `k ≠ 0`, of a weakly parameter-dependent symbol of order `m` is
one of order `k m`. -/
private theorem exists_forall_coefficient_eq_pow (b : WeakParameterSymbol n R V V d m) {k : ℕ}
    (hk : k ≠ 0) : ∃ c : WeakParameterSymbol n R V V d (k * m),
      ∀ p r, c.coefficient p r = b.coefficient p r ^ k := by
  induction k, Nat.one_le_iff_ne_zero.2 hk using Nat.le_induction with
  | base => exact ⟨b.inclusion (by simp) le_rfl, by simp⟩
  | succ k hk' ih =>
    obtain ⟨c, hc⟩ := ih (Nat.one_le_iff_ne_zero.1 hk')
    refine ⟨(c.comp b).inclusion (by push_cast; linarith) le_rfl, fun p r ↦ ?_⟩
    rw [WeakParameterSymbol.coefficient_inclusion, WeakParameterSymbol.coefficient_comp, hc,
      pow_succ, ContinuousLinearMap.mul_def]

/-- The pointwise power `a ^ k`, for `k ≠ 0`, of a symbol `a ∈ S^{m, δ}` lies in `S^{k m, k δ}`. -/
theorem pow_mem_weakParameterSymbols
    {a : CoordinateSpace n × CoordinateSpace n → ℂ → V →L[ℂ] V}
    (ha : a ∈ weakParameterSymbols n R V V d m δ) {k : ℕ} (hk : k ≠ 0) :
    (fun p r ↦ a p r ^ k) ∈ weakParameterSymbols n R V V d (k * m) (k * δ) := by
  obtain ⟨b, hb⟩ := ha
  obtain ⟨c, hc⟩ := exists_forall_coefficient_eq_pow b hk
  refine ⟨c, fun p r ↦ ?_⟩
  simp only [hb, hc, smul_pow, ← Complex.cpow_nat_mul]
  push_cast
  ring_nf

namespace WeakParameterSymbol

variable [CompleteSpace V] {p : Symbol n V V d} (hp : p.IsParameterElliptic R)

include hp

/-- The resolvent symbol `(λ - p)⁻¹` of a parameter-elliptic symbol lies in `S^{0, -1}`: it decays
like `λ⁻¹` if no frequency order is gained. -/
theorem coefficient_resolvent_mem_weakParameterSymbols :
    (resolvent p hp).coefficient ∈ weakParameterSymbols n R V V d 0 (-1) :=
  ⟨-normalizedResolvent p hp, fun q r ↦ by simp [coefficient_resolvent_eq_smul]⟩

/-- **Powers of the resolvent.** For a parameter-elliptic symbol `p` of order `d`, the power
`(λ - p)^{-(i + j)}` lies in `S^{-i d, -j}`: of its `i + j` factors, `i` can be used to gain `d`
frequency orders each, and the other `j` to gain a factor `λ⁻¹` each. -/
theorem coefficient_resolvent_pow_mem_weakParameterSymbols {i j : ℕ} (hij : i + j ≠ 0) :
    (fun q r ↦ (resolvent p hp).coefficient q r ^ (i + j)) ∈
      weakParameterSymbols n R V V d (-(i * d)) (-j) := by
  have h (hj : j ≠ 0) := pow_mem_weakParameterSymbols
    (coefficient_resolvent_mem_weakParameterSymbols hp) hj
  rcases eq_or_ne i 0 with rfl | hi
  · simpa using h (by simpa using hij)
  obtain ⟨b, hb⟩ := exists_forall_coefficient_eq_pow (resolvent p hp) hi
  rcases eq_or_ne j 0 with rfl | hj
  · exact ⟨b.inclusion (by simp) le_rfl, by simp [hb]⟩
  obtain ⟨c, hc⟩ := h hj
  refine ⟨(b.comp c).inclusion (by simp) le_rfl, fun q r ↦ ?_⟩
  simp only [coefficient_inclusion, coefficient_comp, pow_add, hc, hb, mul_smul_comm,
    ContinuousLinearMap.mul_def]
  simp

omit [CompleteSpace V] hp in
/-- A weakly parameter-dependent symbol `a` has parameter decay, as needed for its Balakrishnan
integrals to be symbols, if and only if it lies in `S^{m - d, 1}`. -/
theorem hasParameterDecay_iff_coefficient_mem_weakParameterSymbols (h0 : (0 : ℂ) ∉ R)
    {a : WeakParameterSymbol n R V W d m} :
    a.HasParameterDecay ↔ a.coefficient ∈ weakParameterSymbols n R V W d (m - d) 1 := by
  rw [hasParameterDecay_iff, ← Int.cast_one, mem_weakParameterSymbols_intCast_iff]
  refine exists_congr fun b ↦ forall₂_congr fun q r ↦ ?_
  by_cases hr : r ∈ R
  · rw [zpow_neg_one, eq_inv_smul_iff₀ (ne_of_mem_of_not_mem hr h0), eq_comm]
  · simp [coefficient_of_notMem _ q r hr]

end WeakParameterSymbol

end TauCeti
