/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Basic
public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.AsymptoticSum
public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Homogeneous
import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.SymbolMap

/-!
# Weakly polyhomogeneous symbols

A weakly parameter-dependent symbol `a(x, ξ, r)` of frequency order `m` and anisotropy `d`
(`TauCeti.WeakParameterSymbol`) is *weakly polyhomogeneous* of degree `μ` if it has an expansion

`a ∼ a₀ + a₁ + a₂ + ⋯`

whose `k`-th term is a weakly parameter-dependent symbol of frequency order `m - k`,
quasi-homogeneous of degree `μ - k` under the dilations `(ξ, r) ↦ (t ξ, t ^ (-d) r)` at large
frequencies (`TauCeti.WeakParameterSymbol.IsQuasiHomogeneousAbove`). These are the weakly
homogeneous expansions of Grubb and Seeley. They are the counterpart for symbols depending on a
spectral parameter `λ = 1 / r` of the expansions of classical symbols, and the resolvent
parametrix of a parameter-elliptic classical symbol has such an expansion. The order `m` and the
degree `μ` are separate data: the order measures the growth in the frequency uniformly in the
parameter, while the degree counts the frequency and the parameter together. For instance the
resolvent `(λ - p)⁻¹` of a symbol `p` homogeneous of degree `d` has degree `-d`.

The terms are required to be quasi-homogeneous above one radius common to all of them.

## Main declarations

* `TauCeti.WeakParameterSymbol.IsPolyhomogeneous a μ`: `a` is weakly polyhomogeneous of degree `μ`.
* `TauCeti.WeakParameterSymbol.polyhomogeneousSubmodule`: the space of these symbols.
* `TauCeti.WeakParameterSymbol.IsAsymptoticSum.isPolyhomogeneous`: asymptotic sums of
  quasi-homogeneous symbols are weakly polyhomogeneous.
* `TauCeti.WeakParameterSymbol.IsAsymptoticSum.isPolyhomogeneous_of_forall_isAsymptoticSum`: it is
  enough to expand `a` into symbols which themselves have expansions into quasi-homogeneous symbols.
* `TauCeti.WeakParameterSymbol.IsPolyhomogeneous.of_forall_exists_coefficient_sub_eq`: the property
  only depends on the symbol modulo symbols of order `-∞`.
* `TauCeti.WeakParameterSymbol.IsAsymptoticSum.coefficient_term_eq`: for `μ > m - 1`, the terms are
  determined by the symbol at large frequencies and at the parameters whose dilation orbit stays in
  `R`.
* `TauCeti.WeakParameterSymbol.IsPolyhomogeneous.spatialDeriv`,
  `TauCeti.WeakParameterSymbol.IsPolyhomogeneous.frequencyDeriv`,
  `TauCeti.WeakParameterSymbol.IsPolyhomogeneous.comp`: position derivatives keep the degree,
  frequency derivatives lower it by `1`, and pointwise compositions add the degrees.
* `TauCeti.WeakParameterSymbol.isPolyhomogeneous_ofSymbol`: classical symbols of order `m`, as
  symbols independent of the parameter, are weakly polyhomogeneous of degree `m`.

## References

* G. Grubb and R. T. Seeley, *Weakly parametric pseudodifferential operators and Atiyah–Patodi–
  Singer boundary problems*, Invent. Math. 121 (1995), 481–529, §1.
-/

public section

noncomputable section

namespace TauCeti

namespace WeakParameterSymbol

variable {n : ℕ} {R : TopologicalSpace.Opens ℂ} {V W : Type*} [NormedAddCommGroup V]
  [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] {d m m' μ ρ : ℝ}

/-- A weakly parameter-dependent symbol `a` of frequency order `m` is *weakly polyhomogeneous of
degree `μ`* if it is an asymptotic sum of weakly parameter-dependent symbols `aₖ` of orders `m - k`
which are quasi-homogeneous of degrees `μ - k` above a common radius. -/
def IsPolyhomogeneous (a : WeakParameterSymbol n R V W d m) (μ : ℝ) : Prop :=
  ∃ (ρ : ℝ) (t : ∀ k : ℕ, WeakParameterSymbol n R V W d (m - k)),
    (∀ k, (t k).IsQuasiHomogeneousAbove (μ - k) ρ) ∧
      IsAsymptoticSum (m := fun k : ℕ ↦ m - k) (inclusion (by simp) le_rfl a) t

theorem isPolyhomogeneous_iff {a : WeakParameterSymbol n R V W d m} :
    a.IsPolyhomogeneous μ ↔ ∃ (ρ : ℝ) (t : ∀ k : ℕ, WeakParameterSymbol n R V W d (m - k)),
      (∀ k, (t k).IsQuasiHomogeneousAbove (μ - k) ρ) ∧
        IsAsymptoticSum (m := fun k : ℕ ↦ m - k) (inclusion (by simp) le_rfl a) t :=
  Iff.rfl

/-- **Asymptotic sums of quasi-homogeneous symbols are weakly polyhomogeneous.** The orders `M k` of
the terms may be written in any form, and only have to be at most `m - k`. -/
theorem IsAsymptoticSum.isPolyhomogeneous {M : ℕ → ℝ} {b : WeakParameterSymbol n R V W d (M 0)}
    {t : ∀ k, WeakParameterSymbol n R V W d (M k)} (h : b.IsAsymptoticSum t)
    (hM : ∀ k, M k ≤ m - k) (ht : ∀ k, (t k).IsQuasiHomogeneousAbove (μ - k) ρ)
    {a : WeakParameterSymbol n R V W d m} (ha : a.coefficient = b.coefficient) :
    a.IsPolyhomogeneous μ := by
  refine ⟨ρ, fun k ↦ inclusion (hM k) le_rfl (t k), fun k ↦ (ht k).inclusion _,
    isAsymptoticSum_iff.2 fun N ↦ ?_⟩
  obtain ⟨c, hc⟩ := isAsymptoticSum_iff.1 h N
  exact ⟨inclusion (hM N) le_rfl c, by simpa only [coefficient_inclusion, ha] using hc⟩

/-- A quasi-homogeneous symbol is weakly polyhomogeneous of the same degree. -/
theorem IsQuasiHomogeneousAbove.isPolyhomogeneous {a : WeakParameterSymbol n R V W d m}
    (ha : a.IsQuasiHomogeneousAbove μ ρ) : a.IsPolyhomogeneous μ := by
  refine ⟨ρ,
    fun k ↦ if hk : k = 0 then WeakParameterSymbol.inclusion (by simp [hk]) le_rfl a else 0,
    fun k ↦ ?_, isAsymptoticSum_iff.2 fun N ↦ ?_⟩
  · by_cases hk : k = 0
    · subst hk
      simpa using ha
    · simp [hk]
  · rcases N with _ | N
    · exact ⟨WeakParameterSymbol.inclusion (by simp) le_rfl a, by simp⟩
    · refine ⟨0, ?_⟩
      rw [Finset.sum_eq_single 0 (fun k _ hk ↦ by simp [hk]) (by simp)]
      simp

@[simp]
theorem isPolyhomogeneous_zero : (0 : WeakParameterSymbol n R V W d m).IsPolyhomogeneous μ :=
  (isQuasiHomogeneousAbove_zero (ρ := 0)).isPolyhomogeneous

theorem IsPolyhomogeneous.add {a b : WeakParameterSymbol n R V W d m} (ha : a.IsPolyhomogeneous μ)
    (hb : b.IsPolyhomogeneous μ) : (a + b).IsPolyhomogeneous μ := by
  obtain ⟨ρ, t, ht, hat⟩ := ha
  obtain ⟨ρ', t', ht', hbt⟩ := hb
  refine ⟨max ρ ρ', _, fun k ↦ ((ht k).mono (le_max_left _ _)).add
    ((ht' k).mono (le_max_right _ _)), ?_⟩
  simpa only [map_add] using hat.add hbt

theorem IsPolyhomogeneous.smul {a : WeakParameterSymbol n R V W d m} (ha : a.IsPolyhomogeneous μ)
    (z : ℂ) : (z • a).IsPolyhomogeneous μ := by
  obtain ⟨ρ, t, ht, hat⟩ := ha
  exact ⟨ρ, _, fun k ↦ (ht k).smul z, by simpa only [map_smul] using hat.smul z⟩

theorem IsPolyhomogeneous.neg {a : WeakParameterSymbol n R V W d m} (ha : a.IsPolyhomogeneous μ) :
    (-a).IsPolyhomogeneous μ := by
  simpa using ha.smul (-1)

@[simp]
theorem isPolyhomogeneous_neg_iff {a : WeakParameterSymbol n R V W d m} :
    (-a).IsPolyhomogeneous μ ↔ a.IsPolyhomogeneous μ :=
  ⟨fun h ↦ neg_neg a ▸ h.neg, .neg⟩

theorem IsPolyhomogeneous.sub {a b : WeakParameterSymbol n R V W d m} (ha : a.IsPolyhomogeneous μ)
    (hb : b.IsPolyhomogeneous μ) : (a - b).IsPolyhomogeneous μ := by
  simpa only [sub_eq_add_neg] using ha.add hb.neg

theorem IsPolyhomogeneous.sum {ι : Type*} {s : Finset ι} {f : ι → WeakParameterSymbol n R V W d m}
    (hf : ∀ i ∈ s, (f i).IsPolyhomogeneous μ) : (∑ i ∈ s, f i).IsPolyhomogeneous μ :=
  Finset.sum_induction f (fun a ↦ a.IsPolyhomogeneous μ) (fun _ _ ha hb ↦ ha.add hb)
    isPolyhomogeneous_zero hf

variable (n R V W d m μ) in
/-- The space of the weakly parameter-dependent symbols of frequency order `m` and anisotropy `d`
which are weakly polyhomogeneous of degree `μ`. -/
def polyhomogeneousSubmodule : Submodule ℂ (WeakParameterSymbol n R V W d m) where
  carrier := {a | a.IsPolyhomogeneous μ}
  zero_mem' := isPolyhomogeneous_zero
  add_mem' ha hb := ha.add hb
  smul_mem' z _ ha := ha.smul z

@[simp]
theorem mem_polyhomogeneousSubmodule_iff {a : WeakParameterSymbol n R V W d m} :
    a ∈ polyhomogeneousSubmodule n R V W d m μ ↔ a.IsPolyhomogeneous μ :=
  Iff.rfl

/-- Raising the frequency order keeps weak polyhomogeneity and its degree. -/
theorem IsPolyhomogeneous.inclusion {a : WeakParameterSymbol n R V W d m}
    (ha : a.IsPolyhomogeneous μ) (h : m ≤ m') : (inclusion h le_rfl a).IsPolyhomogeneous μ := by
  obtain ⟨ρ, t, ht, hat⟩ := ha
  exact hat.isPolyhomogeneous (fun k ↦ by linarith) ht (by simp)

/-- Restricting the parameters to a smaller open set keeps weak polyhomogeneity and its degree. -/
theorem IsPolyhomogeneous.restrict {R' : TopologicalSpace.Opens ℂ}
    {a : WeakParameterSymbol n R V W d m} (ha : a.IsPolyhomogeneous μ) (h : R' ≤ R) :
    (WeakParameterSymbol.restrict h a).IsPolyhomogeneous μ := by
  obtain ⟨ρ, t, ht, hat⟩ := ha
  refine ⟨ρ, fun k ↦ WeakParameterSymbol.restrict h (t k), fun k ↦ (ht k).restrict h,
    isAsymptoticSum_iff.2 fun N ↦ ?_⟩
  obtain ⟨c, hc⟩ := isAsymptoticSum_iff.1 hat N
  refine ⟨WeakParameterSymbol.restrict h c, funext fun p ↦ funext fun r ↦ ?_⟩
  by_cases hr : r ∈ R'
  · simpa [hr] using congrFun (congrFun hc p) r
  · simp [coefficient_of_notMem _ p r hr]

/-- **Weak polyhomogeneity is a property of the symbol modulo symbols of order `-∞`.** If `b - a` is
a weakly parameter-dependent symbol of every order and `a` is weakly polyhomogeneous, then so is
`b`, of the same degree. -/
theorem IsPolyhomogeneous.of_forall_exists_coefficient_sub_eq
    {a b : WeakParameterSymbol n R V W d m} (ha : a.IsPolyhomogeneous μ)
    (h : ∀ ν : ℝ, ∃ c : WeakParameterSymbol n R V W d ν,
      b.coefficient - a.coefficient = c.coefficient) : b.IsPolyhomogeneous μ := by
  obtain ⟨ρ, t, ht, hat⟩ := ha
  exact ⟨ρ, t, ht, (hat.isAsymptoticSum_iff_forall_exists_coefficient_sub_eq
    (Filter.tendsto_atBot_add_const_left _ m
      (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))).2 (by simpa using h)⟩

/-- **Uniqueness of the terms.** If the terms of two expansions of the same symbol up to the `k`-th
are quasi-homogeneous of the same degrees `μ - j`, with `μ > m - 1`, then their `k`-th terms agree
at the nonzero frequencies above the radius and at the parameters whose dilation orbit stays in the
set `R` of reciprocal parameters. For a sector `R` these are all `r ∈ R`. The terms are not
determined below the radius. -/
theorem IsAsymptoticSum.coefficient_term_eq {a : WeakParameterSymbol n R V W d m}
    {t t' : ∀ k : ℕ, WeakParameterSymbol n R V W d (m - k)}
    (h : IsAsymptoticSum (m := fun k : ℕ ↦ m - k) (WeakParameterSymbol.inclusion (by simp) le_rfl a)
      t)
    (h' : IsAsymptoticSum (m := fun k : ℕ ↦ m - k)
      (WeakParameterSymbol.inclusion (by simp) le_rfl a) t') (k : ℕ)
    (ht : ∀ j ≤ k, (t j).IsQuasiHomogeneousAbove (μ - j) ρ)
    (ht' : ∀ j ≤ k, (t' j).IsQuasiHomogeneousAbove (μ - j) ρ)
    (hm : m - 1 < μ) (x : CoordinateSpace n) {ξ : CoordinateSpace n} (hξ : ρ ≤ ‖ξ‖) (hξ0 : ξ ≠ 0)
    {r : ℂ} (hr : ∀ s : ℝ, 1 ≤ s → ((s ^ d)⁻¹ : ℝ) • r ∈ R) :
    (t k).coefficient (x, ξ) r = (t' k).coefficient (x, ξ) r := by
  induction k using Nat.strong_induction_on generalizing ξ r with
  | _ k ih =>
  obtain ⟨c, hc⟩ := isAsymptoticSum_iff.1 h (k + 1)
  obtain ⟨c', hc'⟩ := isAsymptoticSum_iff.1 h' (k + 1)
  -- Along the orbit of `(ξ, r)` the terms before the `k`-th agree, so there the difference of the
  -- `k`-th terms is a difference of remainders, of order `m - (k + 1)`.
  refine sub_eq_zero.1 ((c' - c).eq_zero_of_eventually_coefficient_smul_eq (μ := μ - k)
    (by push_cast; linarith) (x := x) hξ0 (r := r) ?_)
  filter_upwards [Filter.eventually_ge_atTop 1] with s hs
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hlow : ∑ j ∈ Finset.range k, (t j).coefficient (x, s • ξ) (((s ^ d)⁻¹ : ℝ) • r) =
      ∑ j ∈ Finset.range k, (t' j).coefficient (x, s • ξ) (((s ^ d)⁻¹ : ℝ) • r) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk := Finset.mem_range.1 hj
    refine ih j hjk (fun i hi ↦ ht i (hi.trans hjk.le)) (fun i hi ↦ ht' i (hi.trans hjk.le)) ?_
      (smul_ne_zero hs0.ne' hξ0) fun u hu ↦ ?_
    · rw [norm_smul, Real.norm_of_nonneg hs0.le]
      exact hξ.trans (le_mul_of_one_le_left (norm_nonneg ξ) hs)
    · rw [smul_smul, ← mul_inv, ← Real.mul_rpow (zero_le_one.trans hu) hs0.le]
      exact hr _ (one_le_mul_of_one_le_of_one_le hu hs)
  have hr1 : r ∈ R := by simpa using hr 1 le_rfl
  rw [smul_sub, ← isQuasiHomogeneousAbove_iff.1 (ht k le_rfl) x ξ hξ r hr1 s hs (hr s hs),
    ← isQuasiHomogeneousAbove_iff.1 (ht' k le_rfl) x ξ hξ r hr1 s hs (hr s hs), coefficient_sub,
    ← hc, ← hc']
  simp only [Finset.sum_range_succ, Pi.sub_apply, Pi.add_apply, Finset.sum_apply, hlow]
  abel

/-- The diagonal sums `∑_{j + k = l} e j k` of symbols quasi-homogeneous of degrees `μ - j - k`
above a common radius are quasi-homogeneous of degrees `μ - l` above it. -/
theorem isQuasiHomogeneousAbove_diagonalTerms
    {e : ∀ j k : ℕ, WeakParameterSymbol n R V W d (m - j - k)}
    (he : ∀ j k : ℕ, (e j k).IsQuasiHomogeneousAbove (μ - j - k) ρ) (l : ℕ) :
    (diagonalTerms e l).IsQuasiHomogeneousAbove (μ - l) ρ := by
  refine isQuasiHomogeneousAbove_iff.2 fun x ξ hξ r hr t ht htr ↦ ?_
  simp only [coefficient_diagonalTerms, Finset.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j hj ↦
    isQuasiHomogeneousAbove_iff.1 ((he j (l - j)).congr_degree ?_) x ξ hξ r hr t ht htr
  rw [Nat.cast_sub (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]
  ring

/-- **Expanding the terms of an expansion.** If `a ∼ ∑ⱼ cⱼ` with `cⱼ` of order `m - j`, and every
`cⱼ` is an asymptotic sum of symbols `e j k` of orders `m - j - k`, quasi-homogeneous of degrees
`μ - j - k` above a common radius, then `a` is weakly polyhomogeneous of degree `μ`. -/
theorem IsAsymptoticSum.isPolyhomogeneous_of_forall_isAsymptoticSum
    {a : WeakParameterSymbol n R V W d m}
    {c : ∀ j : ℕ, WeakParameterSymbol n R V W d (m - j)}
    {e : ∀ j k : ℕ, WeakParameterSymbol n R V W d (m - j - k)}
    (ha : IsAsymptoticSum (m := fun j : ℕ ↦ m - j)
      (WeakParameterSymbol.inclusion (by simp) le_rfl a) c)
    (hc : ∀ j : ℕ, IsAsymptoticSum (m := fun k : ℕ ↦ m - j - k)
      (WeakParameterSymbol.inclusion (by simp) le_rfl (c j)) (e j))
    (he : ∀ j k : ℕ, (e j k).IsQuasiHomogeneousAbove (μ - j - k) ρ) : a.IsPolyhomogeneous μ :=
  ⟨ρ, _, isQuasiHomogeneousAbove_diagonalTerms he, ha.diagonalTerms hc⟩

/-- **The pointwise composition of weakly polyhomogeneous symbols** of degrees `μ'` and `μ` is
weakly polyhomogeneous of degree `μ' + μ`. -/
theorem IsPolyhomogeneous.comp {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U] {μ' : ℝ}
    {b : WeakParameterSymbol n R W U d m'} {a : WeakParameterSymbol n R V W d m}
    (hb : b.IsPolyhomogeneous μ') (ha : a.IsPolyhomogeneous μ) :
    (b.comp a).IsPolyhomogeneous (μ' + μ) := by
  obtain ⟨ρ', s, hs, hbs⟩ := hb
  obtain ⟨ρ, t, ht, hat⟩ := ha
  exact ⟨max ρ' ρ, _, isQuasiHomogeneousAbove_diagonalTerms fun j k ↦
    ((((hs j).mono (le_max_left _ _)).comp ((ht k).mono (le_max_right _ _))).inclusion _
      ).congr_degree (by ring), hbs.comp_diagonalTerms hat⟩

section Deriv

variable [CompleteSpace W]

/-- A position derivative of a weakly polyhomogeneous symbol is weakly polyhomogeneous of the same
degree. -/
theorem IsPolyhomogeneous.spatialDeriv {a : WeakParameterSymbol n R V W d m}
    (ha : a.IsPolyhomogeneous μ) (l : Fin n) : (spatialDeriv l a).IsPolyhomogeneous μ := by
  obtain ⟨ρ, t, ht, hat⟩ := ha
  exact (hat.spatialDeriv l).isPolyhomogeneous (fun _ ↦ le_rfl) (fun k ↦ (ht k).spatialDeriv l)
    (funext fun p ↦ funext fun r ↦ by simp)

/-- A frequency derivative of a weakly polyhomogeneous symbol of degree `μ` is weakly
polyhomogeneous of degree `μ - 1`. -/
theorem IsPolyhomogeneous.frequencyDeriv {a : WeakParameterSymbol n R V W d m}
    (ha : a.IsPolyhomogeneous μ) (l : Fin n) :
    (frequencyDeriv l a).IsPolyhomogeneous (μ - 1) := by
  obtain ⟨ρ, t, ht, hat⟩ := ha
  exact (hat.frequencyDeriv l).isPolyhomogeneous (fun k ↦ (sub_right_comm m (k : ℝ) 1).le)
    (fun k ↦ ((ht k).frequencyDeriv (lt_add_one ρ) l).congr_degree (sub_right_comm _ _ _))
    (funext fun p ↦ funext fun r ↦ by simp)

end Deriv

/-- **Classical symbols are weakly polyhomogeneous.** A classical symbol of order `m`, as a symbol
independent of the parameter, is weakly polyhomogeneous of degree `m`. -/
theorem isPolyhomogeneous_ofSymbol (a : ClassicalSymbol n V W m) :
    (ofSymbol a.toSymbol : WeakParameterSymbol n R V W d m).IsPolyhomogeneous m := by
  let χ : FrequencyCutoff (CoordinateSpace n) := default
  refine ⟨2, fun k ↦ ofSymbol (HomogeneousSymbol.cutoffSymbol χ (a.term k)),
    fun k ↦ isQuasiHomogeneousAbove_ofSymbol (Symbol.isHomogeneousAbove_cutoffSymbol χ _),
    isAsymptoticSum_iff.2 fun N ↦ ⟨ofSymbol (a.remainder χ N), funext fun p ↦ funext fun r ↦ ?_⟩⟩
  by_cases hr : r ∈ R
  · simp [hr]
  · simp [coefficient_of_notMem _ p r hr]

end WeakParameterSymbol

end TauCeti
