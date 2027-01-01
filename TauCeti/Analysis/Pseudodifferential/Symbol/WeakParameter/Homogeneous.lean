/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.Homogeneous
public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Deriv
public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Resolvent
public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Restrict
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Bounds

/-!
# Quasi-homogeneous weakly parameter-dependent symbols

A weakly parameter-dependent symbol `a(x, ξ, r)` of anisotropy `d` (`TauCeti.WeakParameterSymbol`)
depends on the reciprocal spectral parameter `r = 1 / λ`, which counts as `d` frequency orders. The
natural dilations are therefore `(ξ, r) ↦ (t ξ, t ^ (-d) r)`, that is `(ξ, λ) ↦ (t ξ, t ^ d λ)`.
If `p` is a symbol of order `d` homogeneous of degree `d` at large frequencies, as the principal
part of a classical elliptic operator of order `d` cut off near `ξ = 0`, then
`1 - (t ^ (-d) r) p(x, t ξ) = 1 - r p(x, ξ)` there. So the normalized resolvent `(1 - r p)⁻¹` is
invariant under these dilations at large frequencies, and the resolvent `r (1 - r p)⁻¹` is
multiplied by `t ^ (-d)`.

This file records this *quasi-homogeneity at large frequencies*
(`TauCeti.WeakParameterSymbol.IsQuasiHomogeneousAbove`) and its behaviour under the operations of
the calculus. Along the negative real axis of spectral parameters, a dilation of `r` is a
rescaling of the integration variable, so the Balakrishnan integral of a quasi-homogeneous symbol
is homogeneous in the frequency
(`TauCeti.WeakParameterSymbol.IsQuasiHomogeneousAbove.isHomogeneousAbove_balakrishnanIntegral`),
and the integral of an expansion into quasi-homogeneous terms is a classical symbol
(`TauCeti.WeakParameterSymbol.classicalBalakrishnanIntegral`): this is how the symbols of the
negative powers of elliptic operators acquire their classical expansions.

This is the weakly parametric counterpart of the quasi-homogeneity of strongly parameter-dependent
symbols, `TauCeti.ParameterSymbol.IsQuasiHomogeneousAbove`
(`TauCeti/Analysis/Pseudodifferential/Symbol/Parameter/Homogeneous.lean`), whose API it follows.

## Main declarations

* `TauCeti.WeakParameterSymbol.IsQuasiHomogeneousAbove a μ ρ`:
  `a(x, t ξ, t ^ (-d) r) = t ^ μ a(x, ξ, r)` for `t ≥ 1` and `‖ξ‖ ≥ ρ`, whenever `r` and
  `t ^ (-d) r` are reciprocal parameters.
* It is preserved by the linear operations, finite sums and the inclusions between frequency
  orders, and pointwise compositions add the degrees
  (`TauCeti.WeakParameterSymbol.IsQuasiHomogeneousAbove.comp`).
* `TauCeti.WeakParameterSymbol.IsQuasiHomogeneousAbove.of_coefficient_eq_smul`: multiplication by
  the parameter `r` lowers the degree by `d`.
* `TauCeti.WeakParameterSymbol.eq_zero_of_eventually_coefficient_smul_eq`: a symbol cannot grow
  along a dilation orbit with an exponent larger than its order.
* `TauCeti.WeakParameterSymbol.IsQuasiHomogeneousAbove.coefficient_eq_zero_of_lt`: a
  quasi-homogeneous symbol whose order is smaller than its degree vanishes at large frequencies and
  at the parameters whose dilation orbit stays in `R`.
* `TauCeti.WeakParameterSymbol.IsQuasiHomogeneousAbove.spatialDeriv`,
  `TauCeti.WeakParameterSymbol.IsQuasiHomogeneousAbove.frequencyDeriv`: a position derivative keeps
  the degree, and a frequency derivative lowers it by `1` above every larger radius.
  `TauCeti.WeakParameterSymbol.IsQuasiHomogeneousAbove.mixedDeriv_eval_smul` is the
  corresponding identity for the mixed derivatives `∂_x^α ∂_ξ^β`, of degree `μ - |β|`.
* `TauCeti.WeakParameterSymbol.isQuasiHomogeneousAbove_ofSymbol`: a parameter-independent symbol
  homogeneous of degree `μ` at large frequencies is quasi-homogeneous of degree `μ`.
* `TauCeti.WeakParameterSymbol.isQuasiHomogeneousAbove_normalizedResolvent`,
  `TauCeti.WeakParameterSymbol.isQuasiHomogeneousAbove_resolvent`: for `p` homogeneous of degree
  `d` above `ρ`, the normalized resolvent `(1 - r p)⁻¹` and the resolvent `r (1 - r p)⁻¹` are
  quasi-homogeneous of degrees `0` and `-d` above `ρ`.

## References

* G. Grubb and R. T. Seeley, *Weakly parametric pseudodifferential operators and Atiyah–Patodi–
  Singer boundary problems*, Invent. Math. 121 (1995), 481–529, §1 (the weakly homogeneous terms
  of weakly parametric symbols).
* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, second edition, Springer
  (2001), Chapter II, §9 (quasi-homogeneity of the resolvent parametrix).
-/

public section

noncomputable section

namespace TauCeti

namespace WeakParameterSymbol

variable {n : ℕ} {R : TopologicalSpace.Opens ℂ} {V W U : Type*} [NormedAddCommGroup V]
  [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup U]
  [NormedSpace ℂ U] {d m m' μ μ' ρ ρ' : ℝ}

/-- A weakly parameter-dependent symbol of anisotropy `d` is *quasi-homogeneous of degree `μ` above
the radius `ρ`* if `a(x, t ξ, t ^ (-d) r) = t ^ μ a(x, ξ, r)` for every `t ≥ 1` and every frequency
`ξ` of norm at least `ρ` such that both `r` and `t ^ (-d) r` lie in the set `R` of reciprocal
parameters. In the spectral parameter `λ = r⁻¹` the dilation is `(ξ, λ) ↦ (t ξ, t ^ d λ)`, under
which the normalized resolvent of a symbol homogeneous of degree `d` is invariant
(`TauCeti.WeakParameterSymbol.isQuasiHomogeneousAbove_normalizedResolvent`). -/
def IsQuasiHomogeneousAbove (a : WeakParameterSymbol n R V W d m) (μ ρ : ℝ) : Prop :=
  ∀ x ξ, ρ ≤ ‖ξ‖ → ∀ r ∈ R, ∀ t : ℝ, 1 ≤ t → ((t ^ d)⁻¹ : ℝ) • r ∈ R →
    a.coefficient (x, t • ξ) (((t ^ d)⁻¹ : ℝ) • r) = t ^ μ • a.coefficient (x, ξ) r

theorem isQuasiHomogeneousAbove_iff {a : WeakParameterSymbol n R V W d m} :
    a.IsQuasiHomogeneousAbove μ ρ ↔ ∀ x ξ, ρ ≤ ‖ξ‖ → ∀ r ∈ R, ∀ t : ℝ, 1 ≤ t →
      ((t ^ d)⁻¹ : ℝ) • r ∈ R →
        a.coefficient (x, t • ξ) (((t ^ d)⁻¹ : ℝ) • r) = t ^ μ • a.coefficient (x, ξ) r :=
  Iff.rfl

theorem IsQuasiHomogeneousAbove.mono {a : WeakParameterSymbol n R V W d m}
    (ha : a.IsQuasiHomogeneousAbove μ ρ) (h : ρ ≤ ρ') : a.IsQuasiHomogeneousAbove μ ρ' :=
  fun x ξ hξ => ha x ξ (h.trans hξ)

theorem IsQuasiHomogeneousAbove.congr_degree {a : WeakParameterSymbol n R V W d m}
    (ha : a.IsQuasiHomogeneousAbove μ ρ) (h : μ = μ') : a.IsQuasiHomogeneousAbove μ' ρ :=
  h ▸ ha

@[simp]
theorem isQuasiHomogeneousAbove_zero :
    (0 : WeakParameterSymbol n R V W d m).IsQuasiHomogeneousAbove μ ρ :=
  fun _ _ _ _ _ _ _ _ => by simp

theorem IsQuasiHomogeneousAbove.add {a b : WeakParameterSymbol n R V W d m}
    (ha : a.IsQuasiHomogeneousAbove μ ρ) (hb : b.IsQuasiHomogeneousAbove μ ρ) :
    (a + b).IsQuasiHomogeneousAbove μ ρ := fun x ξ hξ r hr t ht htr => by
  rw [coefficient_add, Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply,
    ha x ξ hξ r hr t ht htr, hb x ξ hξ r hr t ht htr, smul_add]

theorem IsQuasiHomogeneousAbove.smul {a : WeakParameterSymbol n R V W d m}
    (ha : a.IsQuasiHomogeneousAbove μ ρ) (c : ℂ) : (c • a).IsQuasiHomogeneousAbove μ ρ :=
  fun x ξ hξ r hr t ht htr => by
    rw [coefficient_smul, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
      ha x ξ hξ r hr t ht htr, smul_comm]

@[simp]
theorem isQuasiHomogeneousAbove_neg_iff {a : WeakParameterSymbol n R V W d m} :
    (-a).IsQuasiHomogeneousAbove μ ρ ↔ a.IsQuasiHomogeneousAbove μ ρ := by
  simp only [isQuasiHomogeneousAbove_iff, coefficient_neg, Pi.neg_apply, smul_neg, neg_inj]

theorem IsQuasiHomogeneousAbove.neg {a : WeakParameterSymbol n R V W d m}
    (ha : a.IsQuasiHomogeneousAbove μ ρ) : (-a).IsQuasiHomogeneousAbove μ ρ :=
  isQuasiHomogeneousAbove_neg_iff.2 ha

theorem IsQuasiHomogeneousAbove.sub {a b : WeakParameterSymbol n R V W d m}
    (ha : a.IsQuasiHomogeneousAbove μ ρ) (hb : b.IsQuasiHomogeneousAbove μ ρ) :
    (a - b).IsQuasiHomogeneousAbove μ ρ := by
  simpa only [sub_eq_add_neg] using ha.add hb.neg

theorem IsQuasiHomogeneousAbove.sum {ι : Type*} {s : Finset ι}
    {f : ι → WeakParameterSymbol n R V W d m} (hf : ∀ i ∈ s, (f i).IsQuasiHomogeneousAbove μ ρ) :
    (∑ i ∈ s, f i).IsQuasiHomogeneousAbove μ ρ :=
  fun x ξ hξ r hr t ht htr => by
    simp only [coefficient_sum, Finset.sum_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i hi => hf i hi x ξ hξ r hr t ht htr

/-- Raising the frequency order does not change the coefficients, hence not quasi-homogeneity.
(Raising the anisotropy changes the dilations, so only the frequency order is raised here.) -/
@[simp]
theorem isQuasiHomogeneousAbove_inclusion_iff {a : WeakParameterSymbol n R V W d m}
    (h : m ≤ m') :
    (inclusion h le_rfl a).IsQuasiHomogeneousAbove μ ρ ↔ a.IsQuasiHomogeneousAbove μ ρ := by
  simp only [isQuasiHomogeneousAbove_iff, coefficient_inclusion]

theorem IsQuasiHomogeneousAbove.inclusion {a : WeakParameterSymbol n R V W d m}
    (ha : a.IsQuasiHomogeneousAbove μ ρ) (h : m ≤ m') :
    (inclusion h le_rfl a).IsQuasiHomogeneousAbove μ ρ :=
  (isQuasiHomogeneousAbove_inclusion_iff h).2 ha

/-- The pointwise composition of symbols quasi-homogeneous of degrees `μ'` and `μ` above the radius
`ρ` is quasi-homogeneous of degree `μ' + μ` above `ρ`. -/
theorem IsQuasiHomogeneousAbove.comp {b : WeakParameterSymbol n R W U d m'}
    {a : WeakParameterSymbol n R V W d m} (hb : b.IsQuasiHomogeneousAbove μ' ρ)
    (ha : a.IsQuasiHomogeneousAbove μ ρ) : (b.comp a).IsQuasiHomogeneousAbove (μ' + μ) ρ :=
  fun x ξ hξ r hr t ht htr => by
    simp only [coefficient_comp, hb x ξ hξ r hr t ht htr, ha x ξ hξ r hr t ht htr,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul,
      Real.rpow_add (zero_lt_one.trans_le ht), mul_comm]

/-- Multiplication by the parameter `r` lowers the degree of quasi-homogeneity by the anisotropy
`d`, since `r` is scaled by `t ^ (-d)`. -/
theorem IsQuasiHomogeneousAbove.of_coefficient_eq_smul {a : WeakParameterSymbol n R V W d m}
    (ha : a.IsQuasiHomogeneousAbove μ ρ) {b : WeakParameterSymbol n R V W d m'}
    (hb : ∀ p r, b.coefficient p r = r • a.coefficient p r) :
    b.IsQuasiHomogeneousAbove (μ - d) ρ := fun x ξ hξ r hr t ht htr => by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  rw [hb, hb, ha x ξ hξ r hr t ht htr, Real.rpow_sub ht0, div_eq_mul_inv, mul_smul, smul_assoc,
    smul_comm r (t ^ μ), smul_comm ((t ^ d)⁻¹) (t ^ μ)]

/-- Restricting the parameters to a smaller open set keeps quasi-homogeneity. -/
theorem IsQuasiHomogeneousAbove.restrict {R' : TopologicalSpace.Opens ℂ}
    {a : WeakParameterSymbol n R V W d m} (ha : a.IsQuasiHomogeneousAbove μ ρ) (h : R' ≤ R) :
    (WeakParameterSymbol.restrict h a).IsQuasiHomogeneousAbove μ ρ := fun x ξ hξ r hr t ht htr => by
  rw [coefficient_restrict h a _ hr, coefficient_restrict h a _ htr,
    ha x ξ hξ r (h hr) t ht (h htr)]

/-- A parameter-independent symbol homogeneous of degree `μ` above the radius `ρ` is
quasi-homogeneous of degree `μ` above `ρ`, for every anisotropy. -/
theorem isQuasiHomogeneousAbove_ofSymbol {b : Symbol n V W m} (hb : b.IsHomogeneousAbove μ ρ) :
    (ofSymbol b : WeakParameterSymbol n R V W d m).IsQuasiHomogeneousAbove μ ρ :=
  fun x ξ hξ r hr t ht htr => by
    rw [coefficient_ofSymbol b _ htr, coefficient_ofSymbol b _ hr,
      Symbol.isHomogeneousAbove_iff.1 hb x ξ hξ t ht]

/-- **Growth along a dilation orbit.** If `a(x, t ξ, t ^ (-d) r) = t ^ μ T` for all large `t`, for a
nonzero frequency `ξ` and an operator `T`, and the order of `a` is smaller than `μ`, then `T = 0`:
the estimates of `a` only allow the growth `t ^ m`. -/
theorem eq_zero_of_eventually_coefficient_smul_eq (a : WeakParameterSymbol n R V W d m)
    (hm : m < μ) {x ξ : CoordinateSpace n} (hξ0 : ξ ≠ 0) {r : ℂ} {T : V →L[ℂ] W}
    (h : ∀ᶠ t : ℝ in Filter.atTop,
      a.coefficient (x, t • ξ) (((t ^ d)⁻¹ : ℝ) • r) = t ^ μ • T) : T = 0 := by
  obtain ⟨C, -, hC⟩ := a.exists_bound_eval (isCompact_singleton (x := x)) [] []
  refine norm_le_zero_iff.1
    (Real.nonpos_of_eventually_rpow_mul_le (C := C) hm (norm_ne_zero_iff.2 hξ0) ?_)
  filter_upwards [h, Filter.eventually_ge_atTop 0] with t hat ht0
  have h := hC (((t ^ d)⁻¹ : ℝ) • r) x rfl (t • ξ)
  rwa [mixedDeriv_nil_nil, coefficient_eval, hat, norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg ht0 μ), norm_smul, Real.norm_of_nonneg ht0,
    List.length_nil, Nat.cast_zero, sub_zero] at h

/-- **A quasi-homogeneous symbol of order smaller than its degree vanishes at large frequencies**,
at the parameters whose dilation orbit stays in the set `R` of reciprocal parameters. That is, if
`m < μ`, then `a(x, ξ, r) = 0` for every nonzero `ξ` with `‖ξ‖ ≥ ρ` and every `r` with
`t ^ (-d) r ∈ R` for all `t ≥ 1`. -/
theorem IsQuasiHomogeneousAbove.coefficient_eq_zero_of_lt {a : WeakParameterSymbol n R V W d m}
    (ha : a.IsQuasiHomogeneousAbove μ ρ) (hm : m < μ) (x : CoordinateSpace n)
    {ξ : CoordinateSpace n} (hξ : ρ ≤ ‖ξ‖) (hξ0 : ξ ≠ 0) {r : ℂ}
    (hr : ∀ t : ℝ, 1 ≤ t → ((t ^ d)⁻¹ : ℝ) • r ∈ R) : a.coefficient (x, ξ) r = 0 :=
  a.eq_zero_of_eventually_coefficient_smul_eq hm hξ0 <|
    (Filter.eventually_ge_atTop 1).mono fun t ht ↦
      ha x ξ hξ r (by simpa using hr 1 le_rfl) t ht (hr t ht)

section Deriv

variable [CompleteSpace W]

/-- A position derivative of a symbol quasi-homogeneous above the radius `ρ` is quasi-homogeneous
of the same degree above `ρ`. -/
theorem IsQuasiHomogeneousAbove.spatialDeriv {a : WeakParameterSymbol n R V W d m}
    (ha : a.IsQuasiHomogeneousAbove μ ρ) (l : Fin n) :
    (spatialDeriv l a).IsQuasiHomogeneousAbove μ ρ := by
  intro x ξ hξ r hr t ht htr
  have h : (fun y ↦ a.coefficient (y, t • ξ) (((t ^ d)⁻¹ : ℝ) • r)) =
      t ^ μ • fun y ↦ a.coefficient (y, ξ) r :=
    funext fun y ↦ ha y ξ hξ r hr t ht htr
  simp only [coefficient_spatialDeriv, h, coordinateDeriv_const_smul, Pi.smul_apply]

/-- A frequency derivative of a symbol quasi-homogeneous of degree `μ` above the radius `ρ` is
quasi-homogeneous of degree `μ - 1` above every larger radius `ρ'`. -/
theorem IsQuasiHomogeneousAbove.frequencyDeriv {a : WeakParameterSymbol n R V W d m}
    (ha : a.IsQuasiHomogeneousAbove μ ρ) (hρ : ρ < ρ') (l : Fin n) :
    (frequencyDeriv l a).IsQuasiHomogeneousAbove (μ - 1) ρ' := by
  intro x ξ hξ r hr t ht htr
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  set g : CoordinateSpace n → V →L[ℂ] W := fun η ↦ a.coefficient (x, η) r
  have hg : HasFDerivAt g (fderiv ℝ g ξ) (t⁻¹ • t • ξ) := by
    rw [inv_smul_smul₀ ht0.ne']
    exact (((a.contDiff_coefficient_apply hr).comp
      (contDiff_const.prodMk contDiff_id)).differentiable (by simp) ξ).hasFDerivAt
  have hdil : HasFDerivAt (fun η : CoordinateSpace n ↦ t ^ μ • g (t⁻¹ • η))
      (t ^ μ • (fderiv ℝ g ξ).comp (t⁻¹ • ContinuousLinearMap.id ℝ (CoordinateSpace n))) (t • ξ) :=
    (hg.comp (t • ξ) ((hasFDerivAt_id _).const_smul t⁻¹)).const_smul (t ^ μ)
  have heq : (fun η ↦ a.coefficient (x, η) (((t ^ d)⁻¹ : ℝ) • r)) =ᶠ[nhds (t • ξ)]
      fun η ↦ t ^ μ • g (t⁻¹ • η) := by
    have hlt : ρ < ‖t⁻¹ • t • ξ‖ := by
      rw [inv_smul_smul₀ ht0.ne']
      exact hρ.trans_le hξ
    filter_upwards [(isOpen_lt continuous_const
      (by fun_prop : Continuous fun η : CoordinateSpace n ↦ ‖t⁻¹ • η‖)).mem_nhds hlt] with η hη
    have h := ha x (t⁻¹ • η) (le_of_lt hη) r hr t ht htr
    rwa [smul_inv_smul₀ ht0.ne'] at h
  simp only [coefficient_frequencyDeriv, coordinateDeriv_singleton, heq.fderiv_eq, hdil.fderiv]
  simp [g, smul_smul, Real.rpow_sub_one ht0.ne', div_eq_mul_inv]

/-- The mixed derivatives `∂_x^α ∂_ξ^β a` of a symbol quasi-homogeneous of degree `μ` above the
radius `ρ` satisfy the identity of quasi-homogeneity of degree `μ - |β|` above every larger radius
`ρ'`: position derivatives keep the degree and each frequency derivative lowers it by `1`. -/
theorem IsQuasiHomogeneousAbove.mixedDeriv_eval_smul {a : WeakParameterSymbol n R V W d m}
    (ha : a.IsQuasiHomogeneousAbove μ ρ) (hρ : ρ < ρ') (α β : List (Fin n)) (x : CoordinateSpace n)
    {ξ : CoordinateSpace n} (hξ : ρ' ≤ ‖ξ‖) {r : ℂ} (hr : r ∈ R) {t : ℝ} (ht : 1 ≤ t)
    (htr : ((t ^ d)⁻¹ : ℝ) • r ∈ R) :
    mixedDeriv α β (a.eval (((t ^ d)⁻¹ : ℝ) • r)).coefficient x (t • ξ) =
      t ^ (μ - β.length) • mixedDeriv α β (a.eval r).coefficient x ξ := by
  have hnil (y : CoordinateSpace n) :
      mixedDeriv [] β (a.eval (((t ^ d)⁻¹ : ℝ) • r)).coefficient y (t • ξ) =
        t ^ (μ - β.length) • mixedDeriv [] β (a.eval r).coefficient y ξ := by
    induction β using List.reverseRecOn generalizing m μ ρ a with
    | nil => simpa using ha y ξ (hρ.le.trans hξ) r hr t ht htr
    | append_singleton β l ih =>
      obtain ⟨ρ₁, h₁, h₂⟩ := exists_between hρ
      simp only [← Symbol.mixedDeriv_frequencyDeriv, ← eval_frequencyDeriv]
      rw [ih (ha.frequencyDeriv h₁ l) h₂]
      congr 2
      simp
      ring
  have h : (fun y ↦ coordinateDeriv β
        (fun η ↦ (a.eval (((t ^ d)⁻¹ : ℝ) • r)).coefficient (y, η)) (t • ξ)) =
      t ^ (μ - β.length) • fun y ↦ coordinateDeriv β (fun η ↦ (a.eval r).coefficient (y, η)) ξ :=
    funext fun y ↦ by simpa [mixedDeriv_def] using hnil y
  rw [mixedDeriv_def, h, coordinateDeriv_const_smul, Pi.smul_apply, mixedDeriv_def]

end Deriv

section Resolvent

variable {p : Symbol n V V d}

/-- Dilating `r` by `t ^ (-d)` cancels the dilation of a symbol homogeneous of degree `d`:
`1 - (t ^ (-d) r) p(x, t ξ) = 1 - r p(x, ξ)` for `t ≥ 1` and `‖ξ‖ ≥ ρ`. -/
private theorem one_sub_smul_coefficient_smul (hpd : p.IsHomogeneousAbove d ρ)
    {x ξ : CoordinateSpace n} (hξ : ρ ≤ ‖ξ‖) (r : ℂ) {t : ℝ} (ht : 1 ≤ t) :
    1 - (((t ^ d)⁻¹ : ℝ) • r) • p.coefficient (x, t • ξ) = 1 - r • p.coefficient (x, ξ) := by
  have htd : t ^ d ≠ 0 := (Real.rpow_pos_of_pos (zero_lt_one.trans_le ht) d).ne'
  rw [Symbol.isHomogeneousAbove_iff.1 hpd x ξ hξ t ht, smul_assoc, smul_comm r, smul_smul,
    inv_mul_cancel₀ htd, one_smul]

variable [CompleteSpace V] {hp : p.IsParameterElliptic R}

/-- For a symbol `p` homogeneous of degree `d` above the radius `ρ`, the normalized resolvent
`(1 - r p)⁻¹` is quasi-homogeneous of degree `0` above `ρ`. -/
theorem isQuasiHomogeneousAbove_normalizedResolvent (hpd : p.IsHomogeneousAbove d ρ) :
    (normalizedResolvent p hp).IsQuasiHomogeneousAbove 0 ρ :=
  fun x ξ hξ r hr t ht htr => by
    rw [coefficient_normalizedResolvent _ htr, coefficient_normalizedResolvent _ hr,
      one_sub_smul_coefficient_smul hpd hξ r ht, Real.rpow_zero, one_smul]

/-- For a symbol `p` homogeneous of degree `d` above the radius `ρ`, the resolvent
`r (1 - r p)⁻¹ = (λ - p)⁻¹` is quasi-homogeneous of degree `-d` above `ρ`. -/
theorem isQuasiHomogeneousAbove_resolvent (hpd : p.IsHomogeneousAbove d ρ) :
    (resolvent p hp).IsQuasiHomogeneousAbove (-d) ρ :=
  fun x ξ hξ r hr t ht htr => by
    rw [coefficient_resolvent _ htr, coefficient_resolvent _ hr,
      one_sub_smul_coefficient_smul hpd hξ r ht, smul_assoc,
      Real.rpow_neg (zero_le_one.trans ht)]

end Resolvent

end WeakParameterSymbol

end TauCeti
