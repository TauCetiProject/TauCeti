/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.Normed
public import TauCeti.RingTheory.Huber.ZeroSequenceOfUnits
public import TauCeti.Analysis.Normed.Monoid.MulUnit
public import TauCeti.Analysis.Normed.Group.Rounding
public import TauCeti.Analysis.Normed.Unbundled.SmoothingSeminorm
import TauCeti.Algebra.Group.Basic
import TauCeti.Analysis.Normed.MulAction
import TauCeti.Analysis.Normed.Unbundled.RingSeminorm
import TauCeti.NumberTheory.Height.TateLimit
import TauCeti.RingTheory.Subsemiring.SpanSingleton

/-!
# Multiplicative pseudo-uniformisers of seminormed rings

A *multiplicative pseudo-uniformiser* of a seminormed ring `R` is a unit `ϖ` with
`0 < ‖ϖ‖ < 1` such that multiplication by `ϖ` scales the norm exactly:
`‖ϖ * x‖ = ‖ϖ‖ * ‖x‖` for every `x`. A seminormed ring is *Tate* (for its given norm) when it
has one. These are the quantitative counterparts of the topological notions
`TauCeti.Huber.IsPseudoUniformizer` and `TauCeti.Huber.IsTateRing`: the topological Tate property
of a ring does not imply that an arbitrary compatible norm admits a multiplicative
pseudo-uniformiser, so the normed notion records a property of the specified norm.

The exact scaling law propagates to every module with contractive scalar action: for
`IsBoundedSMul R M` and every integer `n`,
`‖ϖ ^ n • m‖ = ‖ϖ‖ ^ n * ‖m‖`. Consequently every vector `m` of nonzero norm has a unique
rescaling `ϖ ^ n • m` into the shell `‖ϖ‖ < ‖ϖ ^ n • m‖ ≤ 1`. These are the shell arguments
used throughout nonarchimedean functional analysis over Banach–Tate rings, for instance to turn
topological statements about bounded maps into norm estimates. The inverse norm formula and the
scaling law hold more generally for any unit `u` with `‖u * x‖ = ‖u‖ * ‖x‖`, whatever the size
of `‖u‖`. Only the formula `‖u ^ n‖ = ‖u‖ ^ n` for powers of such a unit still requires `0 < ‖u‖`.

The existence of a multiplicative pseudo-uniformiser forces `‖1‖ = 1`, so a Tate ring is
nonzero, and its powers provide a zero sequence of units (`TauCeti.HasZeroSequenceOfUnits`). An
ultrametric Tate commutative ring is a Tate ring in the topological sense. A
seminormed algebra with `‖1‖ = 1` over a normed field has a multiplicative pseudo-uniformiser
given by any scalar `c` with `0 < ‖c‖ < 1`; in particular nontrivially normed fields are Tate.

In an ultrametric commutative ring with `‖1‖ = 1`, the powers of the ideal `ϖ R°` of the closed
unit ball `R°` are the closed balls of radius `‖ϖ‖ ^ n`. So the norm topology of `R°` is its
`ϖ`-adic topology, and `R°` is `ϖ`-adically complete when `R` is complete. This is how
`ϖ`-adic completeness of the unit ball of a Banach algebra, such as the ring of restricted series
with integral coefficients, follows from metric completeness.

## Main definitions

* `TauCeti.NormedRing.PseudoUniformizer R`: a chosen multiplicative pseudo-uniformiser.
* `TauCeti.NormedRing.IsTate R`: the given norm on `R` admits a multiplicative
  pseudo-uniformiser.
* `TauCeti.NormedRing.PseudoUniformizer.toUnitClosedBall`: `ϖ` as an element of the closed unit
  ball `R°`.
* `TauCeti.NormedRing.PseudoUniformizer.ofNormMul`: a unit scaling the norm by a constant in
  `(0, 1)`, as a multiplicative pseudo-uniformiser.
* `TauCeti.NormedRing.PseudoUniformizer.liftAlgHom`: the algebra homomorphism `S → R° / ϖ R°`
  induced by a multiplicative map `S → R°` which is additive and linear modulo `ϖ R°`.

## Main results

* `TauCeti.NormedRing.norm_units_inv_pow_mul_of_norm_mul`: if `u` scales the norm by `c`, then
  `u⁻ⁿ` scales it by `c⁻ⁿ`.
* `TauCeti.NormedRing.eq_zero_of_norm_pow_mul_le` and
  `TauCeti.NormedRing.eq_zero_of_forall_exists_eq_mul`: vanishing criteria for an element `a` which
  scales the norm by `c`. The first concerns an element `d` such that `aⁿ d` decays faster than
  `cⁿ`, the second a bounded family each of whose values is `a` times another one.
* `TauCeti.NormedRing.norm_units_inv_of_norm_mul` and
  `TauCeti.NormedRing.norm_units_zpow_smul_of_norm_mul`: the inverse norm formula and exact
  scaling `‖u ^ n • m‖ = ‖u‖ ^ n * ‖m‖` for a unit `u` scaling the norm exactly.
* `TauCeti.NormedRing.norm_smul_of_isUnit_of_norm_eq_one`: a unit of norm one of a ring with
  multiplicative norm acts isometrically.
* `TauCeti.NormedRing.PseudoUniformizer.norm_zpow_smul`: exact scaling
  `‖ϖ ^ n • m‖ = ‖ϖ‖ ^ n * ‖m‖` on modules with contractive action.
* `TauCeti.NormedRing.PseudoUniformizer.existsUnique_norm_zpow_smul_mem_Ioc`: the shell
  `‖ϖ‖ < ‖ϖ ^ n • m‖ ≤ 1` determines `n` uniquely.
* `TauCeti.NormedRing.PseudoUniformizer.zpowCeil_norm_zpow_smul`: exact scaling survives
  rounding the norm of the module up to `‖ϖ‖ ^ ℤ ∪ {0}` (`TauCeti.zpowCeil`).
* `TauCeti.NormedRing.PseudoUniformizer.gelfandRadius_zpow_mul`: integer powers of `ϖ` scale
  the spectral seminorm `gelfandRadius` exactly.
* `TauCeti.NormedRing.PseudoUniformizer.isPseudoUniformizer`,
  `TauCeti.NormedRing.IsTate.hasZeroSequenceOfUnits`, and
  `TauCeti.NormedRing.IsTate.isTateRing`: comparison with the topological notions.
* `TauCeti.NormedRing.PseudoUniformizer.ofAlgebraMap`: small nonzero scalars of a normed field
  are multiplicative pseudo-uniformisers of norm-one algebras.
* `TauCeti.NormedRing.PseudoUniformizer.unitClosedBallQuotientMap`: a contractive algebra
  homomorphism induces a map of the closed unit balls modulo a small scalar.
* `TauCeti.NormedRing.PseudoUniformizer.mem_span_toUnitClosedBall_iff`: `ϖ R°` is the closed ball
  of radius `‖ϖ‖`.
* `TauCeti.NormedRing.PseudoUniformizer.mem_span_toUnitClosedBall_pow_iff`: `(ϖ R°) ^ n` is the
  closed ball of radius `‖ϖ‖ ^ n` in `R°`.
* `TauCeti.NormedRing.PseudoUniformizer.mk_eq_mk_iff` and
  `TauCeti.NormedRing.PseudoUniformizer.discreteTopology_quotient_span_toUnitClosedBall`: two
  elements of `R°` agree modulo `ϖ R°` exactly when their distance is at most `‖ϖ‖`, and `R° / ϖ R°`
  is discrete.
* `TauCeti.NormedRing.PseudoUniformizer.isAdic_span_toUnitClosedBall` and
  `TauCeti.NormedRing.PseudoUniformizer.isAdicComplete_span_toUnitClosedBall`: `R°` is `ϖ`-adic,
  and `ϖ`-adically complete when `R` is complete.

## References

* C. Johansson and J. Newton, *Extended eigenvarieties for overconvergent cohomology*,
  arXiv:1604.07739, §2.1.
-/

public section

open Set NNReal

namespace TauCeti.NormedRing

section Scaling

/-! ### Elements scaling the norm by a constant -/

/-- If left multiplication by the unit `u` scales the norm by `c`, then left multiplication by
`u⁻ⁿ` scales it by `c⁻ⁿ`. -/
theorem norm_units_inv_pow_mul_of_norm_mul {R : Type*} [SeminormedRing R] {u : Rˣ} {c : ℝ}
    (hu : ∀ x : R, ‖(u : R) * x‖ = c * ‖x‖) (n : ℕ) (x : R) :
    ‖((u⁻¹ ^ n : Rˣ) : R) * x‖ = c⁻¹ ^ n * ‖x‖ := by
  rw [Units.val_pow_eq_pow_val]
  refine apply_pow_mul_eq_pow_mul (h := fun x : R ↦ ‖x‖) (fun x ↦ ?_) n x
  rcases eq_or_ne c 0 with rfl | hc
  · have h₀ (y : R) : ‖y‖ = 0 := by rw [← Units.mul_inv_cancel_left u y, hu, zero_mul]
    rw [h₀, h₀, mul_zero]
  · rw [eq_inv_mul_iff_mul_eq₀ hc, ← hu, Units.mul_inv_cancel_left]

/-- Let left multiplication by `a` scale the norm by `c`. If `a ^ (M + j) * d` is bounded by a
multiple of `δ ^ j` for some `δ` with `|δ| < c`, then `d = 0`. -/
theorem eq_zero_of_norm_pow_mul_le {R : Type*} [NormedRing R] {a : R} {c δ C : ℝ} (hδ : |δ| < c)
    (ha : ∀ x : R, ‖a * x‖ = c * ‖x‖) {d : R} {M : ℕ}
    (h : ∀ j, ‖a ^ (M + j) * d‖ ≤ C * δ ^ j) : d = 0 := by
  have hc : 0 < c := (abs_nonneg δ).trans_lt hδ
  have hle (j : ℕ) : c ^ M * ‖d‖ ≤ C * (δ / c) ^ j := by
    have hj := h j
    rw [apply_pow_mul_eq_pow_mul (h := fun x : R ↦ ‖x‖) ha, pow_add] at hj
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hc j)]
    linarith
  have hlim := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (r := δ / c) (by
    rwa [abs_div, abs_of_pos hc, div_lt_one hc])).const_mul C
  rw [mul_zero] at hlim
  exact norm_le_zero_iff.1 <|
    nonpos_of_mul_nonpos_right (ge_of_tendsto' hlim hle) (pow_pos hc M)

/-- Let left multiplication by `a` scale the norm by `c < 1`. If each value of the bounded family
`d` is `a` times another value of `d`, then `d` vanishes. -/
theorem eq_zero_of_forall_exists_eq_mul {R X : Type*} [NonUnitalNormedRing R] {a : R} {c C : ℝ}
    (hc : c < 1) (ha : ∀ x : R, ‖a * x‖ = c * ‖x‖) {d : X → R} (hd : ∀ x, ‖d x‖ ≤ C)
    (h : ∀ x, ∃ y, d x = a * d y) (x : X) : d x = 0 := by
  choose σ hσ using h
  have hstep (x : X) : ‖d x‖ = c * ‖d (σ x)‖ := by rw [← ha, ← hσ]
  rcases le_or_gt c 0 with hc₀ | hc₀
  · exact norm_le_zero_iff.1
      ((hstep x).trans_le (mul_nonpos_of_nonpos_of_nonneg hc₀ (norm_nonneg _)))
  · exact norm_eq_zero.1 <| eq_zero_of_comp_eq_mul_of_abs_le (φ := σ) (h := fun x ↦ ‖d x‖)
      ((one_lt_inv₀ hc₀).2 hc) (fun x ↦ (eq_inv_mul_iff_mul_eq₀ hc₀.ne').2 (hstep x).symm)
      (fun x ↦ (abs_norm _).trans_le (hd x)) x

end Scaling

section Units

/-! ### Units scaling the norm exactly -/

variable {R : Type*} [SeminormedRing R] {u : Rˣ} (hu0 : 0 < ‖(u : R)‖)
  (hu : ∀ x : R, ‖(u : R) * x‖ = ‖(u : R)‖ * ‖x‖)
include hu0 hu

section Module

variable {M : Type*} [SeminormedAddGroup M] [MulActionWithZero R M] [IsBoundedSMul R M]

omit hu0 in
/-- **Exact scaling on modules**: a unit by which left multiplication scales the norm exactly
scales the norm of every vector exactly under a contractive scalar action. -/
theorem norm_units_smul_of_norm_mul (m : M) : ‖(u : R) • m‖ = ‖(u : R)‖ * ‖m‖ := by
  refine le_antisymm (norm_smul_le _ _) ?_
  rcases (norm_nonneg (u : R)).eq_or_lt with h0 | hu0
  · rw [← h0, zero_mul]
    exact norm_nonneg _
  calc ‖(u : R)‖ * ‖m‖ = ‖(u : R)‖ * ‖((u⁻¹ : Rˣ) : R) • (u : R) • m‖ := by simp [smul_smul]
    _ ≤ ‖(u : R)‖ * (‖((u⁻¹ : Rˣ) : R)‖ * ‖(u : R) • m‖) := by gcongr; exact norm_smul_le _ _
    _ = ‖(u : R) • m‖ := by
        rw [norm_units_inv_of_norm_mul hu]
        field_simp

omit hu0 in
/-- The inverse of a unit by which left multiplication scales the norm exactly
scales the norm of every vector by `‖u‖⁻¹` under a contractive scalar action. -/
theorem norm_units_inv_smul_of_norm_mul (m : M) :
    ‖((u⁻¹ : Rˣ) : R) • m‖ = ‖(u : R)‖⁻¹ * ‖m‖ := by
  rcases (norm_nonneg (u : R)).eq_or_lt with h0 | hu0
  · rw [← h0, inv_zero, zero_mul]
    exact le_antisymm ((norm_smul_le _ _).trans_eq
      (by rw [norm_eq_zero_of_norm_mul h0.symm hu, zero_mul])) (norm_nonneg _)
  · rw [eq_inv_mul_iff_mul_eq₀ hu0.ne', ← norm_units_smul_of_norm_mul hu]
    simp [smul_smul]

omit hu0 in
/-- **Exact scaling by integer powers**: `‖u ^ n • m‖ = ‖u‖ ^ n * ‖m‖` for every integer `n`,
for a unit `u` by which left multiplication scales the norm exactly, under a
contractive scalar action. -/
theorem norm_units_zpow_smul_of_norm_mul (n : ℤ) (m : M) :
    ‖((u ^ n : Rˣ) : R) • m‖ = ‖(u : R)‖ ^ n * ‖m‖ := by
  rw [mul_comm]
  cases n with
  | ofNat n =>
    simpa using norm_pow_smul_mul_pow (u := (u : R)) (r := ‖(u : R)‖) (s := 1)
      (fun m ↦ by rw [mul_one, norm_units_smul_of_norm_mul hu, mul_comm]) n m
  | negSucc n =>
    simpa [zpow_negSucc, ← inv_pow] using
      norm_pow_smul_mul_pow (u := ((u⁻¹ : Rˣ) : R)) (r := ‖(u : R)‖⁻¹) (s := 1)
        (fun m ↦ by rw [mul_one, norm_units_inv_smul_of_norm_mul hu, mul_comm]) (n + 1) m

end Module

/-- An integer power of a unit of positive norm by which left multiplication scales the norm
exactly has the corresponding power of its norm. -/
theorem norm_units_zpow_of_norm_mul (n : ℤ) : ‖((u ^ n : Rˣ) : R)‖ = ‖(u : R)‖ ^ n := by
  simpa [norm_one_of_norm_mul hu0.ne' hu] using norm_units_zpow_smul_of_norm_mul hu n (1 : R)

/-- A natural power of a unit of positive norm by which left multiplication scales the norm
exactly has the corresponding power of its norm. -/
theorem norm_units_pow_of_norm_mul (n : ℕ) : ‖(u : R) ^ n‖ = ‖(u : R)‖ ^ n := by
  simpa using norm_units_zpow_of_norm_mul hu0 hu n

end Units

section NormOne

variable {R M : Type*} [SeminormedRing R] [NormMulClass R] [SeminormedAddGroup M]
  [MulActionWithZero R M] [IsBoundedSMul R M]

/-- A unit of norm one of a ring with multiplicative norm acts isometrically under a contractive
scalar action. -/
theorem norm_smul_of_isUnit_of_norm_eq_one {u : R} (hu : IsUnit u) (h1 : ‖u‖ = 1) (m : M) :
    ‖u • m‖ = ‖m‖ := by
  obtain ⟨v, rfl⟩ := hu
  rw [norm_units_smul_of_norm_mul (fun x ↦ norm_mul _ _), h1, one_mul]

end NormOne

/-- A **multiplicative pseudo-uniformiser** of a seminormed ring `R`: a unit `ϖ` with
`0 < ‖ϖ‖ < 1` by which left multiplication scales the norm exactly, `‖ϖ * x‖ = ‖ϖ‖ * ‖x‖`.
This is data: it records a choice of such a unit for the given norm. -/
structure PseudoUniformizer (R : Type*) [SeminormedRing R] where
  /-- The chosen unit. -/
  unit : Rˣ
  /-- Left multiplication by the chosen unit scales the norm exactly. -/
  norm_mul : ∀ x : R, ‖(unit : R) * x‖ = ‖(unit : R)‖ * ‖x‖
  /-- The chosen unit has positive norm. -/
  norm_pos : 0 < ‖(unit : R)‖
  /-- The chosen unit has norm less than one. -/
  norm_lt_one : ‖(unit : R)‖ < 1

/-- A seminormed ring is **Tate** for its given norm when it admits a multiplicative
pseudo-uniformiser. This is a property of the specified norm; for an ultrametric commutative
ring it is stronger than the topological `TauCeti.Huber.IsTateRing` (`IsTate.isTateRing`).
Neither completeness nor the ultrametric inequality is included. -/
class IsTate (R : Type*) [SeminormedRing R] : Prop where
  /-- The given norm admits a multiplicative pseudo-uniformiser. -/
  nonempty_pseudoUniformizer : Nonempty (PseudoUniformizer R)

namespace PseudoUniformizer

variable {R : Type*} [SeminormedRing R] (ϖ : PseudoUniformizer R)

include ϖ in
/-- The existence of a multiplicative pseudo-uniformiser forces `‖1‖ = 1`. -/
theorem norm_one : ‖(1 : R)‖ = 1 := norm_one_of_norm_mul ϖ.norm_pos.ne' ϖ.norm_mul

include ϖ in
/-- A seminormed ring with a multiplicative pseudo-uniformiser satisfies `‖1‖ = 1`. -/
theorem normOneClass : NormOneClass R := ⟨ϖ.norm_one⟩

include ϖ in
/-- A seminormed ring with a multiplicative pseudo-uniformiser is nonzero. -/
theorem nontrivial : Nontrivial R :=
  have := ϖ.normOneClass
  NormOneClass.nontrivial

/-- The inverse of a multiplicative pseudo-uniformiser has the inverse norm. -/
@[simp]
theorem norm_inv : ‖((ϖ.unit⁻¹ : Rˣ) : R)‖ = ‖(ϖ.unit : R)‖⁻¹ :=
  norm_units_inv_of_norm_mul ϖ.norm_mul

section Module

variable {M : Type*} [SeminormedAddGroup M] [MulActionWithZero R M] [IsBoundedSMul R M]

/-- **Exact scaling on modules**: a multiplicative pseudo-uniformiser scales the norm of every
vector exactly under a contractive scalar action. -/
@[simp]
theorem norm_smul (m : M) : ‖(ϖ.unit : R) • m‖ = ‖(ϖ.unit : R)‖ * ‖m‖ :=
  norm_units_smul_of_norm_mul ϖ.norm_mul m

/-- The inverse of a multiplicative pseudo-uniformiser scales the norm of every vector by
`‖ϖ‖⁻¹` under a contractive scalar action. -/
@[simp]
theorem norm_inv_smul (m : M) :
    ‖((ϖ.unit⁻¹ : Rˣ) : R) • m‖ = ‖(ϖ.unit : R)‖⁻¹ * ‖m‖ :=
  norm_units_inv_smul_of_norm_mul ϖ.norm_mul m

/-- **Exact scaling by integer powers**: `‖ϖ ^ n • m‖ = ‖ϖ‖ ^ n * ‖m‖` for every integer `n`,
under a contractive scalar action. -/
@[simp]
theorem norm_zpow_smul (n : ℤ) (m : M) :
    ‖((ϖ.unit ^ n : Rˣ) : R) • m‖ = ‖(ϖ.unit : R)‖ ^ n * ‖m‖ :=
  norm_units_zpow_smul_of_norm_mul ϖ.norm_mul n m

/-- **The shell**: every vector `m` of nonzero norm has a unique rescaling `ϖ ^ n • m`, `n ∈ ℤ`,
with `‖ϖ‖ < ‖ϖ ^ n • m‖ ≤ 1`. -/
theorem existsUnique_norm_zpow_smul_mem_Ioc {m : M} (hm : ‖m‖ ≠ 0) :
    ∃! n : ℤ, ‖((ϖ.unit ^ n : Rˣ) : R) • m‖ ∈ Ioc ‖(ϖ.unit : R)‖ 1 := by
  simpa only [ϖ.norm_zpow_smul] using
    existsUnique_zpow_mul_mem_Ioc ϖ.norm_pos ϖ.norm_lt_one
      (lt_of_le_of_ne (norm_nonneg m) (Ne.symm hm))

omit [MulActionWithZero R M] [IsBoundedSMul R M] in
/-- For a vector `m` of nonzero norm and `δ > ‖ϖ‖ ^ k`, there is an integer `n` with
`‖ϖ‖ ^ n * ‖m‖ < δ` whose inverse factor satisfies
`(‖ϖ‖ ^ n)⁻¹ ≤ (‖ϖ‖ ^ (k + 1))⁻¹ * ‖m‖`. This is the common shell estimate for global
operator bounds and quantitative preimage bounds. -/
theorem exists_zpow_mul_norm_lt {m : M} (hm : ‖m‖ ≠ 0) {δ : ℝ} (k : ℤ)
    (hδ : ‖(ϖ.unit : R)‖ ^ k < δ) :
    ∃ n : ℤ, ‖(ϖ.unit : R)‖ ^ n * ‖m‖ < δ ∧
      (‖(ϖ.unit : R)‖ ^ n)⁻¹ ≤ (‖(ϖ.unit : R)‖ ^ (k + 1))⁻¹ * ‖m‖ := by
  set r := ‖(ϖ.unit : R)‖
  have hr0 : 0 < r := ϖ.norm_pos
  obtain ⟨n, ⟨hn₁, hn₂⟩, -⟩ :=
    existsUnique_zpow_mul_mem_Ioc ϖ.norm_pos ϖ.norm_lt_one
      (lt_of_le_of_ne (norm_nonneg m) (Ne.symm hm))
  have hpow : r ^ (n + k) = r ^ n * r ^ k := zpow_add₀ hr0.ne' n k
  refine ⟨n + k, ?_, ?_⟩
  · calc r ^ (n + k) * ‖m‖ = r ^ k * (r ^ n * ‖m‖) := by rw [hpow]; ring
         _ ≤ r ^ k * 1 := mul_le_mul_of_nonneg_left hn₂ (zpow_nonneg hr0.le _)
         _ < δ := by simpa using hδ
  · apply (inv_le_iff_one_le_mul₀ (zpow_pos hr0 (n + k))).mpr
    calc 1 = r⁻¹ * r := (inv_mul_cancel₀ hr0.ne').symm
      _ ≤ r⁻¹ * (r ^ n * ‖m‖) :=
        mul_le_mul_of_nonneg_left hn₁.le (inv_nonneg.mpr hr0.le)
      _ = ((r ^ (k + 1))⁻¹ * ‖m‖) * r ^ (n + k) := by
        rw [hpow, zpow_add_one₀ hr0.ne']
        field_simp

/-- **Exact scaling of the rounded norm**: after rounding the norm of `M` up to
`‖ϖ‖ ^ ℤ ∪ {0}`, integer powers of `ϖ` still scale it exactly,
`zpowCeil ‖ϖ‖ ‖ϖ ^ n • m‖ = ‖ϖ‖ ^ n * zpowCeil ‖ϖ‖ ‖m‖`. -/
theorem zpowCeil_norm_zpow_smul (n : ℤ) (m : M) :
    zpowCeil ‖(ϖ.unit : R)‖ ‖((ϖ.unit ^ n : Rˣ) : R) • m‖ =
      ‖(ϖ.unit : R)‖ ^ n * zpowCeil ‖(ϖ.unit : R)‖ ‖m‖ := by
  rw [ϖ.norm_zpow_smul, zpowCeil_zpow_mul ϖ.norm_pos]

end Module

/-- An integer power of a multiplicative pseudo-uniformiser has the corresponding power of its
norm. -/
@[simp]
theorem norm_zpow (n : ℤ) : ‖((ϖ.unit ^ n : Rˣ) : R)‖ = ‖(ϖ.unit : R)‖ ^ n :=
  norm_units_zpow_of_norm_mul ϖ.norm_pos ϖ.norm_mul n

/-- A natural power of a multiplicative pseudo-uniformiser has the corresponding power of its
norm. -/
@[simp]
theorem norm_pow (n : ℕ) : ‖(ϖ.unit : R) ^ n‖ = ‖(ϖ.unit : R)‖ ^ n :=
  norm_units_pow_of_norm_mul ϖ.norm_pos ϖ.norm_mul n

/-- A positive power of a multiplicative pseudo-uniformiser is again one. -/
def pow (n : ℕ) (hn : n ≠ 0) : PseudoUniformizer R where
  unit := ϖ.unit ^ n
  norm_mul x := by
    simpa [ϖ.norm_pow] using ϖ.norm_zpow_smul n x
  norm_pos := by simpa [ϖ.norm_pow] using pow_pos ϖ.norm_pos n
  norm_lt_one := by simpa [ϖ.norm_pow] using pow_lt_one₀ ϖ.norm_pos.le ϖ.norm_lt_one hn

/-- The unit of `ϖ.pow n hn` is `ϖ.unit ^ n`. -/
@[simp]
theorem pow_unit (n : ℕ) (hn : n ≠ 0) : (ϖ.pow n hn).unit = ϖ.unit ^ n := (rfl)

/-- **A multiplicative pseudo-uniformiser is a pseudo-uniformiser** in the topological sense of
`TauCeti.Huber.IsPseudoUniformizer`: a topologically nilpotent unit. -/
theorem isPseudoUniformizer : Huber.IsPseudoUniformizer (ϖ.unit : R) :=
  Huber.IsPseudoUniformizer.of_norm_lt_one ϖ.unit.isUnit ϖ.norm_lt_one

/-- A unit by which left multiplication scales the norm by a constant `c` with `0 < c < 1` is a
multiplicative pseudo-uniformiser of a seminormed ring with `‖1‖ = 1`. -/
def ofNormMul {R : Type*} [SeminormedRing R] [NormOneClass R] {u : Rˣ} {c : ℝ} (hc : c ∈ Ioo 0 1)
    (hu : ∀ x : R, ‖(u : R) * x‖ = c * ‖x‖) : PseudoUniformizer R :=
  have h : ‖(u : R)‖ = c := by simpa using hu 1
  { unit := u
    norm_mul x := by rw [hu, h]
    norm_pos := h ▸ hc.1
    norm_lt_one := h ▸ hc.2 }

/-- The unit of `ofNormMul hc hu` is `u`. -/
@[simp]
theorem unit_ofNormMul {R : Type*} [SeminormedRing R] [NormOneClass R] {u : Rˣ} {c : ℝ}
    (hc : c ∈ Ioo 0 1) (hu : ∀ x : R, ‖(u : R) * x‖ = c * ‖x‖) : (ofNormMul hc hu).unit = u :=
  (rfl)

/-- The norm of `ofNormMul hc hu` is the scaling constant `c`. -/
theorem norm_unit_ofNormMul {R : Type*} [SeminormedRing R] [NormOneClass R] {u : Rˣ} {c : ℝ}
    (hc : c ∈ Ioo 0 1) (hu : ∀ x : R, ‖(u : R) * x‖ = c * ‖x‖) :
    ‖((ofNormMul hc hu).unit : R)‖ = c := by
  simpa using hu 1

/-- **Small nonzero scalars are multiplicative pseudo-uniformisers** of a seminormed algebra with
`‖1‖ = 1` over a normed field: the image of `c` with `c ≠ 0` and `‖c‖ < 1`. -/
noncomputable def ofAlgebraMap {K A : Type*} [NormedField K] [SeminormedRing A]
    [NormedAlgebra K A] [NormOneClass A] {c : K} (hc : c ≠ 0) (hc1 : ‖c‖ < 1) :
    PseudoUniformizer A where
  unit := Units.map (algebraMap K A).toMonoidHom (Units.mk0 c hc)
  norm_mul x := by
    simp [← Algebra.smul_def, _root_.norm_smul, norm_algebraMap']
  norm_pos := by simpa [norm_algebraMap'] using hc
  norm_lt_one := by simpa [norm_algebraMap'] using hc1

/-- The unit of `ofAlgebraMap hc hc1` is the image of `c`. -/
@[simp]
theorem coe_unit_ofAlgebraMap {K A : Type*} [NormedField K] [SeminormedRing A]
    [NormedAlgebra K A] [NormOneClass A] {c : K} (hc : c ≠ 0) (hc1 : ‖c‖ < 1) :
    (((ofAlgebraMap hc hc1 : PseudoUniformizer A).unit : Aˣ) : A) = algebraMap K A c := (rfl)

section SpectralSeminorm

variable {R : Type*} [SeminormedCommRing R] (ϖ : PseudoUniformizer R)

/-- **Exact scaling of the spectral seminorm**: multiplication by an integer power `ϖ ^ n` of a
multiplicative pseudo-uniformiser scales `gelfandRadius` by `‖ϖ‖ ^ n`. -/
theorem gelfandRadius_zpow_mul (n : ℤ) (x : R) :
    gelfandRadius (((ϖ.unit ^ n : Rˣ) : R) * x) = ‖(ϖ.unit : R)‖ ^ n * gelfandRadius x := by
  simp only [← smoothingFun_normRingSeminorm]
  exact smoothingFun_mul_eq_mul_of_forall (zpow_nonneg ϖ.norm_pos.le n)
    (fun y ↦ by
      rw [normRingSeminorm_apply, normRingSeminorm_apply, ← smul_eq_mul]
      exact ϖ.norm_zpow_smul n y) x

end SpectralSeminorm

section UnitClosedBall

/-! ### The closed unit ball is `ϖ`-adic -/

variable {R : Type*} [SeminormedCommRing R] [IsUltrametricDist R] [NormOneClass R]
  (ϖ : PseudoUniformizer R)

/-- A multiplicative pseudo-uniformiser as an element of the closed unit ball `R°`. -/
def toUnitClosedBall : Subring.unitClosedBall R :=
  ⟨ϖ.unit, Subring.mem_unitClosedBall.2 ϖ.norm_lt_one.le⟩

@[simp]
theorem coe_toUnitClosedBall : (ϖ.toUnitClosedBall : R) = ϖ.unit := (rfl)

/-- **The powers of `ϖ R°` are closed balls**: an element of the closed unit ball `R°` lies in
`(ϖ R°) ^ n` exactly when its norm is at most `‖ϖ‖ ^ n`. -/
theorem mem_span_toUnitClosedBall_pow_iff (n : ℕ) {x : Subring.unitClosedBall R} :
    x ∈ Ideal.span {ϖ.toUnitClosedBall} ^ n ↔ ‖(x : R)‖ ≤ ‖(ϖ.unit : R)‖ ^ n := by
  have hpow (k : ℤ) (y : R) : ‖((ϖ.unit ^ k : Rˣ) : R) * y‖ = ‖(ϖ.unit : R)‖ ^ k * ‖y‖ :=
    ϖ.norm_zpow_smul k y
  rw [← SetLike.mem_coe, toUnitClosedBall, SubsemiringClass.coe_span_singleton_pow,
    Set.mem_preimage, Set.mem_smul_set]
  constructor
  · rintro ⟨y, hy, hxy⟩
    have h := hpow n y
    rw [zpow_natCast, Units.val_pow_eq_pow_val, ← smul_eq_mul, hxy] at h
    rw [h]
    exact mul_le_of_le_one_right (by positivity) (Subring.mem_unitClosedBall.1 hy)
  · intro hx
    -- `ϖ⁻ⁿ x` lies in the unit ball and `ϖⁿ (ϖ⁻ⁿ x) = x`.
    refine ⟨(((ϖ.unit ^ n)⁻¹ : Rˣ) : R) * x, Subring.mem_unitClosedBall.2 ?_, ?_⟩
    · rw [← zpow_natCast, ← zpow_neg, hpow, zpow_neg, zpow_natCast]
      exact inv_mul_le_one_of_le₀ hx (by positivity)
    · rw [smul_eq_mul, ← Units.val_pow_eq_pow_val, Units.mul_inv_cancel_left]

/-- An element of the closed unit ball `R°` lies in `ϖ R°` exactly when its norm is at most
`‖ϖ‖`. -/
theorem mem_span_toUnitClosedBall_iff {x : Subring.unitClosedBall R} :
    x ∈ Ideal.span {ϖ.toUnitClosedBall} ↔ ‖(x : R)‖ ≤ ‖(ϖ.unit : R)‖ := by
  simpa using ϖ.mem_span_toUnitClosedBall_pow_iff 1 (x := x)

/-- **The closed unit ball is `ϖ`-adic**: its norm topology is the `ϖ R°`-adic topology. -/
theorem isAdic_span_toUnitClosedBall : IsAdic (Ideal.span {ϖ.toUnitClosedBall}) :=
  (Subring.unitClosedBall R).isAdic_span_singleton_of_isOpen_of_isBounded
    (Subring.isOpen_unitClosedBall R)
    (Subring.coe_unitClosedBall R ▸ Huber.isBounded_closedBall_zero 1) ϖ.isPseudoUniformizer _

/-- An element of the closed unit ball `R°` vanishes modulo `ϖ R°` exactly when its norm is at most
`‖ϖ‖`. -/
theorem mk_eq_zero_iff {x : Subring.unitClosedBall R} :
    Ideal.Quotient.mk (Ideal.span {ϖ.toUnitClosedBall}) x = 0 ↔ ‖(x : R)‖ ≤ ‖(ϖ.unit : R)‖ := by
  rw [Ideal.Quotient.eq_zero_iff_mem, ϖ.mem_span_toUnitClosedBall_iff]

/-- Two elements of the closed unit ball `R°` agree modulo `ϖ R°` exactly when their distance is at
most `‖ϖ‖`. -/
theorem mk_eq_mk_iff {x y : Subring.unitClosedBall R} :
    Ideal.Quotient.mk (Ideal.span {ϖ.toUnitClosedBall}) x =
      Ideal.Quotient.mk (Ideal.span {ϖ.toUnitClosedBall}) y ↔
        ‖(x : R) - y‖ ≤ ‖(ϖ.unit : R)‖ := by
  rw [← sub_eq_zero, ← map_sub, ϖ.mk_eq_zero_iff, AddSubgroupClass.coe_sub]

/-- The quotient topology on `R° / ϖ R°` is discrete. -/
theorem discreteTopology_quotient_span_toUnitClosedBall :
    DiscreteTopology (Subring.unitClosedBall R ⧸ Ideal.span {ϖ.toUnitClosedBall}) :=
  ϖ.isAdic_span_toUnitClosedBall.discreteTopology_quotient

section LiftAlgHom

variable {O S : Type*} [CommSemiring O] [Algebra O R] [Algebra O (Subring.unitClosedBall R)]
  [IsScalarTower O (Subring.unitClosedBall R) R] [Semiring S] [Algebra O S] {τ : S →* R}
  (hτ : ∀ a, ‖τ a‖ ≤ 1) (hadd : ∀ a b, ‖τ (a + b) - (τ a + τ b)‖ ≤ ‖(ϖ.unit : R)‖)
  (halg : ∀ a, ‖τ (algebraMap O S a) - algebraMap O R a‖ ≤ ‖(ϖ.unit : R)‖)

/-- **Reduction of a multiplicative lift.** Let `τ` be a multiplicative map from an `O`-algebra `S`
to the closed unit ball `R°` which is compatible with addition and with the scalars up to errors of
norm at most `‖ϖ‖`, for example a Teichmüller lift. Then `τ` modulo `ϖ R°` is a homomorphism of
`O`-algebras. -/
def liftAlgHom : S →ₐ[O] Subring.unitClosedBall R ⧸ Ideal.span {ϖ.toUnitClosedBall} where
  toFun a := Ideal.Quotient.mk _ ⟨τ a, Subring.mem_unitClosedBall.2 (hτ a)⟩
  map_one' := (congrArg _ (Subtype.ext (map_one τ))).trans (map_one _)
  map_zero' := by
    rw [ϖ.mk_eq_zero_iff]
    simpa using halg 0
  map_mul' a b := (congrArg _ (Subtype.ext (map_mul τ a b))).trans (map_mul _ _ _)
  map_add' a b := by
    rw [← map_add, ϖ.mk_eq_mk_iff]
    simpa only [Subring.coe_add] using hadd a b
  commutes' a := by
    rw [← Ideal.Quotient.mk_algebraMap, ϖ.mk_eq_mk_iff]
    simpa only [IsScalarTower.algebraMap_apply O (Subring.unitClosedBall R) R,
      Algebra.algebraMap_ofSubsemiring_apply] using halg a

/-- The homomorphism `liftAlgHom` sends `a` to the class of `τ a`. -/
@[simp]
theorem liftAlgHom_apply (a : S) :
    ϖ.liftAlgHom hτ hadd halg a =
      Ideal.Quotient.mk _ ⟨τ a, Subring.mem_unitClosedBall.2 (hτ a)⟩ := (rfl)

end LiftAlgHom

/-- **The closed unit ball of a complete ring is `ϖ`-adically complete.** -/
theorem isAdicComplete_span_toUnitClosedBall {R : Type*} [NormedCommRing R] [IsUltrametricDist R]
    [NormOneClass R] [CompleteSpace R] (ϖ : PseudoUniformizer R) :
    IsAdicComplete (Ideal.span {ϖ.toUnitClosedBall}) (Subring.unitClosedBall R) := by
  have hc : IsClosed (Subring.unitClosedBall R : Set R) :=
    Subring.coe_unitClosedBall R ▸ Metric.isClosed_closedBall
  have : CompleteSpace (Subring.unitClosedBall R) := hc.completeSpace_coe
  exact ϖ.isAdic_span_toUnitClosedBall.isAdicComplete_iff.2 ⟨inferInstance, inferInstance⟩

end UnitClosedBall

section UnitClosedBallQuotientMap

variable {K R S : Type*} [NormedField K] [SeminormedCommRing R] [NormedAlgebra K R]
  [IsUltrametricDist R] [NormOneClass R] [SeminormedCommRing S] [NormedAlgebra K S]
  [IsUltrametricDist S] [NormOneClass S] {c : K} (hc : c ≠ 0) (hc1 : ‖c‖ < 1)

/-- The map of the closed unit balls modulo `c` induced by a contractive algebra homomorphism. -/
noncomputable def unitClosedBallQuotientMap (f : R →ₐ[K] S) (hf : ∀ a, ‖f a‖ ≤ ‖a‖) :
    Subring.unitClosedBall R ⧸ Ideal.span {(ofAlgebraMap (A := R) hc hc1).toUnitClosedBall} →+*
      Subring.unitClosedBall S ⧸ Ideal.span {(ofAlgebraMap (A := S) hc hc1).toUnitClosedBall} :=
  Ideal.quotientMap _ ((f : R →+* S).unitClosedBallMap hf) fun a ha ↦ by
    rw [mem_span_toUnitClosedBall_iff, coe_unit_ofAlgebraMap, norm_algebraMap'] at ha
    rw [Ideal.mem_comap, mem_span_toUnitClosedBall_iff, coe_unit_ofAlgebraMap, norm_algebraMap']
    exact (congrArg norm (RingHom.coe_unitClosedBallMap _ _ a)).le.trans ((hf a).trans ha)

/-- The induced map sends the class of `a` to the class of its image. -/
@[simp]
theorem unitClosedBallQuotientMap_mk (f : R →ₐ[K] S) (hf : ∀ a, ‖f a‖ ≤ ‖a‖)
    (a : Subring.unitClosedBall R) :
    unitClosedBallQuotientMap hc hc1 f hf (Ideal.Quotient.mk _ a) =
      Ideal.Quotient.mk _ ((f : R →+* S).unitClosedBallMap hf a) := by
  simp only [unitClosedBallQuotientMap, Ideal.quotientMap_mk]

end UnitClosedBallQuotientMap

end PseudoUniformizer

namespace IsTate

variable {R : Type*} [SeminormedRing R]

/-- A Tate seminormed ring satisfies `‖1‖ = 1`. -/
instance (priority := 100) normOneClass [IsTate R] : NormOneClass R :=
  (nonempty_pseudoUniformizer (R := R)).some.normOneClass

/-- A Tate seminormed ring admits a zero sequence of units via the powers of any multiplicative
pseudo-uniformiser. -/
instance (priority := 100) hasZeroSequenceOfUnits [IsTate R] : HasZeroSequenceOfUnits R :=
  (nonempty_pseudoUniformizer (R := R)).some.isPseudoUniformizer.hasZeroSequenceOfUnits

/-- **An ultrametric Tate seminormed commutative ring is a Tate ring** in the topological sense:
its closed unit ball is a ring of definition and a multiplicative pseudo-uniformiser is a
topologically nilpotent unit (`TauCeti.Huber.IsTateRing.of_isUnit_norm_lt_one`). -/
instance (priority := 100) isTateRing {R : Type*} [SeminormedCommRing R] [IsUltrametricDist R]
    [IsTate R] : Huber.IsTateRing R :=
  let ϖ := (nonempty_pseudoUniformizer (R := R)).some
  Huber.IsTateRing.of_isUnit_norm_lt_one ϖ.unit.isUnit ϖ.norm_lt_one

/-- **A seminormed algebra with `‖1‖ = 1` over a nontrivially normed field is Tate**, by a scalar
`c` with `0 < ‖c‖ < 1` (`PseudoUniformizer.ofAlgebraMap`). -/
theorem of_normedAlgebra (K : Type*) {A : Type*} [NontriviallyNormedField K] [SeminormedRing A]
    [NormedAlgebra K A] [NormOneClass A] : IsTate A := by
  obtain ⟨c, hc0, hc1⟩ := NormedField.exists_norm_lt_one K
  exact ⟨⟨PseudoUniformizer.ofAlgebraMap (norm_pos_iff.mp hc0) hc1⟩⟩

/-- **A nontrivially normed field is Tate**; for instance `ℚ_[p]`. -/
instance of_nontriviallyNormedField (K : Type*) [NontriviallyNormedField K] : IsTate K :=
  of_normedAlgebra K

end IsTate

end TauCeti.NormedRing
