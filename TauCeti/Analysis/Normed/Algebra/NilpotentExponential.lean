/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Algebra.Logarithm
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.RingTheory.LocalRing.Defs
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import TauCeti.RingTheory.Nilpotent.Log
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.RingTheory.HopkinsLevitzki
import TauCeti.RingTheory.Nilpotent.Exp.Basic

/-!
# Finite exponentials and logarithms as continuous and analytic maps

Let `A` be a topological ring which is a `ℚ`-algebra. The finite exponential `IsNilpotent.exp`
and the finite logarithm `IsNilpotent.log` are purely algebraic: they are the truncations
`∑ i < n, a ^ i / i!` and `∑ i < n, (-1) ^ (i + 1) / i • (u - 1) ^ i` of the exponential and
logarithm series, valid when `a ^ n = 0`, respectively `(u - 1) ^ n = 0`. This file compares
them with the analytic maps of the topological algebra and records their topological properties.

* On nilpotent elements the exponential series of `NormedSpace.exp` terminates, so the finite
  exponential is the exponential of the topological algebra; for a matrix algebra over `ℝ` or
  `ℂ` this is the matrix exponential of Lie theory. Likewise the logarithm series
  `NormedSpace.log` terminates on unipotent elements and equals the finite logarithm.
* For a fixed bound `n`, the finite exponential is continuous on `{a | a ^ n = 0}` and the
  finite logarithm is continuous on `{u | (u - 1) ^ n = 0}`, because there they agree with the
  degree-`n` truncations, which are polynomial maps. In a normed algebra over a nontrivially
  normed field they are analytic there for the same reason.
* Consequently, on any set `s` of elements killed by a common power, the exponential is a
  homeomorphism `s ≃ₜ exp '' s` with inverse the logarithm. Taking `s = {a | a ^ n = 0}`, whose
  image is `{u | (u - 1) ^ n = 0}` by `IsNilpotent.image_exp_setOf_pow_eq_zero`, the nilpotent
  and unipotent elements with a common bound are homeomorphic. If `s` is star-convex and
  nonempty, for instance a real or complex linear subspace, then `exp '' s` is contractible,
  hence simply connected.

The last statement is aimed at unipotent groups over `ℂ`. Every element `X` of a complex
subspace `𝔲` of strictly upper triangular `n × n` matrices satisfies `X ^ n = 0`, so `exp '' 𝔲`
is contractible and simply connected. The complex points of a unipotent group realized inside the
upper unitriangular matrices are of this form, with `𝔲` its Lie algebra.

## Main results

* `NormedSpace.exp_eq_sum_of_pow_eq_zero`: if `a ^ n = 0`, then `NormedSpace.exp a` is the
  truncated exponential series, over any field of characteristic zero;
  `NormedSpace.exp_eq_one_add_of_sq_eq_zero` is the square-zero case `exp a = 1 + a`.
* `NormedSpace.norm_exp_le_of_pow_eq_zero`: if `a ^ n = 0`, then `‖exp a‖` is at most a constant
  times `(1 + ‖a‖) ^ n`.
* `NormedSpace.exists_norm_exp_le_of_isLocalRing`: on a finite-dimensional commutative local
  `ℂ`-algebra with a character `χ`, `‖exp x‖` is at most `|exp (χ x)|` times a polynomial in `‖x‖`.
* `IsNilpotent.normedSpace_exp_eq_exp`: on a nilpotent element, `NormedSpace.exp` is the finite
  exponential.
* `IsNilpotent.normedSpace_exp_apply_of_apply_eq_zero`: the exponential of a nilpotent
  continuous linear endomorphism fixes its kernel without a completeness assumption.
* `IsNilpotent.normedSpace_log_eq_log`: on a unipotent element, `NormedSpace.log` is the finite
  logarithm.
* `IsNilpotent.continuousOn_exp`, `IsNilpotent.continuousOn_log`: continuity on the elements
  satisfying a fixed nilpotency bound.
* `IsNilpotent.continuous_exp_smul_apply`: for a nilpotent endomorphism `N` of a topological module,
  the one-parameter family `x ↦ exp (x • N)` is continuous in each vector.
* `IsNilpotent.analyticOn_exp`, `IsNilpotent.analyticOn_log`: analyticity there, in a normed
  algebra.
* `IsNilpotent.expImageHomeomorph`: the exponential is a homeomorphism from a set with a common
  nilpotency bound onto its image, with inverse the logarithm.
* `IsNilpotent.contractibleSpace_image_exp`, `IsNilpotent.simplyConnectedSpace_image_exp`: the
  exponential image of a nonempty star-convex set with a common nilpotency bound is contractible
  and simply connected.
* `Subgroup.contractibleSpace_of_expSMulHom_log_mem`: a subgroup of unipotent units with
  a common nilpotency bound is contractible if it contains all real scalar exponentials
  of its logarithms.

## References

* B. C. Hall, *Lie Groups, Lie Algebras, and Representations*, 2nd ed., Springer GTM 222
  (2015), §§2.1 and 2.3, for the matrix exponential and logarithm.
* J. E. Humphreys, *Linear Algebraic Groups*, Springer GTM 21 (1975), for the polynomial
  exponential and logarithm of nilpotent and unipotent matrices in characteristic zero.
-/

public section

open Finset Set

namespace NormedSpace

variable (𝕂 : Type*) {A : Type*} [Field 𝕂] [CharZero 𝕂] [Ring A] [Algebra 𝕂 A]
  [TopologicalSpace A] [IsTopologicalRing A]

/-- If `a ^ n = 0`, the exponential series terminates: `NormedSpace.exp a` is its truncation
`∑ i < n, a ^ i / i!`, with coefficients in any field `𝕂` of characteristic zero over which `A`
is an algebra. -/
theorem exp_eq_sum_of_pow_eq_zero {a : A} {n : ℕ} (ha : a ^ n = 0) :
    exp a = ∑ i ∈ range n, (i.factorial : 𝕂)⁻¹ • a ^ i := by
  rw [exp_eq_tsum 𝕂]
  exact tsum_eq_sum fun i hi => by rw [pow_eq_zero_of_le (by simpa using hi) ha, smul_zero]

include 𝕂 in
/-- An element of square zero has exponential `1 + a`. -/
theorem exp_eq_one_add_of_sq_eq_zero {a : A} (ha : a ^ 2 = 0) : exp a = 1 + a := by
  simp [exp_eq_sum_of_pow_eq_zero 𝕂 ha, sum_range_succ]

/-- In a complete normed real or complex algebra, the exponential of a scalar multiple of a
scalar-plus-nilpotent element is a scalar exponential times a finite exponential series. -/
theorem exp_smul_eq_exp_smul_sum_of_pow_eq_zero {𝕜 B : Type*} [RCLike 𝕜] [NormedRing B]
    [NormedAlgebra 𝕜 B] [CompleteSpace B] (c r : 𝕜) (a n : B) (ell : ℕ)
    (ha : a = r • (1 : B) + n) (hn : n ^ ell = 0) :
    exp (c • a) =
      exp (c * r) • ∑ j ∈ range ell, (j.factorial : 𝕜)⁻¹ • (c ^ j • n ^ j) := by
  let := NormedAlgebra.restrictScalars ℚ 𝕜 B
  have hcomm : Commute (c • (r • (1 : B))) (c • n) :=
    (((Commute.one_left n).smul_left r).smul_left c).smul_right c
  have hscalar : exp ((c * r) • (1 : B)) = exp (c * r) • 1 := by
    simp only [← Algebra.algebraMap_eq_smul_one]
    exact (algebraMap_exp_comm (𝔸 := B) (c * r)).symm
  rw [ha, smul_add, exp_add_of_commute hcomm,
    exp_eq_sum_of_pow_eq_zero 𝕜 (a := c • n) (n := ell)
      (by rw [smul_pow, hn, smul_zero]),
    smul_smul, hscalar, Algebra.smul_mul_assoc, one_mul]
  simp only [smul_pow]

/-- If `a ^ n = 0`, then `‖exp a‖` is at most a constant times `(1 + ‖a‖) ^ n`. The constant depends
only on `n` and `‖1‖`. -/
theorem norm_exp_le_of_pow_eq_zero (𝕜 : Type*) {A : Type*} [RCLike 𝕜] [NormedRing A]
    [NormedAlgebra 𝕜 A] {a : A} {n : ℕ} (ha : a ^ n = 0) :
    ‖exp a‖ ≤ n * ((1 + ‖(1 : A)‖) * (1 + ‖a‖) ^ n) := by
  have hone : 1 ≤ 1 + ‖a‖ := le_add_of_nonneg_right (norm_nonneg a)
  have hpow {i : ℕ} (hi : i < n) : ‖a ^ i‖ ≤ (1 + ‖(1 : A)‖) * (1 + ‖a‖) ^ n := by
    rcases i.eq_zero_or_pos with rfl | hi₀
    · rw [pow_zero]
      nlinarith [norm_nonneg (1 : A), one_le_pow₀ (n := n) hone]
    · calc ‖a ^ i‖ ≤ ‖a‖ ^ i := norm_pow_le' a hi₀
        _ ≤ (1 + ‖a‖) ^ i := by gcongr; linarith
        _ ≤ (1 + ‖a‖) ^ n := pow_le_pow_right₀ hone hi.le
        _ ≤ _ := le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (norm_nonneg _))
  rw [exp_eq_sum_of_pow_eq_zero 𝕜 ha]
  refine (norm_sum_le_of_le _ fun i hi ↦ ?_).trans_eq (by rw [sum_const, card_range, nsmul_eq_mul])
  refine (norm_smul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) ?_).trans
    (hpow (mem_range.1 hi)))
  rw [norm_inv, RCLike.norm_natCast]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast i.factorial_pos)

/-- **The exponential on a finite-dimensional local algebra is governed by its scalar part.** Let
`χ` be a character of a finite-dimensional commutative local `ℂ`-algebra `B`. Then `x - χ x` is
nilpotent, so `‖exp x‖` is at most `|exp (χ x)|` times a polynomial in `‖x‖`, with constants
independent of `x`. -/
theorem exists_norm_exp_le_of_isLocalRing {B : Type*} [NormedCommRing B] [NormedAlgebra ℂ B]
    [FiniteDimensional ℂ B] [IsLocalRing B] (χ : B →ₐ[ℂ] ℂ) :
    ∃ C : ℝ, ∃ k : ℕ, ∀ x : B, ‖exp x‖ ≤ C * ‖Complex.exp (χ x)‖ * (1 + ‖x‖) ^ k := by
  have : CompleteSpace B := FiniteDimensional.completeSpace ℂ B
  have : IsArtinianRing B := .of_finite ℂ B
  let _ : NormedAlgebra ℚ B := NormedAlgebra.restrictScalars ℚ ℂ B
  obtain ⟨k, hk⟩ := (isArtinianRing_iff_isNilpotent_maximalIdeal B).1 inferInstance
  have hnil (x : B) : (x - algebraMap ℂ B (χ x)) ^ k = 0 := by
    have hker : x - algebraMap ℂ B (χ x) ∈ IsLocalRing.maximalIdeal B :=
      IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top χ.toRingHom) (by simp [RingHom.mem_ker])
    simpa [hk] using Ideal.pow_mem_pow hker k
  let χ' : B →L[ℂ] ℂ := LinearMap.toContinuousLinearMap χ.toLinearMap
  let D : ℝ := 1 + ‖χ'‖ * ‖(1 : B)‖
  have hn (x : B) : 1 + ‖x - algebraMap ℂ B (χ x)‖ ≤ D * (1 + ‖x‖) := by
    have h₁ : ‖algebraMap ℂ B (χ x)‖ ≤ ‖χ'‖ * ‖x‖ * ‖(1 : B)‖ := by
      rw [norm_algebraMap]
      exact mul_le_mul_of_nonneg_right (show ‖χ' x‖ ≤ _ from χ'.le_opNorm x) (norm_nonneg _)
    have h₂ := norm_sub_le x (algebraMap ℂ B (χ x))
    have h₃ : 0 ≤ ‖χ'‖ * ‖(1 : B)‖ := by positivity
    simp only [D]
    linarith
  refine ⟨‖(1 : B)‖ * (k * ((1 + ‖(1 : B)‖) * D ^ k)), k, fun x ↦ ?_⟩
  calc ‖exp x‖
      = ‖algebraMap ℂ B (Complex.exp (χ x)) * exp (x - algebraMap ℂ B (χ x))‖ := by
        rw [Complex.exp_eq_exp_ℂ, algebraMap_exp_comm, ← exp_add, add_sub_cancel]
    _ ≤ ‖Complex.exp (χ x)‖ * ‖(1 : B)‖ * (k * ((1 + ‖(1 : B)‖) * (D * (1 + ‖x‖)) ^ k)) := by
        refine (norm_mul_le _ _).trans (mul_le_mul (norm_algebraMap B _).le
          ((norm_exp_le_of_pow_eq_zero ℂ (hnil x)).trans ?_) (norm_nonneg _) (by positivity))
        gcongr
        exact hn x
    _ = _ := by rw [mul_pow]; ring

end NormedSpace

namespace IsNilpotent

section TopologicalAlgebra

variable {A : Type*} [Ring A] [Algebra ℚ A] [TopologicalSpace A] [IsTopologicalRing A]

/-- On a nilpotent element the exponential series terminates: `NormedSpace.exp` agrees with the
finite exponential. -/
theorem normedSpace_exp_eq_exp {a : A} (ha : IsNilpotent a) : NormedSpace.exp a = exp a := by
  obtain ⟨n, hn⟩ := ha
  rw [NormedSpace.exp_eq_sum_of_pow_eq_zero ℚ hn, exp_eq_sum hn]

/-- On a unipotent element the logarithm series terminates: `NormedSpace.log` agrees with the
finite logarithm. -/
theorem normedSpace_log_eq_log {a : A} (ha : IsNilpotent (a - 1)) : NormedSpace.log a = log a := by
  obtain ⟨n, hn⟩ := ha
  rw [NormedSpace.log_eq_tsum ℚ, log_eq_sum hn]
  exact tsum_eq_sum fun i hi => by rw [pow_eq_zero_of_le (by simpa using hi) hn, smul_zero]

/-- The finite exponential is continuous on the elements killed by a fixed power. -/
theorem continuousOn_exp (n : ℕ) : ContinuousOn (exp : A → A) {a | a ^ n = 0} := by
  have h : Continuous fun a : A => ∑ i ∈ range n, (i.factorial : ℚ)⁻¹ • a ^ i := by
    simp_rw [Algebra.smul_def]
    fun_prop
  exact h.continuousOn.congr fun _ ha => exp_eq_sum ha

/-- Let `N` be a nilpotent endomorphism of a topological module `V` over `E`. For each vector `v`,
the map `x ↦ exp (x • N) v` is continuous, since it is a polynomial in `x`. -/
theorem continuous_exp_smul_apply {E V : Type*} [CommRing E]
    [TopologicalSpace E] [AddCommGroup V] [Module E V] [Module ℚ V] [TopologicalSpace V]
    [ContinuousAdd V] [ContinuousSMul E V] {N : Module.End E V}
    (hN : IsNilpotent N) (v : V) : Continuous fun x : E ↦ exp (x • N) v := by
  let : Algebra ℚ (Module.End E V) := .ofModule smul_mul_assoc mul_smul_comm
  obtain ⟨n, hn⟩ := hN
  -- Multiplication on `E` need not be continuous, so treat `x ^ i • w` as an iterated action.
  have hpow (i : ℕ) (w : V) : Continuous fun x : E ↦ x ^ i • w := by
    induction i with
    | zero => simpa using continuous_const
    | succ i ih =>
      simp only [pow_succ', mul_smul]
      exact continuous_id.smul ih
  simp only [TauCeti.exp_smul_eq_sum_smul_dividedPower hn, LinearMap.sum_apply,
    LinearMap.smul_apply]
  exact continuous_finsetSum _ fun i _ ↦ hpow i _

/-- The finite logarithm is continuous on the elements `u` with `(u - 1) ^ n = 0` for a fixed
`n`. -/
theorem continuousOn_log (n : ℕ) : ContinuousOn (log : A → A) {u | (u - 1) ^ n = 0} := by
  have h : Continuous fun u : A => ∑ i ∈ range n, ((-1 : ℚ) ^ (i + 1) / i) • (u - 1) ^ i := by
    simp_rw [Algebra.smul_def]
    fun_prop
  exact h.continuousOn.congr fun _ hu => log_eq_sum hu

/-- On a set of elements killed by a common power, the finite exponential is a homeomorphism
onto its image. The inverse is the finite logarithm. -/
noncomputable def expImageHomeomorph {s : Set A} {n : ℕ} (hs : ∀ a ∈ s, a ^ n = 0) :
    s ≃ₜ exp '' s where
  toFun := MapsTo.restrict exp s _ (mapsTo_image exp s)
  invFun := MapsTo.restrict log _ s <| by
    rintro _ ⟨a, ha, rfl⟩
    rwa [log_exp ⟨n, hs a ha⟩]
  left_inv a := Subtype.ext (log_exp ⟨n, hs a a.property⟩)
  right_inv := by
    rintro ⟨_, a, ha, rfl⟩
    exact Subtype.ext (congrArg exp (log_exp ⟨n, hs a ha⟩))
  continuous_toFun := ((continuousOn_exp n).mono hs).mapsToRestrict _
  continuous_invFun := ((continuousOn_log n).mono <| by
    rintro _ ⟨a, ha, rfl⟩
    exact pow_exp_sub_one_eq_zero (hs a ha)).mapsToRestrict _

/-- The homeomorphism `expImageHomeomorph` is the finite exponential. -/
@[simp]
theorem coe_expImageHomeomorph_apply {s : Set A} {n : ℕ} (hs : ∀ a ∈ s, a ^ n = 0) (a : s) :
    (expImageHomeomorph hs a : A) = exp (a : A) :=
  (rfl)

/-- The inverse of `expImageHomeomorph` is the finite logarithm. -/
@[simp]
theorem coe_expImageHomeomorph_symm_apply {s : Set A} {n : ℕ} (hs : ∀ a ∈ s, a ^ n = 0)
    (u : exp '' s) : ((expImageHomeomorph hs).symm u : A) = log (u : A) :=
  (rfl)

variable [Module ℝ A] [ContinuousSMul ℝ A]

/-- The exponential image of a nonempty star-convex set of elements killed by a common power is
contractible. -/
theorem contractibleSpace_image_exp {s : Set A} {x : A} (hs : StarConvex ℝ x s)
    (hne : s.Nonempty) {n : ℕ} (hn : ∀ a ∈ s, a ^ n = 0) : ContractibleSpace (exp '' s) :=
  have := hs.contractibleSpace hne
  (expImageHomeomorph hn).symm.contractibleSpace

/-- The exponential image of a nonempty star-convex set of elements killed by a common power is
simply connected. -/
theorem simplyConnectedSpace_image_exp {s : Set A} {x : A} (hs : StarConvex ℝ x s)
    (hne : s.Nonempty) {n : ℕ} (hn : ∀ a ∈ s, a ^ n = 0) : SimplyConnectedSpace (exp '' s) :=
  have := contractibleSpace_image_exp hs hne hn
  inferInstance

end TopologicalAlgebra

/-- The exponential of a nilpotent continuous linear endomorphism fixes every vector in its
kernel. The exponential series terminates, so no completeness assumption is needed. -/
theorem normedSpace_exp_apply_of_apply_eq_zero {𝕜 V : Type*}
    [NontriviallyNormedField 𝕜] [CharZero 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    {A : V →L[𝕜] V} (hA : IsNilpotent A) {v : V} (hv : A v = 0) :
    NormedSpace.exp A v = v := by
  obtain ⟨k, hk⟩ := hA
  have hsucc : A ^ (k + 1) = 0 := by rw [_root_.pow_succ, hk, zero_mul]
  rw [NormedSpace.exp_eq_sum_of_pow_eq_zero 𝕜 hsucc, Finset.sum_range_succ']
  simp [add_apply, sum_apply, smul_apply, _root_.pow_succ, mul_apply_eq_comp, hv]

section Normed

variable {𝕜 A : Type*} [NontriviallyNormedField 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A]
  [Algebra ℚ A]

/-- In a normed algebra, the finite exponential is analytic on the elements killed by a fixed
power. -/
theorem analyticOn_exp (n : ℕ) : AnalyticOn 𝕜 (exp : A → A) {a | a ^ n = 0} := by
  have h : AnalyticOnNhd 𝕜 (fun a : A => ∑ i ∈ range n, (i.factorial : ℚ)⁻¹ • a ^ i) univ := by
    intro _ _
    simp_rw [Algebra.smul_def]
    fun_prop
  exact (h.analyticOn.mono (subset_univ _)).congr fun _ ha => exp_eq_sum ha

/-- In a normed algebra, the finite logarithm is analytic on the elements `u` with
`(u - 1) ^ n = 0` for a fixed `n`. -/
theorem analyticOn_log (n : ℕ) : AnalyticOn 𝕜 (log : A → A) {u | (u - 1) ^ n = 0} := by
  have h : AnalyticOnNhd 𝕜
      (fun u : A => ∑ i ∈ range n, ((-1 : ℚ) ^ (i + 1) / i) • (u - 1) ^ i) univ := by
    intro _ _
    simp_rw [Algebra.smul_def]
    fun_prop
  exact (h.analyticOn.mono (subset_univ _)).congr fun _ hu => log_eq_sum hu

end Normed

end IsNilpotent

namespace Subgroup

open IsNilpotent TauCeti

variable {A : Type*} [Ring A] [Algebra ℚ A] [Algebra ℝ A]
  [TopologicalSpace A] [IsTopologicalRing A] [ContinuousSMul ℝ A]

/-- A subgroup of unipotent units is contractible if the differences from one have a
uniform nilpotency bound and every real scalar exponential of a logarithm stays in the
group. The contraction is `g ↦ exp ((1 - t) • log g)` and fixes the identity. -/
theorem contractibleSpace_of_expSMulHom_log_mem (G : Subgroup Aˣ) {n : ℕ}
    (hn : ∀ g ∈ G, ((g : A) - 1) ^ n = 0)
    (hcurve : ∀ (g : G) (t : ℝ),
      expSMulHom ℝ (isNilpotent_log ⟨n, hn g g.property⟩) (Multiplicative.ofAdd t) ∈ G) :
    ContractibleSpace G := by
  have hlog : Continuous (fun g : G ↦ log ((g : Aˣ) : A)) :=
    (continuousOn_log n).comp_continuous
      (Units.continuous_val.comp continuous_subtypeVal) (fun g ↦ hn g g.property)
  have hscale : Continuous (fun p : unitInterval × G ↦
      (1 - (p.1 : ℝ)) • log ((p.2 : Aˣ) : A)) :=
    (continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).smul
      (hlog.comp continuous_snd)
  have hpow (t : ℝ) (g : G) : (t • log ((g : Aˣ) : A)) ^ n = 0 := by
    rw [smul_pow, pow_log_eq_zero (hn g g.property), smul_zero]
  -- The topology on units records both the value and the inverse. Their polynomial
  -- formulas use the same nilpotency bound, with opposite scalar parameters.
  let H : (ContinuousMap.id G).Homotopy (ContinuousMap.const G (1 : G)) :=
    { toFun := fun p ↦ ⟨expSMulHom ℝ
        (isNilpotent_log ⟨n, hn p.2 p.2.property⟩)
        (Multiplicative.ofAdd (1 - (p.1 : ℝ))), hcurve p.2 _⟩
      continuous_toFun := by
        apply Continuous.subtype_mk
        apply Units.continuous_iff.mpr
        constructor
        · simpa only [expSMulHom_apply, coe_nilpotentExpUnit, toAdd_ofAdd, Function.comp_def] using
            (continuousOn_exp n).comp_continuous hscale (fun p ↦ hpow _ p.2)
        · simpa only [expSMulHom_apply, coe_inv_nilpotentExpUnit, Pi.neg_apply,
            toAdd_ofAdd, Function.comp_def] using
            (continuousOn_exp n).comp_continuous hscale.neg
              (fun p ↦ by
                simpa only [Pi.neg_apply, Set.mem_ofPred_eq, neg_smul] using
                  hpow (-(1 - (p.1 : ℝ))) p.2)
      map_zero_left := by
        intro g
        apply Subtype.ext
        apply Units.ext
        simp [expSMulHom_apply, exp_log ⟨n, hn g g.property⟩]
      map_one_left := by
        intro g
        apply Subtype.ext
        apply Units.ext
        simp [expSMulHom_apply] }
  exact (contractible_iff_id_nullhomotopic G).mpr ⟨1, ⟨H⟩⟩

end Subgroup
