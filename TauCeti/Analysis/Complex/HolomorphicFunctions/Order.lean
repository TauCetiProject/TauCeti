/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Order
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Basic
import Mathlib.Analysis.Calculus.DSlope

/-!
# Analytic order and divisibility of holomorphic functions

For a holomorphic function `f` on an open set `U ⊆ ℂ` and a point `a ∈ U`, this file relates the
analytic order of `f` at `a` to the ring structure of `holomorphicFunctions U`. The order is
additive on products, is zero exactly when `f` does not vanish at `a`, and, on a connected domain,
is infinite only for `f = 0` by the identity theorem. Hence the holomorphic functions on a
connected open set form an integral domain.

The power `(z - a) ^ n` of the coordinate divides `f` exactly when `f` vanishes to order at least
`n` at `a`, so a function vanishing to finite order `n` at `a` is `(z - a) ^ n` times a
holomorphic function that does not vanish at `a`.

## Main results

* `TauCeti.HolomorphicFunctions.analyticOrderAt_extend_eq_top_iff`: on a connected domain, a
  holomorphic function vanishing to infinite order at a point is zero.
* `TauCeti.HolomorphicFunctions.instIsDomain`: on a connected open set, holomorphic functions
  form an integral domain.
* `TauCeti.HolomorphicFunctions.pow_dvd_iff_le_analyticOrderAt_extend`: `(z - a) ^ n` divides `f`
  exactly when `f` vanishes to order at least `n` at `a`.
* `TauCeti.HolomorphicFunctions.exists_eq_pow_mul_of_analyticOrderAt_extend_eq`: a function of
  finite order `n` at `a` is `(z - a) ^ n` times a function that does not vanish at `a`.
-/

public noncomputable section

open Filter Topology TopologicalSpace

namespace TauCeti.HolomorphicFunctions

variable {U : Opens ℂ} {a : ℂ}

/-! ### The analytic order -/

/-- The analytic order at a point of the domain is additive on products. -/
theorem analyticOrderAt_extend_mul (ha : a ∈ U) (f g : holomorphicFunctions U) :
    analyticOrderAt (extend (f * g)) a =
      analyticOrderAt (extend f) a + analyticOrderAt (extend g) a := by
  rw [extend_mul, analyticOrderAt_mul (analyticOnNhd_extend le_rfl f a ha)
    (analyticOnNhd_extend le_rfl g a ha)]

/-- A holomorphic function has analytic order zero at `a` exactly when it does not vanish
there. -/
theorem analyticOrderAt_extend_eq_zero_iff (ha : a ∈ U) (f : holomorphicFunctions U) :
    analyticOrderAt (extend f) a = 0 ↔ eval a ha f ≠ 0 := by
  rw [(analyticOnNhd_extend le_rfl f a ha).analyticOrderAt_eq_zero, eval_apply,
    extend_apply f ⟨a, ha⟩]

/-- The coordinate `z - a` vanishes to order exactly one at `a`. -/
@[simp]
theorem analyticOrderAt_extend_coordinate_sub (ha : a ∈ U) :
    analyticOrderAt (extend (coordinate U - algebraMap ℂ _ a)) a = 1 := by
  have h : extend (coordinate U - algebraMap ℂ _ a) =ᶠ[𝓝 a] (· - a) := by
    filter_upwards [U.isOpen.mem_nhds ha] with z hz
    simp [extend_apply _ ⟨z, hz⟩]
  rw [analyticOrderAt_congr h, analyticOrderAt_id_sub_const_self]

/-- The coordinate `z - a` raised to the `n`-th power vanishes to order exactly `n` at `a`. -/
@[simp]
theorem analyticOrderAt_extend_coordinate_sub_pow (ha : a ∈ U) (n : ℕ) :
    analyticOrderAt (extend ((coordinate U - algebraMap ℂ _ a) ^ n)) a = n := by
  have h : extend ((coordinate U - algebraMap ℂ _ a) ^ n) =ᶠ[𝓝 a] (· - a) ^ n := by
    filter_upwards [U.isOpen.mem_nhds ha] with z hz
    simp [extend_apply _ ⟨z, hz⟩]
  rw [analyticOrderAt_congr h, analyticOrderAt_pow (f := (· - a)) (by fun_prop),
    analyticOrderAt_id_sub_const_self, nsmul_one]

/-- On a connected domain, a holomorphic function vanishing to infinite order at a point is zero:
this is the identity theorem. -/
theorem analyticOrderAt_extend_eq_top_iff [PreconnectedSpace U] (ha : a ∈ U)
    (f : holomorphicFunctions U) : analyticOrderAt (extend f) a = ⊤ ↔ f = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h, analyticOrderAt_zero]⟩
  have hU : IsPreconnected (U : Set ℂ) := isPreconnected_iff_preconnectedSpace.mpr ‹_›
  have h0 := (analyticOnNhd_extend le_rfl f).eqOn_zero_of_preconnected_of_eventuallyEq_zero hU ha
    (analyticOrderAt_eq_top.mp h)
  ext z
  simpa [extend_apply f z] using h0 z.property

/-! ### The integral domain structure -/

/-- On a connected open set, a product of holomorphic functions vanishes only if a factor does,
by the identity theorem. -/
instance [PreconnectedSpace U] : NoZeroDivisors (holomorphicFunctions U) where
  eq_zero_or_eq_zero_of_mul_eq_zero {f g} hfg := by
    rcases isEmpty_or_nonempty U with hU | ⟨⟨a, ha⟩⟩
    · exact .inl (Subtype.ext (ContinuousMap.ext fun z ↦ (hU.false z).elim))
    have h := (analyticOrderAt_extend_eq_top_iff ha (f * g)).mpr hfg
    rw [analyticOrderAt_extend_mul ha, ENat.add_eq_top] at h
    exact h.imp (analyticOrderAt_extend_eq_top_iff ha f).mp
      (analyticOrderAt_extend_eq_top_iff ha g).mp

/-- On a connected open set, the holomorphic functions form an integral domain. -/
instance instIsDomain [ConnectedSpace U] : IsDomain (holomorphicFunctions U) :=
  NoZeroDivisors.to_isDomain (holomorphicFunctions U)

/-! ### Division by powers of `z - a` -/

/-- The coordinate `z - a` divides a holomorphic function exactly when the function vanishes
at `a`. The quotient is the `dslope` of the function at `a`. -/
theorem coordinate_sub_dvd_iff (ha : a ∈ U) (f : holomorphicFunctions U) :
    coordinate U - algebraMap ℂ _ a ∣ f ↔ eval a ha f = 0 := by
  refine ⟨fun ⟨g, hg⟩ ↦ by simp [hg], fun hf ↦ ?_⟩
  have hd := ((analyticOnNhd_extend le_rfl f).dslope a).differentiableOn
  refine ⟨of U (dslope (extend f) a) hd, ?_⟩
  ext z
  have h := sub_smul_dslope (extend f) a z
  rw [eval_apply, ← extend_apply f ⟨a, ha⟩] at hf
  rw [hf, sub_zero, smul_eq_mul, extend_apply] at h
  simpa using h.symm

/-- The power `(z - a) ^ n` divides a holomorphic function exactly when the function vanishes to
order at least `n` at `a`. -/
theorem pow_dvd_iff_le_analyticOrderAt_extend (ha : a ∈ U) (f : holomorphicFunctions U)
    (n : ℕ) :
    (coordinate U - algebraMap ℂ _ a) ^ n ∣ f ↔ n ≤ analyticOrderAt (extend f) a := by
  refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun h ↦ ?_⟩
  · rw [hg, analyticOrderAt_extend_mul ha, analyticOrderAt_extend_coordinate_sub_pow ha]
    exact le_self_add
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have hf : eval a ha f = 0 := by
      rw [← not_ne_iff, ← analyticOrderAt_extend_eq_zero_iff ha]
      exact (lt_of_lt_of_le (by exact_mod_cast n.succ_pos) h).ne'
    obtain ⟨g, rfl⟩ := (coordinate_sub_dvd_iff ha f).mpr hf
    rw [analyticOrderAt_extend_mul ha, analyticOrderAt_extend_coordinate_sub ha] at h
    have hg : (n : ℕ∞) ≤ analyticOrderAt (extend g) a :=
      (ENat.add_le_add_iff_left ENat.one_ne_top).mp (by rwa [Nat.cast_succ, add_comm] at h)
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih g hg)

/-- A holomorphic function vanishing to finite order `n` at `a` is `(z - a) ^ n` times a
holomorphic function that does not vanish at `a`. -/
theorem exists_eq_pow_mul_of_analyticOrderAt_extend_eq (ha : a ∈ U) {f : holomorphicFunctions U}
    {n : ℕ} (hf : analyticOrderAt (extend f) a = n) :
    ∃ g : holomorphicFunctions U, f = (coordinate U - algebraMap ℂ _ a) ^ n * g ∧
      eval a ha g ≠ 0 := by
  obtain ⟨g, rfl⟩ := (pow_dvd_iff_le_analyticOrderAt_extend ha f n).mpr hf.ge
  refine ⟨g, rfl, (analyticOrderAt_extend_eq_zero_iff ha g).mp ?_⟩
  rw [analyticOrderAt_extend_mul ha, analyticOrderAt_extend_coordinate_sub_pow ha] at hf
  exact (WithTop.add_left_inj (ENat.natCast_ne_top n)).mp (hf.trans (add_zero _).symm)

end TauCeti.HolomorphicFunctions
