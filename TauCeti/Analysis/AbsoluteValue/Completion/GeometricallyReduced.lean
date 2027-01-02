/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.AbsoluteValue.Equivalence
public import Mathlib.Analysis.Normed.Field.WithAbs
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
public import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Field.Ultra
import TauCeti.Analysis.AbsoluteValue.Completion
import TauCeti.Analysis.AbsoluteValue.ValuationSubring
import TauCeti.FieldTheory.RatFunc.Mobius.Basic
import TauCeti.FieldTheory.Separable.GeometricallyReduced
import TauCeti.RingTheory.Frobenius.Splitting
import TauCeti.RingTheory.TensorProduct.Reduced

/-!
# Geometric reducedness of completions

Let `v` be a real absolute value of a field `K` with completion `K_v`. If `v` is nonarchimedean and
discrete, its valuation ring is excellent exactly when `K_v` is geometrically reduced over `K`. This
file shows that the property depends only on the equivalence class of `v`, and that it holds for
`K = k(X)` and every `v` which is trivial on `k`; such a `v` is nonarchimedean. The field `k` is
arbitrary: in characteristic `p` it can have infinite degree over `k ^ p`.

In characteristic `p` the proof uses an additive map `φ` of `K` with `φ (a ^ p * x) = a * φ x` and
`φ 1 ≠ 0`. If `φ` is continuous for `v`, it extends to `K_v`, and
`TauCeti.isGeometricallyReduced_of_map_pow_mul` applies. A map `φ` of this kind on a principal
ideal domain `A`, for instance a Frobenius splitting (`TauCeti.FrobeniusSplitting`), extends to its
field of fractions, and the extension is continuous for every absolute value which is at most `1` on
`A`: it preserves the localization of `A` which is the valuation ring of `v`, and it divides orders
of vanishing by `p`.

## Main results

* `AbsoluteValue.IsEquiv.isGeometricallyReduced_completion_iff`: the property depends only on the
  equivalence class of the absolute value.
* `AbsoluteValue.isGeometricallyReduced_completion_of_map_pow_mul`: the criterion for a field with a
  continuous `p⁻¹`-linear map.
* `AbsoluteValue.exists_forall_lt_imp_lt_of_map_pow_mul`: a `p⁻¹`-linear map that preserves
  `v x ≤ 1` is continuous.
* `AbsoluteValue.isGeometricallyReduced_completion_of_isPrincipalIdealRing`: the case of the field
  of fractions of a principal ideal domain with a `p⁻¹`-linear map.
* `AbsoluteValue.isGeometricallyReduced_completion_ratFunc`: the completions of `k(X)` at
  the absolute values trivial on `k` are geometrically reduced over `k(X)`.

## References

* B. Conrad, *Chow's K/k-image and K/k-trace, and the Lang–Néron theorem*, Enseign. Math. 52
  (2006), Definition 8.1 and Example 8.4.
-/

public section

namespace AbsoluteValue

variable {K : Type*} [Field K] {v : AbsoluteValue K ℝ}

/-- Whether the completion of `K` at `v` is geometrically reduced over `K` depends only on the
equivalence class of `v`. -/
theorem IsEquiv.isGeometricallyReduced_completion_iff {w : AbsoluteValue K ℝ} (h : v.IsEquiv w) :
    Algebra.IsGeometricallyReduced K v.Completion ↔ Algebra.IsGeometricallyReduced K w.Completion :=
  ⟨fun _ ↦ .of_algEquiv h.completionEquiv.toAlgEquiv,
    fun _ ↦ .of_algEquiv h.completionEquiv.symm.toAlgEquiv⟩

/-- Let `K` have characteristic `p`, and let `φ` be an additive map of `K` with
`φ (a ^ p * x) = a * φ x` and `φ 1 ≠ 0`. If `φ` is continuous for the absolute value `v`, then the
completion of `K` at `v` is geometrically reduced over `K`. -/
theorem isGeometricallyReduced_completion_of_map_pow_mul (p : ℕ) [Fact p.Prime] [CharP K p]
    (φ : K →+ K) (hφ : ∀ a x, φ (a ^ p * x) = a * φ x) (hφ1 : φ 1 ≠ 0)
    (hcont : ∀ ε > 0, ∃ δ > 0, ∀ x, v x < δ → v (φ x) < ε) :
    Algebra.IsGeometricallyReduced K v.Completion := by
  -- `φ` as a map `f` of `WithAbs v`, and its extension `Φ` to the completion.
  let f : WithAbs v →+ WithAbs v :=
    (WithAbs.equiv v).symm.toAddMonoidHom.comp (φ.comp (WithAbs.equiv v).toAddMonoidHom)
  have hfφ (x : WithAbs v) : f x = WithAbs.toAbs v (φ x.ofAbs) := by simp [f]
  have hf : Continuous f := by
    refine continuous_of_continuousAt_zero f (Metric.continuousAt_iff.mpr fun ε hε ↦ ?_)
    obtain ⟨δ, hδ, h⟩ := hcont ε hε
    refine ⟨δ, hδ, fun x hx ↦ ?_⟩
    rw [dist_zero_right, WithAbs.norm_eq_apply_ofAbs] at hx
    rw [map_zero, dist_zero_right, hfφ, WithAbs.norm_toAbs_eq]
    exact h _ hx
  let Φ : v.Completion →+ v.Completion :=
    (Completion.ofCompletion (v := v)).toAddMonoidHom.comp
      ((f.completion hf).comp (Completion.toCompletion (v := v)).toAddMonoidHom)
  have hΦ : Continuous Φ := (Completion.continuous_ofCompletion v).comp
    ((f.continuous_completion hf).comp (Completion.continuous_toCompletion v))
  have hΦf (x : WithAbs v) : Φ x = f x := by simp [Φ]
  have hΦφ (c : K) : Φ (algebraMap K v.Completion c) = algebraMap K v.Completion (φ c) := by
    simp [Completion.algebraMap_def, WithAbs.algebraMap_right_apply, hΦf, hfφ]
  have hpow (a x : v.Completion) : Φ (a ^ p * x) = a * Φ x := by
    refine (Completion.denseRange_algebraMap v).induction_on₂
      (isClosed_eq (by fun_prop) (by fun_prop)) (fun a x ↦ ?_) a x
    rw [← map_pow, ← map_mul, hΦφ, hΦφ, hφ, map_mul]
  refine TauCeti.isGeometricallyReduced_of_map_pow_mul p Φ hpow ?_ fun c ↦ ⟨φ c, (hΦφ c).symm⟩
  rw [← map_one (algebraMap K v.Completion), hΦφ]
  simpa using hφ1

/-- An additive map `φ` of `K` with `φ (a ^ p * x) = a * φ x` which preserves the condition
`v x ≤ 1` is continuous at `0` for `v`. This is the last hypothesis of
`AbsoluteValue.isGeometricallyReduced_completion_of_map_pow_mul`. -/
theorem exists_forall_lt_imp_lt_of_map_pow_mul {p : ℕ} (φ : K →+ K)
    (hφ : ∀ a x, φ (a ^ p * x) = a * φ x) (hφv : ∀ x, v x ≤ 1 → v (φ x) ≤ 1) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ∀ x, v x < δ → v (φ x) < ε := by
  by_cases ht : ∃ t : K, t ≠ 0 ∧ v t < 1
  · obtain ⟨t, ht0, ht1⟩ := ht
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε ht1
    -- With `s = t ^ n`, the condition `v x < v (s ^ p)` gives `φ x = s * φ (x / s ^ p)`.
    have hs : (t ^ n) ^ p ≠ 0 := pow_ne_zero p (pow_ne_zero n ht0)
    refine ⟨v ((t ^ n) ^ p), v.pos hs, fun x hx ↦ ?_⟩
    have hy : v (((t ^ n) ^ p)⁻¹ * x) ≤ 1 := by
      rw [map_mul, map_inv₀, inv_mul_le_one₀ (v.pos hs)]
      exact hx.le
    have h := hφ (t ^ n) (((t ^ n) ^ p)⁻¹ * x)
    rw [mul_inv_cancel_left₀ hs] at h
    rw [h, map_mul, map_pow]
    exact (mul_le_of_le_one_right (by positivity) (hφv _ hy)).trans_lt hn
  · -- The trivial absolute value.
    push Not at ht
    refine ⟨1, one_pos, fun x hx ↦ ?_⟩
    have : x = 0 := by
      by_contra h0
      exact (ht x h0).not_gt hx
    simpa [this] using hε

/-- Let `A` be a principal ideal domain of characteristic `p` with field of fractions `K`, and let
`φ₀` be an additive map of `A` with `φ₀ (a ^ p * x) = a * φ₀ x` and `φ₀ 1 ≠ 0`, for instance a
Frobenius splitting. Then the completion of `K` at every absolute value which is at most `1` on `A`,
and hence nonarchimedean, is geometrically reduced over `K`. -/
theorem isGeometricallyReduced_completion_of_isPrincipalIdealRing {A : Type*} [CommRing A]
    [IsPrincipalIdealRing A] [Algebra A K] [IsFractionRing A K] (p : ℕ)
    [Fact p.Prime] [CharP K p] (φ₀ : A →+ A) (hφ₀ : ∀ a x, φ₀ (a ^ p * x) = a * φ₀ x)
    (hφ₀1 : φ₀ 1 ≠ 0) (hA : ∀ a, v (algebraMap A K a) ≤ 1) :
    Algebra.IsGeometricallyReduced K v.Completion := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hv : IsNonarchimedean v :=
    isNonarchimedean_iff_forall_natCast_le_one.mpr fun n ↦ by simpa using hA n
  obtain ⟨φ, hφ, hφA⟩ := TauCeti.exists_map_pow_mul_and_map_algebraMap (K := K) hp φ₀ hφ₀
  -- `φ` preserves the valuation ring, whose elements are fractions `a / b` with `v b = 1`.
  have hφv (x : K) (hx : v x ≤ 1) : v (φ x) ≤ 1 := by
    obtain ⟨a, b, hb, hab⟩ :=
      exists_mul_algebraMap_eq_of_mem_valuationSubring hv
        (fun a ↦ (mem_valuationSubring_iff hv).mpr (hA a)) ((mem_valuationSubring_iff hv).mpr hx)
    have h : algebraMap A K b * φ x = algebraMap A K (φ₀ (b ^ (p - 1) * a)) := by
      have hbx : algebraMap A K (b ^ (p - 1) * a) = algebraMap A K b ^ p * x := by
        rw [RingHom.map_mul, ← hab, map_pow, mul_left_comm, mul_comm x, pow_sub_one_mul hp]
      rw [← hφ, ← hφA, hbx]
    have h' : v (φ x) = v (algebraMap A K b * φ x) := by rw [map_mul, hb, one_mul]
    rw [h', h]
    exact hA _
  refine isGeometricallyReduced_completion_of_map_pow_mul p φ hφ ?_ fun ε hε ↦
    exists_forall_lt_imp_lt_of_map_pow_mul φ hφ hφv hε
  rw [← map_one (algebraMap A K), hφA]
  simpa using hφ₀1

section RatFunc

open Polynomial TauCeti

variable {k : Type*} [Field k] {v : AbsoluteValue (RatFunc k) ℝ}

/-- **The local rings of the projective line are excellent**, in terms of completions: the
completion of the rational function field `k(X)` at an absolute value which is trivial on `k` is
geometrically reduced over `k(X)`, for every field `k`. -/
theorem isGeometricallyReduced_completion_ratFunc (hk : ∀ c : k, v (RatFunc.C c) ≤ 1) :
    Algebra.IsGeometricallyReduced (RatFunc k) v.Completion := by
  obtain _ | ⟨p, hp, hpk⟩ := CharP.exists' k
  · have : CharZero (RatFunc k) := charZero_of_injective_algebraMap (algebraMap k _).injective
    infer_instance
  have : CharP (RatFunc k) p := charP_of_injective_algebraMap (algebraMap k _).injective p
  obtain ⟨τ⟩ := FrobeniusSplitting.nonempty_of_field p k
  have hv : IsNonarchimedean v :=
    isNonarchimedean_iff_forall_natCast_le_one.mpr fun n ↦ by simpa using hk n
  -- An automorphism `σ` of `k(X)` with `v (σ X) ≤ 1`: the identity or `X ↦ X⁻¹`.
  obtain ⟨σ, hσ⟩ : ∃ σ : RatFunc k ≃ₐ[k] RatFunc k, v (σ RatFunc.X) ≤ 1 := by
    rcases le_total (v RatFunc.X) 1 with h | h
    · exact ⟨.refl, h⟩
    · refine ⟨TauCeti.RatFunc.branchPointAut k (Equiv.swap 0 2), ?_⟩
      rw [TauCeti.RatFunc.branchPointAut_swap_zero_two_X, map_inv₀]
      exact inv_le_one_of_one_le₀ h
  -- `k(X)` is the field of fractions of `k[σ X]`, on which `v` is at most `1`.
  let j : k[X] →+* RatFunc k := σ.toRingEquiv.toRingHom.comp (algebraMap k[X] (RatFunc k))
  have hj : letI := j.toAlgebra; IsFractionRing k[X] (RatFunc k) :=
    (IsLocalization.isLocalization_iff_of_ringEquiv (nonZeroDivisors k[X]) σ.toRingEquiv).mp
      inferInstance
  have hjv (f : k[X]) : v (j f) ≤ 1 := by
    induction f using Polynomial.induction_on' with
    | add f g hf hg => exact (map_add j f g ▸ hv _ _).trans (max_le hf hg)
    | monomial n c =>
      have : j (monomial n c) = RatFunc.C c * σ RatFunc.X ^ n := by
        simp [j, ← C_mul_X_pow_eq_monomial, ← RatFunc.algebraMap_eq_C]
      rw [this, map_mul, map_pow]
      exact (mul_le_of_le_one_left (by positivity) (hk c)).trans (pow_le_one₀ (v.nonneg _) hσ)
  let := j.toAlgebra
  exact isGeometricallyReduced_completion_of_isPrincipalIdealRing (A := k[X]) p
    τ.polynomial.toAddMonoidHom τ.polynomial.map_pow_mul (by simp) hjv

end RatFunc

end AbsoluteValue
