/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.WithAbs
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
public import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.RingTheory.Localization.NumDen
import TauCeti.Analysis.AbsoluteValue.Completion
import TauCeti.FieldTheory.RatFunc.Automorphism
import TauCeti.FieldTheory.Separable.FrobeniusSplitting
import TauCeti.RingTheory.TensorProduct.Reduced

/-!
# Geometric reducedness of the completions of a rational function field

Let `v` be a real absolute value of a field `K` with completion `K_v`. If `v` is nonarchimedean and
discrete, its valuation ring is excellent exactly when `K_v` is geometrically reduced over `K`. This
file proves that this holds for `K = k(X)` and every nonarchimedean `v` which is trivial on `k`. The
field `k` is arbitrary: in characteristic `p` it can have infinite degree over `k ^ p`.

In characteristic `p` the proof uses an additive map `φ` of `K` with `φ (a ^ p * x) = a * φ x` and
`φ 1 ≠ 0`. If `φ` is continuous for `v`, it extends to `K_v`, and
`TauCeti.isGeometricallyReduced_of_map_pow_mul` applies. A map `φ` of this kind on a principal
ideal domain `A` extends to its field of fractions, and the extension is continuous for every
nonarchimedean absolute value which is at most `1` on `A`: it preserves the localization of `A`
which is the valuation ring of `v`, and it divides orders of vanishing by `p`.

## Main results

* `AbsoluteValue.isGeometricallyReduced_completion_of_map_pow_mul`: the criterion for a field with a
  continuous `p⁻¹`-linear map.
* `AbsoluteValue.isGeometricallyReduced_completion_of_isPrincipalIdealRing`: the case of the field
  of fractions of a principal ideal domain with a `p⁻¹`-linear map.
* `AbsoluteValue.isGeometricallyReduced_completion_ratFunc`: the completions of `k(X)` at
  the nonarchimedean absolute values trivial on `k` are geometrically reduced over `k(X)`.

## References

* B. Conrad, *Chow's K/k-image and K/k-trace, and the Lang–Néron theorem*, Enseign. Math. 52
  (2006), Definition 8.1 and Example 8.4.
-/

public section

namespace AbsoluteValue

variable {K : Type*} [Field K] {v : AbsoluteValue K ℝ}

/-- Let `K` have characteristic `p`, and let `φ` be an additive map of `K` with
`φ (a ^ p * x) = a * φ x` and `φ 1 ≠ 0`. If `φ` is continuous for the absolute value `v`, then the
completion of `K` at `v` is geometrically reduced over `K`. -/
theorem isGeometricallyReduced_completion_of_map_pow_mul (p : ℕ) [Fact p.Prime] [CharP K p]
    (φ : K →+ K) (hφ : ∀ a x, φ (a ^ p * x) = a * φ x) (hφ1 : φ 1 ≠ 0)
    (hcont : ∀ ε > 0, ∃ δ > 0, ∀ x, v x < δ → v (φ x) < ε) :
    Algebra.IsGeometricallyReduced K v.Completion := by
  let i : WithAbs v →+ v.Completion :=
    ((algebraMap K v.Completion).comp (WithAbs.equiv v).toRingHom).toAddMonoidHom
  have hi (x : WithAbs v) : ‖i x‖ = ‖x‖ :=
    (Completion.norm_algebraMap v _).trans (WithAbs.norm_eq_apply_ofAbs v x).symm
  have hdense : DenseRange i := by
    refine (Completion.denseRange_algebraMap v).mono ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨WithAbs.toAbs v x, rfl⟩
  have hii : IsUniformInducing i := (AddMonoidHomClass.isometry_of_norm i hi).isUniformInducing
  -- The composition of `φ` with the embedding into the completion, which extends to `Φ`.
  let g : WithAbs v →+ v.Completion :=
    ((algebraMap K v.Completion).toAddMonoidHom.comp φ).comp
      (WithAbs.equiv v).toRingHom.toAddMonoidHom
  have hg : UniformContinuous g := by
    refine uniformContinuous_addMonoidHom_of_continuous (continuous_of_continuousAt_zero g ?_)
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := hcont ε hε
    refine ⟨δ, hδ, fun x hx ↦ ?_⟩
    rw [map_zero, dist_zero_right] at *
    rw [WithAbs.norm_eq_apply_ofAbs] at hx
    exact (Completion.norm_algebraMap v _).trans_lt (h _ hx)
  have hd : IsDenseInducing i := hii.isDenseInducing hdense
  let Φ : v.Completion → v.Completion := hd.extend g
  have hΦ : Continuous Φ := (uniformContinuous_uniformly_extend hii hdense hg).continuous
  have hΦi (x : K) : Φ (algebraMap K v.Completion x) = algebraMap K v.Completion (φ x) :=
    hd.extend_eq hg.continuous (WithAbs.toAbs v x)
  have hd' := Completion.denseRange_algebraMap v
  have hadd (x y : v.Completion) : Φ (x + y) = Φ x + Φ y := by
    refine hd'.induction_on₂ (isClosed_eq (by fun_prop) (by fun_prop)) (fun a b ↦ ?_) x y
    rw [← map_add, hΦi, hΦi, hΦi, map_add, map_add]
  have hpow (a x : v.Completion) : Φ (a ^ p * x) = a * Φ x := by
    refine hd'.induction_on₂ (isClosed_eq (by fun_prop) (by fun_prop)) (fun a x ↦ ?_) a x
    rw [← map_pow, ← map_mul, hΦi, hΦi, hφ, map_mul]
  refine TauCeti.isGeometricallyReduced_of_map_pow_mul p (.mk' Φ hadd) hpow ?_
    fun c ↦ ⟨φ c, (hΦi c).symm⟩
  change Φ 1 ≠ 0
  rw [← map_one (algebraMap K v.Completion), hΦi]
  simpa using hφ1

/-- Let `A` be a principal ideal domain with field of fractions `K`. If the nonarchimedean absolute
value `v` is at most `1` on `A`, then an element of `K` of absolute value at most `1` is a fraction
whose denominator has absolute value `1`. -/
private theorem exists_mul_algebraMap_eq_of_le_one {A : Type*} [CommRing A] [IsDomain A]
    [IsPrincipalIdealRing A] [Algebra A K] [IsFractionRing A K] (hv : IsNonarchimedean v)
    (hA : ∀ a, v (algebraMap A K a) ≤ 1) {x : K} (hx : v x ≤ 1) :
    ∃ a b : A, v (algebraMap A K b) = 1 ∧ x * algebraMap A K b = algebraMap A K a := by
  obtain ⟨a, b, hab, rfl⟩ := IsFractionRing.exists_reduced_fraction (A := A) x
  have hmul := IsLocalization.mk'_spec K a b
  refine ⟨a, b, (hA _).antisymm (not_lt.mp fun hb ↦ ?_), hmul⟩
  have ha : v (algebraMap A K a) < 1 := by
    rw [← hmul, map_mul]
    exact (mul_le_of_le_one_left (v.nonneg _) hx).trans_lt hb
  obtain ⟨r, s, hrs⟩ := hab.isCoprime
  have h1 := hv (algebraMap A K (r * a)) (algebraMap A K (s * b))
  rw [← map_add, hrs, map_one, map_one, map_mul, map_mul, map_mul, map_mul] at h1
  exact h1.not_gt (max_lt ((mul_le_of_le_one_left (v.nonneg _) (hA r)).trans_lt ha)
    ((mul_le_of_le_one_left (v.nonneg _) (hA s)).trans_lt hb))

/-- Let `A` be a principal ideal domain of characteristic `p` with field of fractions `K`, and let
`φ₀` be an additive map of `A` with `φ₀ (a ^ p * x) = a * φ₀ x` and `φ₀ 1 ≠ 0`, for instance a
Frobenius splitting. Then the completion of `K` at every nonarchimedean absolute value which is at
most `1` on `A` is geometrically reduced over `K`. -/
theorem isGeometricallyReduced_completion_of_isPrincipalIdealRing {A : Type*} [CommRing A]
    [IsDomain A] [IsPrincipalIdealRing A] [Algebra A K] [IsFractionRing A K] (p : ℕ)
    [Fact p.Prime] [CharP K p] (φ₀ : A →+ A) (hφ₀ : ∀ a x, φ₀ (a ^ p * x) = a * φ₀ x)
    (hφ₀1 : φ₀ 1 ≠ 0) (hv : IsNonarchimedean v) (hA : ∀ a, v (algebraMap A K a) ≤ 1) :
    Algebra.IsGeometricallyReduced K v.Completion := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨φ, hφ, hφA⟩ := TauCeti.exists_map_pow_mul_and_map_algebraMap (K := K) hp φ₀ hφ₀
  -- `φ` preserves the valuation ring, whose elements are fractions `a / b` with `v b = 1`.
  have hφv (x : K) (hx : v x ≤ 1) : v (φ x) ≤ 1 := by
    obtain ⟨a, b, hb, hab⟩ := exists_mul_algebraMap_eq_of_le_one hv hA hx
    have h : algebraMap A K b * φ x = algebraMap A K (φ₀ (b ^ (p - 1) * a)) := by
      have hbx : algebraMap A K (b ^ (p - 1) * a) = algebraMap A K b ^ p * x := by
        rw [RingHom.map_mul, ← hab, map_pow, mul_left_comm, mul_comm x, pow_sub_one_mul hp]
      rw [← hφ, ← hφA, hbx]
    have h' : v (φ x) = v (algebraMap A K b * φ x) := by rw [map_mul, hb, one_mul]
    rw [h', h]
    exact hA _
  refine isGeometricallyReduced_completion_of_map_pow_mul p φ hφ ?_ fun ε hε ↦ ?_
  · rw [← map_one (algebraMap A K), hφA]
    simpa using hφ₀1
  by_cases ht : ∃ t : K, t ≠ 0 ∧ v t < 1
  · -- `φ (t ^ (n * p) * y) = t ^ n * φ y`.
    obtain ⟨t, ht0, ht1⟩ := ht
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε ht1
    have htn : t ^ n ≠ 0 := pow_ne_zero n ht0
    refine ⟨v ((t ^ n) ^ p), v.pos (pow_ne_zero p htn), fun x hx ↦ ?_⟩
    have hy : v (((t ^ n) ^ p)⁻¹ * x) ≤ 1 := by
      rw [map_mul, map_inv₀, inv_mul_le_one₀ (v.pos (pow_ne_zero p htn))]
      exact hx.le
    have h := hφ (t ^ n) (((t ^ n) ^ p)⁻¹ * x)
    rw [mul_inv_cancel_left₀ (pow_ne_zero p htn)] at h
    rw [h, map_mul, map_pow]
    exact (mul_le_of_le_one_right (by positivity) (hφv _ hy)).trans_lt hn
  · -- The trivial absolute value.
    push Not at ht
    refine ⟨1, one_pos, fun x hx ↦ ?_⟩
    have : x = 0 := by
      by_contra h0
      exact (ht x h0).not_gt hx
    simpa [this] using hε

section RatFunc

open Polynomial TauCeti

variable {k : Type*} [Field k] {v : AbsoluteValue (RatFunc k) ℝ}

/-- If the elements of a field `L` are the fractions of elements of a subring `A`, then `L` is the
field of fractions of `A`. -/
private theorem isFractionRing_toAlgebra {A L : Type*} [CommRing A] [Field L] {j : A →+* L}
    (hj : Function.Injective j) (hsurj : ∀ z, ∃ x y, z = j x / j y) :
    letI := j.toAlgebra
    IsFractionRing A L := by
  let := j.toAlgebra
  have : FaithfulSMul A L := (faithfulSMul_iff_algebraMap_injective _ _).mpr hj
  exact .of_field _ _ hsurj

/-- **The local rings of the projective line are excellent**, in terms of completions: the
completion of the rational function field `k(X)` at a nonarchimedean absolute value which is trivial
on `k` is geometrically reduced over `k(X)`, for every field `k`. -/
theorem isGeometricallyReduced_completion_ratFunc (hv : IsNonarchimedean v)
    (hk : ∀ c : k, v (RatFunc.C c) ≤ 1) :
    Algebra.IsGeometricallyReduced (RatFunc k) v.Completion := by
  obtain _ | ⟨p, hp, hpk⟩ := CharP.exists' k
  · have : CharZero (RatFunc k) := charZero_of_injective_algebraMap (algebraMap k _).injective
    infer_instance
  have : CharP (RatFunc k) p := charP_of_injective_algebraMap (algebraMap k _).injective p
  obtain ⟨φ₀, hφ₀, h1⟩ := exists_map_pow_mul_and_map_one_polynomial p k
  have h1' : φ₀ 1 ≠ 0 := by simp [h1]
  -- An automorphism `σ` of `k(X)` with `v (σ X) ≤ 1`: the identity or `X ↦ X⁻¹`.
  obtain ⟨σ, hσ⟩ : ∃ σ : RatFunc k ≃ₐ[k] RatFunc k, v (σ RatFunc.X) ≤ 1 := by
    rcases le_total (v RatFunc.X) 1 with h | h
    · exact ⟨.refl, h⟩
    · have htop : IntermediateField.adjoin k {(RatFunc.X : RatFunc k)⁻¹} = ⊤ := by
        rw [eq_top_iff, ← RatFunc.adjoin_X, IntermediateField.adjoin_simple_le_iff]
        simpa using inv_mem (IntermediateField.mem_adjoin_simple_self k (RatFunc.X : RatFunc k)⁻¹)
      refine ⟨TauCeti.RatFunc.algEquivOfAdjoinEqTop htop, ?_⟩
      rw [TauCeti.RatFunc.algEquivOfAdjoinEqTop_X, map_inv₀]
      exact inv_le_one_of_one_le₀ h
  -- `k(X)` is the field of fractions of `k[σ X]`, on which `v` is at most `1`.
  let j : k[X] →+* RatFunc k := (σ : RatFunc k →+* RatFunc k).comp (algebraMap k[X] (RatFunc k))
  have hj : Function.Injective j := σ.injective.comp (IsFractionRing.injective k[X] (RatFunc k))
  have hjv (f : k[X]) : v (j f) ≤ 1 := by
    induction f using Polynomial.induction_on' with
    | add f g hf hg => exact (map_add j f g ▸ hv _ _).trans (max_le hf hg)
    | monomial n c =>
      have : j (monomial n c) = RatFunc.C c * σ RatFunc.X ^ n := by
        simp [j, ← C_mul_X_pow_eq_monomial, ← RatFunc.algebraMap_eq_C]
      rw [this, map_mul, map_pow]
      exact (mul_le_of_le_one_left (by positivity) (hk c)).trans (pow_le_one₀ (v.nonneg _) hσ)
  refine @AbsoluteValue.isGeometricallyReduced_completion_of_isPrincipalIdealRing (RatFunc k) _ v
    k[X] _ _ _ j.toAlgebra ?_ p _ _ φ₀ hφ₀ h1' hv hjv
  refine isFractionRing_toAlgebra hj fun z ↦ ?_
  obtain ⟨f, g, -, h⟩ := IsFractionRing.div_surjective k[X] (σ.symm z)
  refine ⟨f, g, ?_⟩
  change z = σ _ / σ _
  rw [← map_div₀, h, AlgEquiv.apply_symm_apply]

end RatFunc

end AbsoluteValue
