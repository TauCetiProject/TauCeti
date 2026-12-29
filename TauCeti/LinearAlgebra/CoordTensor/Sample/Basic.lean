/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CoordTensor.CutDivisorPrice
public import TauCeti.NumberTheory.NumberField.Global.Places.Basic
import Mathlib.Analysis.Normed.Field.Ultra
import TauCeti.Analysis.AbsoluteValue.Nonarchimedean
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic

/-!
# Samples of prices at the finite places of a number field

Let `K` be a number field, `A` a field with a ring homomorphism `ι : K →+* A`, `X` a set of sites,
`W` a width function on `X` and `H` a function of tensors over `A` on the finite sets of sites,
such as a local price for the trivial absolute value of `A` at the width `W`. A *sample* of `H` at a
finite place `v` of `K` and an exponent `e` (`TauCeti.IsSample`) is an absolute value `u` on `A`
with `u (ι x) = |x|_v ^ e` for `x ∈ K`, where `|·|_v` is the degree-normalised absolute value
`TauCeti.GlobalNumberFields.normAbs`, together with a local price `P` for `u` at the width `W` that
lies below `H` on every tensor with entries of absolute value at most `1`. In the normalisation
`|·|_v ^ t` of the absolute value extending the `p`-adic one, `t = n_v e` with the local degree
`n_v = [K_v : ℚ_p] / [K : ℚ]`.

The *cut samples*: for `Y ⊆ X` and `g ≥ 0`, the cut price `TauCeti.cutPrice Y g`, `g · log₂` of
the flattening rank across `Y`, has a sample at every absolute value `u` with `u ∘ ι = |·|_v ^ e`
and `e ≥ 0` (`TauCeti.isSample_cutDivisorPrice`, `TauCeti.exists_isSample_cutPrice`). The sample is
the divisor price `TauCeti.cutDivisorPrice u Y g`, the soft maximum `soft_g(log₂ u(d₁), …)` over the
elementary divisors `dᵢ` of the flattening across `Y`. It is a local price for `u` at the cut width
since `u` is nonarchimedean, being bounded by `1` on the integers, and it is at most the cut price
on `u`-integral tensors. For `A = K` and `ι` the identity, `u = |·|_v ^ e` is such an absolute value
for every `e > 0`, so the cut prices have samples at every finite place and every positive exponent
(`TauCeti.exists_isSample_cutPrice_id`).

## Main definitions

* `TauCeti.IsSample`: samples of a function of tensors at a finite place and an exponent.

## Main results

* `TauCeti.IsSample.isNontrivial`: the absolute value of a sample is nontrivial.
* `TauCeti.isSample_cutDivisorPrice`, `TauCeti.exists_isSample_cutPrice`: the divisor prices across
  `Y` are samples of the cut prices across `Y`.
* `TauCeti.exists_isSample_cutPrice_id`: the cut prices over a number field have samples at
  every finite place and every positive exponent.

## References

* OpenAI, *Adelic comparison for tensors and Hodge filtrations*, December 11, 2026 edition, in the
  repository [openai/math](https://github.com/openai/math); not peer reviewed. Theorem A.1 (3),
  p. 6, states an averaged form of the comparison with the functionals at the places, which is not
  used here. That paper uses natural logarithms.
-/

public section

namespace TauCeti

open IsDedekindDomain NumberField GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] {X : Type*} [DecidableEq X]

/-- A sample of `H` (a function of tensors over a field `A` containing `K` through `ι`) at the
finite place `v` and the exponent `e`: an absolute value `u` on `A` with `u (ι x) = |x|_v ^ e` for
`x ∈ K`, for the degree-normalised absolute value `|·|_v` (`TauCeti.GlobalNumberFields.normAbs`),
and a local price `P` for `u` at the width `W` with `P(T) ≤ H(T)` for every tensor `T` whose
entries have `u ≤ 1`. -/
structure IsSample {A : Type*} [Field A] (ι : K →+* A)
    (H : (S : Finset X) → CoordTensor A S → WithBot ℝ) (W : Finset X → ℝ)
    (v : HeightOneSpectrum (𝓞 K)) (e : ℝ) (u : AbsoluteValue A ℝ)
    (P : (S : Finset X) → CoordTensor A S → WithBot ℝ) : Prop where
  /-- `u` restricts to `|·|_v ^ e` on `K`. -/
  map_apply : ∀ x : K, u (ι x) = normAbs (Sum.inl v) x ^ e
  /-- `P` is a local price for `u` at the width `W`. -/
  isLocalPrice : IsLocalPrice u W P
  /-- `P` is at most `H` on `u`-integral tensors. -/
  le : ∀ (S : Finset X) (T : CoordTensor A S), (∀ x, u (T.coeff x) ≤ 1) → P S T ≤ H S T

variable {A : Type*} [Field A]

/-- The absolute value `u` of a sample is nontrivial, for every exponent `e`. -/
theorem IsSample.isNontrivial {ι : K →+* A} {H : (S : Finset X) → CoordTensor A S → WithBot ℝ}
    {W : Finset X → ℝ} {v : HeightOneSpectrum (𝓞 K)} {e : ℝ} {u : AbsoluteValue A ℝ}
    {P : (S : Finset X) → CoordTensor A S → WithBot ℝ} (h : IsSample ι H W v e u P) :
    u.IsNontrivial := by
  -- Take `π ∈ K` with `0 < |π|_v < 1`; then `u (ι π) = |π|_v ^ e ≠ 1`.
  obtain ⟨π, hπ0, hπ1⟩ := (v.isNontrivial_adicAbv (K := K)
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).exists_abv_lt_one
  -- `NumberField.HeightOneSpectrum.adicAbv K v` is defined as `v.adicAbv` at the base `N(v)`.
  have hπ1' : NumberField.HeightOneSpectrum.adicAbv K v π < 1 := hπ1
  have ha0 : 0 < normAbs (Sum.inl v) π := normAbs_pos _ hπ0
  have ha1 : normAbs (Sum.inl v) π < 1 := by
    rw [normAbs_inl]
    exact Real.rpow_lt_one (AbsoluteValue.nonneg _ _) hπ1'
      (one_div_pos.2 (Nat.cast_pos.2 Module.finrank_pos))
  refine ⟨ι π, (map_ne_zero ι).2 hπ0, fun h1 => ?_⟩
  rw [h.map_apply] at h1
  rcases lt_trichotomy e 0 with he | rfl | he
  · exact (Real.one_lt_rpow_of_pos_of_lt_one_of_neg ha0 ha1 he).ne' h1
  · -- There is no sample at `e = 0`, since `u 0 = 0` while `|0|_v ^ 0 = 1`.
    simpa using h.map_apply 0
  · exact (Real.rpow_lt_one ha0.le ha1 he).ne h1

/-- **Cut samples.** For `Y ⊆ X` and `g ≥ 0`, let `u` be an absolute value on `A` with
`u (ι x) = |x|_v ^ e` for `x ∈ K` and `e ≥ 0`. Then the divisor price across `Y` for `u` is a sample
of the cut price across `Y` at `v` and `e`. Here `u` is nonarchimedean, being bounded by `1` on the
integers. -/
theorem isSample_cutDivisorPrice (ι : K →+* A) (Y : Set X) {g : ℝ} (hg : 0 ≤ g)
    (v : HeightOneSpectrum (𝓞 K)) {e : ℝ} (he : 0 ≤ e) (u : AbsoluteValue A ℝ)
    (hu : ∀ x, u (ι x) = normAbs (Sum.inl v) x ^ e) :
    IsSample ι (cutPrice Y g) (cutWidth Y g) v e u (cutDivisorPrice u Y g) := by
  have hv : IsNonarchimedean u := AbsoluteValue.isNonarchimedean_iff_forall_natCast_le_one.2
    fun n => by
      rw [← map_natCast ι n, hu]
      exact Real.rpow_le_one (normAbs_nonneg _ _)
        (normAbs_inl_le_one_of_isIntegral v (isIntegral_natCast n)) he
  exact ⟨hu, isLocalPrice_cutDivisorPrice hv Y hg, fun _ _ hT => cutDivisorPrice_le_cutPrice hg hT⟩

/-- **Cut samples.** For `Y ⊆ X` and `g ≥ 0`, the cut price across `Y` over a field `A` containing
`K` has a sample at every absolute value `u` on `A` with `u (ι x) = |x|_v ^ e` for `x ∈ K` and
`e ≥ 0`: the divisor price across `Y` (`TauCeti.isSample_cutDivisorPrice`). -/
theorem exists_isSample_cutPrice (ι : K →+* A) (Y : Set X) {g : ℝ} (hg : 0 ≤ g)
    (v : HeightOneSpectrum (𝓞 K)) {e : ℝ} (he : 0 ≤ e) (u : AbsoluteValue A ℝ)
    (hu : ∀ x, u (ι x) = normAbs (Sum.inl v) x ^ e) :
    ∃ P, IsSample ι (cutPrice Y g) (cutWidth Y g) v e u P :=
  ⟨_, isSample_cutDivisorPrice ι Y hg v he u hu⟩

/-- **Cut samples over the number field itself.** For `Y ⊆ X` and `g ≥ 0`, the cut price across `Y`
over `K` has a sample at every finite place `v` and every exponent `e > 0`, at the absolute value
`|·|_v ^ e`. -/
theorem exists_isSample_cutPrice_id (Y : Set X) {g : ℝ} (hg : 0 ≤ g)
    (v : HeightOneSpectrum (𝓞 K)) {e : ℝ} (he : 0 < e) :
    ∃ u P, IsSample (RingHom.id K) (cutPrice Y g) (cutWidth Y g) v e u P := by
  -- `|·|_v ^ e` is the power `e / [K : ℚ]` of the nonarchimedean `v`-adic absolute value.
  have ht : 0 < e / Module.finrank ℚ K := div_pos he (Nat.cast_pos.2 Module.finrank_pos)
  refine ⟨(NumberField.HeightOneSpectrum.adicAbv K v).nonarchRpow
    (NumberField.HeightOneSpectrum.isNonarchimedean_adicAbv K v) ht,
    exists_isSample_cutPrice _ Y hg v he.le _ fun x => ?_⟩
  rw [RingHom.id_apply, AbsoluteValue.nonarchRpow_apply, normAbs_inl,
    ← Real.rpow_mul (AbsoluteValue.nonneg _ _), one_div_mul_eq_div]

end TauCeti
