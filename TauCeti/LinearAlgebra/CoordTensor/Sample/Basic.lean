/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CoordTensor.CutDivisorPrice
public import TauCeti.NumberTheory.NumberField.Global.Places.Basic
public import TauCeti.NumberTheory.Height.Arakelov.Arch
import Mathlib.Analysis.Normed.Field.Ultra
import TauCeti.Analysis.AbsoluteValue.Nonarchimedean
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic
import TauCeti.Data.ENNReal.NatCastDiv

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

*Places without a close sample.* Let `T` be a tensor over `K`, carried to `A` by `ι`
(`TauCeti.CoordTensor.map`), and fix exponents `e v > 0` and tolerances `ε v` at the finite places.
A place `v` has no close sample when every sample of `H` at `v` and `e v` lies more than `ε v` below
`H` at `ι T` (`TauCeti.farPlaces`). Suppose that `H` satisfies the product formula at `T`: for every
finite set `s` of finite places some samples `P_v`, `v ∈ s`, have
`∑_(v ∈ s) (P_v(ι T) - H(ι T)) / e v + arch T ≥ 0`. If `δ e v ≤ ε v` with `δ > 0`, each place
without a close sample contributes a term below `-δ`, so fewer than `arch T / δ` places, or none,
have no close sample (`TauCeti.card_mul_lt_arch_of_subset_farPlaces`, `TauCeti.finite_farPlaces`,
`TauCeti.ncard_farPlaces_mul_lt_arch`). If `T` is integral at `v`, every sample at `v` and a
nonnegative exponent lies below `H` at `ι T` (`TauCeti.IsSample.apply_map_le`). So for integral `T`,
at every other place `v` some sample `P` has `H(ι T) - ε v ≤ P(ι T) ≤ H(ι T)`
(`TauCeti.exists_isSample_le_of_notMem_farPlaces`).

## Main definitions

* `TauCeti.IsSample`: samples of a function of tensors at a finite place and an exponent.
* `TauCeti.farPlaces`: the finite places without a close sample at a tensor.

## Main results

* `TauCeti.IsSample.isNontrivial`: the absolute value of a sample is nontrivial.
* `TauCeti.isSample_cutDivisorPrice`, `TauCeti.exists_isSample_cutPrice`: the divisor prices across
  `Y` are samples of the cut prices across `Y`.
* `TauCeti.exists_isSample_cutPrice_id`: the cut prices over a number field have samples at
  every finite place and every positive exponent.
* `TauCeti.IsSample.apply_map_le`: a sample at `v` lies below `H` at every tensor over `K`
  integral at `v`.
* `TauCeti.card_mul_lt_arch_of_subset_farPlaces`, `TauCeti.finite_farPlaces`,
  `TauCeti.ncard_farPlaces_mul_lt_arch`: under the product formula at `T`, fewer than
  `arch T / δ` finite places, or none, have no close sample.
* `TauCeti.exists_isSample_le_of_notMem_farPlaces`: at every other place some sample is close
  from below.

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
  -- Take `π ∈ K` with `0 < |π|_v < 1`; then `u (ι π) = |π|_v ^ e`, which is `1` only for `e = 0`.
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
  -- So `e = 0`. There is no sample at `e = 0`, since `u 0 = 0` while `|0|_v ^ 0 = 1`.
  obtain rfl := (Real.rpow_right_inj ha0 ha1.ne).1 (h1.trans (Real.rpow_zero _).symm)
  simpa using h.map_apply 0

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

section FarPlaces

variable {ι : K →+* A} {H : (S : Finset X) → CoordTensor A S → WithBot ℝ} {W : Finset X → ℝ}

/-- A sample at the finite place `v` and a nonnegative exponent lies below `H` at every tensor over
`K` whose coordinates are integral at `v`, carried to `A` by `ι`: the coordinates of `ι T` have
`u ≤ 1`. This covers tensors whose coordinates are algebraic integers, by
`TauCeti.GlobalNumberFields.normAbs_inl_le_one_of_isIntegral`. -/
theorem IsSample.apply_map_le {v : HeightOneSpectrum (𝓞 K)} {e : ℝ} {u : AbsoluteValue A ℝ}
    {P : (S : Finset X) → CoordTensor A S → WithBot ℝ} (hP : IsSample ι H W v e u P) (he : 0 ≤ e)
    {S : Finset X} {T : CoordTensor K S} (hT : ∀ x, normAbs (Sum.inl v) (T.coeff x) ≤ 1) :
    P S (T.map ι) ≤ H S (T.map ι) :=
  hP.le S _ fun x => by
    rw [CoordTensor.coeff_map, hP.map_apply]
    exact Real.rpow_le_one (normAbs_nonneg _ _) (hT x) he

variable (ι H W) in
/-- The places without a close sample: the finite places `v` of `K` at which every sample of `H`
at the exponent `e v` lies more than `ε v` below `H` at the tensor `T` over `A`. -/
def farPlaces (e ε : HeightOneSpectrum (𝓞 K) → ℝ) {S : Finset X} (T : CoordTensor A S) :
    Set (HeightOneSpectrum (𝓞 K)) :=
  {v | ∀ u P, IsSample ι H W v (e v) u P → P S T + ε v < H S T}

@[simp]
theorem mem_farPlaces {e ε : HeightOneSpectrum (𝓞 K) → ℝ} {S : Finset X} {T : CoordTensor A S}
    {v : HeightOneSpectrum (𝓞 K)} :
    v ∈ farPlaces ι H W e ε T ↔ ∀ u P, IsSample ι H W v (e v) u P → P S T + ε v < H S T :=
  Iff.rfl

variable {e ε : HeightOneSpectrum (𝓞 K) → ℝ} {S : Finset X} {T : CoordTensor K S} {h δ : ℝ}

/-- **Places without a close sample**, on a finite set: let `s` be a nonempty finite set of finite
places without an `ε v`-close sample, with positive exponents `e v` and `δ e v ≤ ε v` at every
`v ∈ s`. If samples `P_v` of `H` at the places `v ∈ s` satisfy the product formula
`∑_(v ∈ s) (P_v(ι T) - H(ι T)) / e v + arch T ≥ 0`, then `|s| δ < arch T`. The values of `P_v`
and `H` at `ι T` are read as the reals `p v` and `h`. -/
theorem card_mul_lt_arch_of_subset_farPlaces (hh : H S (T.map ι) = h)
    {s : Finset (HeightOneSpectrum (𝓞 K))} (hs : s.Nonempty) (he : ∀ v ∈ s, 0 < e v)
    (hδ : ∀ v ∈ s, δ * e v ≤ ε v) (hsf : ↑s ⊆ farPlaces ι H W e ε (T.map ι))
    (u : HeightOneSpectrum (𝓞 K) → AbsoluteValue A ℝ)
    (P : HeightOneSpectrum (𝓞 K) → (S : Finset X) → CoordTensor A S → WithBot ℝ)
    (p : HeightOneSpectrum (𝓞 K) → ℝ)
    (hP : ∀ v ∈ s, IsSample ι H W v (e v) (u v) (P v) ∧ P v S (T.map ι) = p v)
    (hsum : 0 ≤ ∑ v ∈ s, (p v - h) / e v + arch T.coeff) :
    s.card * δ < arch T.coeff := by
  -- every term of the sum is below `-δ`, since the sample at `v` is not `ε v`-close
  have hlt (v : HeightOneSpectrum (𝓞 K)) (hv : v ∈ s) : (p v - h) / e v < -δ := by
    obtain ⟨hPv, hpv⟩ := hP v hv
    have hfar := hsf hv (u v) (P v) hPv
    rw [hpv, hh, ← WithBot.coe_add, WithBot.coe_lt_coe] at hfar
    rw [div_lt_iff₀ (he v hv)]
    linarith [hδ v hv]
  have := Finset.sum_lt_sum_of_nonempty hs hlt
  rw [Finset.sum_const, nsmul_eq_mul] at this
  linarith

/-- **Places without a close sample**: let `δ > 0`, and let the exponents `e v` be positive and
`δ e v ≤ ε v` at every finite place `v` without an `ε v`-close sample. If `H` satisfies the product
formula at `T` with these exponents, that is for every finite set `s` of finite places some samples
`P_v` of `H` at the places `v ∈ s` satisfy `∑_(v ∈ s) (P_v(ι T) - H(ι T)) / e v + arch T ≥ 0`, then
only finitely many places have no `ε v`-close sample. -/
theorem finite_farPlaces (hh : H S (T.map ι) = h) (hδ0 : 0 < δ)
    (he : ∀ v ∈ farPlaces ι H W e ε (T.map ι), 0 < e v)
    (hδ : ∀ v ∈ farPlaces ι H W e ε (T.map ι), δ * e v ≤ ε v)
    (hpf : ∀ s : Finset (HeightOneSpectrum (𝓞 K)),
      ∃ (u : HeightOneSpectrum (𝓞 K) → AbsoluteValue A ℝ)
        (P : HeightOneSpectrum (𝓞 K) → (S : Finset X) → CoordTensor A S → WithBot ℝ)
        (p : HeightOneSpectrum (𝓞 K) → ℝ),
        (∀ v ∈ s, IsSample ι H W v (e v) (u v) (P v) ∧ P v S (T.map ι) = p v) ∧
          0 ≤ ∑ v ∈ s, (p v - h) / e v + arch T.coeff) :
    (farPlaces ι H W e ε (T.map ι)).Finite := by
  -- every finite set `s` of such places has `|s| δ ≤ arch T`
  refine Set.finite_of_forall_finset_card_mul_le (ENNReal.ofReal_pos.2 hδ0).ne'
    (ENNReal.ofReal_ne_top (r := arch T.coeff)) fun s hsf => ?_
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  obtain ⟨u, P, p, hP, hsum⟩ := hpf s
  have := card_mul_lt_arch_of_subset_farPlaces hh hs (fun v hv => he v (hsf hv))
    (fun v hv => hδ v (hsf hv)) hsf u P p hP hsum
  exact (ENNReal.natCast_mul_ofReal_le_ofReal_iff
    ((mul_nonneg s.card.cast_nonneg hδ0.le).trans this.le)).2 this.le

/-- **Places without a close sample**, counted: under the hypotheses of
`TauCeti.finite_farPlaces`, fewer than `arch T / δ` finite places, or none, have no `ε v`-close
sample. For samples at one exponent `t > 0` in the normalisation `|·|_v ^ t` of the absolute value
extending the `p`-adic one, `e v = t / n_v ≤ [K : ℚ] t`, since the local degree
`n_v = [K_v : ℚ_p] / [K : ℚ]` is at least `1 / [K : ℚ]`; then `ε v = ε` and `δ = ε / ([K : ℚ] t)`
give fewer than `[K : ℚ] t arch T / ε` places without an `ε`-close sample. -/
theorem ncard_farPlaces_mul_lt_arch (hh : H S (T.map ι) = h) (hδ0 : 0 < δ)
    (he : ∀ v ∈ farPlaces ι H W e ε (T.map ι), 0 < e v)
    (hδ : ∀ v ∈ farPlaces ι H W e ε (T.map ι), δ * e v ≤ ε v)
    (hpf : ∀ s : Finset (HeightOneSpectrum (𝓞 K)),
      ∃ (u : HeightOneSpectrum (𝓞 K) → AbsoluteValue A ℝ)
        (P : HeightOneSpectrum (𝓞 K) → (S : Finset X) → CoordTensor A S → WithBot ℝ)
        (p : HeightOneSpectrum (𝓞 K) → ℝ),
        (∀ v ∈ s, IsSample ι H W v (e v) (u v) (P v) ∧ P v S (T.map ι) = p v) ∧
          0 ≤ ∑ v ∈ s, (p v - h) / e v + arch T.coeff)
    (hne : (farPlaces ι H W e ε (T.map ι)).Nonempty) :
    (farPlaces ι H W e ε (T.map ι)).ncard * δ < arch T.coeff := by
  have hfin := finite_farPlaces hh hδ0 he hδ hpf
  obtain ⟨u, P, p, hP, hsum⟩ := hpf hfin.toFinset
  rw [Set.ncard_eq_toFinset_card _ hfin]
  exact card_mul_lt_arch_of_subset_farPlaces hh (hfin.toFinset_nonempty.2 hne)
    (fun v hv => he v (hfin.mem_toFinset.1 hv)) (fun v hv => hδ v (hfin.mem_toFinset.1 hv))
    hfin.coe_toFinset.subset u P p hP hsum

/-- At a place with a close sample, some sample is close from below: for a nonnegative exponent
`e v` and a tensor `T` whose coordinates are integral at `v`, such as one whose coordinates are
algebraic integers, a place `v` outside the places without an `ε v`-close sample carries a sample
`P` with `H(ι T) - ε v ≤ P(ι T) ≤ H(ι T)`. -/
theorem exists_isSample_le_of_notMem_farPlaces {v : HeightOneSpectrum (𝓞 K)}
    (hT : ∀ x, normAbs (Sum.inl v) (T.coeff x) ≤ 1) (he : 0 ≤ e v)
    (hv : v ∉ farPlaces ι H W e ε (T.map ι)) :
    ∃ u P, IsSample ι H W v (e v) u P ∧ H S (T.map ι) ≤ P S (T.map ι) + ε v ∧
      P S (T.map ι) ≤ H S (T.map ι) := by
  simp only [mem_farPlaces, not_forall, not_lt] at hv
  obtain ⟨u, P, hP, hle⟩ := hv
  exact ⟨u, P, hP, hle, hP.apply_map_le he hT⟩

end FarPlaces

end TauCeti
