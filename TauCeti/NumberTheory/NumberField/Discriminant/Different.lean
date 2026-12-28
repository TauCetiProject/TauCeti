/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.RingTheory.FractionalIdeal.Norm

import Mathlib.RingTheory.DedekindDomain.Factorization

/-!
# The inverse different of a number field

The inverse different `𝔇_K⁻¹` of a number field `K`, the trace dual of `𝓞 K`, has absolute norm
`|D_K|⁻¹`, since the different `𝔇_K` has norm `|D_K|` (Mathlib's
`NumberField.absNorm_differentIdeal`).

As a fractional ideal it is written `FractionalIdeal.dual ℤ ℚ 1`. For use as a coefficient module it
is also given a name as an `𝓞 K`-submodule of `K`.

## Main declarations

* `TauCeti.NumberField.inverseDifferent`: the inverse different as an `𝓞 K`-submodule of `K`, with
  `TauCeti.NumberField.mem_inverseDifferent_iff`: it is the trace dual of `𝓞 K`.
* `NumberField.absNorm_dual_one`: `N(𝔇_K⁻¹) = |D_K|⁻¹`.
* `NumberField.absNorm_dual`: the trace dual `I^∨ = 𝔇_K⁻¹ I⁻¹` of a fractional ideal `I` has
  absolute norm `(|D_K| N(I))⁻¹`.
* `NumberField.exists_add_mul_mem_dual_one_eq_one`: for every nonzero `s : 𝓞 K`, there exist
  `c : 𝓞 K`, `μ ∈ differentIdeal ℤ (𝓞 K)`, and `a ∈ 𝔇_K⁻¹` with `s * c + μ * a = 1`.

## Provenance

`NumberField.absNorm_dual_one` is factored out of the proof of
`TauCeti.exists_isAddFundamentalDomain_selfAdjointAdele`, which is ported from
`New.exists_isAddFundamentalDomain_realAdele` in
`src/Lib/SiegelWeil/OneVector/SiegelClassSum.lean` of
https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0, descended
from https://github.com/lsernau/grh-lean).
-/

public section

open scoped NumberField nonZeroDivisors

namespace NumberField

variable (K : Type*) [Field K] [NumberField K]

/-- The inverse different of a number field `K`, the trace dual of `𝓞 K`, has absolute norm
`|D_K|⁻¹`. -/
theorem absNorm_dual_one :
    FractionalIdeal.absNorm (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K)) =
      (|discr K| : ℚ)⁻¹ := by
  rw [← inv_inv (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K)),
    ← coeIdeal_differentIdeal (A := ℤ) (K := ℚ) (L := K) (B := 𝓞 K), map_inv₀,
    FractionalIdeal.coeIdeal_absNorm, absNorm_differentIdeal K (𝓞 K)]
  simp

/-- The trace dual `I^∨ = 𝔇_K⁻¹ I⁻¹` of a fractional ideal `I` of a number field `K` has absolute
norm `(|D_K| N(I))⁻¹`. Both sides are `0` for `I = 0`. -/
@[simp]
theorem absNorm_dual (I : FractionalIdeal (𝓞 K)⁰ K) :
    FractionalIdeal.absNorm (FractionalIdeal.dual ℤ ℚ I) =
      (|discr K| * FractionalIdeal.absNorm I : ℚ)⁻¹ := by
  rw [FractionalIdeal.dual_eq_mul_inv, map_mul, absNorm_dual_one, map_inv₀, mul_inv, Int.cast_abs]

/-- **Bézout identity for the different and inverse different.** For a nonzero algebraic integer
`s : 𝓞 K` of a number field `K`, there exist `c : 𝓞 K`, `μ ∈ differentIdeal ℤ (𝓞 K)`, and
`a ∈ dual ℤ ℚ 1` such that `s * c + μ * a = 1` in `K`. -/
theorem exists_add_mul_mem_dual_one_eq_one {K : Type*} [Field K] [NumberField K] {s : 𝓞 K}
    (hs : s ≠ 0) :
    ∃ (c μ : 𝓞 K) (a : K), μ ∈ differentIdeal ℤ (𝓞 K) ∧
      a ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) ∧
      algebraMap (𝓞 K) K (s * c) + algebraMap (𝓞 K) K μ * a = 1 := by
  let codiff : FractionalIdeal (𝓞 K)⁰ K := FractionalIdeal.dual ℤ ℚ 1
  have hsK : (Ideal.span {s} : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := by
    rw [FractionalIdeal.coeIdeal_ne_zero, ne_eq, Ideal.span_singleton_eq_bot]
    exact hs
  obtain ⟨μ₀, h_sum⟩ : ∃ μ₀ : K,
      (Ideal.span {s} : FractionalIdeal (𝓞 K)⁰ K) +
        FractionalIdeal.spanSingleton (𝓞 K)⁰ μ₀ * codiff = 1 :=
    IsDedekindDomain.exists_add_spanSingleton_mul_eq FractionalIdeal.coeIdeal_le_one hsK
      (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)
  have h1_mem : (1 : K) ∈ (Ideal.span {s} : FractionalIdeal (𝓞 K)⁰ K) +
      FractionalIdeal.spanSingleton (𝓞 K)⁰ μ₀ * codiff := by
    rw [h_sum]
    exact FractionalIdeal.one_mem_one _
  rw [FractionalIdeal.mem_add] at h1_mem
  obtain ⟨x₁, hx₁, x₂, hx₂, hx_add⟩ := h1_mem
  obtain ⟨y₁, hy₁, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hx₁
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hy₁
  obtain ⟨a, ha, rfl⟩ := FractionalIdeal.mem_singleton_mul.mp hx₂
  have hμ₀_inv : μ₀ ∈ (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [coeIdeal_differentIdeal ℤ ℚ K (𝓞 K),
      FractionalIdeal.mem_inv_iff (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)]
    exact fun z hz ↦ (h_sum ▸ le_add_self)
      (FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _) hz)
  obtain ⟨μ, hμ, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hμ₀_inv
  exact ⟨c, μ, a, hμ, ha, hx_add⟩

end NumberField

namespace TauCeti.NumberField

variable (K : Type*) [Field K] [NumberField K]

/-- The inverse different `𝔇_K⁻¹ = dual ℤ ℚ 1` of a number field `K`, as an `𝓞 K`-submodule
of `K`. -/
noncomputable abbrev inverseDifferent : Submodule (𝓞 K) K :=
  (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) : FractionalIdeal (𝓞 K)⁰ K)

variable {K} in
/-- The inverse different of a number field `K` is the trace dual of `𝓞 K`. -/
theorem mem_inverseDifferent_iff {x : K} :
    x ∈ inverseDifferent K ↔ x ∈ Submodule.traceDual ℤ ℚ (1 : Submodule (𝓞 K) K) := by
  rw [inverseDifferent, FractionalIdeal.coeToSubmodule_dual_one]

end TauCeti.NumberField
