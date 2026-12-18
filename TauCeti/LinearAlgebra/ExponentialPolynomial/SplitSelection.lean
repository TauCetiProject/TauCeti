/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExponentialPolynomial.JointWeights

/-!
# Selecting a noncontracting split factor

Suppose a nonconstant polynomial matrix path starts at the identity.
At each time write the matrix as a factor with compact powers times a
positive split factor. If these split factors commute with each other
and with the entire path, then every sufficiently late split factor is
nontrivial and all its eigenvalues are at least one.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §10, for the
  shearing argument. Here the proof uses traces and determinants.
-/

public section

open Matrix Module Set Filter

namespace TauCeti

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
  (T₀ : ℝ) (R a s : ℝ → GeneralLinearGroup κ ℝ)
  (hp : ∀ i j, ExponentialPolynomial.IsPolynomialOnTail T₀ (fun t ↦ (R t).val i j))
  (h0 : R T₀ = 1) (hne : ∃ t ≥ T₀, R t ≠ 1)
  (hprod : ∀ t ≥ T₀, R t = a t * s t)
  (hc : ∀ t ≥ T₀, ∃ K : Set (GeneralLinearGroup κ ℝ), IsCompact K ∧
    ∀ n : ℕ, a t ^ n ∈ K)
  (hd : ∀ t ≥ T₀, ∃ (b : Basis κ ℝ (κ → ℝ)) (d : κ → ℝ), (∀ i, 0 < d i) ∧
    ∀ i, (s t).val *ᵥ b i = d i • b i)
  (hs : ∀ t ≥ T₀, ∀ u ≥ T₀, Commute (s t) (s u))
  (hr : ∀ t ≥ T₀, ∀ u ≥ T₀, Commute (s t) (R u))

include hp h0 hne hprod hc hd hs hr

/-- For all sufficiently large `t`, the split factor `s t` differs from the identity
and every real eigenvalue of `s t` is at least one. -/
theorem eventually_noncontracting_split :
    ∀ᶠ t in atTop, s t ≠ 1 ∧
      ∀ (r : ℝ) (v : κ → ℝ), v ≠ 0 → (s t).val *ᵥ v = r • v → 1 ≤ r := by
  have he := ExponentialPolynomial.eventually_eigenvalue_ge_one hp h0 hprod hc hd hs hr
  have hn := ExponentialPolynomial.eventually_not_exists_isCompact_forall_pow_mem hp h0 hne
  filter_upwards [eventually_ge_atTop T₀, he, hn] with t ht h h'
  refine ⟨fun hst ↦ h' ?_, h⟩
  obtain ⟨K, hk, hK⟩ := hc t ht
  refine ⟨K, hk, fun n ↦ ?_⟩
  rw [hprod t ht, hst, mul_one]
  exact hK n

/-- Choose a time with a nontrivial positive split factor and no
eigenvalue below one. -/
theorem exists_noncontracting_split :
    ∃ t ≥ T₀, s t ≠ 1 ∧
      ∀ (r : ℝ) (v : κ → ℝ), v ≠ 0 → (s t).val *ᵥ v = r • v → 1 ≤ r :=
  ((eventually_ge_atTop T₀).and
    (eventually_noncontracting_split T₀ R a s hp h0 hne hprod hc hd hs hr)).exists

end TauCeti
