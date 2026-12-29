/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Laplace.Localization
public import TauCeti.RepresentationTheory.DiscreteSeries.FlenstedJensen.ZeroWeight

/-!
# Localization of the discrete-series Laplace integrand

For a Laplace datum of positive scale, if the sum of the squared Frobenius norms of the two
noncompact parts is at most `r²` with `0 ≤ r ≤ 1 / 6`, the value of the integrand is attained
where both components are within Frobenius distance `4r` of the identity.

## Main definitions

* `TauCeti.DiscreteSeries.laplaceIntegrand`: the phase-corrected product of two coefficients.

## Main results

* `IsLaplaceDatum.exists_laplaceIntegrand_eq_and_frobenius_norm_subOnePair_le`, in the
  namespace `TauCeti.DiscreteSeries`: the localization of the integrand.

Adapted from `src/New/Appendix/DiscreteSeries/{SteepParameters,Localization}.lean` of
<https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh>
(Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Matrix
open scoped ComplexConjugate Matrix.Norms.Frobenius

namespace TauCeti.DiscreteSeries

local notation "U[" ε "]" => unitaryGroupOf (diagonal fun i ↦ ((ε i : ℤ) : ℂ))

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- The product of two Flensted–Jensen coefficients, conjugating the second and multiplying by
the exponential of the negative phase. -/
noncomputable def laplaceIntegrand (ε : n → ℤˣ) (l : n → ℤ) (η : m → ℤˣ) (k : m → ℤ)
    (g : Matrix n n ℂ) (g' : Matrix m m ℂ) (phase : ℂ) : ℂ :=
  flenstedJensen ε l g * conj (flenstedJensen η k g') * Complex.exp (-phase)

theorem laplaceIntegrand_def (ε : n → ℤˣ) (l : n → ℤ) (η : m → ℤˣ) (k : m → ℤ)
    (g : Matrix n n ℂ) (g' : Matrix m m ℂ) (phase : ℂ) :
    laplaceIntegrand ε l η k g g' phase =
      flenstedJensen ε l g * conj (flenstedJensen η k g') * Complex.exp (-phase) := (rfl)

variable {S : Type*} {ε : n → ℤˣ} {η : m → ℤˣ}

/-- For a Laplace datum of positive scale and `0 ≤ r ≤ 1 / 6`, a total squared noncompact norm
at most `r²` lets both components come within `4r` of identity at the same integrand value. -/
theorem IsLaplaceDatum.exists_laplaceIntegrand_eq_and_frobenius_norm_subOnePair_le {X : Type*}
    [Fintype X] [DecidableEq X] [Group S] {l : n → ℤ} {k : m → ℤ}
    {j : S →* U[ε] × U[η]} {τ : X ↪ m} {B : ℝ} {M : ℕ} {e : X ⊕ Fin M ≃ n}
    {φ : S →* Multiplicative ℂ}
    (h : IsLaplaceDatum ε l η k j τ B e φ) (hB : 0 < B) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 6⁻¹)
    {s : S} (hs : ‖noncompactPart ε (j s).fst.val.val‖ ^ 2 +
      ‖noncompactPart η (j s).snd.val.val‖ ^ 2 ≤ r ^ 2) :
    ∃ t : S, laplaceIntegrand ε l η k (j t).fst.val.val (j t).snd.val.val (φ t).toAdd =
      laplaceIntegrand ε l η k (j s).fst.val.val (j s).snd.val.val (φ s).toAdd ∧
      ‖(subOnePair j t).1‖ ≤ 4 * r ∧ ‖(subOnePair j t).2‖ ≤ 4 * r := by
  obtain ⟨u, -, s₀, hblock, hφ, hnear⟩ := h.exists_frobenius_norm_subOnePair_mul_le hB hr hr' hs
  have hleft := congrArg Prod.fst hblock
  have hright := congrArg Prod.snd hblock
  dsimp only at hleft hright
  simp only [subOnePair_fst, subOnePair_snd, conjTranspose_submatrix, conjTranspose_one,
    Matrix.mul_assoc] at hleft hright
  have h₁ := flenstedJensen_mul_eq_of_constant_sign_zero_weight_block
    h.sign_inl h.weight_inl hleft (j s).fst.val.val
  have h₂ := flenstedJensen_mul_eq_of_constant_sign_zero_weight_block
    (fun x ↦ (h.sign_weight_right x).1) (fun x ↦ (h.sign_weight_right x).2)
    hright (j s).snd.val.val
  have hphase : φ (s₀ * s) = φ s := by rw [map_mul, toAdd_eq_zero.1 hφ, one_mul]
  refine ⟨s₀ * s, ?_, hnear⟩
  simp only [laplaceIntegrand_def, hphase, map_mul, Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul,
    Units.val_mul, h₁, h₂]

end TauCeti.DiscreteSeries
