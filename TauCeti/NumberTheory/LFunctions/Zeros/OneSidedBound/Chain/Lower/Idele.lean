/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Auxiliary.Idele
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Host
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Data

/-!
# The ideles of the lower theta chain

Let `D` be admissible data with host `E`, `(j, α, υ)` Weil data of `E` and `ϖ_M` the auxiliary
idele, and let `m = 2 ^ D.e` be the length of the chain. The finite frames of the lower spaces of
the theta chain are glued bases built from three finite ideles:

* the *chain idele* `a = α / conj ϖ_M`;
* the *level idele* `π_N`, the principal idele of the stored norm witness `π_N` of the level
  prime, so that `π_N * conj π_N = N`;
* the *scale* `u_j = (a / ā) ^ ⌈(m - j) / 2⌉` of the `j`-th lower space, a finite idele of norm
  one, trivial from the terminal stage `j = m` on.

## Main definitions and results

* `TauCeti.OneSidedBound.AdmissibleData.chainIdele`: the idele `a = α / conj ϖ_M`.
* `TauCeti.OneSidedBound.AdmissibleData.levelIdele`: the idele `π_N`.
* `TauCeti.OneSidedBound.AdmissibleData.levelIdele_mul_star`: `π_N * conj π_N = N`.
* `TauCeti.OneSidedBound.AdmissibleData.chainScale`: the scale `u_j`.
* `TauCeti.OneSidedBound.AdmissibleData.chainScale_of_le`: `u_j = 1` for `m ≤ j`.

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/New/UpperBound/Objects/Rows.lean`, declarations `New.Data.ideleA`, `New.Data.piNIdele`
and `New.Data.latticeScale`.
-/

public noncomputable section

open IsDedekindDomain NumberField NumberField.IsCMField
open scoped NNReal NumberField NumberField.AdeleRing

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {C : ℝ≥0} {x : ℕ} (D : AdmissibleData P C x)

local notation "E" => P.hostField (22 * D.e)

local notation "m" => (2 ^ D.e : ℕ)

/-- The level idele `π_N`: the principal finite idele of the norm witness `π_N` of the level
prime. -/
def levelIdele : 𝔸ᶠ[E]ˣ :=
  FiniteAdeleRing.unitEmbedding (𝓞 E) E
    (Units.mk0 (D.πN : E) (RingOfIntegers.coe_ne_zero_iff.mpr D.πN_ne_zero))

@[simp]
theorem coe_levelIdele : (D.levelIdele : 𝔸ᶠ[E]) = algebraMap E 𝔸ᶠ[E] (D.πN : E) :=
  (rfl)

/-- The chain idele `a = α / conj ϖ_M` of Weil data `W`, with `ϖ_M` the auxiliary idele. -/
def chainIdele (W : WeilData (P.hostCMType (22 * D.e))) : 𝔸ᶠ[E]ˣ :=
  W.α / star D.auxiliaryIdele

theorem chainIdele_def (W : WeilData (P.hostCMType (22 * D.e))) :
    D.chainIdele W = W.α / star D.auxiliaryIdele :=
  (rfl)

/-- **`π_N * conj π_N = N`** in the finite adeles. -/
theorem levelIdele_mul_star :
    (D.levelIdele : 𝔸ᶠ[E]) * star (D.levelIdele : 𝔸ᶠ[E]) = D.N := by
  have h : (D.πN : E) * star (D.πN : E) = D.N := by
    rw [star_eq_complexConj, ← coe_ringOfIntegersComplexConj, ← map_mul, D.πN_mul_conj,
      map_natCast]
  rw [coe_levelIdele, ← algebraMap_star_comm, ← map_mul, h, map_natCast]

/-- The scale `u_j = (a / ā) ^ ⌈(m - j) / 2⌉` of the `j`-th lower space, `a` the chain idele. -/
def chainScale (W : WeilData (P.hostCMType (22 * D.e))) (j : ℕ) : unitary 𝔸ᶠ[E] :=
  ⟨D.chainIdele W * ((star (D.chainIdele W))⁻¹ : 𝔸ᶠ[E]ˣ), by
    rw [Units.mul_inv_mem_unitary, star_star]
    exact mul_comm _ _⟩ ^ ((m - j + 1) / 2)

theorem coe_chainScale (W : WeilData (P.hostCMType (22 * D.e))) (j : ℕ) :
    (D.chainScale W j : 𝔸ᶠ[E]) =
      (D.chainIdele W * ((star (D.chainIdele W))⁻¹ : 𝔸ᶠ[E]ˣ)) ^ ((m - j + 1) / 2) :=
  (rfl)

/-- The scale is trivial from the terminal stage on. -/
theorem chainScale_of_le (W : WeilData (P.hostCMType (22 * D.e))) {j : ℕ} (hj : m ≤ j) :
    D.chainScale W j = 1 := by
  refine Subtype.ext ?_
  -- `(0 + 1) / 2 = 0` by evaluation of natural number division.
  rw [coe_chainScale, Nat.sub_eq_zero_of_le hj, show (0 + 1) / 2 = 0 from rfl, pow_zero,
    OneMemClass.coe_one]

end TauCeti.OneSidedBound.AdmissibleData
