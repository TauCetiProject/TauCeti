/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HyperKloosterman.Basic
public import TauCeti.NumberTheory.AddCharacter.LiftTrace
import Mathlib.FieldTheory.Finite.Basic

/-!
# Normalized Kloosterman traces

Given a finite field `k` of cardinality `q`, a chosen square root `c` of `q` in the coefficient
field, and an extension `F/k` of degree `d`, the normalized rank-`r` Kloosterman trace is
`(-1)^(r-1) c^(-d*(r-1))` times the raw sum with the trace-lifted additive character.
The sign is the cohomological sign, while the power of `c` comes from the half Tate twist.
Choosing `c^d` over the extension preserves the normalization in towers.

## References

* D. Xu and X. Zhu, *Bessel F-isocrystals for reductive groups*, Invent. Math. 227 (2022),
  997–1092, §1.1.1 and §4.4.3.
-/

public section

open Module

namespace TauCeti

variable (k F : Type*) [Field k] [Field F] [Finite F] [Algebra k F]
  {K : Type*} [CommRing K]

/-- The normalized rank-`r` Kloosterman trace over `F/k`, with unit `c` in the coefficient ring
and additive character `ψ` of `k`. When `c` squares to the cardinality of `k`, this is the
weight-zero normalization. The total formula at rank zero uses
the raw empty-tuple sum. -/
noncomputable def normalizedHyperKloosterman (c : Kˣ) (r : ℕ) (ψ : AddChar k K) (a : Fˣ) : K :=
  (-1) ^ (r - 1) * (↑(c⁻¹ : Kˣ) : K) ^ (finrank k F * (r - 1)) *
    hyperKloosterman F r (ψ.liftTrace F) a

/-- The normalized trace in terms of the raw hyper-Kloosterman sum. -/
theorem normalizedHyperKloosterman_def (c : Kˣ) (r : ℕ) (ψ : AddChar k K) (a : Fˣ) :
    normalizedHyperKloosterman k F c r ψ a =
      (-1) ^ (r - 1) * (↑(c⁻¹ : Kˣ) : K) ^ (finrank k F * (r - 1)) *
        hyperKloosterman F r (ψ.liftTrace F) a := (rfl)

/-- The empty-tuple sum is unchanged by normalization. -/
@[simp] theorem normalizedHyperKloosterman_zero [DecidableEq F] (c : Kˣ)
    (ψ : AddChar k K) (a : Fˣ) :
    normalizedHyperKloosterman k F c 0 ψ a = if a = 1 then 1 else 0 := by
  simp [normalizedHyperKloosterman_def]

/-- In rank one there is no normalization factor. -/
@[simp] theorem normalizedHyperKloosterman_one (c : Kˣ) (ψ : AddChar k K) (a : Fˣ) :
    normalizedHyperKloosterman k F c 1 ψ a = ψ (Algebra.trace k F a) := by
  simp [normalizedHyperKloosterman_def]

/-- In rank two the trace is minus the raw sum divided by the degree power of the chosen root. -/
theorem normalizedHyperKloosterman_two (c : Kˣ) (ψ : AddChar k K) (a : Fˣ) :
    normalizedHyperKloosterman k F c 2 ψ a =
      -((↑(c⁻¹ : Kˣ) : K) ^ finrank k F * hyperKloosterman F 2 (ψ.liftTrace F) a) := by
  simp [normalizedHyperKloosterman_def]

/-- Normalized traces commute with coefficient change, carrying the chosen square root and
character to their images. -/
theorem normalizedHyperKloosterman_ringHomComp {L : Type*} [CommRing L] (f : K →+* L)
    (c : Kˣ) (r : ℕ) (ψ : AddChar k K) (a : Fˣ) :
    normalizedHyperKloosterman k F (Units.map f.toMonoidHom c) r
      (f.toMonoidHom.compAddChar ψ) a = f (normalizedHyperKloosterman k F c r ψ a) := by
  have h : (f.toMonoidHom.compAddChar ψ).liftTrace F =
      f.toMonoidHom.compAddChar (ψ.liftTrace F) := by
    ext x
    simp [MonoidHom.coe_compAddChar]
  rw [normalizedHyperKloosterman_def, h, hyperKloosterman_ringHomComp,
    normalizedHyperKloosterman_def]
  simp

/-- Over a tower `F/E/k`, the normalization using the lifted character and the root
`c^[E:k]` gives the same trace as the normalization over `k`. -/
theorem normalizedHyperKloosterman_tower (E : Type*) [Field E]
    [Algebra k E] [Algebra E F] [IsScalarTower k E F] (c : Kˣ) (r : ℕ)
    (ψ : AddChar k K) (a : Fˣ) :
    normalizedHyperKloosterman E F (c ^ finrank k E) r (ψ.liftTrace E) a =
      normalizedHyperKloosterman k F c r ψ a := by
  let : Finite E := Finite.of_injective _ (FaithfulSMul.algebraMap_injective E F)
  simp only [normalizedHyperKloosterman_def, AddChar.liftTrace_liftTrace, ← inv_pow,
    Units.val_pow_eq_pow_val, ← pow_mul, ← Nat.mul_assoc, Module.finrank_mul_finrank k E F]

/-- The degree power of a chosen square root of the base-field cardinality is a square root of
the extension-field cardinality. -/
theorem sq_pow_finrank_eq_card (c : K) (hc : c ^ 2 = Nat.card k) :
    (c ^ finrank k F) ^ 2 = Nat.card F := by
  rw [pow_right_comm, hc, ← Nat.cast_pow, Module.natCard_eq_pow_finrank (K := k) (V := F)]

/-- Summing normalized traces of positive rank over the nonzero arguments gives minus the
half-twist scalar to the appropriate power. This follows from additive orthogonality for a
nontrivial base character, which remains nontrivial after lifting. -/
theorem sum_normalizedHyperKloosterman_succ [IsDomain K] [Fintype F] [DecidableEq F] (c : Kˣ)
    (r : ℕ) {ψ : AddChar k K} (hψ : ψ ≠ 1) :
    ∑ a : Fˣ, normalizedHyperKloosterman k F c (r + 1) ψ a =
      -((↑(c⁻¹ : Kˣ) : K) ^ (finrank k F * r)) := by
  let : Finite k := Finite.of_injective _ (FaithfulSMul.algebraMap_injective k F)
  have hψF : ψ.liftTrace F ≠ 1 := AddChar.liftTrace_eq_one_iff.not.mpr hψ
  simp only [normalizedHyperKloosterman_def, Nat.add_sub_cancel, ← Finset.mul_sum]
  rw [sum_hyperKloosterman_eq_neg_one_pow hψF, pow_succ]
  have hs : ((-1 : K) ^ r) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, neg_one_sq, one_pow]
  calc
    _ = ((-1 : K) ^ r) ^ 2 * (↑(c⁻¹ : Kˣ) : K) ^ (finrank k F * r) * (-1) := by ring
    _ = _ := by simp [hs]

end TauCeti
