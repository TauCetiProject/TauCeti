/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.NumberTheory.Ostrowski
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.Analysis.AbsoluteValue.Discrete
public import TauCeti.Analysis.AbsoluteValue.ResidueField
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Absolute values lying over the `p`-adic absolute value on `ℚ`

An absolute value `w` on a division algebra over `ℚ` satisfies
`w.LiesOver (Rat.AbsoluteValue.padic p)` exactly when it agrees with `padicNorm p` on `ℚ`.

Let `F` be a normed division ring (such as a normed field) which is a normed algebra over `ℚ_[p]`,
not necessarily complete, such as `ℂ_[p]` or an algebraic closure of `ℚ_[p]`. For a ring
homomorphism `σ : E →+* F` from a field over `ℚ`, the absolute value `x ↦ ‖σ x‖` of `E`
(Mathlib's `NumberField.place σ`) restricts on `ℚ` to the `p`-adic absolute value
`Rat.AbsoluteValue.padic p`, in the sense of Mathlib's `AbsoluteValue.LiesOver`: a rational number
has the same norm in `F` as in `ℚ_[p]`. This is the normalisation of the places of a number field
read through `p`-adic embeddings, and the input of their classification by the primes above `p`.

## Main results

* `AbsoluteValue.liesOver_padic_iff` characterizes lying over `p` by restriction to `ℚ`.
* `RingHom.place_liesOver_padic`: `x ↦ ‖σ x‖` lies over the `p`-adic absolute value of `ℚ`.
* `Rat.AbsoluteValue.isNonarchimedean_padic`, `Rat.AbsoluteValue.isDiscrete_padic` and
  `Rat.AbsoluteValue.hasFiniteResidueField_padic`: the `p`-adic absolute value of `ℚ` is
  nonarchimedean, discrete and has finite residue field.
-/

public section

/-- An absolute value lies over the p-adic absolute value exactly when its restriction
to rational numbers agrees with the p-adic norm. -/
theorem AbsoluteValue.liesOver_padic_iff {K : Type*} [DivisionRing K] [Algebra ℚ K]
    (w : AbsoluteValue K ℝ) (p : ℕ) [Fact p.Prime] :
    w.LiesOver (Rat.AbsoluteValue.padic p) ↔ ∀ x : ℚ, w x = padicNorm p x := by
  simp [AbsoluteValue.liesOver_iff, AbsoluteValue.ext_iff]

open NumberField

namespace RingHom

variable {E : Type*} [Field E] [Algebra ℚ E] {F : Type*} [NormedDivisionRing F] (σ : E →+* F)
  (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F]

/-- On `ℚ`, the absolute value `x ↦ ‖σ x‖` is the `p`-adic absolute value. The field `E` is any
field over `ℚ`, not necessarily a number field: for instance an algebraic closure of `ℚ`. -/
instance place_liesOver_padic : (place σ).LiesOver (Rat.AbsoluteValue.padic p) :=
  ⟨AbsoluteValue.ext fun q ↦ by
    -- `F` is a normed algebra over `ℚ_[p]`, so a rational number has the same norm in both
    have hq : ‖(q : F)‖ = ‖(q : ℚ_[p])‖ := by
      rw [← map_ratCast (algebraMap ℚ_[p] F), norm_algebraMap']
    simp [place_apply, hq]⟩

end RingHom

namespace Rat.AbsoluteValue

variable (p : ℕ) [Fact p.Prime]

/-- The `p`-adic absolute value of `ℚ` is nonarchimedean. -/
theorem isNonarchimedean_padic : IsNonarchimedean (padic p) :=
  AbsoluteValue.isNonarchimedean_iff_forall_natCast_le_one.2 fun n ↦ by
    exact_mod_cast padic_le_one p n

/-- The `p`-adic absolute value of `ℚ` is discrete: its values below `1` are at most `1 / p`. -/
theorem isDiscrete_padic : (padic p).IsDiscrete := by
  refine AbsoluteValue.isDiscrete_iff.2 ⟨(p : ℝ)⁻¹,
    inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt), fun x hx ↦ ?_⟩
  rw [padic_eq_padicNorm, ← Padic.eq_padicNorm] at hx ⊢
  -- A `p`-adic norm below `p ^ 0` is at most `p ^ (0 - 1)`.
  simpa using (Padic.norm_lt_pow_iff_norm_le_pow_sub_one (x : ℚ_[p]) 0).1 (by simpa using hx)

/-- The `p`-adic absolute value of `ℚ` has finite residue field: every rational number of
`p`-adic absolute value at most `1` is congruent to one of `0, 1, …, p - 1` modulo elements of
absolute value less than `1`. -/
theorem hasFiniteResidueField_padic : (padic p).HasFiniteResidueField := by
  refine AbsoluteValue.hasFiniteResidueField_iff.2
    ⟨(Finset.range p).image (Nat.cast : ℕ → ℚ), fun x hx ↦ ?_⟩
  have hx' : ‖(x : ℚ_[p])‖ ≤ 1 := by
    rw [Padic.eq_padicNorm]
    rw [padic_eq_padicNorm] at hx
    exact_mod_cast hx
  -- Reduce the `p`-adic integer `x` modulo `p`.
  let z : ℤ_[p] := ⟨x, hx'⟩
  obtain ⟨n, hnp, hn⟩ := PadicInt.exists_mem_range z
  refine ⟨n, Finset.mem_image_of_mem _ (Finset.mem_range.2 hnp), ?_⟩
  have heq : ((z - n : ℤ_[p]) : ℚ_[p]) = ((x - n : ℚ) : ℚ_[p]) := by
    rw [PadicInt.coe_sub, PadicInt.coe_natCast, Rat.cast_sub, Rat.cast_natCast]
  rw [IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits, PadicInt.norm_def, heq,
    Padic.eq_padicNorm] at hn
  rw [padic_eq_padicNorm]
  exact_mod_cast hn

end Rat.AbsoluteValue
