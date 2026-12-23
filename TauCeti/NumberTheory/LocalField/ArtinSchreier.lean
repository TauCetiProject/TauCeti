/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Separable
public import Mathlib.NumberTheory.LocalField.Basic

import TauCeti.Analysis.Normed.Field.ArtinSchreier
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.NumberTheory.LocalField.FiniteExtension.IntermediateField

/-!
# The Artin–Schreier image in a local field of characteristic `p`

Let `K` be a nonarchimedean local field of characteristic `p`, let `L` be a finite extension of `K`
and let `℘(c) = c ^ p - c`. When `L / K` is separable, Artin–Schreier theory identifies the
quotient `L ⧸ ℘(L)` with `H¹(G_L, 𝔽_p)`. This file shows that `℘(L)` contains no nonzero `K`-line,
because `K` is imperfect, and deduces that the automorphism group of `L / K` acts faithfully on
`L ⧸ ℘(L)`, whether or not `L / K` is separable.

## Main results

* `TauCeti.IsNonarchimedeanLocalField.eq_zero_of_forall_exists_pow_sub_self_eq_smul`: if `L / K` is
  separable, the elements `c ^ p - c` of `L` contain no nonzero `K`-line.
* `TauCeti.IsNonarchimedeanLocalField.exists_forall_pow_sub_self_ne_of_ne_one`: a nontrivial
  automorphism of `L / K` moves some class modulo the elements `c ^ p - c`.
-/

public section

namespace TauCeti.IsNonarchimedeanLocalField

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {L : Type*} [Field L] [Algebra K L] [Module.Finite K L]
  (p : ℕ) [Fact p.Prime] [CharP K p]

variable (K) in
/-- In a finite separable extension `L` of a local field `K` of characteristic `p`, the elements
`c ^ p - c` contain no nonzero `K`-line. This is
`TauCeti.eq_zero_of_forall_exists_pow_sub_self_eq_smul` for the spectral norm. -/
theorem eq_zero_of_forall_exists_pow_sub_self_eq_smul
    [Algebra.IsSeparable K L] {d : L} (h : ∀ y : K, ∃ c : L, c ^ p - c = y • d) : d = 0 := by
  let _ := normalizedNontriviallyNormedField K
  have := normalizedNormedField_completeSpace K
  have := normalizedNormedField_isUltrametricDist K
  let _ := algebraicExtensionNormedField K L
  have := algebraicExtensionNormedField_completeSpace K L
  let _ : NormedAlgebra K L := spectralNorm.normedAlgebra K L
  exact TauCeti.eq_zero_of_forall_exists_pow_sub_self_eq_smul (not_perfectField_of_charP K p) h

/-- **Automorphisms of local fields of characteristic `p` act faithfully modulo the Artin–Schreier
image.** Let `L` be a finite extension of a local field `K` of characteristic `p`. For every
nontrivial `K`-automorphism `σ` of `L` there is `a : L` such that `σ a - a` is not of the form
`c ^ p - c` with `c : L`. -/
theorem exists_forall_pow_sub_self_ne_of_ne_one {σ : Gal(L/K)} (hσ : σ ≠ 1) :
    ∃ a : L, ∀ c : L, c ^ p - c ≠ σ a - a := by
  contrapose! hσ
  -- `L` is separable over the fixed field `F` of `σ`, which is again a local field.
  let F := IntermediateField.fixedField (Subgroup.zpowers σ)
  let _ := finiteIntermediateFieldValuativeRel K L F
  let _ := finiteIntermediateFieldTopology K L F
  have := finiteIntermediateField_isNonarchimedeanLocalField K L F
  have : CharP F p := charP_of_injective_algebraMap (algebraMap K F).injective p
  refine AlgEquiv.ext fun a ↦ sub_eq_zero.1 <|
    eq_zero_of_forall_exists_pow_sub_self_eq_smul F p fun y ↦ ?_
  obtain ⟨c, hc⟩ := hσ (y • a)
  have hy : σ y = y :=
    (IntermediateField.mem_fixedField_iff _ _).1 y.property σ (Subgroup.mem_zpowers σ)
  exact ⟨c, by simp [hc, IntermediateField.smul_def, hy, mul_sub]⟩

end TauCeti.IsNonarchimedeanLocalField
