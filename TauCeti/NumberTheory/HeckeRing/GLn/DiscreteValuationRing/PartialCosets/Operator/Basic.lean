/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.PartialCosets.Basic
public import TauCeti.RepresentationTheory.HeckeOperator.Basic

import TauCeti.RepresentationTheory.HeckeOperator.Retraction

/-!
# Partial minuscule Hecke operators for `GL_n`

Let `R` be a commutative ring with an algebra map to a field `K`, let `K₀ = integralGL R K (Fin n)`,
and let `π ∈ Kˣ`. For `r, j : ℕ`, the *partial minuscule Hecke operator*
`HeckeRing.GLn.partialMinusculeOperator R ρ π r j` of a representation `ρ` of `GL_n(K)` over a
commutative semiring `A` is the Hecke operator at level `K₀` of the indicator function of
`HeckeRing.GLn.partialMinusculeCosets R π n r j`. Inside the minuscule double coset `K₀ η_j K₀`,
the cutoff `r` selects the cosets `g K₀` whose lattice `g Rⁿ` contains the first `r` standard basis
vectors (equivalently, whose inverse `g⁻¹` has integral entries in its first `r` columns). Varying
`r` interpolates between the full minuscule Hecke operator (`r = 0`) and the empty sum (`r ≥ n`,
`j > 0`), giving the partial sums used in the staged Satake formula.

This file establishes the boundary cases, vanishing, and two-block parahoric invariance for
`partialMinusculeOperator`:

* At `r = 0`, it coincides with the full minuscule double coset operator `[K₀ η_j K₀]`
  (`HeckeRing.GLn.partialMinusculeOperator_zero_left`).
* At `j = 0`, it fixes every `K₀`-invariant vector
  (`HeckeRing.GLn.partialMinusculeOperator_zero_right_apply`).
* When `R` is a discrete valuation ring and `π` is the image of its uniformizer `ϖ`, it vanishes
  for `0 < n ≤ r` and `0 < j` (`HeckeRing.GLn.partialMinusculeOperator_eq_zero_of_le`), and it maps
  every `K₀`-invariant vector into the invariants of the two-block parahoric subgroup preserving
  the first `r` coordinates modulo `(ϖ)` unconditionally
  (`HeckeRing.GLn.partialMinusculeOperator_apply_mem_weightSpace_parahoric`).

## Main definitions

* `HeckeRing.GLn.partialMinusculeOperator`: the Hecke operator at level `GL_n(R)` of the indicator
  of `HeckeRing.GLn.partialMinusculeCosets R π n r j`.

## Main results

* `HeckeRing.GLn.partialMinusculeOperator_zero_left`: `T_{0, j} = [K₀ η_j K₀]`.
* `HeckeRing.GLn.partialMinusculeOperator_zero_right_apply`: `T_{r, 0} v = v` on `K₀`-invariant
  vectors.
* `HeckeRing.GLn.partialMinusculeOperator_eq_zero_of_le`: when `R` is a discrete valuation ring and
  `π` is the image of its uniformizer `ϖ`, `T_{r, j} = 0` for `0 < n ≤ r` and `0 < j`.
* `HeckeRing.GLn.partialMinusculeOperator_apply_mem_weightSpace_parahoric`: when `R` is a discrete
  valuation ring and `π` is the image of its uniformizer `ϖ`, `T_{r, j} v` is invariant under the
  two-block parahoric subgroup preserving the first `r` coordinates modulo `(ϖ)` for any
  `K₀`-invariant vector `v`.

## References

* G. Shimura, *Introduction to the arithmetic theory of automorphic functions*, Princeton
  University Press (1971), Chapter 3.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/LocalGL/Iwahori/HeckeDegrees.lean` (`New.partialHecke`, `New.partialHecke_zero_eq_heckeGL`,
`New.partialHecke_zero_right`, `New.partialHecke_top_eq_zero`, `New.partialHecke_mem_levelSpace`),
generalized from `ℂ`-representations of `GL_N(LocField w)` to representations over any commutative
semiring `A` and any discrete valuation ring `R` mapping to a field `K`, without finiteness
hypotheses on the residue field.
-/

public section

open Matrix TauCeti

namespace HeckeRing.GLn

section Basic

variable (R : Type*) [CommRing R] {K A W : Type*} [Field K] [Algebra R K]
  [CommSemiring A] [AddCommMonoid W] [Module A W] {n : ℕ}

/-- The partial minuscule Hecke operator `T_{r, j}` of a representation `ρ` of `GL_n(K)` at level
`GL_n(R)`, defined as the Hecke operator of the indicator of `partialMinusculeCosets R π n r j`. -/
noncomputable def partialMinusculeOperator (ρ : Representation A (GL (Fin n) K) W) (π : Kˣ)
    (r j : ℕ) : Module.End A W :=
  ρ.heckeOperator (integralGL R K (Fin n)) ((partialMinusculeCosets R π n r j).indicator 1)

theorem partialMinusculeOperator_def (ρ : Representation A (GL (Fin n) K) W) (π : Kˣ) (r j : ℕ) :
    partialMinusculeOperator R ρ π r j =
      ρ.heckeOperator (integralGL R K (Fin n)) ((partialMinusculeCosets R π n r j).indicator 1) :=
  (rfl)

/-- At `r = 0`, `partialMinusculeOperator` is the full minuscule double coset operator
`[K₀ η_j K₀]`. -/
@[simp]
theorem partialMinusculeOperator_zero_left (ρ : Representation A (GL (Fin n) K) W) (π : Kˣ)
    (j : ℕ) :
    partialMinusculeOperator R ρ π 0 j =
      ρ.doubleCosetOperator (integralGL R K (Fin n)) (minusculeDiag π n j) := by
  rw [partialMinusculeOperator_def, partialMinusculeCosets_zero_left,
    Representation.doubleCosetOperator_def]

/-- At `j = 0`, `partialMinusculeOperator` fixes every `GL_n(R)`-invariant vector. -/
theorem partialMinusculeOperator_zero_right_apply (ρ : Representation A (GL (Fin n) K) W) (π : Kˣ)
    (r : ℕ) {v : W}
    (hv : v ∈ Representation.weightSpace (ρ.comp (integralGL R K (Fin n)).subtype) 1) :
    partialMinusculeOperator R ρ π r 0 v = v := by
  rw [partialMinusculeOperator_def, partialMinusculeCosets_zero_right]
  exact ρ.heckeOperator_indicator_self_apply hv

end Basic

section DiscreteValuationRing

variable {R K A W : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [CommSemiring A] [AddCommMonoid W] [Module A W]
  {ϖ : R} {π : Kˣ} {n : ℕ}

/-- When `R` is a discrete valuation ring and `π` is the image of its uniformizer `ϖ`, for
`0 < n ≤ r` and `0 < j`, `partialMinusculeCosets R π n r j` is empty, so
`partialMinusculeOperator R ρ π r j = 0`. -/
theorem partialMinusculeOperator_eq_zero_of_le (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    (ρ : Representation A (GL (Fin n) K) W) {r j : ℕ} (hn : 0 < n) (hr : n ≤ r) (hj : 0 < j) :
    partialMinusculeOperator R ρ π r j = 0 := by
  rw [partialMinusculeOperator_def, partialMinusculeCosets_eq_empty_of_le hϖ hπ hn hr hj,
    Set.indicator_empty, Representation.heckeOperator_def]
  simp

/-- When `R` is a discrete valuation ring and `π` is the image of its uniformizer `ϖ`, on any
`GL_n(R)`-invariant vector `v`, `partialMinusculeOperator R ρ π r j v` is invariant under the
two-block parahoric subgroup preserving the first `r` coordinates modulo `(ϖ)`. -/
theorem partialMinusculeOperator_apply_mem_weightSpace_parahoric (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) (ρ : Representation A (GL (Fin n) K) W) (r j : ℕ) {v : W}
    (hv : v ∈ Representation.weightSpace (ρ.comp (integralGL R K (Fin n)).subtype) 1) :
    partialMinusculeOperator R ρ π r j v ∈
      Representation.weightSpace
        (ρ.comp ((parahoricSubgroup
          (fun i : Fin n ↦ OrderDual.toDual (if (i : ℕ) < r then 0 else 1 : ℕ))
          (IsLocalRing.maximalIdeal R)).map
            (GeneralLinearGroup.map (algebraMap R K))).subtype) 1 := by
  classical
  rw [Representation.mem_weightSpace]
  rintro ⟨_, ⟨k, hk, rfl⟩⟩
  simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, MonoidHom.one_apply, one_smul]
  rw [partialMinusculeOperator_def,
    ← Representation.heckeOperator_apply_comp_inv_mul
      (fun _ _ hl ↦ partialMinusculeCosets_indicator_mul_right R π r j hl) hv]
  refine congrArg (fun f ↦ ρ.heckeOperator (integralGL R K (Fin n)) f v) (funext fun g ↦ ?_)
  simp [Set.indicator_apply, ← map_inv, mul_mem_partialMinusculeCosets_iff_left hϖ hπ (inv_mem hk)]

end DiscreteValuationRing

end HeckeRing.GLn
