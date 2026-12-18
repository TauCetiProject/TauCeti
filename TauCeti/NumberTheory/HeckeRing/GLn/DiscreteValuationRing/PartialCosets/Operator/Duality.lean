/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.PartialCosets.Operator.Basic

import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.PartialCosets.Duality
import TauCeti.NumberTheory.HeckeRing.GLn.InverseTranspose

/-!
# Inverse-transpose duality for partial minuscule Hecke operators of `GL_n`

For a discrete valuation ring `R` with uniformizer `ϖ` mapping to `π ∈ Kˣ` and
`K₀ = integralGL R K (Fin n)`, the partial minuscule Hecke operator
`HeckeRing.GLn.partialMinusculeOperator R ρ π r j` sums over the minuscule cosets `g K₀` whose
lattice `g Rⁿ` contains the first `r` standard basis vectors; varying `r` gives the partial sums
used in the staged Satake formula.

Combining the set-level duality
`HeckeRing.GLn.diagGL_mul_inverseTranspose_mem_partialMinusculeCosets_iff`
with the general indicator duality `Representation.heckeOperator_comp_inverseTranspose_indicator`,
this file proves that for `r + i + j = n`, `θ(g) = (g⁻¹)ᵀ`, and any `K₀`-invariant vector `v`,
`T_{r, j}(ρ ∘ θ) v = ρ(diag(1, …, 1, π⁻¹, …, π⁻¹)) (T_{r, i}(ρ) v)`,
where `diag(1, …, 1, π⁻¹, …, π⁻¹)` has `r` entries equal to `1` followed by `n - r` entries equal
to `π⁻¹`.

## Main results

* `HeckeRing.GLn.partialMinusculeOperator_comp_inverseTranspose`: when `R` is a discrete valuation
  ring and `π` is the image of its uniformizer `ϖ`, for `r + i + j = n` and any `K₀`-invariant
  vector `v`, `T_{r, j}(ρ ∘ θ) v = ρ(diag(1, …, 1, π⁻¹, …, π⁻¹)) (T_{r, i}(ρ) v)`, where the
  diagonal has `r` entries equal to `1` followed by `n - r` entries equal to `π⁻¹`.

## References

* G. Shimura, *Introduction to the arithmetic theory of automorphic functions*, Princeton
  University Press (1971), Chapter 3.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/LocalGL/Iwahori/HeckeDegrees.lean` (`New.partialHecke_dual`), generalized from
`ℂ`-representations of `GL_N(LocField w)` to representations over any commutative semiring `A` and
any discrete valuation ring `R` mapping to a field `K`, without finiteness hypotheses on the
residue field.
-/

public section

open Matrix TauCeti

namespace HeckeRing.GLn

variable {R K A W : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [CommSemiring A] [AddCommMonoid W] [Module A W]
  {ϖ : R} {π : Kˣ} {n : ℕ}

/-- **Inverse-transpose duality of partial minuscule Hecke operators.** Let `R` be a discrete
valuation ring and let `π ∈ Kˣ` be the image of its uniformizer `ϖ`, with `r + i + j = n`. On any
`GL_n(R)`-invariant vector `v` of a representation `ρ` of `GL_n(K)`, the operator `T_{r, j}` for
`g ↦ ρ((g⁻¹)ᵀ)` equals `ρ(diag(1, …, 1, π⁻¹, …, π⁻¹))` applied to `T_{r, i} v`, where the diagonal
has `r` entries equal to `1` followed by `n - r` entries equal to `π⁻¹`. -/
theorem partialMinusculeOperator_comp_inverseTranspose (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) (ρ : Representation A (GL (Fin n) K) W) {r i j : ℕ}
    (hrij : r + i + j = n) {v : W}
    (hv : v ∈ Representation.weightSpace (ρ.comp (integralGL R K (Fin n)).subtype) 1) :
    partialMinusculeOperator R (ρ.comp GeneralLinearGroup.inverseTranspose.toMonoidHom) π r j v =
      ρ (GeneralLinearGroup.diagonal fun a : Fin n ↦ if (a : ℕ) < r then 1 else π⁻¹)
        (partialMinusculeOperator R ρ π r i v) := by
  let c : GL (Fin n) K :=
    GeneralLinearGroup.diagonal fun a : Fin n ↦ if (a : ℕ) < r then 1 else π⁻¹
  have hc_inv : c⁻¹ =
      GeneralLinearGroup.diagonal fun a : Fin n ↦ if (a : ℕ) < r then 1 else π := by
    dsimp only [c]
    rw [← map_inv]
    congr 1
    ext a
    by_cases ha : (a : ℕ) < r <;> simp [ha]
  rw [partialMinusculeOperator_def, partialMinusculeOperator_def]
  exact ρ.heckeOperator_comp_inverseTranspose_indicator
    (fun _ _ hk ↦ mul_mem_partialMinusculeCosets_iff_right hk) c
    (fun g ↦ by
      rw [hc_inv]
      exact diagGL_mul_inverseTranspose_mem_partialMinusculeCosets_iff hϖ hπ hrij g) hv

end HeckeRing.GLn
