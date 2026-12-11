/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
public import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.PartialCosets
public import TauCeti.RepresentationTheory.HeckeOperator

import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.PartialDuality
import TauCeti.NumberTheory.HeckeRing.GLn.FractionRing
import TauCeti.RepresentationTheory.HeckeOperator.Pullback

/-!
# Partial minuscule Hecke operators and inverse-transpose duality for `GL_n`

Let `R` be a commutative ring with an algebra map to a field `K`, let `K₀ = integralGL R K (Fin n)`,
and let `π ∈ Kˣ`. For `r, j : ℕ`, the *partial minuscule Hecke operator*
`HeckeRing.GLn.partialMinusculeOperator R ρ π r j` of a representation `ρ` of `GL_n(K)` over a
commutative semiring `A` is the Hecke operator at level `K₀` of the indicator function of
`HeckeRing.GLn.partialMinusculeCosets R π n r j`.

This file establishes the boundary cases, two-block parahoric invariance, and inverse-transpose
duality for `partialMinusculeOperator`:

* At `r = 0`, it coincides with the full minuscule double coset operator `[K₀ η_j K₀]`
  (`HeckeRing.GLn.partialMinusculeOperator_zero_left`).
* At `j = 0`, it fixes every `K₀`-invariant vector
  (`HeckeRing.GLn.partialMinusculeOperator_zero_right`).
* When `R` is a discrete valuation ring with uniformizer `ϖ` mapping to `π`, it vanishes for
  `0 < n ≤ r` and `0 < j` (`HeckeRing.GLn.partialMinusculeOperator_eq_zero_of_le`), maps
  `K₀`-invariant vectors into invariants of the two-block parahoric subgroup preserving the first
  `r` coordinates modulo `(ϖ)` unconditionally
  (`HeckeRing.GLn.partialMinusculeOperator_apply_mem_weightSpace_parahoric`), and satisfies the
  duality
  `T_{r, j}(ρ ∘ θ) v = ρ(diag(1, …, 1, π⁻¹, …, π⁻¹)) (T_{r, i}(ρ) v)`
  for `r + i + j = n` and `θ(g) = (g⁻¹)ᵀ`
  (`HeckeRing.GLn.partialMinusculeOperator_comp_inverseTranspose`).

## Main definitions

* `HeckeRing.GLn.partialMinusculeOperator`: the Hecke operator at level `GL_n(R)` of the indicator
  of `HeckeRing.GLn.partialMinusculeCosets R π n r j`.

## Main results

* `HeckeRing.GLn.partialMinusculeOperator_zero_left`: `T_{0, j} = [K₀ η_j K₀]`.
* `HeckeRing.GLn.partialMinusculeOperator_zero_right`: `T_{r, 0} v = v` on `K₀`-invariant vectors.
* `HeckeRing.GLn.partialMinusculeOperator_eq_zero_of_le`: `T_{r, j} = 0` for `0 < n ≤ r`, `0 < j`.
* `HeckeRing.GLn.partialMinusculeOperator_apply_mem_weightSpace_parahoric`: two-block parahoric
  invariance of `T_{r, j} v` on `K₀`-invariant vectors.
* `HeckeRing.GLn.partialMinusculeOperator_comp_inverseTranspose`: inverse-transpose duality
  `T_{r, j}(ρ ∘ θ) v = ρ(diag(1, …, 1, π⁻¹, …, π⁻¹)) (T_{r, i}(ρ) v)` for `r + i + j = n`.

## References

* G. Shimura, *Introduction to the arithmetic theory of automorphic functions*, Princeton
  University Press (1971), Chapter 3.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/LocalGL/Iwahori/HeckeDegrees.lean` (`New.partialHecke`, `New.partialHecke_zero_eq_heckeGL`,
`New.partialHecke_zero_right`, `New.partialHecke_top_eq_zero`, `New.partialHecke_mem_levelSpace`,
`New.partialHecke_dual`), generalized from `ℂ`-representations of `GL_N(LocField w)` to
representations over any commutative semiring `A` and any discrete valuation ring `R` mapping to a
field `K`, without finiteness hypotheses on the residue field.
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
theorem partialMinusculeOperator_zero_left (ρ : Representation A (GL (Fin n) K) W) (π : Kˣ)
    (j : ℕ) :
    partialMinusculeOperator R ρ π 0 j =
      ρ.doubleCosetOperator (integralGL R K (Fin n)) (minusculeDiag π n j) := by
  rw [partialMinusculeOperator_def, Representation.doubleCosetOperator_def,
    partialMinusculeCosets_zero_left]

/-- At `j = 0`, `partialMinusculeOperator` fixes every `GL_n(R)`-invariant vector. -/
theorem partialMinusculeOperator_zero_right (ρ : Representation A (GL (Fin n) K) W) (π : Kˣ)
    (r : ℕ) {v : W}
    (hv : v ∈ Representation.weightSpace (ρ.comp (integralGL R K (Fin n)).subtype) 1) :
    partialMinusculeOperator R ρ π r 0 v = v := by
  classical
  rw [partialMinusculeOperator_def, partialMinusculeCosets_zero_right]
  have h := Representation.heckeOperator_apply_eq_sum (ρ := ρ) (K := integralGL R K (Fin n))
    (f := (integralGL R K (Fin n) : Set (GL (Fin n) K)).indicator (1 : GL (Fin n) K → A))
    (fun g k hk ↦ by
      rw [Set.indicator_apply, Set.indicator_apply, Pi.one_apply, Pi.one_apply]
      simp only [SetLike.mem_coe, mul_mem_cancel_right hk])
    hv (s := {()}) (r := fun _ : Unit ↦ 1) (by simp)
    (fun g hg ↦ by
      refine ⟨(), Finset.mem_singleton_self (), ?_⟩
      have hmem : g ∈ integralGL R K (Fin n) := by
        by_contra hnot
        exact hg (Set.indicator_of_notMem hnot _)
      exact QuotientGroup.eq.mpr (by simpa using hmem))
  rw [Finset.sum_singleton, Set.indicator_of_mem (one_mem (integralGL R K (Fin n)))] at h
  simpa using h

end Basic

section DiscreteValuationRing

variable {R K A W : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [CommSemiring A] [AddCommMonoid W] [Module A W]
  {ϖ : R} {π : Kˣ} {n : ℕ}

/-- For `0 < n ≤ r` and `0 < j`, `partialMinusculeCosets R π n r j` is empty, so
`partialMinusculeOperator R ρ π r j = 0`. -/
theorem partialMinusculeOperator_eq_zero_of_le (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    (ρ : Representation A (GL (Fin n) K) W) {r j : ℕ} (hn : 0 < n) (hr : n ≤ r) (hj : 0 < j) :
    partialMinusculeOperator R ρ π r j = 0 := by
  rw [partialMinusculeOperator_def, partialMinusculeCosets_eq_empty_of_le hϖ hπ hn hr hj,
    Set.indicator_empty, Representation.heckeOperator_def]
  simp

/-- On a `GL_n(R)`-invariant vector `v`, `partialMinusculeOperator R ρ π r j v` is invariant under
the two-block parahoric subgroup preserving the first `r` coordinates modulo `(ϖ)`. -/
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
      (fun g l hl ↦ by
        rw [Set.indicator_apply, Set.indicator_apply, Pi.one_apply, Pi.one_apply]
        simp only [mul_mem_partialMinusculeCosets_iff_right hl])
      hv]
  refine congrArg (fun f ↦ ρ.heckeOperator (integralGL R K (Fin n)) f v) (funext fun g ↦ ?_)
  rw [Set.indicator_apply, Set.indicator_apply, Pi.one_apply, Pi.one_apply, ← map_inv]
  simp only [mul_mem_partialMinusculeCosets_iff_left hϖ hπ (inv_mem hk)]

/-- **Inverse-transpose duality of partial minuscule Hecke operators.** Let `R` be a discrete
valuation ring with uniformizer `ϖ` mapping to `π ∈ Kˣ`, and let `r + i + j = n`. On any
`GL_n(R)`-invariant vector `v` of a representation `ρ` of `GL_n(K)`, the operator `T_{r, j}` for
`g ↦ ρ((g⁻¹)ᵀ)` equals `ρ(diag(1, …, 1, π⁻¹, …, π⁻¹))` applied to `T_{r, i} v`. -/
theorem partialMinusculeOperator_comp_inverseTranspose (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) (ρ : Representation A (GL (Fin n) K) W) {r i j : ℕ}
    (hrij : r + i + j = n) {v : W}
    (hv : v ∈ Representation.weightSpace (ρ.comp (integralGL R K (Fin n)).subtype) 1) :
    partialMinusculeOperator R (ρ.comp GeneralLinearGroup.inverseTranspose.toMonoidHom) π r j v =
      ρ (diagGL fun a : Fin n ↦ if (a : ℕ) < r then 1 else π⁻¹)
        (partialMinusculeOperator R ρ π r i v) := by
  classical
  let c : GL (Fin n) K := diagGL fun a : Fin n ↦ if (a : ℕ) < r then 1 else π⁻¹
  have hc_inv : c⁻¹ = diagGL fun a : Fin n ↦ if (a : ℕ) < r then 1 else π := by
    dsimp only [c]
    rw [← map_inv]
    congr 1
    ext a
    by_cases ha : (a : ℕ) < r <;> simp [ha]
  have hcomap : (integralGL R K (Fin n)).comap GeneralLinearGroup.inverseTranspose.toMonoidHom =
      integralGL R K (Fin n) := by
    ext g
    exact inverseTranspose_mem_integralGL_iff
  have hfun : (fun g : GL (Fin n) K ↦
      (partialMinusculeCosets R π n r i).indicator (1 : GL (Fin n) K → A)
        (c⁻¹ * GeneralLinearGroup.inverseTranspose.toMonoidHom g)) =
      (partialMinusculeCosets R π n r j).indicator 1 := by
    ext g
    rw [hc_inv, MulEquiv.coe_toMonoidHom, Set.indicator_apply, Set.indicator_apply,
      Pi.one_apply, Pi.one_apply]
    simp only [diagGL_mul_inverseTranspose_mem_partialMinusculeCosets_iff hϖ hπ hrij g]
  rw [partialMinusculeOperator_def, partialMinusculeOperator_def]
  have h := Representation.heckeOperator_comp_apply_inv_mul (ρ := ρ)
    (K := integralGL R K (Fin n))
    (f := (partialMinusculeCosets R π n r i).indicator (1 : GL (Fin n) K → A))
    GeneralLinearGroup.inverseTranspose.toMonoidHom
    (QuotientGroup.mk_surjective.comp GeneralLinearGroup.inverseTranspose.surjective)
    (fun g k hk ↦ by
      rw [Set.indicator_apply, Set.indicator_apply, Pi.one_apply, Pi.one_apply]
      simp only [mul_mem_partialMinusculeCosets_iff_right hk])
    hv c
  rwa [hcomap, hfun] at h

end DiscreteValuationRing

end HeckeRing.GLn
