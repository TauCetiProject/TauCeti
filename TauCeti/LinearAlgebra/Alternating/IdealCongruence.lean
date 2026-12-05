/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Ideal.Operations
import TauCeti.LinearAlgebra.ExteriorPower.Basis
import TauCeti.LinearAlgebra.Multilinear.Quotient
import TauCeti.RingTheory.Ideal.Operations

/-!
# Ideal congruences for alternating maps

This file establishes determinant-scaling congruence theorems modulo an ideal `I : Ideal R` for
alternating maps over a commutative ring `R`.

## Main results

* `AlternatingMap.sub_det_smul_mem_smul_span_range` and
  `AlternatingMap.sub_smul_mem_smul_span_range_of_det_sub_mem`: if `f ≡ N g (mod I • ⊤)` and
  `N.det ≡ c (mod I)`, then `ω f - c • ω g ∈ I • Submodule.span R (Set.range ω)`.
* `AlternatingMap.map_apply_eq_map_smul_of_sub_mem`: under the same congruences, any additive map
  `φ` annihilating `r • ω m` for `r ∈ I` satisfies `φ (ω f) = φ (c • ω g)`.
* `AlternatingMap.sub_smul_mem_smul_span_range_pi` and
  `AlternatingMap.map_apply_eq_map_smul_pi_of_sub_mem`: specializations to coordinate spaces
  `κ → R` for finite `κ`.

## Provenance

Adapted and generalized from `New.Variety.grothendieckSymbol_transformation` in `grh-lean`
(https://github.com/lsernau/grh-lean at commit `e4a38e1fd292c45690e455458c58cca52d646a87`,
Apache 2.0, Copyright 2026 Anthropic, PBC), file `src/Lib/Cohomology/Hodge/GrothendieckSymbol.lean`.
-/

public section

namespace AlternatingMap

section CommRing

variable {R ι P : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] [AddCommGroup P] [Module R P]

section Module

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- If `f i - ∑ j, N i j • g j ∈ I • ⊤` for all `i`, then
`ω f - N.det • ω g ∈ I • Submodule.span R (Set.range ω)`. -/
theorem sub_det_smul_mem_smul_span_range (ω : M [⋀^ι]→ₗ[R] P) (I : Ideal R) (N : Matrix ι ι R)
    {f g : ι → M} (h : ∀ i, f i - ∑ j, N i j • g j ∈ I • (⊤ : Submodule R M)) :
    ω f - N.det • ω g ∈ I • Submodule.span R (Set.range ω) := by
  rw [← ω.map_sum_smul N g]
  exact ω.toMultilinearMap.sub_mem_smul_span_range_of_sub_mem I h

/-- If `f i - ∑ j, N i j • g j ∈ I • ⊤` for all `i` and `N.det - c ∈ I`, then
`ω f - c • ω g ∈ I • Submodule.span R (Set.range ω)`. -/
theorem sub_smul_mem_smul_span_range_of_det_sub_mem (ω : M [⋀^ι]→ₗ[R] P) (I : Ideal R)
    (N : Matrix ι ι R) {c : R} {f g : ι → M}
    (h : ∀ i, f i - ∑ j, N i j • g j ∈ I • (⊤ : Submodule R M)) (hc : N.det - c ∈ I) :
    ω f - c • ω g ∈ I • Submodule.span R (Set.range ω) := by
  have hsplit : ω f - c • ω g = (ω f - N.det • ω g) + (N.det - c) • ω g := by
    rw [sub_smul, sub_add_sub_cancel]
  exact hsplit ▸ Submodule.add_mem _ (ω.sub_det_smul_mem_smul_span_range I N h)
    (Submodule.smul_mem_smul hc (Submodule.subset_span ⟨g, rfl⟩))

/-- If `φ : P →+ Q` annihilates `r • ω m` for `r ∈ I`, then `f ≡ N g (mod I • ⊤)` and
`N.det ≡ c (mod I)` imply `φ (ω f) = φ (c • ω g)`. -/
theorem map_apply_eq_map_smul_of_sub_mem {Q : Type*} [AddCommMonoid Q]
    (ω : M [⋀^ι]→ₗ[R] P) (I : Ideal R) (φ : P →+ Q)
    (hφ : ∀ r ∈ I, ∀ m : ι → M, φ (r • ω m) = 0)
    (N : Matrix ι ι R) {c : R} {f g : ι → M}
    (h : ∀ i, f i - ∑ j, N i j • g j ∈ I • (⊤ : Submodule R M)) (hc : N.det - c ∈ I) :
    φ (ω f) = φ (c • ω g) := by
  have hzero : φ (ω f - c • ω g) = 0 :=
    φ.map_eq_zero_of_mem_ideal_smul_span_range I ω hφ
      (ω.sub_smul_mem_smul_span_range_of_det_sub_mem I N h hc)
  have hadd : φ (ω f - c • ω g) + φ (c • ω g) = φ (ω f) := by
    rw [← map_add, sub_add_cancel]
  rw [← hadd, hzero, zero_add]

end Module

/-- Coordinate-space specialization of `sub_smul_mem_smul_span_range_of_det_sub_mem` for finite `κ`:
if `f i k - ∑ j, N i j * g j k ∈ I` and `N.det - c ∈ I`, then
`ω f - c • ω g ∈ I • Submodule.span R (Set.range ω)`. -/
theorem sub_smul_mem_smul_span_range_pi {κ : Type*} [Finite κ]
    (ω : (κ → R) [⋀^ι]→ₗ[R] P) (I : Ideal R) (N : Matrix ι ι R) {c : R} {f g : ι → κ → R}
    (h : ∀ i k, f i k - ∑ j, N i j * g j k ∈ I) (hc : N.det - c ∈ I) :
    ω f - c • ω g ∈ I • Submodule.span R (Set.range ω) := by
  classical
  let _ : Fintype κ := Fintype.ofFinite κ
  refine ω.sub_smul_mem_smul_span_range_of_det_sub_mem I N (fun i ↦ ?_) hc
  have hdecomp : f i - ∑ j, N i j • g j =
      ∑ k : κ, (f i k - ∑ j, N i j * g j k) • Pi.single k (1 : R) := by
    simpa [Finset.sum_apply] using pi_eq_sum_univ' (f i - ∑ j, N i j • g j)
  rw [hdecomp]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem_smul (h i k) Submodule.mem_top

/-- Coordinate-space specialization of `map_apply_eq_map_smul_of_sub_mem` for finite `κ`: if
`φ : P →+ Q` annihilates `r • ω m` for `r ∈ I`, then `f i k ≡ ∑ j, N i j * g j k (mod I)` and
`N.det ≡ c (mod I)` imply `φ (ω f) = φ (c • ω g)`. -/
theorem map_apply_eq_map_smul_pi_of_sub_mem {κ Q : Type*} [Finite κ] [AddCommMonoid Q]
    (ω : (κ → R) [⋀^ι]→ₗ[R] P) (I : Ideal R) (φ : P →+ Q)
    (hφ : ∀ r ∈ I, ∀ m : ι → κ → R, φ (r • ω m) = 0)
    (N : Matrix ι ι R) {c : R} {f g : ι → κ → R}
    (h : ∀ i k, f i k - ∑ j, N i j * g j k ∈ I) (hc : N.det - c ∈ I) :
    φ (ω f) = φ (c • ω g) := by
  have hzero : φ (ω f - c • ω g) = 0 :=
    φ.map_eq_zero_of_mem_ideal_smul_span_range I ω hφ
      (ω.sub_smul_mem_smul_span_range_pi I N h hc)
  have hadd : φ (ω f - c • ω g) + φ (c • ω g) = φ (ω f) := by
    rw [← map_add, sub_add_cancel]
  rw [← hadd, hzero, zero_add]

end CommRing

end AlternatingMap
