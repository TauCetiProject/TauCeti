/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.RingTheory.Valuation.FinsetDvd

/-!
# Normalized minimal-support kernel vectors over pre-valuation domains

Over a pre-valuation domain `R`, every finite family of elements has a member dividing all others
(`TauCeti.PreValuationRing.exists_forall_dvd`). Applying this to a nonzero kernel vector of minimal
support for a matrix `M : Matrix m d R` yields a normalized kernel vector `a : d → R` with some
coordinate `a ν = 1` that is rigid with respect to support inclusion: every kernel vector `b`
supported inside `Function.support a` is a scalar multiple `b = b ν • a`
(`TauCeti.Matrix.exists_mulVec_eq_zero_and_apply_eq_one`).

In particular, for a singular square matrix `M : Matrix d d R` (`M.det = 0`), every ring
endomorphism `g : R →+* R` whose entrywise action preserves `M *ᵥ (g ∘ a) = 0` must fix `a`
(`TauCeti.Matrix.exists_mulVec_eq_zero_and_forall_comp_eq`), an instance of Artin's minimal-support
argument. Together with transport of kernel vectors along ring homomorphisms
(`TauCeti.Matrix.mulVec_comp_eq_zero_of_eq_mul_map`) and determinant vanishing under a ring
homomorphism killing `M *ᵥ s` for a vector with a non-zero-divisor image entry
(`TauCeti.RingHom.map_det_eq_zero_of_map_mulVec_eq_zero`), this supplies the core linear-algebraic
ingredients for ruling out divisibility of determinants by uniformizers under semilinear
endomorphisms.

## Main results

* `TauCeti.Matrix.mulVec_comp_eq_zero_of_eq_mul_map`: if `C = ρ * M.map g` and `M *ᵥ a = 0`, then
  `C *ᵥ (g ∘ a) = 0`.
* `TauCeti.RingHom.map_det_eq_zero_of_map_mulVec_eq_zero`: if `ψ : S →+* T` kills `M *ᵥ s` and
  sends some coordinate `s ν` into `nonZeroDivisors T`, then `ψ M.det = 0`.
* `TauCeti.Matrix.exists_mulVec_eq_zero_and_apply_eq_one`: a matrix over a pre-valuation domain
  with a nonzero kernel vector admits a kernel vector `a` with `a ν = 1` such that every kernel
  vector supported inside `Function.support a` equals `b ν • a`.
* `TauCeti.Matrix.exists_mulVec_eq_zero_and_forall_comp_eq`: a singular square matrix over a
  pre-valuation domain admits a kernel vector `a` with `a ν = 1` fixed by every ring endomorphism
  `g : R →+* R` satisfying `M *ᵥ (g ∘ a) = 0`.
* `TauCeti.Matrix.exists_mulVec_eq_zero_and_forall_eq_mul_map_comp_eq`: specialization to ring
  endomorphisms `g` for which `M` is a left multiple of `M.map g`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicHodge/Kisin/PeriodMatrixFrame.lean`
(`New.exists_mulVec_eq_zero_and_forall_comp_eq`, `RingHom.map_det_eq_zero_of_map_mulVec_eq_zero`,
and `New.Lift.Chart.map_mulVec_comp_eq_zero_of_eq_mul_smul`), generalized from valuation rings to
pre-valuation domains, rectangular matrices, and arbitrary non-zero-divisor coordinates.
-/

public section

open Matrix Function

namespace TauCeti.Matrix

/-- If `C = ρ * M.map g` for a ring homomorphism `g : R →+* S` and `M *ᵥ a = 0`, then
`C *ᵥ (g ∘ a) = 0`. -/
theorem mulVec_comp_eq_zero_of_eq_mul_map {l m d R S : Type*} [Fintype m] [Fintype d]
    [Semiring R] [Semiring S] {g : R →+* S} {M : Matrix m d R} {ρ : Matrix l m S}
    {C : Matrix l d S} {a : d → R} (hC : C = ρ * M.map g) (ha : M *ᵥ a = 0) :
    C *ᵥ (g ∘ a) = 0 := by
  have hma : M.map g *ᵥ (g ∘ a) = 0 :=
    funext fun i ↦ by simp [← g.map_mulVec, ha]
  rw [hC, ← mulVec_mulVec, hma, mulVec_zero]

end TauCeti.Matrix

namespace TauCeti.RingHom

/-- If a ring homomorphism `ψ : S →+* T` kills every entry of `M *ᵥ s` and maps some coordinate
`s ν` into `nonZeroDivisors T`, then `ψ M.det = 0`. -/
theorem map_det_eq_zero_of_map_mulVec_eq_zero {d S T : Type*} [CommRing S] [CommRing T]
    [Fintype d] [DecidableEq d] (ψ : S →+* T) {M : Matrix d d S} {s : d → S}
    (hMs : ∀ k : d, ψ ((M *ᵥ s) k) = 0) {ν : d} (hν : ψ (s ν) ∈ nonZeroDivisors T) :
    ψ M.det = 0 := by
  have hmul : M.map ψ *ᵥ (ψ ∘ s) = 0 :=
    funext fun k ↦ (ψ.map_mulVec M s k).symm.trans (hMs k)
  exact (ψ.map_det M).trans (det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hmul hν)

end TauCeti.RingHom

namespace TauCeti.Matrix

variable {m d R : Type*} [Fintype d] [CommRing R] [IsDomain R] [PreValuationRing R]

/-- A matrix over a pre-valuation domain with a nonzero kernel vector admits a kernel vector `a`
with some coordinate `a ν = 1` such that every kernel vector `b` supported inside
`Function.support a` satisfies `b = b ν • a`. -/
theorem exists_mulVec_eq_zero_and_apply_eq_one {M : Matrix m d R}
    (hker : ∃ v : d → R, v ≠ 0 ∧ M *ᵥ v = 0) :
    ∃ (a : d → R) (ν : d), a ν = 1 ∧ M *ᵥ a = 0 ∧
      ∀ b : d → R, M *ᵥ b = 0 → Function.support b ⊆ Function.support a → b = b ν • a := by
  classical
  -- Pick a nonzero kernel vector `w` of minimal support.
  obtain ⟨w, ⟨hw, hMw⟩, hmin⟩ := exists_minimalFor_of_wellFoundedLT
    (fun v : d → R ↦ v ≠ 0 ∧ M *ᵥ v = 0) Function.support hker
  -- Since `R` is a pre-valuation ring, one coordinate `w ν` divides all others.
  have : Nonempty d := (ne_iff.mp hw).nonempty
  obtain ⟨ν, hν⟩ := TauCeti.PreValuationRing.exists_forall_dvd w
  choose a ha using hν
  generalize ht : w ν = t at ha
  obtain rfl : w = t • a := funext ha
  have ht0 : t ≠ 0 := left_ne_zero_of_smul hw
  have haν : a ν = 1 := by simpa [ht0] using ht
  have hMa : M *ᵥ a = 0 := by simpa [ht0, mulVec_smul] using hMw
  have hsupp : Function.support (t • a) = Function.support a := by
    ext i
    simp [ht0]
  refine ⟨a, ν, haν, hMa, fun b hMb hba ↦ sub_eq_zero.mp (by_contra fun hne ↦ ?_)⟩
  -- Otherwise `b - b ν • a` is a nonzero kernel vector whose support lies in `support a`
  -- while missing `ν`, contradicting minimality of `support (t • a)`.
  have hker' : M *ᵥ (b - b ν • a) = 0 := by
    rw [mulVec_sub, hMb, mulVec_smul, hMa, smul_zero, sub_zero]
  have hsub : Function.support (b - b ν • a) ⊆ Function.support (t • a) := by
    rw [hsupp]
    intro i hi
    by_cases hbi : b i = 0
    · exact right_ne_zero_of_mul (by simpa [hbi] using hi)
    · exact hba hbi
  have hν_mem : ν ∈ Function.support (b - b ν • a) :=
    hmin ⟨hne, hker'⟩ hsub (by simp [haν, ht0])
  simp [haν] at hν_mem

/-- A singular square matrix `M` over a pre-valuation domain `R` admits a kernel vector `a`, with
some coordinate `a ν = 1`, that is fixed by every ring endomorphism `g : R →+* R` satisfying
`M *ᵥ (g ∘ a) = 0`. -/
theorem exists_mulVec_eq_zero_and_forall_comp_eq [DecidableEq d] {M : Matrix d d R}
    (hdet : M.det = 0) :
    ∃ (a : d → R) (ν : d), a ν = 1 ∧ M *ᵥ a = 0 ∧
      ∀ g : R →+* R, M *ᵥ (g ∘ a) = 0 → g ∘ a = a := by
  obtain ⟨a, ν, haν, hMa, huniq⟩ :=
    exists_mulVec_eq_zero_and_apply_eq_one (exists_mulVec_eq_zero_iff.mpr hdet)
  refine ⟨a, ν, haν, hMa, fun g hg ↦ ?_⟩
  have hsub : Function.support (g ∘ a) ⊆ Function.support a := fun i hi hai ↦
    hi (by simp [hai])
  simpa [haν] using huniq (g ∘ a) hg hsub

/-- A singular square matrix `M` over a pre-valuation domain `R` admits a kernel vector `a`, with
some coordinate `a ν = 1`, that is fixed by every ring endomorphism `g : R →+* R` for which `M` is
a left multiple of `M.map g`. -/
theorem exists_mulVec_eq_zero_and_forall_eq_mul_map_comp_eq [DecidableEq d] {M : Matrix d d R}
    (hdet : M.det = 0) :
    ∃ (a : d → R) (ν : d), a ν = 1 ∧ M *ᵥ a = 0 ∧
      ∀ g : R →+* R, (∃ ρ : Matrix d d R, M = ρ * M.map g) → g ∘ a = a := by
  obtain ⟨a, ν, haν, hMa, hfix⟩ := exists_mulVec_eq_zero_and_forall_comp_eq hdet
  exact ⟨a, ν, haν, hMa, fun g ⟨ρ, hρ⟩ ↦
    hfix g (mulVec_comp_eq_zero_of_eq_mul_map hρ hMa)⟩

end TauCeti.Matrix
