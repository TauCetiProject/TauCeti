/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing

import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Order.WellFoundedSet
import TauCeti.LinearAlgebra.Matrix.MulVec.Basic
import TauCeti.RingTheory.Valuation.FinsetDvd

/-!
# Normalised minimal-support kernel vectors over a pre-valuation domain

Over a pre-valuation domain `R`, every matrix `M : Matrix m d R` with a nonzero kernel vector
admits a kernel vector `a : d → R` with some coordinate `a ν = 1` that is rigid with respect to
support inclusion: every kernel vector `b` supported inside `Function.support a` satisfies
`b = b ν • a` (`Matrix.exists_mulVec_eq_zero_and_forall_eq_smul_of_support_subset`).

Consequently, `a` is fixed by every map `g : R → R` satisfying `g 0 = 0`, `g 1 = 1` and
`M *ᵥ (g ∘ a) = 0` (`Matrix.exists_mulVec_eq_zero_and_forall_comp_eq`), and in particular by every
ring endomorphism `g : R →+* R` for which `M` is a left multiple of `M.map g`
(`Matrix.exists_mulVec_eq_zero_and_forall_eq_mul_map_comp_eq`). This is Artin's minimal-support
argument carried out over a pre-valuation domain rather than a field.

For matrices over fields, the vector `a` has its coordinates in every subfield over which the kernel
can be defined. Hence a nonzero kernel which is defined over two subfields contains a nonzero vector
with coordinates in their intersection (`Matrix.exists_ne_zero_mulVec_eq_zero_of_map`).

## Main results

* `Matrix.exists_mulVec_eq_zero_and_forall_eq_smul_of_support_subset`: for a matrix
  `M : Matrix m d R` over a pre-valuation domain `R` with a nonzero kernel vector, there exist
  `a : d → R` and `ν : d` with `a ν = 1`, `M *ᵥ a = 0`, and `b = b ν • a` for every kernel vector
  `b` supported inside `Function.support a`.
* `Matrix.exists_mulVec_eq_zero_and_forall_comp_eq`: for a matrix `M : Matrix m d R` over a
  pre-valuation domain `R` with a nonzero kernel vector, there exist `a : d → R` and `ν : d` with
  `a ν = 1`, `M *ᵥ a = 0`, and `g ∘ a = a` for every `g : R → R` fixing `0` and `1` such that
  `M *ᵥ (g ∘ a) = 0`.
* `Matrix.exists_mulVec_eq_zero_and_forall_comp_eq_of_det_eq_zero`: specialisation to a square
  matrix `M : Matrix d d R` with `M.det = 0`.
* `Matrix.exists_mulVec_eq_zero_and_forall_eq_mul_map_comp_eq`: specialisation to ring
  endomorphisms `g : R →+* R` for which `M` is a left multiple of `M.map g`.
* `Matrix.exists_mulVec_eq_zero_and_forall_eq_mul_map_comp_eq_of_det_eq_zero`: square-matrix
  specialisation with `M.det = 0`.
* `Matrix.exists_ne_zero_mulVec_eq_zero_of_map`: if matrices over two fields `K` and `L` have the
  same nonzero kernel over a common extension field, then a nonzero vector with coordinates in the
  intersection of `K` and `L` lies in the kernel.

## Proof idea

Choose a nonzero kernel vector `w` of minimal support. Because the principal ideals of a
pre-valuation ring are totally ordered, some coordinate `t = w ν` divides every `w i`, giving
`w = t • a` with `t ≠ 0`, `a ν = 1`, and `M *ᵥ a = 0` (using that `R` is a domain). For any kernel
vector `b` supported inside `Function.support a`, the difference `b - b ν • a` lies in `ker M`,
has support contained in `Function.support w`, and vanishes at `ν`; minimality forces
`b = b ν • a`. Taking `b = g ∘ a` yields `g ∘ a = a`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commits
`72fead102f663d5c7a407964a13dc0cf9d977207` and `647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`,
Apache 2.0, Copyright 2026 Anthropic, PBC), file `src/Lib/PadicHodge/Kisin/PeriodMatrixFrame.lean`
(`New.exists_mulVec_eq_zero_and_forall_comp_eq`), generalized from valuation rings, square singular
matrices, and ring endomorphisms to pre-valuation domains, arbitrary matrices with a nonzero kernel
vector, support-rigidity, and maps fixing `0` and `1`.
-/

@[expose] public section

open Function Matrix

namespace Matrix

/-- Over a pre-valuation domain `R`, if `M : Matrix m d R` has a nonzero kernel vector, then there
exist `a : d → R` and `ν : d` with `a ν = 1` and `M *ᵥ a = 0` such that every kernel vector `b`
supported inside `Function.support a` satisfies `b = b ν • a`. -/
theorem exists_mulVec_eq_zero_and_forall_eq_smul_of_support_subset {m d R : Type*} [Fintype d]
    [CommRing R] [IsDomain R] [PreValuationRing R] {M : Matrix m d R}
    (hw₀ : ∃ w : d → R, w ≠ 0 ∧ M *ᵥ w = 0) :
    ∃ (a : d → R) (ν : d), a ν = 1 ∧ M *ᵥ a = 0 ∧
      ∀ b : d → R, M *ᵥ b = 0 → support b ⊆ support a → b = b ν • a := by
  classical
  -- Pick a nonzero kernel vector `w` of minimal support.
  obtain ⟨w, ⟨hw, hMw⟩, hmin⟩ := exists_minimalFor_of_wellFoundedLT
    (fun v : d → R ↦ v ≠ 0 ∧ M *ᵥ v = 0) support hw₀
  -- Since `R` is a pre-valuation ring, one coordinate `w ν` divides all others.
  have : Nonempty d := (Function.ne_iff.mp hw).nonempty
  obtain ⟨ν, hν⟩ := TauCeti.PreValuationRing.exists_forall_dvd w
  choose a ha using hν
  generalize ht : w ν = t at ha
  obtain rfl : w = t • a := funext ha
  have ht₀ : t ≠ 0 := left_ne_zero_of_smul hw
  have haν : a ν = 1 := by simpa [ht₀] using ht
  have hMa : M *ᵥ a = 0 := by simpa [ht₀, mulVec_smul] using hMw
  have hsupp : support (t • a) = support a := support_const_smul_of_ne_zero t a ht₀
  refine ⟨a, ν, haν, hMa, fun b hMb hba ↦ sub_eq_zero.mp (by_contra fun hne ↦ ?_)⟩
  -- Otherwise `b - b ν • a` is a nonzero kernel vector whose support lies in `support a`
  -- while missing `ν`, contradicting minimality of `support (t • a)`.
  have hker' : M *ᵥ (b - b ν • a) = 0 := by
    rw [mulVec_sub, hMb, mulVec_smul, hMa, smul_zero, sub_zero]
  have hsub : support (b - b ν • a) ⊆ support (t • a) := by
    rw [hsupp]
    exact (support_sub _ _).trans (Set.union_subset hba (support_const_smul_subset _ _))
  have hν_mem : ν ∈ support (b - b ν • a) :=
    hmin ⟨hne, hker'⟩ hsub (by simp [haν, ht₀])
  simp [haν] at hν_mem

/-- Over a pre-valuation domain `R`, if `M : Matrix m d R` has a nonzero kernel vector, then there
exist `a : d → R` and `ν : d` with `a ν = 1` and `M *ᵥ a = 0` such that every function `g : R → R`
with `g 0 = 0`, `g 1 = 1`, and `M *ᵥ (g ∘ a) = 0` satisfies `g ∘ a = a`. -/
theorem exists_mulVec_eq_zero_and_forall_comp_eq {m d R : Type*} [Fintype d] [CommRing R]
    [IsDomain R] [PreValuationRing R] {M : Matrix m d R}
    (hw₀ : ∃ w : d → R, w ≠ 0 ∧ M *ᵥ w = 0) :
    ∃ (a : d → R) (ν : d), a ν = 1 ∧ M *ᵥ a = 0 ∧
      ∀ g : R → R, g 0 = 0 → g 1 = 1 → M *ᵥ (g ∘ a) = 0 → g ∘ a = a := by
  obtain ⟨a, ν, haν, hMa, huniq⟩ :=
    exists_mulVec_eq_zero_and_forall_eq_smul_of_support_subset hw₀
  refine ⟨a, ν, haν, hMa, fun g hg0 hg1 hg ↦ ?_⟩
  simpa [haν, hg1] using huniq (g ∘ a) hg (support_comp_subset hg0 a)

/-- Over a pre-valuation domain `R`, a square matrix `M : Matrix d d R` with `M.det = 0` has a
kernel vector `a : d → R` with some coordinate `a ν = 1` such that every function `g : R → R` with
`g 0 = 0`, `g 1 = 1`, and `M *ᵥ (g ∘ a) = 0` satisfies `g ∘ a = a`. -/
theorem exists_mulVec_eq_zero_and_forall_comp_eq_of_det_eq_zero {d R : Type*} [Fintype d]
    [DecidableEq d] [CommRing R] [IsDomain R] [PreValuationRing R] {M : Matrix d d R}
    (h_det : M.det = 0) :
    ∃ (a : d → R) (ν : d), a ν = 1 ∧ M *ᵥ a = 0 ∧
      ∀ g : R → R, g 0 = 0 → g 1 = 1 → M *ᵥ (g ∘ a) = 0 → g ∘ a = a :=
  exists_mulVec_eq_zero_and_forall_comp_eq (exists_mulVec_eq_zero_iff.mpr h_det)

/-- Over a pre-valuation domain `R`, if `M : Matrix m d R` has a nonzero kernel vector, then there
exist `a : d → R` and `ν : d` with `a ν = 1` and `M *ᵥ a = 0` such that every ring endomorphism
`g : R →+* R` for which `M` is a left multiple of `M.map g` satisfies `g ∘ a = a`. -/
theorem exists_mulVec_eq_zero_and_forall_eq_mul_map_comp_eq {m d R : Type*} [Fintype m]
    [Fintype d] [CommRing R] [IsDomain R] [PreValuationRing R] {M : Matrix m d R}
    (hw₀ : ∃ w : d → R, w ≠ 0 ∧ M *ᵥ w = 0) :
    ∃ (a : d → R) (ν : d), a ν = 1 ∧ M *ᵥ a = 0 ∧
      ∀ g : R →+* R, (∃ ρ : Matrix m m R, M = ρ * M.map g) → g ∘ a = a := by
  obtain ⟨a, ν, haν, hMa, hfix⟩ := exists_mulVec_eq_zero_and_forall_comp_eq hw₀
  exact ⟨a, ν, haν, hMa, fun g ⟨ρ, hρ⟩ ↦
    hfix g (map_zero g) (map_one g) (mulVec_comp_eq_zero_of_eq_mul_map hρ hMa)⟩

/-- Over a pre-valuation domain `R`, a square matrix `M : Matrix d d R` with `M.det = 0` has a
kernel vector `a : d → R` with some coordinate `a ν = 1` such that every ring endomorphism
`g : R →+* R` for which `M` is a left multiple of `M.map g` satisfies `g ∘ a = a`. -/
theorem exists_mulVec_eq_zero_and_forall_eq_mul_map_comp_eq_of_det_eq_zero {d R : Type*}
    [Fintype d] [DecidableEq d] [CommRing R] [IsDomain R] [PreValuationRing R]
    {M : Matrix d d R} (h_det : M.det = 0) :
    ∃ (a : d → R) (ν : d), a ν = 1 ∧ M *ᵥ a = 0 ∧
      ∀ g : R →+* R, (∃ ρ : Matrix d d R, M = ρ * M.map g) → g ∘ a = a :=
  exists_mulVec_eq_zero_and_forall_eq_mul_map_comp_eq (exists_mulVec_eq_zero_iff.mpr h_det)

/-! ### Solutions over a subfield -/

section Field

variable {m m' n K L M : Type*} [Fintype n] [Field K] [Field L] [Field M]

/-- Let `φ : K → M` be a map of fields, `A` a matrix over `K` and `c` a vector over `M` which is
killed by `A`. If every map `g : M → M` fixing `0` and `1` such that `A` kills `g ∘ c` fixes the
coordinates of `c`, then these coordinates come from `K`. -/
theorem exists_comp_eq_and_mulVec_eq_zero (φ : K →+* M) {A : Matrix m n K} {c : n → M}
    (hc : A.map φ *ᵥ c = 0)
    (h : ∀ g : M → M, g 0 = 0 → g 1 = 1 → A.map φ *ᵥ (g ∘ c) = 0 → g ∘ c = c) :
    ∃ a : n → K, φ ∘ a = c ∧ A *ᵥ a = 0 := by
  algebraize [φ]
  -- Apply the hypothesis to a `K`-linear retraction of `φ`.
  obtain ⟨r, hr⟩ := (Algebra.linearMap K M).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 φ.injective)
  have hr₁ : r 1 = 1 := by simpa using LinearMap.congr_fun hr 1
  have hA : A *ᵥ (r ∘ c) = 0 := funext fun i ↦ by
    simpa [mulVec, dotProduct, ← RingHom.algebraMap_toAlgebra φ, ← Algebra.smul_def] using
      congrArg r (congrFun hc i)
  refine ⟨r ∘ c, h (φ ∘ r) (by simp) (by simp [hr₁]) (funext fun i ↦ ?_), hA⟩
  rw [Function.comp_assoc, ← RingHom.map_mulVec, hA, Pi.zero_apply, map_zero, Pi.zero_apply]

/-- **Solutions over an intersection of fields.** Let `φ : K → M` and `ψ : L → M` be maps of fields
whose images have the intersection `K₀`. Suppose that a matrix `A` over `K` and a matrix `B` over
`L` have the same kernel over `M`. If this kernel is nonzero, then it contains a nonzero vector with
coordinates in `K₀`. -/
theorem exists_ne_zero_mulVec_eq_zero_of_map {K₀ : Type*} {α : K₀ → K} {β : K₀ → L}
    {φ : K →+* M} {ψ : L →+* M}
    (h : ∀ a b, φ a = ψ b → ∃ c, α c = a ∧ β c = b)
    {A : Matrix m n K} {B : Matrix m' n L}
    (hAB : ∀ c : n → M, A.map φ *ᵥ c = 0 ↔ B.map ψ *ᵥ c = 0)
    (hA : ∃ c : n → M, c ≠ 0 ∧ A.map φ *ᵥ c = 0) :
    ∃ c₀ : n → K₀, α ∘ c₀ ≠ 0 ∧ A *ᵥ (α ∘ c₀) = 0 ∧ B *ᵥ (β ∘ c₀) = 0 := by
  obtain ⟨c, i, hi, hc, hfix⟩ := exists_mulVec_eq_zero_and_forall_comp_eq hA
  obtain ⟨a, ha, hAa⟩ := exists_comp_eq_and_mulVec_eq_zero φ hc hfix
  obtain ⟨b, hb, hBb⟩ := exists_comp_eq_and_mulVec_eq_zero ψ ((hAB c).1 hc)
    fun g h₀ h₁ hg ↦ hfix g h₀ h₁ ((hAB _).2 hg)
  choose c₀ hαc hβc using fun j ↦ h (a j) (b j) (congrFun (ha.trans hb.symm) j)
  obtain rfl : α ∘ c₀ = a := funext hαc
  obtain rfl : β ∘ c₀ = b := funext hβc
  refine ⟨c₀, fun h₀ ↦ ?_, hAa, hBb⟩
  simp [← ha, h₀] at hi

end Field

end Matrix
