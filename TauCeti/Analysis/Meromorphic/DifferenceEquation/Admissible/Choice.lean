/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Meromorphic.DifferenceEquation.Admissible.Basic
import TauCeti.GroupTheory.QuotientGroup.Countable
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Block.Basic
import TauCeti.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas

/-!
# Choosing common admissible directions

A countable family of countable block systems over an uncountable field admits a common
direction outside any prescribed countable set of classes modulo `q^ℤ`. Each system
excludes countably many classes by `Units.countable_forbiddenDirections`.

For the diagonal blocks of a block triangular matrix only the slopes in the image of the grading
need to be checked. In particular a countable family of such matrices over `ℂ` admits
a common summation direction. This selection does not require the dilation to contract.

## References

* J. Sauloy, *Classification analytique locale des équations aux q-différences de pentes
  arbitraires*, Ann. Fac. Sci. Toulouse **33** (2024), §3, https://doi.org/10.5802/afst.1784.
-/

public section

open Matrix Set TauCeti.BlockTriangularGroup

open TauCeti

namespace Units

variable {K : Type*} [Field K]

/-- Over an uncountable field, countably many systems of countably many invertible blocks
admit a common direction outside any prescribed countable set of classes modulo `q^ℤ`. -/
theorem exists_forall_isAdmissibleDirection [Uncountable K] {J : Type*} [Countable J]
    {ι : J → Type*} [∀ j, Countable (ι j)] {r : ∀ j, ι j → Type*}
    [∀ j i, Fintype (r j i)] [∀ j i, DecidableEq (r j i)]
    (q : Kˣ) (μ : ∀ j, ι j → ℤ) {C : ∀ j i, Matrix (r j i) (r j i) K}
    (hC : ∀ j i, IsUnit (C j i)) {s : Set (Kˣ ⧸ Subgroup.zpowers q)} (hs : s.Countable) :
    ∃ c : Kˣ, QuotientGroup.mk c ∉ s ∧ ∀ j, IsAdmissibleDirection q (μ j) (C j) c := by
  have hf := countable_iUnion fun j ↦ q.countable_forbiddenDirections (μ j) (hC j)
  obtain ⟨c, hc⟩ := (hs.union hf).exists_mk_notMem
  exact ⟨c, fun h ↦ hc (.inl h), fun j ↦ mk_notMem_forbiddenDirections_iff.mp
    fun h ↦ hc (.inr (mem_iUnion.mpr ⟨j, h⟩))⟩

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Admissibility for all integer-indexed diagonal blocks of `C` is equivalent to admissibility
for the blocks whose slope lies in `Set.range μ`. -/
theorem isAdmissibleDirection_toSquareBlock_iff_range
    (q : Kˣ) (μ : m → ℤ) (C : Matrix m m K) (c : Kˣ) :
    IsAdmissibleDirection q id (fun s : ℤ ↦ C.toSquareBlock μ s) c ↔
      IsAdmissibleDirection q (Subtype.val : Set.range μ → ℤ)
        (fun s ↦ C.toSquareBlock μ s.val) c := by
  have hempty {s : ℤ} (hs : s ∉ Set.range μ) : spectrum K (C.toSquareBlock μ s) = ∅ := by
    have : IsEmpty {a : m // μ a = s} := ⟨fun ⟨a, ha⟩ ↦ hs ⟨a, ha⟩⟩
    ext α; simp
  simp only [isAdmissibleDirection_iff, id_eq]
  refine ⟨fun h ⟨s, _⟩ ⟨t, _⟩ hst α hα β hβ k ↦ h s t hst α hα β hβ k,
    fun h s t hst α hα β hβ k ↦ ?_⟩
  by_cases hs : s ∈ Set.range μ
  · by_cases ht : t ∈ Set.range μ
    · exact h ⟨s, hs⟩ ⟨t, ht⟩ hst α hα β hβ k
    · exact (hempty ht ▸ hβ).elim
  · exact (hempty hs ▸ hα).elim

private theorem isUnit_toSquareBlock_of_mem {μ : m → ℤ} {C : GL m K}
    (hC : C ∈ blockTriangularGroup K μ) (a : Set.range μ) :
    IsUnit (C.val.toSquareBlock μ a.val) := by
  rw [← coe_diagBlock (b := μ) a.val ⟨C, hC⟩]
  exact (diagBlock μ a.val ⟨C, hC⟩).isUnit

/-- Over an uncountable field the diagonal blocks of countably many block triangular units
of possibly different sizes have a common direction outside any countable set of classes. -/
theorem exists_forall_isAdmissibleDirection_toSquareBlock [Uncountable K]
    {J : Type*} [Countable J] {m : J → Type*} [∀ j, Fintype (m j)] [∀ j, DecidableEq (m j)]
    (q : Kˣ) (μ : ∀ j, m j → ℤ) {C : ∀ j, GL (m j) K}
    (hC : ∀ j, C j ∈ blockTriangularGroup K (μ j))
    {s : Set (Kˣ ⧸ Subgroup.zpowers q)} (hs : s.Countable) :
    ∃ c : Kˣ, QuotientGroup.mk c ∉ s ∧
      ∀ j, IsAdmissibleDirection q id (fun a : ℤ ↦ (C j).val.toSquareBlock (μ j) a) c := by
  obtain ⟨c, hc, h⟩ := exists_forall_isAdmissibleDirection (ι := fun j ↦ Set.range (μ j))
    (r := fun j a ↦ {i // μ j i = a.val}) q (fun _ ↦ Subtype.val)
    (fun j ↦ isUnit_toSquareBlock_of_mem (hC j)) hs
  exact ⟨c, hc, fun j ↦ (isAdmissibleDirection_toSquareBlock_iff_range q (μ j) _ c).mpr (h j)⟩

/-- If the quotient by powers of `q` is infinite, the diagonal blocks of any block triangular
unit admit an admissible direction. No contraction hypothesis is needed. -/
theorem exists_isAdmissibleDirection_toSquareBlock (q : Kˣ)
    [Infinite (Kˣ ⧸ Subgroup.zpowers q)] (μ : m → ℤ) {C : GL m K}
    (hC : C ∈ blockTriangularGroup K μ) :
    ∃ c : Kˣ, IsAdmissibleDirection q id (fun a : ℤ ↦ C.val.toSquareBlock μ a) c := by
  have hf := finite_forbiddenDirections q (Subtype.val : Set.range μ → ℤ)
    (isUnit_toSquareBlock_of_mem hC)
  obtain ⟨x, hx⟩ := hf.exists_notMem
  obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective x
  exact ⟨c, (isAdmissibleDirection_toSquareBlock_iff_range q μ _ c).mpr
    (mk_notMem_forbiddenDirections_iff.mp hx)⟩

end Units
