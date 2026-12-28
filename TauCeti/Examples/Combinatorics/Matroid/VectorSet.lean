/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Rat
public import TauCeti.Combinatorics.Matroid.Linear.Affine
public import TauCeti.Combinatorics.Matroid.Linear.VectorSet
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import TauCeti.Combinatorics.Matroid.Flat.Geometric

/-!
# Examples: the geometric lattices of small sets of vectors and points

For a set `S` of vectors, the intersections of `S` with the linear subspaces form the lattice of
flats of `TauCeti.linearMatroidOn K S`, and for a set `S` of points, the intersections with the
affine subspaces form the lattice of flats of `TauCeti.affineMatroidOn K S`. This file records that
these lattices are geometric for finite `S`, and works out small cases: the vectors `(1, 0)`,
`(0, 1)`, `(1, 1)` have five flats, the set `{(1, 0)}` is not a flat of `{(1, 0), (2, 0)}`, and
three collinear points with a point off their line have ten affine flats.

## References

* Richard P. Stanley, *Enumerative Combinatorics, Volume 1*, second edition, Cambridge University
  Press, 2012, §3.3 and Figure 3.7.
-/

public section

open Set Matroid

namespace TauCeti.Examples

section Geometric

variable {K V P : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [AddTorsor V P]

/-! ### The lattices are geometric -/

example (S : Set V) [Finite S] : Finite (linearMatroidOn K S).Flat := inferInstance
example (S : Set V) : IsUpperModularLattice (linearMatroidOn K S).Flat := inferInstance
example (S : Set V) : IsAtomistic (linearMatroidOn K S).Flat := inferInstance

example (S : Set P) [Finite S] : Finite (affineMatroidOn K S).Flat := inferInstance
example (S : Set P) : IsUpperModularLattice (affineMatroidOn K S).Flat := inferInstance
example (S : Set P) : IsAtomistic (affineMatroidOn K S).Flat := inferInstance

/-- The lattice of flats of the linear matroid of the inclusion of `S` is `L(S)`. -/
noncomputable example (S : Set V) :
    (linearMatroid K ((↑) : S → V)).Flat ≃o (linearMatroidOn K S).Flat :=
  (isLinearMatroid_linearMatroid K _).flatOrderIsoLinearMatroidOn Subtype.range_coe

/-- The set `{(1, 0)}` is not a flat of `{(1, 0), (2, 0)}`: the line through `(1, 0)` contains
`(2, 0)`, which is a different vector in every characteristic, and is zero in characteristic `2`. -/
example : ¬ (linearMatroidOn K {((1 : K), (0 : K)), (2, 0)}).IsFlat {(1, 0)} := by
  rw [isFlat_linearMatroidOn_iff_eq_inter_span]
  intro h
  have h2 : ((2 : K), (0 : K)) ∈ ({(1, 0)} : Set (K × K)) := by
    rw [h]
    exact ⟨by simp, Submodule.mem_span_singleton.2 ⟨2, by simp⟩⟩
  have h2 : (1 : K) + 1 = 1 := by simpa [one_add_one_eq_two] using h2
  simp at h2

end Geometric

/-! ### Counting flats -/

section Uniform

variable (K : Type*) [DivisionRing K]

/-- The vectors `(1, 0)`, `(0, 1)` and `(1, 1)`. -/
def threeVectors : Fin 3 → K × K := ![(1, 0), (0, 1), (1, 1)]

/-- The flats of the three vectors `(1, 0)`, `(0, 1)`, `(1, 1)` are the sets that contain all of
them as soon as they contain two. -/
theorem isFlat_threeVectors_iff (F : Finset (Fin 3)) :
    (linearMatroid K (threeVectors K)).IsFlat F ↔ (2 ≤ F.card → F = Finset.univ) := by
  have h := isLinearMatroid_linearMatroid K (threeVectors K)
  refine ⟨fun hF ↦ ?_, fun hF ↦ h.isFlat_of_forall_exists_linearMap fun i hi ↦ ?_⟩
  · obtain ⟨U, hU⟩ := h.isFlat_iff.1 hF
    have hmem (i : Fin 3) : i ∈ F ↔ threeVectors K i ∈ U := by
      rw [← Finset.mem_coe, hU, mem_preimage, SetLike.mem_coe]
    -- Each of the three vectors is the sum or the difference of the other two.
    have h2 : 0 ∈ F → 1 ∈ F → 2 ∈ F := by
      simp only [hmem]
      exact fun h0 h1 ↦ by simpa [threeVectors] using U.add_mem h0 h1
    have h1 : 0 ∈ F → 2 ∈ F → 1 ∈ F := by
      simp only [hmem]
      exact fun h0 h2 ↦ by simpa [threeVectors] using U.sub_mem h2 h0
    have h0 : 1 ∈ F → 2 ∈ F → 0 ∈ F := by
      simp only [hmem]
      exact fun h1 h2 ↦ by simpa [threeVectors] using U.sub_mem h2 h1
    clear hF hU hmem
    revert F
    decide
  · -- The form `g k` vanishes on the vector `k` and on no other.
    let g : Fin 3 → (K × K →ₗ[K] K) :=
      ![.snd K K K, .fst K K K, .fst K K K - .snd K K K]
    have hg (k j : Fin 3) : g k (threeVectors K j) = 0 ↔ j = k := by
      fin_cases k <;> fin_cases j <;> simp [g, threeVectors]
    obtain ⟨k, hki, hk⟩ : ∃ k, i ≠ k ∧ ∀ j ∈ F, j = k := by
      clear h hg
      revert i F
      decide
    exact ⟨g k, fun j hj ↦ (hg k j).2 (hk j hj), (hg k i).not.2 hki⟩

/-- The vectors `(1, 0)`, `(0, 1)` and `(1, 1)` have five flats, over every division ring. -/
example : Nat.card (linearMatroidOn K (range (threeVectors K))).Flat = 5 := by
  rw [← Nat.card_congr ((isLinearMatroid_linearMatroid K (threeVectors K)
    ).flatOrderIsoLinearMatroidOn rfl).toEquiv,
    Flat.natCard_eq_card_filter _ (isFlat_threeVectors_iff K)]
  decide

end Uniform

/-- The points `a = (0, 0)`, `b = (1, 0)`, `c = (2, 0)` on a line, and `d = (0, 1)` off it. -/
def fourPoints : Fin 4 → ℚ × ℚ := ![(0, 0), (1, 0), (2, 0), (0, 1)]

/-- The flats of the affine matroid of the four points are the sets that contain all of the
collinear points `a`, `b`, `c` as soon as they contain two of them. -/
theorem isFlat_fourPoints_iff (F : Finset (Fin 4)) :
    (linearMatroid ℚ fun i ↦ Homogenization.ofPoint (R := ℚ) (fourPoints i)).IsFlat F ↔
      (2 ≤ (F ∩ {0, 1, 2}).card → {0, 1, 2} ⊆ F) := by
  have h := isLinearMatroid_linearMatroid ℚ fun i ↦
    Homogenization.ofPoint (R := ℚ) (fourPoints i)
  refine ⟨fun hF ↦ ?_, fun hF ↦
    (isLinearMatroid_ofPoint_iff.1 h).isFlat_of_forall_exists_linearMap fun i hi ↦ ?_⟩
  · obtain ⟨U, hU⟩ := h.isFlat_ofPoint_iff.1 hF
    have hmem (i : Fin 4) : i ∈ F ↔ fourPoints i ∈ U := by
      rw [← Finset.mem_coe, hU, mem_preimage, SetLike.mem_coe]
    -- Each of the three collinear points lies on the line through the other two.
    have h2 : 0 ∈ F → 1 ∈ F → 2 ∈ F := by
      simp only [hmem]
      exact fun h0 h1 ↦ by
        simpa [fourPoints, AffineMap.lineMap_apply] using AffineMap.lineMap_mem (2 : ℚ) h0 h1
    have h1 : 0 ∈ F → 2 ∈ F → 1 ∈ F := by
      simp only [hmem]
      exact fun h0 h2 ↦ by
        simpa [fourPoints, AffineMap.lineMap_apply] using AffineMap.lineMap_mem (1 / 2 : ℚ) h0 h2
    have h0 : 1 ∈ F → 2 ∈ F → 0 ∈ F := by
      simp only [hmem]
      exact fun h1 h2 ↦ by
        have := AffineMap.lineMap_mem (-1 : ℚ) h1 h2
        norm_num [fourPoints, AffineMap.lineMap_apply] at this ⊢
        exact this
    clear hF hU hmem h
    revert F
    decide
  · -- The form `g k` vanishes on the line `ad`, `bd`, `cd`, `abc` respectively.
    let x : (ℚ × ℚ) × ℚ →ₗ[ℚ] ℚ := .fst ℚ ℚ ℚ ∘ₗ .fst ℚ (ℚ × ℚ) ℚ
    let y : (ℚ × ℚ) × ℚ →ₗ[ℚ] ℚ := .snd ℚ ℚ ℚ ∘ₗ .fst ℚ (ℚ × ℚ) ℚ
    let z : (ℚ × ℚ) × ℚ →ₗ[ℚ] ℚ := .snd ℚ (ℚ × ℚ) ℚ
    let g : Fin 4 → ((ℚ × ℚ) × ℚ →ₗ[ℚ] ℚ) := ![x, x + y - z, x + (2 : ℚ) • y - (2 : ℚ) • z, y]
    let line : Fin 4 → Finset (Fin 4) := ![{0, 3}, {1, 3}, {2, 3}, {0, 1, 2}]
    have hg (k j : Fin 4) : g k (fourPoints j, 1) = 0 ↔ j ∈ line k := by
      fin_cases k <;> fin_cases j <;> norm_num [g, x, y, z, line, fourPoints]
    obtain ⟨k, hki, hk⟩ : ∃ k, i ∉ line k ∧ ∀ j ∈ F, j ∈ line k := by
      clear h hg
      revert i F
      decide
    exact ⟨g k, fun j hj ↦ (hg k j).2 (hk j hj), (hg k i).not.2 hki⟩

/-- Three collinear points and a point off their line have ten affine flats: `∅`, the four points,
the lines `ad`, `bd`, `cd`, `abc`, and the whole set. -/
example : Nat.card (affineMatroidOn ℚ (range fourPoints)).Flat = 10 := by
  rw [← Nat.card_congr ((isLinearMatroid_linearMatroid ℚ fun i ↦
    Homogenization.ofPoint (R := ℚ) (fourPoints i)).flatOrderIsoAffineMatroidOn rfl).toEquiv,
    Flat.natCard_eq_card_filter _ isFlat_fourPoints_iff]
  decide

end TauCeti.Examples
