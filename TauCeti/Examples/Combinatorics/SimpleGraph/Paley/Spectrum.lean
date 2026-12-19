/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Paley.Eigenvectors
public import TauCeti.Combinatorics.SimpleGraph.Paley.Spectrum
public import TauCeti.Examples.Combinatorics.SimpleGraph.Paley.Basic
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Examples of the spectrum of Paley graphs

The adjacency spectrum of small Paley graphs, read off `TauCeti.adjEigenvalues_paleyGraph`, and
the eigenvalues of the additive characters, read off `TauCeti.adjMatrix_mulVec_stdAddChar`.

* For `q = 9` and `q = 25` the eigenvalues are integers: `4, 1, -2` and `12, 2, -3`. For `q = 5`
  the sorted spectrum `2, (√5 - 1)/2, (√5 - 1)/2, -(√5 + 1)/2, -(√5 + 1)/2` has sum `0`, the trace
  of the adjacency matrix, and sum of squares `10`, twice the number of edges.
* The quadratic Gauss sum is `3` over `𝔽₉`, `-5` over `𝔽₂₅`, `7` over `𝔽₄₉` and `-9` over `𝔽₈₁`,
  so its sign is not always `+1`. Accordingly the character `x ↦ ψ(a x)` has eigenvalue `1` or `-2`
  over `𝔽₉`, `-3` or `2` over `𝔽₂₅`, `3` or `-4` over `𝔽₄₉` and `-5` or `4` over `𝔽₈₁`, as `a` is
  a nonzero square or not.
* Primality of `p` in `q = p ^ f` is needed for the sign: `paleySign 25 1 = 1`, while the sign for
  `𝔽₂₅` is `paleySign 5 2 = -1`.
* Over `𝔽₃` the Paley graph is the triangle, with largest eigenvalue `2`, not `(q - 1)/2 = 1`.
-/

public section

open Finset SimpleGraph TauCeti TauCeti.FiniteField

namespace TauCeti.PaleyExample

/-! ### The sorted spectrum -/

-- Over `𝔽₉` the sorted spectrum is `4, 1, 1, 1, 1, -2, -2, -2, -2`.
example (i : Fin (Fintype.card F9)) :
    (paleyGraph F9).adjEigenvalues i =
      if (i : ℕ) = 0 then 4 else if (i : ℕ) ≤ 4 then 1 else -2 := by
  have hq : Nat.card F9 = 9 := Nat.card_eq_fintype_card.trans card_F9
  rw [adjEigenvalues_paleyGraph (hq ▸ rfl), hq]
  norm_num

-- Over `𝔽₂₅` the sorted spectrum is `12`, then `2` twelve times and `-3` twelve times.
example [Fintype (GaloisField 5 2)] [DecidableEq (GaloisField 5 2)]
    (i : Fin (Fintype.card (GaloisField 5 2))) :
    (paleyGraph (GaloisField 5 2)).adjEigenvalues i =
      if (i : ℕ) = 0 then 12 else if (i : ℕ) ≤ 12 then 2 else -3 := by
  have hq := GaloisField.card 5 2 two_ne_zero
  rw [adjEigenvalues_paleyGraph (hq ▸ rfl), hq]
  norm_num

-- Over `𝔽₁₃` the eigenvalues other than the degree `6` are `(√13 - 1)/2` and `-(√13 + 1)/2`.
example (i : Fin (Fintype.card (ZMod 13))) :
    (paleyGraph (ZMod 13)).adjEigenvalues i =
      if (i : ℕ) = 0 then 6 else if (i : ℕ) ≤ 6 then (√13 - 1) / 2 else -(√13 + 1) / 2 := by
  rw [adjEigenvalues_paleyGraph (by simp), Nat.card_zmod]
  norm_num

-- Over `𝔽₅` the sorted eigenvalues sum to `0`, the trace of the adjacency matrix.
example : ∑ i, (paleyGraph (ZMod 5)).adjEigenvalues i = 0 := by
  simp only [adjEigenvalues_paleyGraph (F := ZMod 5) (by simp), Nat.card_zmod]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ if i = 0 then _ else if i ≤ (5 - 1) / 2 then _ else _),
    ZMod.card]
  simp [Finset.sum_range_succ]
  ring

-- Over `𝔽₅` the squares of the sorted eigenvalues sum to `10`, twice the number of edges.
example : ∑ i, (paleyGraph (ZMod 5)).adjEigenvalues i ^ 2 = 10 := by
  simp only [adjEigenvalues_paleyGraph (F := ZMod 5) (by simp), Nat.card_zmod]
  rw [Fin.sum_univ_eq_sum_range
    (fun i ↦ (if i = 0 then _ else if i ≤ (5 - 1) / 2 then _ else _) ^ 2), ZMod.card]
  simp [Finset.sum_range_succ]
  ring_nf
  norm_num

-- The hypothesis `q ≡ 1 (mod 4)` is needed: over `𝔽₃` the Paley graph is the triangle, whose
-- largest eigenvalue is `2`, while `(q - 1)/2 = 1`.
example : (paleyGraph (ZMod 3)).largestEigenvalue = 2 := by
  have h3 : paleyGraph (ZMod 3) = ⊤ := paleyGraph_eq_top (by decide)
  simp only [h3]
  rw [largestEigenvalue_top, ZMod.card]
  norm_num

/-! ### Characters as eigenvectors -/

section Characters

attribute [local instance] Fintype.ofFinite

-- The quadratic Gauss sum is `3` over `𝔽₉`, `-5` over `𝔽₂₅`, `7` over `𝔽₄₉` and `-9` over `𝔽₈₁`.
example [DecidableEq (GaloisField 3 2)] :
    ((quadraticChar (GaloisField 3 2)).ringHomComp (Int.castRingHom ℂ)).gauss = 3 := by
  have hq := GaloisField.card 3 2 two_ne_zero
  rw [gauss_quadraticChar_eq_paleySign_mul_sqrt (hq ▸ rfl) hq, hq]
  norm_num [paleySign_def]

example [DecidableEq (GaloisField 5 2)] :
    ((quadraticChar (GaloisField 5 2)).ringHomComp (Int.castRingHom ℂ)).gauss = -5 := by
  have hq := GaloisField.card 5 2 two_ne_zero
  rw [gauss_quadraticChar_eq_paleySign_mul_sqrt (hq ▸ rfl) hq, hq]
  norm_num [paleySign_def]

example [DecidableEq (GaloisField 7 2)] :
    ((quadraticChar (GaloisField 7 2)).ringHomComp (Int.castRingHom ℂ)).gauss = 7 := by
  have hq := GaloisField.card 7 2 two_ne_zero
  rw [gauss_quadraticChar_eq_paleySign_mul_sqrt (hq ▸ rfl) hq, hq]
  norm_num [paleySign_def]

example [DecidableEq (GaloisField 3 4)] :
    ((quadraticChar (GaloisField 3 4)).ringHomComp (Int.castRingHom ℂ)).gauss = -9 := by
  have hq := GaloisField.card 3 4 four_ne_zero
  rw [gauss_quadraticChar_eq_paleySign_mul_sqrt (hq ▸ rfl) hq, hq]
  norm_num [paleySign_def]

-- Over `𝔽₉` the character `x ↦ ψ(a x)` has eigenvalue `1` for a nonzero square `a`, and `-2`
-- otherwise.
example [DecidableEq (GaloisField 3 2)] {a : GaloisField 3 2} (ha : IsSquare a) (ha₀ : a ≠ 0) :
    ((paleyGraph _).adjMatrix ℂ).mulVec (fun x ↦ stdAddChar _ (a * x)) =
      (1 : ℂ) • fun x ↦ stdAddChar _ (a * x) := by
  have hq := GaloisField.card 3 2 two_ne_zero
  rw [adjMatrix_mulVec_stdAddChar (hq ▸ rfl) hq ha₀, hq,
    (quadraticChar_one_iff_isSquare ha₀).2 ha]
  norm_num [paleySign_def]

example [DecidableEq (GaloisField 3 2)] {a : GaloisField 3 2} (ha : ¬IsSquare a) :
    ((paleyGraph _).adjMatrix ℂ).mulVec (fun x ↦ stdAddChar _ (a * x)) =
      (-2 : ℂ) • fun x ↦ stdAddChar _ (a * x) := by
  have hq := GaloisField.card 3 2 two_ne_zero
  rw [adjMatrix_mulVec_stdAddChar (hq ▸ rfl) hq (by rintro rfl; exact ha .zero), hq,
    quadraticChar_neg_one_iff_not_isSquare.2 ha]
  norm_num [paleySign_def]

-- Over `𝔽₂₅` the eigenvalues are `-3` for a nonzero square `a` and `2` otherwise: the sign of the
-- Gauss sum is `-1`.
example [DecidableEq (GaloisField 5 2)] {a : GaloisField 5 2} (ha : IsSquare a) (ha₀ : a ≠ 0) :
    ((paleyGraph _).adjMatrix ℂ).mulVec (fun x ↦ stdAddChar _ (a * x)) =
      (-3 : ℂ) • fun x ↦ stdAddChar _ (a * x) := by
  have hq := GaloisField.card 5 2 two_ne_zero
  rw [adjMatrix_mulVec_stdAddChar (hq ▸ rfl) hq ha₀, hq,
    (quadraticChar_one_iff_isSquare ha₀).2 ha]
  norm_num [paleySign_def]

example [DecidableEq (GaloisField 5 2)] {a : GaloisField 5 2} (ha : ¬IsSquare a) :
    ((paleyGraph _).adjMatrix ℂ).mulVec (fun x ↦ stdAddChar _ (a * x)) =
      (2 : ℂ) • fun x ↦ stdAddChar _ (a * x) := by
  have hq := GaloisField.card 5 2 two_ne_zero
  rw [adjMatrix_mulVec_stdAddChar (hq ▸ rfl) hq (by rintro rfl; exact ha .zero), hq,
    quadraticChar_neg_one_iff_not_isSquare.2 ha]
  norm_num [paleySign_def]

-- Over `𝔽₄₉` the eigenvalues are `3` and `-4`.
example [DecidableEq (GaloisField 7 2)] {a : GaloisField 7 2} (ha : IsSquare a) (ha₀ : a ≠ 0) :
    ((paleyGraph _).adjMatrix ℂ).mulVec (fun x ↦ stdAddChar _ (a * x)) =
      (3 : ℂ) • fun x ↦ stdAddChar _ (a * x) := by
  have hq := GaloisField.card 7 2 two_ne_zero
  rw [adjMatrix_mulVec_stdAddChar (hq ▸ rfl) hq ha₀, hq,
    (quadraticChar_one_iff_isSquare ha₀).2 ha]
  norm_num [paleySign_def]

example [DecidableEq (GaloisField 7 2)] {a : GaloisField 7 2} (ha : ¬IsSquare a) :
    ((paleyGraph _).adjMatrix ℂ).mulVec (fun x ↦ stdAddChar _ (a * x)) =
      (-4 : ℂ) • fun x ↦ stdAddChar _ (a * x) := by
  have hq := GaloisField.card 7 2 two_ne_zero
  rw [adjMatrix_mulVec_stdAddChar (hq ▸ rfl) hq (by rintro rfl; exact ha .zero), hq,
    quadraticChar_neg_one_iff_not_isSquare.2 ha]
  norm_num [paleySign_def]

-- Over `𝔽₈₁` the eigenvalues are `-5` and `4`.
example [DecidableEq (GaloisField 3 4)] {a : GaloisField 3 4} (ha : IsSquare a) (ha₀ : a ≠ 0) :
    ((paleyGraph _).adjMatrix ℂ).mulVec (fun x ↦ stdAddChar _ (a * x)) =
      (-5 : ℂ) • fun x ↦ stdAddChar _ (a * x) := by
  have hq := GaloisField.card 3 4 four_ne_zero
  rw [adjMatrix_mulVec_stdAddChar (hq ▸ rfl) hq ha₀, hq,
    (quadraticChar_one_iff_isSquare ha₀).2 ha]
  norm_num [paleySign_def]

example [DecidableEq (GaloisField 3 4)] {a : GaloisField 3 4} (ha : ¬IsSquare a) :
    ((paleyGraph _).adjMatrix ℂ).mulVec (fun x ↦ stdAddChar _ (a * x)) =
      (4 : ℂ) • fun x ↦ stdAddChar _ (a * x) := by
  have hq := GaloisField.card 3 4 four_ne_zero
  rw [adjMatrix_mulVec_stdAddChar (hq ▸ rfl) hq (by rintro rfl; exact ha .zero), hq,
    quadraticChar_neg_one_iff_not_isSquare.2 ha]
  norm_num [paleySign_def]

end Characters

-- Over `𝔽₅` the character `x ↦ ψ(x)` has eigenvalue `(√5 - 1)/2 = 2 cos(2π/5)`.
example : ((paleyGraph (ZMod 5)).adjMatrix ℂ).mulVec (fun x ↦ stdAddChar _ (1 * x)) =
    (((√5 : ℂ) - 1) / 2) • fun x ↦ stdAddChar _ (1 * x) := by
  have h := adjMatrix_mulVec_stdAddChar (F := ZMod 5) (p := 5) (f := 1) (by simp) (by simp)
    one_ne_zero
  rw [map_one, Nat.card_zmod] at h
  convert h using 3
  norm_num [paleySign_def]

-- Primality of `p` is needed for the sign: `paleySign 25 1 = 1`, while the Gauss sum of `𝔽₂₅` has
-- sign `paleySign 5 2 = -1`.
example : paleySign 25 1 = 1 ∧ paleySign 5 2 = -1 := by
  simp [paleySign_def]

end TauCeti.PaleyExample
