/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Paley.Eigenvectors
public import TauCeti.Combinatorics.SimpleGraph.Paley.Spectrum
public import TauCeti.Examples.Combinatorics.SimpleGraph.Paley.Basic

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

/-- `TauCeti.adjEigenvalues_paleyGraph` for a field with `q` elements and any `Fintype` and
`DecidableEq` instances on it. -/
theorem adjEigenvalues_paleyGraph_of_natCard_eq {F : Type*} [Field F] [inst : Fintype F]
    [DecidableEq F] {q : ℕ} (hq : Nat.card F = q) (h4 : q % 4 = 1) (i : Fin (Fintype.card F)) :
    (paleyGraph F).adjEigenvalues i =
      if (i : ℕ) = 0 then ((q : ℝ) - 1) / 2
      else if (i : ℕ) ≤ (q - 1) / 2 then (√q - 1) / 2 else -(√q + 1) / 2 := by
  -- Replace `inst` by the `Fintype` instance of `TauCeti.adjEigenvalues_paleyGraph`, built from a
  -- `Finite` instance that does not mention `inst`.
  have : Finite F := inferInstance
  obtain rfl : inst = Fintype.ofFinite F := Subsingleton.elim _ _
  subst hq
  exact adjEigenvalues_paleyGraph h4 i

-- Over `𝔽₉` the sorted spectrum is `4, 1, 1, 1, 1, -2, -2, -2, -2`.
example (i : Fin (Fintype.card F9)) :
    (paleyGraph F9).adjEigenvalues i =
      if (i : ℕ) = 0 then 4 else if (i : ℕ) ≤ 4 then 1 else -2 := by
  rw [adjEigenvalues_paleyGraph_of_natCard_eq (Nat.card_eq_fintype_card.trans card_F9) rfl,
    show √((9 : ℕ) : ℝ) = 3 by
      rw [show ((9 : ℕ) : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq zero_le_three]]
  norm_num

-- Over `𝔽₂₅` the sorted spectrum is `12`, then `2` twelve times and `-3` twelve times.
example [Fintype (GaloisField 5 2)] [DecidableEq (GaloisField 5 2)]
    (i : Fin (Fintype.card (GaloisField 5 2))) :
    (paleyGraph (GaloisField 5 2)).adjEigenvalues i =
      if (i : ℕ) = 0 then 12 else if (i : ℕ) ≤ 12 then 2 else -3 := by
  rw [adjEigenvalues_paleyGraph_of_natCard_eq (GaloisField.card 5 2 two_ne_zero) rfl,
    show √((5 ^ 2 : ℕ) : ℝ) = 5 by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.sqrt_sq (by norm_num)]]
  norm_num

-- Over `𝔽₁₃` the eigenvalues other than the degree `6` are `(√13 - 1)/2` and `-(√13 + 1)/2`.
example (i : Fin (Fintype.card (ZMod 13))) :
    (paleyGraph (ZMod 13)).adjEigenvalues i =
      if (i : ℕ) = 0 then 6 else if (i : ℕ) ≤ 6 then (√13 - 1) / 2 else -(√13 + 1) / 2 := by
  rw [adjEigenvalues_paleyGraph_of_natCard_eq (Nat.card_zmod 13) rfl]
  norm_num

-- Over `𝔽₅` the sorted eigenvalues sum to `0`, the trace of the adjacency matrix.
example : ∑ i, (paleyGraph (ZMod 5)).adjEigenvalues i = 0 := by
  simp only [adjEigenvalues_paleyGraph_of_natCard_eq (Nat.card_zmod 5) rfl]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ if i = 0 then _ else if i ≤ (5 - 1) / 2 then _ else _),
    ZMod.card]
  simp [Finset.sum_range_succ]
  ring

-- Over `𝔽₅` the squares of the sorted eigenvalues sum to `10`, twice the number of edges.
example : ∑ i, (paleyGraph (ZMod 5)).adjEigenvalues i ^ 2 = 10 := by
  simp only [adjEigenvalues_paleyGraph_of_natCard_eq (Nat.card_zmod 5) rfl]
  rw [Fin.sum_univ_eq_sum_range
    (fun i ↦ (if i = 0 then _ else if i ≤ (5 - 1) / 2 then _ else _) ^ 2), ZMod.card]
  simp [Finset.sum_range_succ]
  ring_nf
  norm_num

-- The hypothesis `q ≡ 1 (mod 4)` is needed: over `𝔽₃` the Paley graph is the triangle, whose
-- largest eigenvalue is `2`, while `(q - 1)/2 = 1`.
example : (paleyGraph (ZMod 3)).largestEigenvalue = 2 := by
  have h3 : paleyGraph (ZMod 3) = ⊤ := paleyGraph_eq_top (by decide)
  have := largestEigenvalue_top (V := ZMod 3)
  rw [ZMod.card] at this
  convert this using 2
  norm_num

/-! ### Characters as eigenvectors -/

section Characters

attribute [local instance] Fintype.ofFinite

/-- For a field with `q = p ^ f = m ^ 2` elements, the Gauss sum of the quadratic character is
`paleySign p f * m`. -/
theorem gauss_quadraticChar_of_natCard_eq {F : Type*} [Field F] [Finite F] [DecidableEq F]
    {p f m : ℕ} [Fact p.Prime] (hq : Nat.card F = p ^ f) (hm : p ^ f = m ^ 2)
    (h4 : p ^ f % 4 = 1) :
    ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)).gauss = paleySign p f * m := by
  rw [gauss_quadraticChar_eq_paleySign_mul_sqrt (hq ▸ h4) hq, hq, hm, Nat.cast_pow,
    Real.sqrt_sq (Nat.cast_nonneg m), Complex.ofReal_natCast]

/-- For a field with `q = p ^ f = m ^ 2` elements and `a ≠ 0`, the character `x ↦ ψ(a x)` is an
eigenvector of the Paley graph with eigenvalue `(η(a) paleySign p f m - 1)/2`. -/
theorem adjMatrix_mulVec_stdAddChar_of_natCard_eq {F : Type*} [Field F] [Finite F]
    [DecidableEq F] {p f m : ℕ} [Fact p.Prime] (hq : Nat.card F = p ^ f) (hm : p ^ f = m ^ 2)
    (h4 : p ^ f % 4 = 1) {a : F} (ha : a ≠ 0) :
    ((paleyGraph F).adjMatrix ℂ).mulVec (fun x ↦ stdAddChar F (a * x)) =
      ((((quadraticChar F a : ℤ) : ℂ) * paleySign p f * m - 1) / 2) •
        fun x ↦ stdAddChar F (a * x) := by
  rw [adjMatrix_mulVec_stdAddChar (hq ▸ h4) hq ha, hq, hm, Nat.cast_pow,
    Real.sqrt_sq (Nat.cast_nonneg m), Complex.ofReal_natCast]

-- The quadratic Gauss sum is `3` over `𝔽₉`, `-5` over `𝔽₂₅`, `7` over `𝔽₄₉` and `-9` over `𝔽₈₁`.
example [DecidableEq (GaloisField 3 2)] :
    ((quadraticChar (GaloisField 3 2)).ringHomComp (Int.castRingHom ℂ)).gauss = 3 := by
  rw [gauss_quadraticChar_of_natCard_eq (m := 3) (GaloisField.card 3 2 two_ne_zero) rfl rfl]
  norm_num [paleySign_def]

example [DecidableEq (GaloisField 5 2)] :
    ((quadraticChar (GaloisField 5 2)).ringHomComp (Int.castRingHom ℂ)).gauss = -5 := by
  rw [gauss_quadraticChar_of_natCard_eq (m := 5) (GaloisField.card 5 2 two_ne_zero) rfl rfl]
  norm_num [paleySign_def]

example [DecidableEq (GaloisField 7 2)] :
    ((quadraticChar (GaloisField 7 2)).ringHomComp (Int.castRingHom ℂ)).gauss = 7 := by
  rw [gauss_quadraticChar_of_natCard_eq (m := 7) (GaloisField.card 7 2 two_ne_zero) rfl rfl]
  norm_num [paleySign_def]

example [DecidableEq (GaloisField 3 4)] :
    ((quadraticChar (GaloisField 3 4)).ringHomComp (Int.castRingHom ℂ)).gauss = -9 := by
  rw [gauss_quadraticChar_of_natCard_eq (m := 9) (GaloisField.card 3 4 four_ne_zero) rfl rfl]
  norm_num [paleySign_def]

-- Over `𝔽₉` the character `x ↦ ψ(a x)` has eigenvalue `1` for a nonzero square `a`, and `-2`
-- otherwise.
example [DecidableEq (GaloisField 3 2)] {a : GaloisField 3 2} (ha : IsSquare a) (ha₀ : a ≠ 0) :
    ((paleyGraph _).adjMatrix ℂ).mulVec (fun x ↦ stdAddChar _ (a * x)) =
      (1 : ℂ) • fun x ↦ stdAddChar _ (a * x) := by
  rw [adjMatrix_mulVec_stdAddChar_of_natCard_eq (m := 3) (GaloisField.card 3 2 two_ne_zero) rfl
    rfl ha₀, (quadraticChar_one_iff_isSquare ha₀).2 ha]
  norm_num [paleySign_def]

example [DecidableEq (GaloisField 3 2)] {a : GaloisField 3 2} (ha : ¬IsSquare a) :
    ((paleyGraph _).adjMatrix ℂ).mulVec (fun x ↦ stdAddChar _ (a * x)) =
      (-2 : ℂ) • fun x ↦ stdAddChar _ (a * x) := by
  rw [adjMatrix_mulVec_stdAddChar_of_natCard_eq (m := 3) (GaloisField.card 3 2 two_ne_zero) rfl
    rfl (by rintro rfl; exact ha .zero), quadraticChar_neg_one_iff_not_isSquare.2 ha]
  norm_num [paleySign_def]

-- Over `𝔽₂₅` the eigenvalues are `-3` for a nonzero square `a` and `2` otherwise: the sign of the
-- Gauss sum is `-1`.
example [DecidableEq (GaloisField 5 2)] {a : GaloisField 5 2} (ha : IsSquare a) (ha₀ : a ≠ 0) :
    ((paleyGraph _).adjMatrix ℂ).mulVec (fun x ↦ stdAddChar _ (a * x)) =
      (-3 : ℂ) • fun x ↦ stdAddChar _ (a * x) := by
  rw [adjMatrix_mulVec_stdAddChar_of_natCard_eq (m := 5) (GaloisField.card 5 2 two_ne_zero) rfl
    rfl ha₀, (quadraticChar_one_iff_isSquare ha₀).2 ha]
  norm_num [paleySign_def]

example [DecidableEq (GaloisField 5 2)] {a : GaloisField 5 2} (ha : ¬IsSquare a) :
    ((paleyGraph _).adjMatrix ℂ).mulVec (fun x ↦ stdAddChar _ (a * x)) =
      (2 : ℂ) • fun x ↦ stdAddChar _ (a * x) := by
  rw [adjMatrix_mulVec_stdAddChar_of_natCard_eq (m := 5) (GaloisField.card 5 2 two_ne_zero) rfl
    rfl (by rintro rfl; exact ha .zero), quadraticChar_neg_one_iff_not_isSquare.2 ha]
  norm_num [paleySign_def]

-- Over `𝔽₄₉` the eigenvalues are `3` and `-4`.
example [DecidableEq (GaloisField 7 2)] {a : GaloisField 7 2} (ha : IsSquare a) (ha₀ : a ≠ 0) :
    ((paleyGraph _).adjMatrix ℂ).mulVec (fun x ↦ stdAddChar _ (a * x)) =
      (3 : ℂ) • fun x ↦ stdAddChar _ (a * x) := by
  rw [adjMatrix_mulVec_stdAddChar_of_natCard_eq (m := 7) (GaloisField.card 7 2 two_ne_zero) rfl
    rfl ha₀, (quadraticChar_one_iff_isSquare ha₀).2 ha]
  norm_num [paleySign_def]

example [DecidableEq (GaloisField 7 2)] {a : GaloisField 7 2} (ha : ¬IsSquare a) :
    ((paleyGraph _).adjMatrix ℂ).mulVec (fun x ↦ stdAddChar _ (a * x)) =
      (-4 : ℂ) • fun x ↦ stdAddChar _ (a * x) := by
  rw [adjMatrix_mulVec_stdAddChar_of_natCard_eq (m := 7) (GaloisField.card 7 2 two_ne_zero) rfl
    rfl (by rintro rfl; exact ha .zero), quadraticChar_neg_one_iff_not_isSquare.2 ha]
  norm_num [paleySign_def]

-- Over `𝔽₈₁` the eigenvalues are `-5` and `4`.
example [DecidableEq (GaloisField 3 4)] {a : GaloisField 3 4} (ha : IsSquare a) (ha₀ : a ≠ 0) :
    ((paleyGraph _).adjMatrix ℂ).mulVec (fun x ↦ stdAddChar _ (a * x)) =
      (-5 : ℂ) • fun x ↦ stdAddChar _ (a * x) := by
  rw [adjMatrix_mulVec_stdAddChar_of_natCard_eq (m := 9) (GaloisField.card 3 4 four_ne_zero) rfl
    rfl ha₀, (quadraticChar_one_iff_isSquare ha₀).2 ha]
  norm_num [paleySign_def]

example [DecidableEq (GaloisField 3 4)] {a : GaloisField 3 4} (ha : ¬IsSquare a) :
    ((paleyGraph _).adjMatrix ℂ).mulVec (fun x ↦ stdAddChar _ (a * x)) =
      (4 : ℂ) • fun x ↦ stdAddChar _ (a * x) := by
  rw [adjMatrix_mulVec_stdAddChar_of_natCard_eq (m := 9) (GaloisField.card 3 4 four_ne_zero) rfl
    rfl (by rintro rfl; exact ha .zero), quadraticChar_neg_one_iff_not_isSquare.2 ha]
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
