/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Iterated Frobenius kernel chains for matrices

Given a matrix relation `Q * B.map i = ρ * Q.map φA` over a semiring `A` and a reduction
`π : A →+* F` into a commutative ring `F` intertwining `φA` with a `q`-th-power Frobenius
endomorphism `frob`, this module builds an iterated `q`-th-power kernel chain for `Q.map π`
(`Matrix.exists_dvd_pow_and_mulVec_mulVec_pow_eq_zero`).

Starting from a kernel vector `a` of `Q.map π`, each step produces a matrix `C` over `S` that
carries the Frobenius-twisted vector `a ^ q ^ n` back into the kernel of `Q.map π`, while its
determinant is controlled by dividing a power of `π (i B.det) * k`. The free scalar `k : F`
lets callers absorb an extra normalizing factor into the common divisibility bound. This is used
in period-matrix frame arguments to propagate a nontrivial kernel vector modulo `p` along iterated
Frobenius twists and deduce non-divisibility of determinants.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicHodge/Kisin/PeriodMatrixFrame.lean` (`exists_dvd_pow_and_mulVec_pow_eq_zero`).
-/

public section

namespace Matrix

/-- Given `Q * B.map i = ρ * Q.map φA` and a reduction `π : A →+* F` intertwining `φA` with a
`q`-th-power endomorphism `frob`, every kernel vector `a` of `Q.map π` generates an iterated
kernel chain: for each `n : ℕ` and any scaling factor `k : F`, there is a matrix `C` over `S`
carrying the Frobenius-twisted vector `a ^ q ^ n` back into the kernel of `Q.map π` whose
determinant satisfies `π (i B.det) * k * π (i C.det) ∣ (π (i B.det) * k) ^ q ^ n`. -/
theorem exists_dvd_pow_and_mulVec_mulVec_pow_eq_zero {d A S F : Type*} [Fintype d] [DecidableEq d]
    [Semiring A] [CommRing S] [CommRing F] {i : S →+* A} {π : A →+* F} {φA : A →+* A}
    {frob : F →+* F} {q : ℕ} (hfrob : ∀ x : F, frob x = x ^ q)
    (hπ : ∀ x : A, π (φA x) = frob (π x)) {Q ρ : Matrix d d A} {B : Matrix d d S} {a : d → F}
    (hφ : Q * B.map i = ρ * Q.map φA) (ha : Q.map π *ᵥ a = 0) (k : F) (n : ℕ) :
    ∃ C : Matrix d d S,
      π (i B.det) * k * π (i C.det) ∣ (π (i B.det) * k) ^ q ^ n ∧
      Q.map π *ᵥ (C.map (π.comp i) *ᵥ a ^ q ^ n) = 0 := by
  rcases lt_trichotomy q 1 with hq0 | rfl | hq
  · have h01 : (0 : F) = 1 := by
      simpa [Nat.lt_one_iff.mp hq0] using (map_zero frob).symm.trans (hfrob 0)
    have : Subsingleton F := subsingleton_of_zero_eq_one h01
    exact ⟨1, ⟨0, Subsingleton.elim _ _⟩, Subsingleton.elim _ _⟩
  · exact ⟨1, by simp, by simpa using ha⟩
  set R : S →+* F := π.comp i
  set K : F := R B.det * k
  have hmap_mulVec (M : Matrix d d F) (v : d → F) :
      M.map frob *ᵥ (frob ∘ v) = frob ∘ (M *ᵥ v) :=
    funext fun r ↦ (frob.map_mulVec M v r).symm
  induction n with
  | zero => exact ⟨1, by simp, by simpa [pow_one] using ha⟩
  | succ n ih =>
    obtain ⟨C, hCK, hCa⟩ := ih
    let Cq : Matrix d d S := Matrix.of fun r c ↦ C r c ^ q
    have hmap : Cq.map R = (C.map R).map frob :=
      Matrix.ext fun r c ↦ by simp [Cq, map_pow, hfrob]
    have hmul : Q.map π *ᵥ ((B * Cq).map R *ᵥ a ^ q ^ (n + 1)) = 0 := by
      have hQB : Q.map π * B.map R = ρ.map π * (Q.map π).map frob := by
        have h := congrArg (Matrix.map · π) hφ
        simp only [Matrix.map_mul, Matrix.map_map] at h
        exact h.trans (by congr 1; ext r c; exact hπ (Q r c))
      have ha_pow : a ^ q ^ (n + 1) = frob ∘ (a ^ q ^ n) :=
        funext fun r ↦ by simp [hfrob, pow_succ, pow_mul]
      calc Q.map π *ᵥ ((B * Cq).map R *ᵥ a ^ q ^ (n + 1))
          = (Q.map π * B.map R) *ᵥ ((C.map R).map frob *ᵥ (frob ∘ (a ^ q ^ n))) := by
            rw [Matrix.map_mul, hmap, ha_pow, mulVec_mulVec, ← Matrix.mul_assoc, ← mulVec_mulVec]
        _ = ρ.map π *ᵥ ((Q.map π).map frob *ᵥ (frob ∘ (C.map R *ᵥ a ^ q ^ n))) := by
            rw [hQB, hmap_mulVec, ← mulVec_mulVec]
        _ = ρ.map π *ᵥ (frob ∘ (Q.map π *ᵥ (C.map R *ᵥ a ^ q ^ n))) := by rw [hmap_mulVec]
        _ = 0 := by rw [hCa]; simp [Function.comp_def, ← Pi.zero_def]
    refine ⟨B * Cq, ?_, hmul⟩
    have hdetC : π (i Cq.det) = (R C.det) ^ q := by
      calc π (i Cq.det) = (Cq.map R).det := by simpa [R] using R.map_det Cq
        _ = ((C.map R).map frob).det := congrArg Matrix.det hmap
        _ = frob (C.map R).det := by simpa using (frob.map_det (C.map R)).symm
        _ = frob (R C.det) := by simpa using congrArg frob (R.map_det C).symm
        _ = (R C.det) ^ q := hfrob _
    rw [det_mul, map_mul, map_mul, hdetC, pow_succ, pow_mul, ← mul_assoc]
    have h1 : K * R B.det ∣ K ^ q :=
      (mul_dvd_mul_left K (dvd_mul_right (R B.det) k)).trans (by rw [← sq]; exact pow_dvd_pow K hq)
    exact (mul_dvd_mul h1 dvd_rfl).trans (by rw [← mul_pow]; exact pow_dvd_pow_of_dvd hCK q)

end Matrix
