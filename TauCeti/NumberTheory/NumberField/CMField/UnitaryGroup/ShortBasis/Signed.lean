/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Different
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PointLattice
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ShortBasis
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SuccessiveMinima

/-!
# Covering and short bases for frames of any signs

Let `V` be a Hermitian space over a CM field `E` with an adelic frame of any signs, `Λ_V` its
rational lattice, `λ(V)` its first minimum (truncated at one) and `m = [E : ℚ] · n` the real
dimension of its archimedean coordinate space. Let `N ≥ 1` be an integer in the different of `E`.

* Every point of the archimedean coordinate space lies within `m² N / (2 λ(V))` of the
  coordinates of a vector of `Λ_V` (`exists_mem_lattice_norm_sub_archCoords_le`).
* `Λ_V` contains a basis of `E^n` over `E` of vectors of length at most `m N / (2 λ(V))`
  (`exists_basis_mem_lattice_vectorLength_le`).

For signs `(1, …, 1)`, `exists_basis_mem_lattice_norm_traceCoords_sq_le` gives a bound that does
not depend on the frame.

## Proof outline

In trace coordinates the Euclidean dual of `Λ_V` is the signed image of its trace dual. The
integer `N` carries the trace dual into the Hermitian dual, which lies in `Λ_V`. So nonzero dual
vectors have length at least `√2 λ(V) / N` (`le_norm_of_mem_dual_map_traceCoords_lattice`), and
Euclidean transference bounds every successive minimum of `Λ_V` by `m N / (√2 λ(V))`
(`successiveMin_map_traceCoords_lattice_le`). Short bases then come from a real basis attaining
the minima, and covering from rounding coordinates in that basis.

These are `New.Space.exists_norm_sub_archCoords_le` and `New.Space.exists_short_basis` in
`src/Lib/Adelic/Reduction/FirstMinimumShortBases.lean` of
[leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c6/src/Lib/Adelic/Reduction/FirstMinimumShortBases.lean)
at `bc0e48a9c6` (Apache 2.0, descended from lsernau/grh-lean). There the covering comes from a
transference argument by induction on the dimension, with the lattice scaled by `2 / N`; here the
existing Gaussian transference bounds the last minimum instead.
-/

public section

open Module NumberField

namespace TauCeti.FramedHermitianSpace

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  {s : ι → ℤˣ} (V : FramedHermitianSpace E s) {N : ℕ}

/-- **Covering by the lattice of a frame of any signs.** If a positive integer `N` lies in the
different of `E`, every point `u` of the archimedean coordinate space lies within
`([E : ℚ] · n)² · N / (2 λ(V))` of the archimedean coordinates of some vector of `Λ_V`, where `n`
is the rank. -/
theorem exists_mem_lattice_norm_sub_archCoords_le (hN : N ≠ 0)
    (hNd : (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E)) (u : EuclideanSpace ℂ (ι × InfinitePlace E)) :
    ∃ a ∈ V.lattice, ‖u - V.archCoords a‖ ≤
      (finrank ℚ E * Fintype.card ι) ^ 2 * N / (2 * V.firstMinimum) := by
  have hmin := V.firstMinimum_pos
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨0, zero_mem _, ?_⟩
    rw [Subsingleton.elim u (V.archCoords 0), sub_self, norm_zero]
    positivity
  set A := (V.lattice.restrictScalars ℤ).map (V.traceCoords.restrictScalars ℤ)
  have hdim := V.finrank_euclideanSpace_eq_finrank_mul_card
  have hm : 0 < finrank ℝ (EuclideanSpace ℂ (ι × InfinitePlace E)) := by
    rw [hdim]
    exact Nat.mul_pos finrank_pos Fintype.card_pos
  obtain ⟨_, ⟨a, ha, rfl⟩, hux⟩ :=
    A.exists_mem_norm_sub_le_finrank_mul_successiveMin_last hm ((√2 : ℝ) • u)
  refine ⟨a, ha, ?_⟩
  have hlast := V.successiveMin_map_traceCoords_lattice_le hN hNd ⟨_, Nat.sub_one_lt hm.ne'⟩
  rw [LinearMap.restrictScalars_apply, traceCoords_apply, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hux
  have hux' := hux.trans (mul_le_mul_of_nonneg_left hlast (Nat.cast_nonneg _))
  rw [hdim, Nat.cast_mul] at hux'
  have h2 : (0 : ℝ) < √2 := by positivity
  rw [← le_div_iff₀' h2] at hux'
  refine hux'.trans (le_of_eq ?_)
  field_simp
  rw [Real.sq_sqrt zero_le_two]

/-- **Short bases for frames of any signs.** If a positive integer `N` lies in the different of
`E`, then `Λ_V` contains a basis of `E^n` over `E` whose vectors have length at most
`[E : ℚ] · n · N / (2 λ(V))`, where `n` is the rank. The vectors need not form a basis over the
ring of integers. -/
theorem exists_basis_mem_lattice_vectorLength_le (hN : N ≠ 0)
    (hNd : (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E)) :
    ∃ b : Basis ι E (ι → E), ∀ i, b i ∈ V.lattice ∧
      V.vectorLength (b i) ≤ finrank ℚ E * Fintype.card ι * N / (2 * V.firstMinimum) := by
  have hmin := V.firstMinimum_pos
  let R : ℝ := finrank ℚ E * Fintype.card ι * N / (√2 * V.firstMinimum)
  obtain ⟨b, hb⟩ := V.exists_basis_traceCoords_sq_le_of_minima V.lattice (B := R ^ 2) fun i ↦
    pow_le_pow_left₀ (ZLattice.successiveMin_nonneg _ _ _)
      (V.successiveMin_map_traceCoords_lattice_le hN hNd i) 2
  refine ⟨b, fun i ↦ ⟨(hb i).1, ?_⟩⟩
  have hR : 0 ≤ R := by positivity
  have h := (pow_le_pow_iff_left₀ (norm_nonneg _) hR two_ne_zero).mp (hb i).2
  rw [norm_traceCoords, ← le_div_iff₀' (by positivity)] at h
  refine h.trans (le_of_eq ?_)
  simp only [R]
  field_simp
  rw [Real.sq_sqrt zero_le_two]

end TauCeti.FramedHermitianSpace
