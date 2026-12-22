/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Different
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.Hom
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FirstMinimum
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.MulVec
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ShortBasis.Signed

/-!
# The first minimum of a space of maps

Let `S` and `T` be hermitian spaces over a CM field `E` with adelic frames, on `n` and `n′`. A
rational `n′ × n` matrix `M`, read as the vector `vec Mᵀ` of the space of maps `Hom(S, T)`, maps the
lattice of `S` to that of `T` when `vec Mᵀ` is a lattice vector, and the length of `M y` is at most
the product of the lengths of `M` and `y`
(`TauCeti.FramedHermitianSpace.vectorLength_mulVec_le`).

A nonzero `M` does not kill all vectors of a basis of `E^n`. Applied to a basis of short vectors in
the lattice of `S`, this bounds the first minimum of `Hom(S, T)` from below by a constant times the
product of the first minima of `S` and `T`.

## Main results

* `TauCeti.FramedHermitianSpace.firstMinimum_mul_firstMinimum_le_hom`: if `S` has positive rank
  `n` and the positive integer `N` lies in the different of `E`, then
  `λ(S) λ(T) ≤ ([E : ℚ] · n · N / 2) λ(Hom(S, T))`.
* `TauCeti.FramedHermitianSpace.height_onHom_le`: under the same hypotheses, the same bound for the
  heights, `ht(x ↦ h x g⁻¹) ≤ ([E : ℚ] · n · N / 2) ht_S(g) ht_T(h)`.

## References

The bound follows `New.Rows.firstMinimum_mul_le_hom` in
`src/New/OneLift/ComparisonOperator/ThetaKernelEstimates.lean` of
leanprover-community/riemann-hypothesis at bc0e48a9c6 (Apache 2.0). There the constant is
`6 N (f n)² n′ n`, with `f = [E : ℚ] / 2`; here the length of `M y` is bounded through the Euclidean
norms of the matrices at the infinite places, without the factor `n′ n`, and the short basis is
that of `TauCeti.FramedHermitianSpace.exists_basis_mem_lattice_vectorLength_le`, so that the
constant is `f n N`.
-/

public section

open Matrix Module NumberField

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} (S : FramedHermitianSpace E s) (T : FramedHermitianSpace E s')

/-- **The first minimum of a space of maps.** If the positive integer `N` lies in the different of
`E` and `S` has positive rank `n`, then `λ(S) λ(T) ≤ ([E : ℚ] · n · N / 2) λ(Hom(S, T))`. -/
theorem firstMinimum_mul_firstMinimum_le_hom [Nonempty n] {N : ℕ} (hN : N ≠ 0)
    (hNd : (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E)) :
    S.firstMinimum * T.firstMinimum ≤
      finrank ℚ E * Fintype.card n * N / 2 * (S.hom T).firstMinimum := by
  set C : ℝ := finrank ℚ E * Fintype.card n * N / 2 with hC
  have hC_one : 1 ≤ C := by
    have h2 : (2 : ℝ) ≤ finrank ℚ E := by
      have h := IsTotallyComplex.finrank E
      have h_pos : 0 < finrank ℚ E := finrank_pos
      exact_mod_cast (by lia : 2 ≤ finrank ℚ E)
    have hn : (1 : ℝ) ≤ Fintype.card n := Nat.one_le_cast.2 Fintype.card_pos
    have hN' : (1 : ℝ) ≤ N := Nat.one_le_cast.2 (Nat.pos_of_ne_zero hN)
    rw [hC, le_div_iff₀ two_pos, one_mul]
    nlinarith [mul_le_mul hn hN' zero_le_one (zero_le_one.trans hn)]
  have hC_pos : 0 < C := zero_lt_one.trans_le hC_one
  have hS := S.firstMinimum_pos
  rw [← div_le_iff₀' hC_pos, le_firstMinimum_iff]
  refine ⟨(div_le_one hC_pos).2 ((mul_le_of_le_one_right hS.le
    T.firstMinimum_le_one).trans (S.firstMinimum_le_one.trans hC_one)), fun z hz hz_ne ↦ ?_⟩
  -- Every vector `z` is `vec Mᵀ` for the matrix `M` with entries `z (i, j)`, by definition.
  obtain ⟨M, rfl⟩ : ∃ M : Matrix n' n E, vec Mᵀ = z := ⟨of (Function.curry z), rfl⟩
  obtain ⟨b, hb⟩ := S.exists_basis_mem_lattice_vectorLength_le hN hNd
  -- As `M ≠ 0`, some vector of the short basis has a nonzero image, which is a vector of `Λ_T`.
  obtain ⟨j, hj⟩ : ∃ j, M *ᵥ b j ≠ 0 := by
    by_contra! h
    have hM : M.mulVecLin = 0 := b.ext h
    refine hz_ne ?_
    rw [← mulVecLin_zero, mulVecLin_injective.eq_iff] at hM
    simp [hM]
  rw [div_le_iff₀ hC_pos]
  calc S.firstMinimum * T.firstMinimum
    _ ≤ S.firstMinimum * ((S.hom T).vectorLength (vec Mᵀ) * (C / S.firstMinimum)) := by
      gcongr
      refine (T.firstMinimum_le_vectorLength (mulVec_mem_lattice hz (hb j).1) hj).trans
        ((S.vectorLength_mulVec_le T M (b j)).trans ?_)
      gcongr
      · exact vectorLength_nonneg _ _
      · exact (hb j).2.trans_eq (by rw [hC]; ring)
    _ = (S.hom T).vectorLength (vec Mᵀ) * C := by field_simp

/-- **Heights on a space of maps.** If the positive integer `N` lies in the different of `E` and
`S` has positive rank `n`, then the height of the action `x ↦ h x g⁻¹` on `Hom(S, T)` is at most
`[E : ℚ] · n · N / 2` times the product of the heights of `g` and `h`. -/
theorem height_onHom_le [Nonempty n] {N : ℕ} (hN : N ≠ 0)
    (hNd : (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E)) (g : adelicUnitaryGroup E s)
    (h : adelicUnitaryGroup E s') :
    (S.hom T).height (adelicUnitaryGroup.onHom E s s' (g, h)) ≤
      finrank ℚ E * Fintype.card n * N / 2 * (S.height g * T.height h) := by
  have hmin := firstMinimum_mul_firstMinimum_le_hom (MulOpposite.op g • S) (MulOpposite.op h • T)
    hN hNd
  rw [height_def, height_def, height_def, smul_onHom_hom]
  have hS := (MulOpposite.op g • S).firstMinimum_pos
  have hT := (MulOpposite.op h • T).firstMinimum_pos
  have hH := ((MulOpposite.op g • S).hom (MulOpposite.op h • T)).firstMinimum_pos
  -- Clearing the denominators turns the goal into `hmin`.
  field_simp
  linarith

end TauCeti.FramedHermitianSpace
