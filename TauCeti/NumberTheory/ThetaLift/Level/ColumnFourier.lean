/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import TauCeti.NumberTheory.Padics.Basic
public import TauCeti.NumberTheory.ThetaLift.UpOperator
import Mathlib.Analysis.Normed.Ring.Finite
import TauCeti.Algebra.BigOperators.Pi
import TauCeti.InformationTheory.Coding.CharacterSum

/-!
# Fourier expansion of the marked-column datum

A residue matrix test that prescribes just one column expands using only frequencies on that
column. After applying a lift linear in the residue datum, the ultrametric inequality charges
only the denominator of the column expansion, rather than the cardinality of the full matrix
space. A bound on the unweighted character modes thus controls the lift of the indicator, even
when the other columns are unrestricted. The estimates allow a semilinear lift so they can be
applied after transporting the complex coefficients to a prime-adic field.

The Fourier step is used in `New.Data.schrodingerOpAt_directDatum_mem_raises` in
[lsernau/grh-lean][grh]. Here the expansion is taken over the tested column rather than over the
whole residue matrix space.

[grh]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/ValuationAtLevel.lean
-/

public section

open Matrix

namespace TauCeti.ThetaLift

/-- The indicator of one prescribed column, multiplied by the number of possible columns, is a
sum of character modes. Each mode depends only on that column, and the translating coefficient
is the value of the character at the negative pairing with the prescribed column. -/
theorem card_pow_smul_lastColDatum_eq_sum {I J R K : Type*} [Fintype I] [DecidableEq I]
    [CommRing R] [Fintype R] [DecidableEq R] [CommRing K] [IsDomain K] {ψ : AddChar R K}
    (hψ : ψ.IsPrimitive) (l : J) (z : I → R) :
    ((Fintype.card R : K) ^ Fintype.card I) • lastColDatum K l z =
      ∑ w : I → R, ψ (-(z ⬝ᵥ w)) • (fun T : Matrix I J R ↦ ψ (T.col l ⬝ᵥ w)) := by
  classical
  ext T
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, lastColDatum_apply]
  simp_rw [← AddChar.map_add_eq_mul, ← sub_eq_neg_add, ← sub_dotProduct]
  rw [AddChar.sum_apply_dotProduct hψ]
  by_cases ht : T.col l = z <;> simp [ht, sub_eq_zero]

/-- For an ultrametric linear image of the prescribed-column datum, a bound on all column modes
also bounds the image after multiplication by the number of possible columns. If that scalar
is nonzero in the target field, the loss is at most its inverse norm. -/
theorem norm_card_pow_mul_apply_lastColDatum_le {I J R K F E : Type*} [Fintype I] [CommRing R]
    [Fintype R] [DecidableEq R] [CommRing K] [IsDomain K] [NormedField F]
    [SeminormedAddCommGroup E] [NormedSpace F E] [IsUltrametricDist E]
    {ψ : AddChar R K} (hψ : ψ.IsPrimitive) (l : J) (z : I → R) {σ : K →+* F}
    (L : (Matrix I J R → K) →ₛₗ[σ] E) {B : ℝ}
    (hB : ∀ w : I → R, ‖L (fun T ↦ ψ (T.col l ⬝ᵥ w))‖ ≤ B) :
    ‖(Fintype.card R : F)‖ ^ Fintype.card I * ‖L (lastColDatum K l z)‖ ≤ B := by
  classical
  have h := congrArg L (card_pow_smul_lastColDatum_eq_sum hψ l z)
  simp only [map_smulₛₗ, map_sum, map_pow, map_natCast] at h
  rw [← norm_pow, ← norm_smul, h]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonempty Finset.univ_nonempty fun w _ ↦ ?_
  have hunit : ‖σ (ψ (-(z ⬝ᵥ w)))‖ = 1 := by
    simpa [MonoidHom.coe_compAddChar] using
      (σ.toMonoidHom.compAddChar ψ).norm_apply (-(z ⬝ᵥ w))
  simpa only [norm_smul, hunit, one_mul] using hB w

/-- For the direct datum at a family of split places with residue field `ZMod p`, the Fourier
loss is at most `p` to the power `#places * #rows`. The mode bounds can be tested after applying
a semilinear lift of the residue functions; no bound on modes in the other columns is needed. -/
theorem norm_apply_directDatum_le_of_norm_columnModes_le {p : ℕ} [Fact p.Prime]
    {P I J K F E : Type*} [Fintype P] [Fintype I] [DecidableEq I] [CommRing K] [IsDomain K]
    [NormedField F] [NormedAlgebra ℚ_[p] F] [SeminormedAddCommGroup E] [NormedSpace F E]
    [IsUltrametricDist E] {ψ : AddChar (ZMod p) K} (hψ : ψ.IsPrimitive) (l : J) (i : I)
    {σ : K →+* F} (L : (Matrix I J (P → ZMod p) → K) →ₛₗ[σ] E) {B : ℝ}
    (hB : ∀ w : I → P → ZMod p, ‖L (fun T ↦ ψ (∑ v : P, (T.col l ⬝ᵥ w) v))‖ ≤ B) :
    ‖L (directDatum K l i)‖ ≤ (p : ℝ) ^ (Fintype.card P * Fintype.card I) * B := by
  classical
  let e : (P → ZMod p) →+ ZMod p := Fintype.sumAddMonoidHom
  have he (x : P → ZMod p) : e x = ∑ v : P, x v := Fintype.sumAddMonoidHom_apply x
  -- A nonzero frequency is detected by testing in any one coordinate on which it is nonzero.
  have hprim : (ψ.compAddMonoidHom e).IsPrimitive := by
    intro x hx
    obtain ⟨v, hv⟩ : ∃ v, x v ≠ 0 := by simpa [funext_iff] using hx
    obtain ⟨a, ha⟩ := AddChar.ne_one_iff.mp (hψ hv)
    apply AddChar.ne_one_iff.mpr
    refine ⟨Pi.single v a, ?_⟩
    simpa [he, ← Pi.single_mul_right] using ha
  have h := norm_card_pow_mul_apply_lastColDatum_le hprim l (Pi.single i 1) L
    (fun w ↦ by simpa only [AddChar.compAddMonoidHom_apply, he] using hB w)
  have hcard : Fintype.card (P → ZMod p) = p ^ Fintype.card P := by simp
  rw [← directDatum_def, hcard, Nat.cast_pow, norm_pow, TauCeti.norm_natCast_p, ← pow_mul,
    inv_pow] at h
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  exact (inv_mul_le_iff₀ (pow_pos hp _)).mp h

end TauCeti.ThetaLift
