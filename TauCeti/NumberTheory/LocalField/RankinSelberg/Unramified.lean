/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Haar.UpperUnitriangularQuotient
public import TauCeti.NumberTheory.LocalField.RankinSelberg.EqualRank
public import TauCeti.NumberTheory.LocalField.RankinSelberg.UnequalRank
public import TauCeti.RepresentationTheory.Whittaker.Unramified
import TauCeti.Algebra.BigOperators.GroupWithZero.Action
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Data.Fin.Extend
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Subalgebra
import TauCeti.NumberTheory.HeckeRing.GLn.ValuationSubring
import TauCeti.NumberTheory.LocalField.Haar.AbsDet
import TauCeti.Order.Fin.Antitone
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.HasSum
import TauCeti.RingTheory.Valuation.ValuativeRel.ResidueCard

/-!
# The unramified local Rankin–Selberg integral

Let `F` be a nonarchimedean local field with ring of integers `𝒪`, uniformizer `π` and residue field
of order `q`, and let `ψ` be an additive character that is nontrivial on `π⁻¹ 𝒪`. Let `W` and `W'`
be unramified Whittaker functions on `GLₙ(F)` and `GLₘ(F)`, `m ≤ n`, for `ψ` and `ψ⁻¹`, with
parameters `z₁, …, zₙ` and `z'₁, …, z'ₘ` (`TauCeti.IsUnramifiedWhittakerFunction`): they are right
invariant under the invertible matrices over `𝒪`, and their values at `π^λ`, for weakly decreasing
`λ`, are given by Shintani's formula. If `ψ` is also trivial on `𝒪`, then the Whittaker functions of
spherical vectors are of this kind, with the Satake parameters as `zᵢ`
(`TauCeti.isUnramifiedWhittakerFunction_whittakerMap`).

If `|zᵢ z'ⱼ q ^ (-s)| < 1` for all `i` and `j`, then the local Rankin–Selberg integral, for an
invariant measure on `N \ GLₘ(F)` that is finite on compact sets, converges absolutely and equals

`∏_{i, j} (1 - zᵢ z'ⱼ q ^ (-s))⁻¹`,

the unramified `L`-factor for the parameters `z` and `z'`, up to `W(1) W'(1)` and the measure of
`N GLₘ(𝒪)` in `N \ GLₘ(F)`. That this product is the `L`-factor of a pair of representations,
defined by all their local integrals, is not proved here. For `m = n` the test function is
the characteristic function of `𝒪ⁿ`, and for `m < n` the auxiliary index `j` is `0`.

The integral is the sum over `a ∈ ℤ^m` of the values of the integrand at `π^a`, weighted by the
measures of the cells `N π^a GLₘ(𝒪)`
(`TauCeti.UpperUnitriangularQuotient.hasSum_integral_iwasawaCell`). The integrand vanishes unless
`a` is weakly decreasing with nonnegative entries. There the powers of `q` in Shintani's formula and
in the measure of the cell cancel, and the Cauchy identity `∑_λ s_λ(z) s_λ(z') T ^ |λ| =
∏_{i, j} (1 - zᵢ z'ⱼ T)⁻¹` for `T = q ^ (-s)` gives the result.

The ranks are written `n + 1` and `m + 1`, as for Whittaker functions.

## Main results

* `TauCeti.RankinSelberg.integrable_equalRankIntegrand_of_isUnramifiedWhittakerFunction`,
  `TauCeti.RankinSelberg.equalRankIntegral_eq_mul_prod_of_isUnramifiedWhittakerFunction`: the case
  `m = n`.
* `TauCeti.RankinSelberg.integrable_unequalRankIntegrand_of_isUnramifiedWhittakerFunction`,
  `TauCeti.RankinSelberg.unequalRankIntegral_eq_mul_prod_of_isUnramifiedWhittakerFunction`: the case
  `m < n`, `j = 0`.

## References

* J. W. Cogdell, *Lectures on L-functions, converse theorems, and functoriality for GLₙ*, in
  *Lectures on Automorphic L-functions*, Fields Institute Monographs 20 (2004), Lecture 7.
* H. Jacquet, J. A. Shalika, *On Euler products and the classification of automorphic
  representations I*, Amer. J. Math. 103 (1981), 499–558, §2.
-/

public section

open HeckeRing.GLn Matrix GeneralLinearGroup MeasureTheory Measure MvPolynomial ValuativeRel

namespace TauCeti.RankinSelberg

open UpperUnitriangularQuotient

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {π : Fˣ}

/-- The integral of a function that is constant on the Iwasawa cells, if its values, weighted by the
measures of the cells, are the terms of the Cauchy identity for `x`, `y` and a scalar `T`. If the
measure is not finite on compact sets, then all cells have infinite measure, and both sides are
zero. -/
private theorem integrable_and_integral_eq {M N : ℕ} [MeasurableSpace (GL (Fin N) F)]
    [BorelSpace (GL (Fin N) F)] (hπ : IsUniformizer F π)
    (ρ : Measure (UpperUnitriangularQuotient (Fin N) F))
    [SMulInvariantMeasure (GL (Fin N) F)ᵐᵒᵖ (UpperUnitriangularQuotient (Fin N) F) ρ]
    {f : UpperUnitriangularQuotient (Fin N) F → ℂ} {c : (Fin N → ℤ) → ℂ}
    (hf : ∀ a, ∀ q ∈ iwasawaCell π a, f q = c a) {x : Fin M → ℂ} {y : Fin N → ℂ}
    {T : ℂ} (hxy : ∀ i j, ‖x i * y j * T‖ < 1) {C : ℂ}
    (h0 : ∀ a, c a ≠ 0 → Antitone a ∧ ∀ i, 0 ≤ a i)
    (hc : ∀ l : DominantWeight N, l.IsPolynomial → ρ.real (iwasawaCell π l.val) * c l.val =
      ρ.real (iwasawaCell π 0) * C *
        (T ^ l.shape.card * eval x (diagramSchurPoly M ℂ l.shape) *
          eval y (diagramSchurPoly N ℂ l.shape))) :
    (IsFiniteMeasureOnCompacts ρ → Integrable f ρ) ∧
      ∫ q, f q ∂ρ = ρ.real (iwasawaCell π 0) * C * ∏ i, ∏ j, (1 - x i * y j * T)⁻¹ := by
  have hT (i : Fin M) (j : Fin N) : x i * y j * T = (T • x) i * y j := by
    rw [Pi.smul_apply, smul_eq_mul]
    ring
  simp only [hT, ← (isHomogeneous_diagramSchurPoly (R := ℂ)).eval_smul] at hxy hc ⊢
  by_cases hρ : IsFiniteMeasureOnCompacts ρ
  · have hsum := hasSum_of_forall_eq_eval_diagramSchurPoly hxy
      (g := fun a ↦ ρ.real (iwasawaCell π a) * c a) (fun a ha ↦ h0 a (right_ne_zero_of_mul ha)) hc
    have hint : Integrable f ρ := (integrable_iff_summable_iwasawaCell hπ ρ hf).2 <| by
      simpa [abs_of_nonneg measureReal_nonneg] using hsum.summable.norm
    refine ⟨fun _ ↦ hint, ?_⟩
    simpa using (hasSum_integral_iwasawaCell hπ ρ hf hint).unique (by simpa using hsum)
  · refine ⟨fun h ↦ absurd h hρ, ?_⟩
    have hcell (a : Fin N → ℤ) : ρ.real (iwasawaCell π a) = 0 := by
      rw [measureReal_def, of_not_not (mt isFiniteMeasureOnCompacts_of_measure_iwasawaCell_ne_top
        hρ), ENNReal.toReal_top]
    rw [hcell, Complex.ofReal_zero, zero_mul, zero_mul]
    by_cases hi : Integrable f ρ
    · refine (hasSum_integral_iwasawaCell hπ ρ hf hi).unique ?_
      simpa only [hcell, zero_smul] using hasSum_zero
    · exact integral_undef hi

/-- The powers of `r = √q` in the measure of a cell, in the values of the two Whittaker functions
and in the power of `|det|` cancel. -/
private theorem zpow_mul_zpow_mul_zpow_mul_zpow_eq_one {r : ℂ} (hr : r ≠ 0) (m n : ℕ)
    (a : Fin (m + 1) → ℤ) :
    (r ^ 2) ^ (∑ i : Fin (m + 1), (((m + 1 : ℕ) : ℤ) - 1 - 2 * (i : ℤ)) * a i) *
      r ^ (∑ i : Fin (m + 1), (2 * (i : ℤ) - n) * a i) *
        r ^ (∑ i : Fin (m + 1), (2 * (i : ℤ) - m) * a i) *
          (r ^ ((n : ℤ) - m)) ^ ∑ i, a i = 1 := by
  have hexp : ((2 : ℕ) : ℤ) * (∑ i : Fin (m + 1), (((m + 1 : ℕ) : ℤ) - 1 - 2 * (i : ℤ)) * a i) +
      ∑ i : Fin (m + 1), (2 * (i : ℤ) - n) * a i + ∑ i : Fin (m + 1), (2 * (i : ℤ) - m) * a i +
        ((n : ℤ) - m) * ∑ i, a i = 0 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    push_cast
    ring
  simp only [← zpow_natCast, ← _root_.zpow_mul, ← zpow_add₀ hr]
  rw [hexp, zpow_zero]

/-- The term of the integral over the cells for a polynomial weight `λ`. If `w` and `w'` are the
values of Shintani's formula at `π^λ` for `GLₙ₊₁` and `GLₘ₊₁`, with the values `S` and `S'` of the
Schur polynomials, then all powers of `√q` cancel. -/
private theorem measureReal_iwasawaCell_mul_eq {m : ℕ} [MeasurableSpace (GL (Fin (m + 1)) F)]
    [BorelSpace (GL (Fin (m + 1)) F)] (hπ : IsUniformizer F π)
    (ρ : Measure (UpperUnitriangularQuotient (Fin (m + 1)) F))
    [SMulInvariantMeasure (GL (Fin (m + 1)) F)ᵐᵒᵖ (UpperUnitriangularQuotient (Fin (m + 1)) F) ρ]
    (n : ℕ) {l : DominantWeight (m + 1)} (hl : l.IsPolynomial) {w w' S S' C C' : ℂ} (T : ℂ)
    (hw : w = ((√(Nat.card 𝓀[F]) : ℝ) : ℂ) ^ (∑ i : Fin (m + 1), (2 * (i : ℤ) - n) * l.val i) *
      S * C)
    (hw' : w' = ((√(Nat.card 𝓀[F]) : ℝ) : ℂ) ^ (∑ i : Fin (m + 1), (2 * (i : ℤ) - m) * l.val i) *
      S' * C') :
    ρ.real (iwasawaCell π l.val) *
        (w * w' * (T * ((√(Nat.card 𝓀[F]) : ℝ) : ℂ) ^ ((n : ℤ) - m)) ^ ∑ i, l.val i) =
      ρ.real (iwasawaCell π 0) * (C * C') * (T ^ l.shape.card * S * S') := by
  have hq : (0 : ℝ) < Nat.card 𝓀[F] := natCard_residueField_pos
  have h := zpow_mul_zpow_mul_zpow_mul_zpow_eq_one (Complex.ofReal_sqrt_ne_zero hq) m n l.val
  rw [Complex.sq_ofReal_sqrt hq.le] at h
  rw [measureReal_iwasawaCell_fin hπ, hw, hw', mul_zpow,
    ← zpow_natCast T, DominantWeight.natCast_card_shape hl]
  push_cast at h ⊢
  linear_combination (ρ.real (iwasawaCell π 0) * C * C' * T ^ (∑ i, l.val i) * S * S') * h

/-! ### Equal rank -/

section EqualRank

variable {n : ℕ} {ψ : AddChar F ℂ} {W W' : GL (Fin (n + 1)) F → ℂ} {z z' : Fin (n + 1) → ℂˣ} {s : ℂ}

private theorem equalRankIntegrand_diagonal_zpow_mul (hπ : IsUniformizer F π)
    (hW : IsUnramifiedWhittakerFunction π ψ z W) (hW' : IsUnramifiedWhittakerFunction π ψ⁻¹ z' W')
    (a : Fin (n + 1) → ℤ) {k : GL (Fin (n + 1)) F}
    (hk : k ∈ integralGL 𝒪[F] F (Fin (n + 1))) :
    equalRankIntegrand W W' ({v | ∀ i, v i ∈ 𝒪[F]}.indicator 1) s
        (GeneralLinearGroup.diagonal (fun i ↦ π ^ a i) * k) =
      if 0 ≤ a (Fin.last n) then
        W (GeneralLinearGroup.diagonal fun i ↦ π ^ a i) *
          W' (GeneralLinearGroup.diagonal fun i ↦ π ^ a i) *
            ((Nat.card 𝓀[F] : ℂ) ^ (-s)) ^ ∑ i, a i
      else 0 := by
  -- The last row of `π^a k` is the product of the last row of `π^a` and `k`.
  have hrow : (∀ i, ((GeneralLinearGroup.diagonal (fun i ↦ π ^ a i) * k :
      GL (Fin (n + 1)) F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F).row (Fin.last n) i ∈ 𝒪[F]) ↔
      0 ≤ a (Fin.last n) := by
    have h := forall_mul_mem_iff (S := subalgebraOfSubring 𝒪[F])
      (MonoidHom.mem_range.2 <| (mem_range_map_val_iff _ k).2 <| by
        simpa only [mem_subalgebraOfSubring] using mem_integralGL_integer_iff.1 hk)
      (M := replicateRow Unit (Pi.single (Fin.last n) ((π ^ a (Fin.last n) : Fˣ) : F)))
    simp only [mem_subalgebraOfSubring, Matrix.mul_apply, replicateRow_apply, Pi.single_apply,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, forall_const] at h
    simp only [Units.val_mul, GeneralLinearGroup.coe_diagonal_apply, row_apply, diagonal_mul]
    rw [h, ← hπ.zpow_mem_integer_iff]
    exact ⟨fun h ↦ by simpa using h (Fin.last n), fun h i ↦ by split_ifs; exacts [h, zero_mem _]⟩
  rw [equalRankIntegrand_def, hW.apply_mul_of_mem _ hk, hW'.apply_mul_of_mem _ hk, map_mul,
    absDet_eq_one_of_mem_integralGL hk, mul_one, absDet_diagonal_zpow_cpow hπ]
  split_ifs with h
  · rw [Set.indicator_of_mem (hrow.2 h), Pi.one_apply, mul_one]
  · rw [Set.indicator_of_notMem (mt hrow.1 h), mul_zero, zero_mul]

private theorem integrable_and_equalRankIntegral_eq [MeasurableSpace (GL (Fin (n + 1)) F)]
    [BorelSpace (GL (Fin (n + 1)) F)] (hπ : IsUniformizer F π)
    (ρ : Measure (UpperUnitriangularQuotient (Fin (n + 1)) F))
    [SMulInvariantMeasure (GL (Fin (n + 1)) F)ᵐᵒᵖ (UpperUnitriangularQuotient (Fin (n + 1)) F) ρ]
    (hψ : ∃ x ∈ 𝒪[F], ψ ((π : F)⁻¹ * x) ≠ 1)
    (hW : IsUnramifiedWhittakerFunction π ψ z W) (hW' : IsUnramifiedWhittakerFunction π ψ⁻¹ z' W')
    (hs : ∀ i j, ‖(z i : ℂ) * z' j * (Nat.card 𝓀[F] : ℂ) ^ (-s)‖ < 1) :
    (IsFiniteMeasureOnCompacts ρ →
      Integrable (fun q ↦ equalRankIntegrand W W' ({v | ∀ i, v i ∈ 𝒪[F]}.indicator 1) s q.out) ρ) ∧
      equalRankIntegral ρ W W' ({v | ∀ i, v i ∈ 𝒪[F]}.indicator 1) s =
        ρ.real (iwasawaCell π 0) * (W 1 * W' 1) *
          ∏ i, ∏ j, (1 - (z i : ℂ) * z' j * (Nat.card 𝓀[F] : ℂ) ^ (-s))⁻¹ := by
  rw [equalRankIntegral_def]
  refine integrable_and_integral_eq hπ ρ (c := fun a ↦ if 0 ≤ a (Fin.last n) then
    W (GeneralLinearGroup.diagonal fun i ↦ π ^ a i) *
      W' (GeneralLinearGroup.diagonal fun i ↦ π ^ a i) *
        ((Nat.card 𝓀[F] : ℂ) ^ (-s)) ^ ∑ i, a i else 0) ?_ hs ?_ ?_
  · intro a q hq
    obtain ⟨k, hk, rfl⟩ := mem_iwasawaCell.1 hq
    rw [equalRankIntegrand_out_mk hW.isWhittakerFunction hW'.isWhittakerFunction,
      equalRankIntegrand_diagonal_zpow_mul hπ hW hW' a hk]
  · intro a ha
    simp only [ne_eq, ite_eq_right_iff, not_forall] at ha
    obtain ⟨hlast, ha⟩ := ha
    have hanti : Antitone a := by
      by_contra h
      exact ha (by rw [hW.apply_diagonal_zpow_eq_zero hπ hψ h, zero_mul, zero_mul])
    exact ⟨hanti, fun i ↦ hlast.trans (hanti (Fin.le_last i))⟩
  · intro l hl
    have h := measureReal_iwasawaCell_mul_eq hπ ρ n hl ((Nat.card 𝓀[F] : ℂ) ^ (-s))
      (hW.apply_diagonal_zpow_of_isPolynomial hl) (hW'.apply_diagonal_zpow_of_isPolynomial hl)
    rw [sub_self, zpow_zero, mul_one] at h
    rwa [ite_eq_left ((l.isPolynomial_def.1 hl) _)]

variable [MeasurableSpace (GL (Fin (n + 1)) F)] [BorelSpace (GL (Fin (n + 1)) F)]

/-- **Convergence of the unramified integral for `m = n`.** Let `ψ` be nontrivial on `π⁻¹ 𝒪`, and
let `W` and `W'` be unramified Whittaker functions for `ψ` and `ψ⁻¹` with parameters `z` and `z'`.
For the characteristic function of `𝒪ⁿ⁺¹` and an invariant measure that is finite on compact sets,
the integral converges absolutely if `|zᵢ z'ⱼ q ^ (-s)| < 1` for all `i` and `j`. -/
theorem integrable_equalRankIntegrand_of_isUnramifiedWhittakerFunction (hπ : IsUniformizer F π)
    (ρ : Measure (UpperUnitriangularQuotient (Fin (n + 1)) F)) [IsFiniteMeasureOnCompacts ρ]
    [SMulInvariantMeasure (GL (Fin (n + 1)) F)ᵐᵒᵖ (UpperUnitriangularQuotient (Fin (n + 1)) F) ρ]
    (hψ : ∃ x ∈ 𝒪[F], ψ ((π : F)⁻¹ * x) ≠ 1)
    (hW : IsUnramifiedWhittakerFunction π ψ z W) (hW' : IsUnramifiedWhittakerFunction π ψ⁻¹ z' W')
    (hs : ∀ i j, ‖(z i : ℂ) * z' j * (Nat.card 𝓀[F] : ℂ) ^ (-s)‖ < 1) :
    Integrable (fun q ↦ equalRankIntegrand W W' ({v | ∀ i, v i ∈ 𝒪[F]}.indicator 1) s q.out) ρ :=
  (integrable_and_equalRankIntegral_eq hπ ρ hψ hW hW' hs).1 inferInstance

/-- **The unramified Rankin–Selberg integral for `m = n`.** Let `ψ` be nontrivial on `π⁻¹ 𝒪`, and
let `W` and `W'` be unramified Whittaker functions for `ψ` and `ψ⁻¹` with parameters `z` and `z'`.
For the characteristic function of `𝒪ⁿ⁺¹`, the integral is `∏_{i, j} (1 - zᵢ z'ⱼ q ^ (-s))⁻¹`, the
unramified `L`-factor for the parameters `z` and `z'`, times `W(1) W'(1)` and the measure of `N K`
for `K = GLₙ₊₁(𝒪)`, if `|zᵢ z'ⱼ q ^ (-s)| < 1` for all `i` and `j`. For an invariant measure that is
not finite on compact sets both sides are zero. -/
theorem equalRankIntegral_eq_mul_prod_of_isUnramifiedWhittakerFunction (hπ : IsUniformizer F π)
    (ρ : Measure (UpperUnitriangularQuotient (Fin (n + 1)) F))
    [SMulInvariantMeasure (GL (Fin (n + 1)) F)ᵐᵒᵖ (UpperUnitriangularQuotient (Fin (n + 1)) F) ρ]
    (hψ : ∃ x ∈ 𝒪[F], ψ ((π : F)⁻¹ * x) ≠ 1)
    (hW : IsUnramifiedWhittakerFunction π ψ z W) (hW' : IsUnramifiedWhittakerFunction π ψ⁻¹ z' W')
    (hs : ∀ i j, ‖(z i : ℂ) * z' j * (Nat.card 𝓀[F] : ℂ) ^ (-s)‖ < 1) :
    equalRankIntegral ρ W W' ({v | ∀ i, v i ∈ 𝒪[F]}.indicator 1) s =
      ρ.real (iwasawaCell π 0) * (W 1 * W' 1) *
        ∏ i, ∏ j, (1 - (z i : ℂ) * z' j * (Nat.card 𝓀[F] : ℂ) ^ (-s))⁻¹ :=
  (integrable_and_equalRankIntegral_eq hπ ρ hψ hW hW' hs).2

end EqualRank

/-! ### Unequal rank -/

section UnequalRank

variable {m n : ℕ} {ψ : AddChar F ℂ} {W : GL (Fin (n + 1)) F → ℂ} {W' : GL (Fin (m + 1)) F → ℂ}
  {z : Fin (n + 1) → ℂˣ} {z' : Fin (m + 1) → ℂˣ} {s : ℂ}

private theorem unequalRankIntegrand_diagonal_zpow_mul (hπ : IsUniformizer F π)
    (h : m + 1 + 0 < n + 1)
    (hW : IsUnramifiedWhittakerFunction π ψ z W) (hW' : IsUnramifiedWhittakerFunction π ψ⁻¹ z' W')
    (a : Fin (m + 1) → ℤ) {k : GL (Fin (m + 1)) F}
    (hk : k ∈ integralGL 𝒪[F] F (Fin (m + 1))) :
    unequalRankIntegrand h W W' s (GeneralLinearGroup.diagonal (fun i ↦ π ^ a i) * k) 0 =
      W (GeneralLinearGroup.diagonal fun i ↦ π ^ Function.extend (Fin.castLE h.le) a 0 i) *
        W' (GeneralLinearGroup.diagonal fun i ↦ π ^ a i) *
          ((Nat.card 𝓀[F] : ℂ) ^ (-s) * ((√(Nat.card 𝓀[F]) : ℝ) : ℂ) ^ ((n : ℤ) - m)) ^
            ∑ i, a i := by
  have hk' : blockEmbedding h.le k 0 ∈ integralGL 𝒪[F] F (Fin (n + 1)) := by
    rw [blockEmbedding_zero]
    obtain ⟨k, rfl⟩ := hk
    refine ⟨stabilizeGL _ h.le k, ?_⟩
    simpa only [GeneralLinearGroup.map_eq_unitsMap, RingHom.toMonoidHom_eq_coe] using
      (stabilizeGL_map h.le _ k).symm
  have hdiag : (fun i : Fin (n + 1) ↦ if hi : (i : ℕ) < m + 1 then π ^ a ⟨i, hi⟩ else 1) =
      fun i ↦ π ^ Function.extend (Fin.castLE h.le) a 0 i := by
    ext i
    rw [Fin.extend_castLE_apply]
    split_ifs <;> simp
  have hpow : (Nat.card 𝓀[F] : ℂ) ^ (-s) * ((√(Nat.card 𝓀[F]) : ℝ) : ℂ) ^ ((n : ℤ) - m) =
      (Nat.card 𝓀[F] : ℂ) ^ (-(s - ((n : ℤ) - m : ℤ) / 2)) := by
    rw [← Complex.natCast_cpow_one_half, ← Complex.cpow_int_mul,
      ← Complex.cpow_add _ _ (natCard_residueField_ne_zero F)]
    congr 1
    ring
  rw [unequalRankIntegrand_def, blockEmbedding_diagGL_mul, hdiag, hW.apply_mul_of_mem _ hk',
    hW'.apply_mul_of_mem _ hk, map_mul, absDet_eq_one_of_mem_integralGL hk, mul_one,
    absDet_diagonal_zpow_cpow hπ, hpow]
  congr 3
  push_cast
  ring

private theorem integrable_and_integral_unequalRankIntegrand_eq
    [MeasurableSpace (GL (Fin (m + 1)) F)] [BorelSpace (GL (Fin (m + 1)) F)]
    (hπ : IsUniformizer F π) (h : m + 1 + 0 < n + 1)
    (ρ : Measure (UpperUnitriangularQuotient (Fin (m + 1)) F))
    [SMulInvariantMeasure (GL (Fin (m + 1)) F)ᵐᵒᵖ (UpperUnitriangularQuotient (Fin (m + 1)) F) ρ]
    (hψ : ∃ x ∈ 𝒪[F], ψ ((π : F)⁻¹ * x) ≠ 1)
    (hW : IsUnramifiedWhittakerFunction π ψ z W) (hW' : IsUnramifiedWhittakerFunction π ψ⁻¹ z' W')
    (hs : ∀ i j, ‖(z i : ℂ) * z' j * (Nat.card 𝓀[F] : ℂ) ^ (-s)‖ < 1) :
    (IsFiniteMeasureOnCompacts ρ → Integrable (fun q ↦ unequalRankIntegrand h W W' s q.out 0) ρ) ∧
      ∫ q, unequalRankIntegrand h W W' s q.out 0 ∂ρ =
        ρ.real (iwasawaCell π 0) * (W 1 * W' 1) *
          ∏ i, ∏ j, (1 - (z i : ℂ) * z' j * (Nat.card 𝓀[F] : ℂ) ^ (-s))⁻¹ := by
  refine integrable_and_integral_eq hπ ρ
    (c := fun a ↦
      W (GeneralLinearGroup.diagonal fun i ↦ π ^ Function.extend (Fin.castLE h.le) a 0 i) *
      W' (GeneralLinearGroup.diagonal fun i ↦ π ^ a i) *
        ((Nat.card 𝓀[F] : ℂ) ^ (-s) * ((√(Nat.card 𝓀[F]) : ℝ) : ℂ) ^ ((n : ℤ) - m)) ^ ∑ i, a i)
    (fun a q hq ↦ ?_) hs (fun a ha ↦ ?_) fun l hl ↦ ?_
  · obtain ⟨k, hk, rfl⟩ := mem_iwasawaCell.1 hq
    rw [unequalRankIntegrand_out_mk h hW.isWhittakerFunction hW'.isWhittakerFunction,
      unequalRankIntegrand_diagonal_zpow_mul hπ h hW hW' a hk]
  · refine Fin.antitone_and_nonneg_of_antitone_extend_castLE h (not_not.1 fun hanti ↦ ?_)
    exact ha (by rw [hW.apply_diagonal_zpow_eq_zero hπ hψ hanti, zero_mul, zero_mul])
  · have hshape : l.shape.colLen 0 ≤ n + 1 := l.colLen_zero_shape_le.trans (by omega)
    have hzl := hW.apply_diagonal_zpow_of_isPolynomial
      (isPolynomial_weightOfShape (n + 1) l.shape)
    have hsum := (Fin.castLE_injective h.le).sum_smul_extend_zero
      (fun i : Fin (n + 1) ↦ 2 * (i : ℤ) - n) l.val
    simp only [smul_eq_mul, Fin.val_castLE] at hsum
    rw [weightOfShape_shape_eq_extend h.le hl, shape_weightOfShape hshape, hsum] at hzl
    exact measureReal_iwasawaCell_mul_eq hπ ρ n hl _ hzl
      (hW'.apply_diagonal_zpow_of_isPolynomial hl)

variable [MeasurableSpace (GL (Fin (m + 1)) F)] [BorelSpace (GL (Fin (m + 1)) F)]

/-- **Convergence of the unramified integral for `m < n` and `j = 0`.** Let `ψ` be nontrivial on
`π⁻¹ 𝒪`, and let `W` on `GLₙ₊₁` and `W'` on `GLₘ₊₁` be unramified Whittaker functions for `ψ` and
`ψ⁻¹` with parameters `z` and `z'`. The matrix variable `x` of the integrand has no rows, so it is
`0`. For an invariant measure that is finite on compact sets, the integral converges absolutely if
`|zᵢ z'ⱼ q ^ (-s)| < 1` for all `i` and `j`. -/
theorem integrable_unequalRankIntegrand_of_isUnramifiedWhittakerFunction
    (hπ : IsUniformizer F π) (h : m + 1 + 0 < n + 1)
    (ρ : Measure (UpperUnitriangularQuotient (Fin (m + 1)) F)) [IsFiniteMeasureOnCompacts ρ]
    [SMulInvariantMeasure (GL (Fin (m + 1)) F)ᵐᵒᵖ (UpperUnitriangularQuotient (Fin (m + 1)) F) ρ]
    (hψ : ∃ x ∈ 𝒪[F], ψ ((π : F)⁻¹ * x) ≠ 1)
    (hW : IsUnramifiedWhittakerFunction π ψ z W) (hW' : IsUnramifiedWhittakerFunction π ψ⁻¹ z' W')
    (hs : ∀ i j, ‖(z i : ℂ) * z' j * (Nat.card 𝓀[F] : ℂ) ^ (-s)‖ < 1) :
    Integrable (fun q ↦ unequalRankIntegrand h W W' s q.out 0) ρ :=
  (integrable_and_integral_unequalRankIntegrand_eq hπ h ρ hψ hW hW' hs).1 inferInstance

/-- **The unramified Rankin–Selberg integral for `m < n` and `j = 0`.** Let `ψ` be nontrivial on
`π⁻¹ 𝒪`, and let `W` on `GLₙ₊₁` and `W'` on `GLₘ₊₁` be unramified Whittaker functions for `ψ` and
`ψ⁻¹` with parameters `z` and `z'`. The integral is `∏_{i, j} (1 - zᵢ z'ⱼ q ^ (-s))⁻¹`, the
unramified `L`-factor for the parameters `z` and `z'`, times `W(1) W'(1)`, the measure of `N K` for
`K = GLₘ₊₁(𝒪)` and the mass of the space of `0 × (m + 1)` matrices, which is a point, if
`|zᵢ z'ⱼ q ^ (-s)| < 1` for all `i` and `j`. If the measure on `N \ GLₘ₊₁(F)` is not finite on
compact sets, then both sides are zero. -/
theorem unequalRankIntegral_eq_mul_prod_of_isUnramifiedWhittakerFunction
    (hπ : IsUniformizer F π) (h : m + 1 + 0 < n + 1)
    (ρ : Measure (UpperUnitriangularQuotient (Fin (m + 1)) F))
    [SMulInvariantMeasure (GL (Fin (m + 1)) F)ᵐᵒᵖ (UpperUnitriangularQuotient (Fin (m + 1)) F) ρ]
    [MeasurableSpace (Matrix (Fin 0) (Fin (m + 1)) F)]
    (μ : Measure (Matrix (Fin 0) (Fin (m + 1)) F)) (hψ : ∃ x ∈ 𝒪[F], ψ ((π : F)⁻¹ * x) ≠ 1)
    (hW : IsUnramifiedWhittakerFunction π ψ z W) (hW' : IsUnramifiedWhittakerFunction π ψ⁻¹ z' W')
    (hs : ∀ i j, ‖(z i : ℂ) * z' j * (Nat.card 𝓀[F] : ℂ) ^ (-s)‖ < 1) :
    unequalRankIntegral h ρ μ W W' s =
      μ.real Set.univ * (ρ.real (iwasawaCell π 0) * (W 1 * W' 1) *
        ∏ i, ∏ j, (1 - (z i : ℂ) * z' j * (Nat.card 𝓀[F] : ℂ) ^ (-s))⁻¹) := by
  rw [← (integrable_and_integral_unequalRankIntegrand_eq hπ h ρ hψ hW hW' hs).2,
    unequalRankIntegral_index_zero]
  simp only [unequalRankIntegrand_def, blockEmbedding_zero]

end UnequalRank

end TauCeti.RankinSelberg
