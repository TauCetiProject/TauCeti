/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Haar.UpperUnitriangularQuotient
public import TauCeti.NumberTheory.LocalField.RankinSelberg.EqualRank
public import TauCeti.NumberTheory.LocalField.RankinSelberg.UnequalRank
public import TauCeti.RepresentationTheory.Whittaker.DominantWeight
import TauCeti.NumberTheory.HeckeRing.GLn.ValuationSubring
import TauCeti.NumberTheory.LocalField.Haar.AbsDet
import TauCeti.RingTheory.MvPolynomial.Symmetric.HasSum
import TauCeti.RingTheory.Valuation.ValuativeRel.ResidueCard

/-!
# The unramified local Rankin–Selberg integral

Let `F` be a nonarchimedean local field with ring of integers `𝒪`, uniformizer `π` and residue field
of order `q`, and let `ψ` be an additive character that is nontrivial on `π⁻¹ 𝒪`. Let `W` and `W'`
be unramified Whittaker functions on `GLₙ(F)` and `GLₘ(F)`, `m ≤ n`, for `ψ` and `ψ⁻¹`, with
parameters `z₁, …, zₙ` and `z'₁, …, z'ₘ` (`TauCeti.IsUnramifiedWhittakerFunction`): they are right
invariant under the invertible matrices over `𝒪`, and their values on the torus are given by
Shintani's formula. The Whittaker functions of spherical vectors are of this kind, with the Satake
parameters as `zᵢ` (`TauCeti.isUnramifiedWhittakerFunction_whittakerMap`).

If `|zᵢ z'ⱼ q ^ (-s)| < 1` for all `i` and `j`, then the local Rankin–Selberg integral converges
absolutely and equals the unramified `L`-factor

`L(s, π × π') = ∏_{i, j} (1 - zᵢ z'ⱼ q ^ (-s))⁻¹`,

up to `W(1) W'(1)` and the measure of `N GLₘ(𝒪)` in `N \ GLₘ(F)`. For `m = n` the test function is
the characteristic function of `𝒪ⁿ`, and for `m < n` the auxiliary index `j` is `0`.

The integral is the sum over `a ∈ ℤ^m` of the values of the integrand at `π^a`, weighted by the
measures of the cells `N π^a GLₘ(𝒪)`
(`TauCeti.UpperUnitriangularQuotient.hasSum_integral_iwasawaCell`). The integrand vanishes unless
`a` is weakly decreasing with nonnegative entries. There the powers of `q` in Shintani's formula and
in the measure of the cell cancel, and the Cauchy identity `∑_λ s_λ(z) s_λ(z') T ^ |λ| =
∏_{i, j} (1 - zᵢ z'ⱼ T)⁻¹` for `T = q ^ (-s)` gives the result.

The ranks are written `n + 1` and `m + 1`, as for Whittaker functions.

## Main results

* `TauCeti.RankinSelberg.integrable_equalRankIntegrand_unramified`,
  `TauCeti.RankinSelberg.equalRankIntegral_unramified`: the case `m = n`.
* `TauCeti.RankinSelberg.integrable_unequalRankIntegrand_unramified`,
  `TauCeti.RankinSelberg.unequalRankIntegral_unramified`: the case `m < n`, `j = 0`.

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
measures of the cells, are the terms of the Cauchy identity. If the measure is not finite on compact
sets, then all cells have infinite measure, and both sides are zero. -/
private theorem integrable_and_integral_eq {M N : ℕ} [MeasurableSpace (GL (Fin N) F)]
    [BorelSpace (GL (Fin N) F)] (hπ : IsUniformizer F π)
    (ρ : Measure (UpperUnitriangularQuotient (Fin N) F))
    [SMulInvariantMeasure (GL (Fin N) F)ᵐᵒᵖ (UpperUnitriangularQuotient (Fin N) F) ρ]
    {f : UpperUnitriangularQuotient (Fin N) F → ℂ} {c : (Fin N → ℤ) → ℂ}
    (hf : ∀ a, ∀ q ∈ iwasawaCell π a, f q = c a) {x : Fin M → ℂ} {y : Fin N → ℂ}
    (hxy : ∀ i j, ‖x i * y j‖ < 1) {C : ℂ} (h0 : ∀ a, c a ≠ 0 → Antitone a ∧ ∀ i, 0 ≤ a i)
    (hc : ∀ l : DominantWeight N, l.IsPolynomial → ρ.real (iwasawaCell π l.val) * c l.val =
      ρ.real (iwasawaCell π 0) * C *
        (eval x (diagramSchurPoly M ℂ l.shape) * eval y (diagramSchurPoly N ℂ l.shape))) :
    (IsFiniteMeasureOnCompacts ρ → Integrable f ρ) ∧
      ∫ q, f q ∂ρ = ρ.real (iwasawaCell π 0) * C * ∏ i, ∏ j, (1 - x i * y j)⁻¹ := by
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

private theorem ofReal_sqrt_natCard_residueField_ne_zero :
    ((√(Nat.card 𝓀[F]) : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.2 (natCard_residueField_pos (K := F))).ne'

private theorem natCard_residueField_zpow (k : ℤ) :
    (Nat.card 𝓀[F] : ℂ) ^ k = ((√(Nat.card 𝓀[F]) : ℝ) : ℂ) ^ (2 * k) := by
  rw [_root_.zpow_mul]
  congr 1
  exact_mod_cast (Real.sq_sqrt (Nat.cast_nonneg (Nat.card 𝓀[F]))).symm

private theorem natCard_residueField_cpow_neg_sub (s : ℂ) (k : ℤ) :
    (Nat.card 𝓀[F] : ℂ) ^ (-(s - k / 2)) =
      (Nat.card 𝓀[F] : ℂ) ^ (-s) * ((√(Nat.card 𝓀[F]) : ℝ) : ℂ) ^ k := by
  have hq : (Nat.card 𝓀[F] : ℂ) ≠ 0 := natCard_residueField_ne_zero F
  have hr : ((√(Nat.card 𝓀[F]) : ℝ) : ℂ) = (Nat.card 𝓀[F] : ℂ) ^ (1 / 2 : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (Nat.cast_nonneg _)]
    push_cast
    rfl
  rw [hr, ← Complex.cpow_int_mul, ← Complex.cpow_add _ _ hq]
  congr 1
  ring

/-! ### Equal rank -/

section EqualRank

variable {n : ℕ} {ψ : AddChar F ℂ} {W W' : GL (Fin (n + 1)) F → ℂ} {z z' : Fin (n + 1) → ℂ} {s : ℂ}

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
  -- The last row of `π^a k` is `π^{aₙ}` times that of `k`.
  have hrow : (∀ i, ((GeneralLinearGroup.diagonal (fun i ↦ π ^ a i) * k :
      GL (Fin (n + 1)) F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F).row (Fin.last n) i ∈ 𝒪[F]) ↔
      0 ≤ a (Fin.last n) := by
    simp only [Units.val_mul, GeneralLinearGroup.coe_diagonal_apply, row_apply, diagonal_mul]
    rw [forall_mul_apply_mem_integer_iff hk, hπ.zpow_mem_integer_iff]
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
    (hs : ∀ i j, ‖z i * z' j * (Nat.card 𝓀[F] : ℂ) ^ (-s)‖ < 1) :
    (IsFiniteMeasureOnCompacts ρ →
      Integrable (fun q ↦ equalRankIntegrand W W' ({v | ∀ i, v i ∈ 𝒪[F]}.indicator 1) s q.out) ρ) ∧
      equalRankIntegral ρ W W' ({v | ∀ i, v i ∈ 𝒪[F]}.indicator 1) s =
        ρ.real (iwasawaCell π 0) * (W 1 * W' 1) *
          ∏ i, ∏ j, (1 - z i * z' j * (Nat.card 𝓀[F] : ℂ) ^ (-s))⁻¹ := by
  rw [equalRankIntegral_def]
  have hcomm (i j : Fin (n + 1)) : z i * z' j * (Nat.card 𝓀[F] : ℂ) ^ (-s) =
      ((Nat.card 𝓀[F] : ℂ) ^ (-s) • z) i * z' j := by
    rw [Pi.smul_apply, smul_eq_mul]
    ring
  simp only [hcomm] at hs ⊢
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
    have hr := ofReal_sqrt_natCard_residueField_ne_zero (F := F)
    have hexp : 2 * ∑ i : Fin (n + 1), (((n + 1 : ℕ) : ℤ) - 1 - 2 * (i : ℤ)) * l.val i =
        -(∑ i : Fin (n + 1), (2 * (i : ℤ) - n) * l.val i) -
          ∑ i : Fin (n + 1), (2 * (i : ℤ) - n) * l.val i := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      push_cast
      ring
    rw [ite_eq_left ((l.isPolynomial_def.1 hl) _), measureReal_iwasawaCell_fin hπ,
      hW.apply_diagonal_zpow hl, hW'.apply_diagonal_zpow hl,
      (isHomogeneous_diagramSchurPoly (R := ℂ)).eval_smul, ← DominantWeight.natCast_card_shape hl,
      zpow_natCast]
    simp only [Complex.ofReal_mul, Complex.ofReal_zpow, Complex.ofReal_natCast]
    rw [natCard_residueField_zpow, hexp, zpow_sub₀ hr, _root_.zpow_neg]
    have hne := zpow_ne_zero (∑ i : Fin (n + 1), (2 * (i : ℤ) - n) * l.val i) hr
    field_simp

variable [MeasurableSpace (GL (Fin (n + 1)) F)] [BorelSpace (GL (Fin (n + 1)) F)]

/-- **Convergence of the unramified integral for `m = n`.** For unramified Whittaker functions `W`
and `W'` with parameters `z` and `z'`, and the characteristic function of `𝒪ⁿ⁺¹`, the integral
converges absolutely if `|zᵢ z'ⱼ q ^ (-s)| < 1` for all `i` and `j`. -/
theorem integrable_equalRankIntegrand_unramified (hπ : IsUniformizer F π)
    (ρ : Measure (UpperUnitriangularQuotient (Fin (n + 1)) F)) [IsFiniteMeasureOnCompacts ρ]
    [SMulInvariantMeasure (GL (Fin (n + 1)) F)ᵐᵒᵖ (UpperUnitriangularQuotient (Fin (n + 1)) F) ρ]
    (hψ : ∃ x ∈ 𝒪[F], ψ ((π : F)⁻¹ * x) ≠ 1)
    (hW : IsUnramifiedWhittakerFunction π ψ z W) (hW' : IsUnramifiedWhittakerFunction π ψ⁻¹ z' W')
    (hs : ∀ i j, ‖z i * z' j * (Nat.card 𝓀[F] : ℂ) ^ (-s)‖ < 1) :
    Integrable (fun q ↦ equalRankIntegrand W W' ({v | ∀ i, v i ∈ 𝒪[F]}.indicator 1) s q.out) ρ :=
  (integrable_and_equalRankIntegral_eq hπ ρ hψ hW hW' hs).1 inferInstance

/-- **The unramified Rankin–Selberg integral for `m = n`.** For unramified Whittaker functions `W`
and `W'` with parameters `z` and `z'`, and the characteristic function of `𝒪ⁿ⁺¹`, the integral is
`∏_{i, j} (1 - zᵢ z'ⱼ q ^ (-s))⁻¹`, the `L`-factor, times `W(1) W'(1)` and the measure of `N K` for
`K = GLₙ₊₁(𝒪)`, if `|zᵢ z'ⱼ q ^ (-s)| < 1` for all `i` and `j`. For an invariant measure that is not
finite on compact sets both sides are zero. -/
theorem equalRankIntegral_unramified (hπ : IsUniformizer F π)
    (ρ : Measure (UpperUnitriangularQuotient (Fin (n + 1)) F))
    [SMulInvariantMeasure (GL (Fin (n + 1)) F)ᵐᵒᵖ (UpperUnitriangularQuotient (Fin (n + 1)) F) ρ]
    (hψ : ∃ x ∈ 𝒪[F], ψ ((π : F)⁻¹ * x) ≠ 1)
    (hW : IsUnramifiedWhittakerFunction π ψ z W) (hW' : IsUnramifiedWhittakerFunction π ψ⁻¹ z' W')
    (hs : ∀ i j, ‖z i * z' j * (Nat.card 𝓀[F] : ℂ) ^ (-s)‖ < 1) :
    equalRankIntegral ρ W W' ({v | ∀ i, v i ∈ 𝒪[F]}.indicator 1) s =
      ρ.real (iwasawaCell π 0) * (W 1 * W' 1) *
        ∏ i, ∏ j, (1 - z i * z' j * (Nat.card 𝓀[F] : ℂ) ^ (-s))⁻¹ :=
  (integrable_and_equalRankIntegral_eq hπ ρ hψ hW hW' hs).2

end EqualRank

/-! ### Unequal rank -/

section UnequalRank

variable {m n : ℕ} {ψ : AddChar F ℂ} {W : GL (Fin (n + 1)) F → ℂ} {W' : GL (Fin (m + 1)) F → ℂ}
  {z : Fin (n + 1) → ℂ} {z' : Fin (m + 1) → ℂ} {s : ℂ}

/-- The vector `(a₀, …, aₘ, 0, …, 0)`. -/
private def extendZero (n : ℕ) (a : Fin (m + 1) → ℤ) (i : Fin (n + 1)) : ℤ :=
  if hi : (i : ℕ) < m + 1 then a ⟨i, hi⟩ else 0

private theorem extendZero_castLE (h : m + 1 ≤ n + 1) (a : Fin (m + 1) → ℤ) (i : Fin (m + 1)) :
    extendZero n a (Fin.castLE h i) = a i := by
  rw [extendZero, dite_eq_left (by simpa using i.is_le)]
  rfl

private theorem antitone_and_nonneg_of_antitone_extendZero (h : m < n) {a : Fin (m + 1) → ℤ}
    (ha : Antitone (extendZero n a)) : Antitone a ∧ ∀ i, 0 ≤ a i := by
  have hle : m + 1 ≤ n + 1 := by omega
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · simpa only [extendZero_castLE] using ha ((Fin.castLE_le_castLE_iff hle).2 hij)
  · have := ha (Fin.le_last (Fin.castLE hle i))
    rwa [extendZero_castLE, extendZero, dite_eq_right (by simp; omega)] at this

private theorem sum_mul_extendZero (h : m < n) (a : Fin (m + 1) → ℤ) (c : ℕ → ℤ) :
    ∑ i : Fin (n + 1), c i * extendZero n a i = ∑ i : Fin (m + 1), c i * a i := by
  have hle : m + 1 ≤ n + 1 := by omega
  refine (Fintype.sum_of_injective (Fin.castLE hle) (Fin.castLE_injective hle) _ _
    (fun i hi ↦ ?_) fun i ↦ by rw [extendZero_castLE, Fin.val_castLE]).symm
  rw [extendZero, dite_eq_right fun hlt ↦ hi ⟨⟨i, hlt⟩, rfl⟩, mul_zero]

private theorem weightOfShape_shape_eq_extendZero {l : DominantWeight (m + 1)}
    (hl : l.IsPolynomial) : (weightOfShape (n + 1) l.shape).val = extendZero n l.val := by
  ext i
  rw [weightOfShape_apply, extendZero]
  split_ifs with hi
  · exact DominantWeight.natCast_rowLen_shape hl ⟨i, hi⟩
  · rw [l.rowLen_shape_eq_zero_of_le (not_lt.1 hi), Nat.cast_zero]

private theorem unequalRankIntegrand_diagonal_zpow_mul (hπ : IsUniformizer F π)
    (h : m + 1 + 0 < n + 1)
    (hW : IsUnramifiedWhittakerFunction π ψ z W) (hW' : IsUnramifiedWhittakerFunction π ψ⁻¹ z' W')
    (a : Fin (m + 1) → ℤ) {k : GL (Fin (m + 1)) F}
    (hk : k ∈ integralGL 𝒪[F] F (Fin (m + 1))) :
    unequalRankIntegrand h W W' s (GeneralLinearGroup.diagonal (fun i ↦ π ^ a i) * k) 0 =
      W (GeneralLinearGroup.diagonal fun i ↦ π ^ extendZero n a i) *
        W' (GeneralLinearGroup.diagonal fun i ↦ π ^ a i) *
          ((Nat.card 𝓀[F] : ℂ) ^ (-s) * ((√(Nat.card 𝓀[F]) : ℝ) : ℂ) ^ ((n : ℤ) - m)) ^
            ∑ i, a i := by
  have hk' : blockEmbedding h.le k 0 ∈ integralGL 𝒪[F] F (Fin (n + 1)) := by
    rw [blockEmbedding_zero]
    obtain ⟨k, rfl⟩ := hk
    exact ⟨stabilizeGL _ _ k, (stabilizeGL_map _ _ k).symm⟩
  have hdiag : (fun i : Fin (n + 1) ↦ if hi : (i : ℕ) < m + 1 then π ^ a ⟨i, hi⟩ else 1) =
      fun i ↦ π ^ extendZero n a i := by
    ext i
    rw [extendZero]
    split_ifs <;> simp
  rw [unequalRankIntegrand_def, blockEmbedding_diagGL_mul, hdiag, hW.apply_mul_of_mem _ hk',
    hW'.apply_mul_of_mem _ hk, map_mul, absDet_eq_one_of_mem_integralGL hk, mul_one,
    absDet_diagonal_zpow_cpow hπ, ← natCard_residueField_cpow_neg_sub]
  push_cast
  ring_nf

private theorem integrable_and_integral_unequalRankIntegrand_eq
    [MeasurableSpace (GL (Fin (m + 1)) F)] [BorelSpace (GL (Fin (m + 1)) F)]
    (hπ : IsUniformizer F π) (h : m + 1 + 0 < n + 1)
    (ρ : Measure (UpperUnitriangularQuotient (Fin (m + 1)) F))
    [SMulInvariantMeasure (GL (Fin (m + 1)) F)ᵐᵒᵖ (UpperUnitriangularQuotient (Fin (m + 1)) F) ρ]
    (hψ : ∃ x ∈ 𝒪[F], ψ ((π : F)⁻¹ * x) ≠ 1)
    (hW : IsUnramifiedWhittakerFunction π ψ z W) (hW' : IsUnramifiedWhittakerFunction π ψ⁻¹ z' W')
    (hs : ∀ i j, ‖z i * z' j * (Nat.card 𝓀[F] : ℂ) ^ (-s)‖ < 1) :
    (IsFiniteMeasureOnCompacts ρ → Integrable (fun q ↦ unequalRankIntegrand h W W' s q.out 0) ρ) ∧
      ∫ q, unequalRankIntegrand h W W' s q.out 0 ∂ρ =
        ρ.real (iwasawaCell π 0) * (W 1 * W' 1) *
          ∏ i, ∏ j, (1 - z i * z' j * (Nat.card 𝓀[F] : ℂ) ^ (-s))⁻¹ := by
  have hcomm (i : Fin (n + 1)) (j : Fin (m + 1)) : z i * z' j * (Nat.card 𝓀[F] : ℂ) ^ (-s) =
      ((Nat.card 𝓀[F] : ℂ) ^ (-s) • z) i * z' j := by
    rw [Pi.smul_apply, smul_eq_mul]
    ring
  simp only [hcomm] at hs ⊢
  refine integrable_and_integral_eq hπ ρ
    (c := fun a ↦ W (GeneralLinearGroup.diagonal fun i ↦ π ^ extendZero n a i) *
      W' (GeneralLinearGroup.diagonal fun i ↦ π ^ a i) *
        ((Nat.card 𝓀[F] : ℂ) ^ (-s) * ((√(Nat.card 𝓀[F]) : ℝ) : ℂ) ^ ((n : ℤ) - m)) ^ ∑ i, a i)
    (fun a q hq ↦ ?_) hs (fun a ha ↦ ?_) fun l hl ↦ ?_
  · obtain ⟨k, hk, rfl⟩ := mem_iwasawaCell.1 hq
    rw [unequalRankIntegrand_out_mk h hW.isWhittakerFunction hW'.isWhittakerFunction,
      unequalRankIntegrand_diagonal_zpow_mul hπ h hW hW' a hk]
  · refine antitone_and_nonneg_of_antitone_extendZero (n := n) (by omega) (not_not.1 fun hanti ↦ ?_)
    exact ha (by rw [hW.apply_diagonal_zpow_eq_zero hπ hψ hanti, zero_mul, zero_mul])
  · have hr := ofReal_sqrt_natCard_residueField_ne_zero (F := F)
    have hshape : l.shape.colLen 0 ≤ n + 1 := l.colLen_zero_shape_le.trans (by omega)
    have hexp : 2 * ∑ i : Fin (m + 1), (((m + 1 : ℕ) : ℤ) - 1 - 2 * (i : ℤ)) * l.val i =
        -(∑ i : Fin (m + 1), (2 * (i : ℤ) - n) * l.val i) -
          ∑ i : Fin (m + 1), (2 * (i : ℤ) - m) * l.val i - ((n : ℤ) - m) * ∑ i, l.val i := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      push_cast
      ring
    have hzl := hW.apply_diagonal_zpow (isPolynomial_weightOfShape (n + 1) l.shape)
    rw [weightOfShape_shape_eq_extendZero hl, shape_weightOfShape hshape,
      sum_mul_extendZero (by omega) l.val fun i ↦ 2 * (i : ℤ) - n] at hzl
    rw [measureReal_iwasawaCell_fin hπ, hzl, hW'.apply_diagonal_zpow hl,
      (isHomogeneous_diagramSchurPoly (R := ℂ)).eval_smul, mul_zpow, ← _root_.zpow_mul]
    simp only [Complex.ofReal_mul, Complex.ofReal_zpow, Complex.ofReal_natCast]
    rw [natCard_residueField_zpow, hexp, zpow_sub₀ hr, zpow_sub₀ hr, _root_.zpow_neg,
      ← DominantWeight.natCast_card_shape hl, zpow_natCast]
    have h1 := zpow_ne_zero (∑ i : Fin (m + 1), (2 * (i : ℤ) - n) * l.val i) hr
    have h2 := zpow_ne_zero (∑ i : Fin (m + 1), (2 * (i : ℤ) - m) * l.val i) hr
    have h3 := zpow_ne_zero (((n : ℤ) - m) * l.shape.card) hr
    field_simp

variable [MeasurableSpace (GL (Fin (m + 1)) F)] [BorelSpace (GL (Fin (m + 1)) F)]

/-- **Convergence of the unramified integral for `m < n` and `j = 0`.** The matrix variable `x` of
the integrand has no rows, so it is `0`. The integral converges absolutely if
`|zᵢ z'ⱼ q ^ (-s)| < 1` for all `i` and `j`. -/
theorem integrable_unequalRankIntegrand_unramified (hπ : IsUniformizer F π) (h : m + 1 + 0 < n + 1)
    (ρ : Measure (UpperUnitriangularQuotient (Fin (m + 1)) F)) [IsFiniteMeasureOnCompacts ρ]
    [SMulInvariantMeasure (GL (Fin (m + 1)) F)ᵐᵒᵖ (UpperUnitriangularQuotient (Fin (m + 1)) F) ρ]
    (hψ : ∃ x ∈ 𝒪[F], ψ ((π : F)⁻¹ * x) ≠ 1)
    (hW : IsUnramifiedWhittakerFunction π ψ z W) (hW' : IsUnramifiedWhittakerFunction π ψ⁻¹ z' W')
    (hs : ∀ i j, ‖z i * z' j * (Nat.card 𝓀[F] : ℂ) ^ (-s)‖ < 1) :
    Integrable (fun q ↦ unequalRankIntegrand h W W' s q.out 0) ρ :=
  (integrable_and_integral_unequalRankIntegrand_eq hπ h ρ hψ hW hW' hs).1 inferInstance

/-- **The unramified Rankin–Selberg integral for `m < n` and `j = 0`.** For unramified Whittaker
functions `W` on `GLₙ₊₁` and `W'` on `GLₘ₊₁` with parameters `z` and `z'`, the integral is
`∏_{i, j} (1 - zᵢ z'ⱼ q ^ (-s))⁻¹`, the `L`-factor, times `W(1) W'(1)`, the measure of `N K` for
`K = GLₘ₊₁(𝒪)` and the mass of the space of `0 × (m + 1)` matrices, which is a point, if
`|zᵢ z'ⱼ q ^ (-s)| < 1` for all `i` and `j`. If the measure on `N \ GLₘ₊₁(F)` is not finite on
compact sets, then both sides are zero. -/
theorem unequalRankIntegral_unramified (hπ : IsUniformizer F π) (h : m + 1 + 0 < n + 1)
    (ρ : Measure (UpperUnitriangularQuotient (Fin (m + 1)) F))
    [SMulInvariantMeasure (GL (Fin (m + 1)) F)ᵐᵒᵖ (UpperUnitriangularQuotient (Fin (m + 1)) F) ρ]
    [MeasurableSpace (Matrix (Fin 0) (Fin (m + 1)) F)]
    (μ : Measure (Matrix (Fin 0) (Fin (m + 1)) F)) (hψ : ∃ x ∈ 𝒪[F], ψ ((π : F)⁻¹ * x) ≠ 1)
    (hW : IsUnramifiedWhittakerFunction π ψ z W) (hW' : IsUnramifiedWhittakerFunction π ψ⁻¹ z' W')
    (hs : ∀ i j, ‖z i * z' j * (Nat.card 𝓀[F] : ℂ) ^ (-s)‖ < 1) :
    unequalRankIntegral h ρ μ W W' s =
      μ.real Set.univ * (ρ.real (iwasawaCell π 0) * (W 1 * W' 1) *
        ∏ i, ∏ j, (1 - z i * z' j * (Nat.card 𝓀[F] : ℂ) ^ (-s))⁻¹) := by
  rw [← (integrable_and_integral_unequalRankIntegrand_eq hπ h ρ hψ hW hW' hs).2,
    unequalRankIntegral_index_zero]
  simp only [unequalRankIntegrand_def, blockEmbedding_zero]

end UnequalRank

end TauCeti.RankinSelberg
