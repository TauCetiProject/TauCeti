/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.DualPair.PlaceProduct
public import TauCeti.Analysis.HeisenbergModel.Fock.Moment

/-!
# The archimedean Tate test vector on a dual pair

For a finite index set `R` with signs `ε : R → ℤˣ`, a finite type `T` of places, and a weight
`m : T → ℕ`, the **Tate test vector** `TauCeti.Fock.tateVector ε T m` on `Hom(R, R)` over `T` is
the Fock vector of the polynomial `∏ τ : T, ∏ i : R, X (τ, i, i) ^ m τ`. Its moments are all
finite (`TauCeti.Fock.hasFiniteMoments_tateVector`).

When `ε` is bijective (a hyperbolic plane, taking each sign `±1` once), every family of
sign-preserving matrices `g : T → U(ε)` is diagonal, and the pair `(g, 1)` acting in the
determinant-twisted Weil representation `TauCeti.Fock.piPairWeil` with weights `1 - m` and `0`
fixes `tateVector ε T m` (`TauCeti.Fock.piPairWeil_tateVector`): the polynomial scales by
`∏ τ, det(g τ) ^ m τ` while the determinant character and vacuum multiplier contribute the inverse.

## Main definitions

* `TauCeti.Fock.tateVector`: the Fock vector of `∏ τ : T, ∏ i : R, X (τ, i, i) ^ m τ`.

## Main results

* `TauCeti.Fock.tateVector_def`, `TauCeti.Fock.tateVector_zero`: defining equation and
  specialization at weight `0` to the vacuum.
* `TauCeti.Fock.hasFiniteMoments_tateVector`: the Tate test vector has finite moments of all orders.
* `TauCeti.Fock.piPairWeil_tateVector`: invariance of the Tate test vector under sign-preserving
  unitary families when `ε` is bijective.

## Provenance

Adapted and generalized (from `InfinitePlace E` to any finite type `T` of places) from
`New.Exchange.tateVector`, `New.Exchange.isSchwartzVector_tateVector`, and
`New.Exchange.realPairWeil_tateVector` in `grh/src/Lib/SiegelWeil/Tower/TestVector.lean` of
`lsernau/grh-lean` (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC).

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, thesis (1950), §2.5.
-/

public noncomputable section

open Matrix MvPolynomial

namespace TauCeti.Fock

variable {R : Type*} [Fintype R] [DecidableEq R] (ε : R → ℤˣ) (T : Type*) [Fintype T]
  [DecidableEq T]

/-- The **Tate test vector** of weight `m : T → ℕ` on the Fock space of `Hom(R, R)` over `T`:
the polynomial Fock vector of `∏ τ : T, ∏ i : R, X (τ, i, i) ^ m τ`. -/
def tateVector (m : T → ℕ) : FockSpace (blockSign T (pairSigns ε ε)) :=
  polyVector (blockSign T (pairSigns ε ε)) (∏ τ : T, ∏ i : R, X (τ, i, i) ^ m τ)

/-- Unfold `tateVector` into `polyVector` of the diagonal monomial product. -/
theorem tateVector_def (m : T → ℕ) :
    tateVector ε T m =
      polyVector (blockSign T (pairSigns ε ε)) (∏ τ : T, ∏ i : R, X (τ, i, i) ^ m τ) :=
  (rfl)

/-- At weight `0`, the Tate test vector is the vacuum. -/
@[simp]
theorem tateVector_zero :
    tateVector ε T 0 = ReproducingModel.vacuum := by
  simp [tateVector_def, polyVector_one]

/-- All moments of the Tate test vector are finite. -/
theorem hasFiniteMoments_tateVector (m : T → ℕ) :
    HasFiniteMoments (tateVector ε T m) :=
  hasFiniteMoments_polyVector _

/-- **Invariance of the Tate test vector under sign-preserving families.** Let `ε : R → ℤˣ` take
each sign `±1` once (`Function.Bijective ε`). For any family `g : T → U(ε)` whose components do
not mix the signs, the pair `(g, 1)` acting in `piPairWeil` with weights `1 - m` and `0` fixes
`tateVector ε T m`. -/
theorem piPairWeil_tateVector (hε : Function.Bijective ε) (m : T → ℕ)
    (g : T → unitaryGroup ε)
    (hg : ∀ τ i j, ε i ≠ ε j → ((g τ : GL R ℂ) : Matrix R R ℂ) i j = 0) :
    piPairWeil ε ε T (fun τ ↦ 1 - (m τ : ℤ)) 0 (g, 1) (tateVector ε T m) =
      tateVector ε T m := by
  -- Every `g τ` is diagonal because `ε` is injective, so its determinant is the product of its
  -- diagonal entries and also the product of its `1 × 1` sign-block determinants.
  have h_diag (τ : T) : ((g τ : GL R ℂ) : Matrix R R ℂ).IsDiag :=
    fun i j hij ↦ hg τ i j (hε.injective.ne hij)
  have h_det (τ : T) : ∏ i : R, ((g τ : GL R ℂ) : Matrix R R ℂ) i i =
      ((g τ : GL R ℂ) : Matrix R R ℂ).det := by
    simpa [det_diagonal] using congrArg Matrix.det (h_diag τ).diagonal_diag
  have h_card (σ : ℤˣ) : Fintype.card {c : R // ε c = σ} = 1 := by
    obtain ⟨r, hr, huniq⟩ := hε.existsUnique σ
    have : Unique {c : R // ε c = σ} := ⟨⟨⟨r, hr⟩⟩, fun ⟨c, hc⟩ ↦ Subtype.ext (huniq c hc)⟩
    exact Fintype.card_unique
  have h_block_det (τ : T) :
      ∏ σ : ℤˣ, (((g τ : GL R ℂ) : Matrix R R ℂ).toSquareBlock ε σ).det =
        ((g τ : GL R ℂ) : Matrix R R ℂ).det := by
    rw [← h_det τ]
    refine Fintype.prod_equiv (Equiv.ofBijective ε hε).symm _ _ fun σ ↦ ?_
    set r : R := (Equiv.ofBijective ε hε).symm σ
    have hr : ε r = σ := (Equiv.ofBijective ε hε).apply_symm_apply σ
    have : Unique {c : R // ε c = σ} :=
      ⟨⟨⟨r, hr⟩⟩, fun ⟨c, hc⟩ ↦ Subtype.ext (hε.injective (hc.trans hr.symm))⟩
    rw [det_unique]
    have h_def : (default : {c : R // ε c = σ}).val = r :=
      hε.injective ((default : {c : R // ε c = σ}).property.trans hr.symm)
    simp [h_def]
  -- Expand `piPairWeil` on the polynomial vector and evaluate both the character and substitution.
  rw [tateVector_def, piPairWeil_polyVector_of_signBlocks T _ _ (g, 1) hg (fun _ i j h ↦ by
    simp [one_apply_ne (fun hij ↦ h (congrArg ε hij))])]
  simp only [Pi.one_apply]
  set M : Matrix (T × R × R) (T × R × R) ℂ := Matrix.of fun a i ↦
    if a.1 = i.1 then
      if ε a.2.1 = ε a.2.2 then ((g a.1 : GL R ℂ) : Matrix R R ℂ) i.2.1 a.2.1 *
        (((1 : unitaryGroup ε)⁻¹ : GL R ℂ) : Matrix R R ℂ) a.2.2 i.2.2
      else (((g a.1 : GL R ℂ)⁻¹ : GL R ℂ) : Matrix R R ℂ) a.2.1 i.2.1 *
        (((1 : unitaryGroup ε) : GL R ℂ) : Matrix R R ℂ) i.2.2 a.2.2
    else 0
  have h_subst (τ : T) (i : R) :
      linearSubst M (X (τ, i, i)) = ((g τ : GL R ℂ) : Matrix R R ℂ) i i • X (τ, i, i) := by
    rw [linearSubst_X, Fintype.sum_eq_single (τ, i, i)]
    · simp [M, smul_eq_C_mul]
    · rintro ⟨τ', j, k⟩ hne
      by_cases hτ : τ = τ'
      · subst hτ
        by_cases hk : i = k
        · subst hk
          have hj : j ≠ i := fun h ↦ hne (by simp [h])
          simp [M, h_diag τ hj]
        · simp [M, one_apply_ne hk]
      · simp [M, hτ]
  have h_poly :
      linearSubst M (∏ τ : T, ∏ i : R, X (τ, i, i) ^ m τ) =
        (∏ τ : T, ((g τ : GL R ℂ) : Matrix R R ℂ).det ^ m τ) •
          ∏ τ : T, ∏ i : R, X (τ, i, i) ^ m τ := by
    simp only [map_prod, map_pow, h_subst, smul_pow, Finset.prod_smul]
    congr 1
    exact Finset.prod_congr rfl fun τ _ ↦ by rw [Finset.prod_pow, h_det τ]
  have h_char (τ : T) :
      ∏ σ : ℤˣ, (((g τ : GL R ℂ) : Matrix R R ℂ).toSquareBlock ε σ).det ^
          (1 - (m τ : ℤ) - Fintype.card {c : R // ε c = -σ}) *
        ((((1 : unitaryGroup ε) : GL R ℂ) : Matrix R R ℂ).toSquareBlock ε σ).det ^
          ((0 : T → ℤ) τ + Fintype.card {r : R // ε r = -σ}) =
        (((g τ : GL R ℂ) : Matrix R R ℂ).det ^ m τ)⁻¹ := by
    simp only [h_card, Nat.cast_one, sub_sub, add_comm (m τ : ℤ) 1, sub_add_cancel_left,
      OneMemClass.coe_one, Units.val_one, toSquareBlock_one, det_one, _root_.one_zpow, mul_one,
      _root_.zpow_neg, zpow_natCast]
    rw [Finset.prod_inv_distrib, Finset.prod_pow, h_block_det τ]
  simp_rw [h_char, h_poly, map_smul, smul_smul, ← Finset.prod_mul_distrib]
  have h_mul : ∏ τ : T, (((g τ : GL R ℂ) : Matrix R R ℂ).det ^ m τ)⁻¹ *
      ((g τ : GL R ℂ) : Matrix R R ℂ).det ^ m τ = 1 :=
    Finset.prod_eq_one fun τ _ ↦ inv_mul_cancel₀ (pow_ne_zero _ (g τ : GL R ℂ).det_ne_zero)
  rw [h_mul, one_smul]

end TauCeti.Fock
