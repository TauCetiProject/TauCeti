/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.DualPair.DeterminantVector

/-!
# The archimedean Tate test vector on a dual pair

For a finite index set `R` with signs `ε : R → ℤˣ`, a finite type `T` of places, and a weight
`m : T → ℕ`, the **Tate test vector** `TauCeti.Fock.tateVector ε T m` on `Hom(R, R)` over `T` is
the Fock vector of the polynomial `∏ τ : T, ∏ i : R, X (τ, i, i) ^ m τ`. Its moments are all
finite (`TauCeti.Fock.hasFiniteMoments_tateVector`).

If `ε` is injective, this is the determinant vector `TauCeti.Fock.detVector` of the identity
matrices with the exponents `m τ` for both signs (`TauCeti.Fock.tateVector_eq_detVector`). So when
`ε` is bijective (a hyperbolic plane, taking each sign `±1` once), for a family `g : T → U(ε)` of
sign-preserving matrices the pair `(g, 1)`, acting in the determinant-twisted Weil representation
`TauCeti.Fock.piPairWeil` with weights `1 - m` and `0`, fixes `tateVector ε T m`
(`TauCeti.Fock.piPairWeil_tateVector_eq_self`): the polynomial scales by `∏ τ, det(g τ) ^ m τ`
while the determinant character and vacuum multiplier contribute the inverse.

## Main definitions

* `TauCeti.Fock.tateVector`: the Fock vector of `∏ τ : T, ∏ i : R, X (τ, i, i) ^ m τ`.

## Main results

* `TauCeti.Fock.tateVector_def`, `TauCeti.Fock.tateVector_zero`: defining equation and
  specialization at weight `0` to the vacuum.
* `TauCeti.Fock.hasFiniteMoments_tateVector`: the Tate test vector has finite moments of all orders.
* `TauCeti.Fock.tateVector_eq_detVector`: the Tate test vector is a determinant vector when `ε` is
  injective.
* `TauCeti.Fock.piPairWeil_tateVector_eq_self`: invariance of the Tate test vector under
  sign-preserving unitary families when `ε` is bijective.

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

/-- **The Tate test vector is a determinant vector.** If `ε` takes each sign at most once, the
block of each sign has at most one index, so the determinants of the linear forms of the identity
matrix are the variables `X (τ, i, i)`, and `1` for a sign that `ε` does not take. -/
theorem tateVector_eq_detVector (hε : Function.Injective ε) (m : T → ℕ) :
    tateVector ε T m = detVector ε ε (fun τ _ ↦ m τ) 1 := by
  rw [tateVector_def, detVector_def, detPoly_def]
  congr 1
  refine Finset.prod_congr rfl fun τ _ ↦ Fintype.prod_of_injective ε hε _ _ (fun σ hσ ↦ ?_)
    fun i ↦ ?_
  · have : IsEmpty {j // ε j = σ} := ⟨fun j ↦ hσ ⟨j, j.property⟩⟩
    rw [det_isEmpty, one_pow]
  · have : Subsingleton {j // ε j = ε i} :=
      ⟨fun a b ↦ Subtype.ext (hε (a.property.trans b.property.symm))⟩
    rw [det_eq_elem_of_subsingleton _ ⟨i, rfl⟩, signBlockForm_apply,
      Fintype.sum_subsingleton _ ⟨i, rfl⟩]
    simp

/-- **Invariance of the Tate test vector under sign-preserving families.** Let `ε : R → ℤˣ` take
each sign `±1` once (`Function.Bijective ε`). For any family `g : T → U(ε)` whose components do
not mix the signs, the pair `(g, 1)` acting in `piPairWeil` with weights `1 - m` and `0` fixes
`tateVector ε T m`. -/
theorem piPairWeil_tateVector_eq_self (hε : Function.Bijective ε) (m : T → ℕ)
    (g : T → unitaryGroup ε)
    (hg : ∀ τ i j, ε i ≠ ε j → ((g τ : GL R ℂ) : Matrix R R ℂ) i j = 0) :
    piPairWeil ε ε T (fun τ ↦ 1 - (m τ : ℤ)) 0 (g, 1) (tateVector ε T m) =
      tateVector ε T m := by
  have h_card (σ : ℤˣ) : Fintype.card {c : R // ε c = σ} = 1 :=
    Fintype.card_eq_one_iff_nonempty_unique.2 <|
      (unique_subtype_iff_existsUnique _).2 (hε.existsUnique σ)
  rw [tateVector_eq_detVector ε T hε.injective]
  exact piPairWeil_detVector_eq_self _ _ _ _ g hg fun τ r ↦ by simp [h_card]

end TauCeti.Fock
