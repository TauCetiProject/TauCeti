/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Sum
public import TauCeti.LinearAlgebra.IntegralLattice.Scaling
public import TauCeti.LinearAlgebra.IntegralLattice.Unimodular
public import TauCeti.LinearAlgebra.IntegralLattice.Unit
import TauCeti.LinearAlgebra.IntegralLattice.Examples
import TauCeti.LinearAlgebra.IntegralLattice.Milgram
import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Isotropic.Basic
import TauCeti.LinearAlgebra.IntegralLattice.PosDef.EvenUnimodular
import TauCeti.LinearAlgebra.IntegralLattice.Signature
import TauCeti.NumberTheory.IntegralLattice.RationalForm
import TauCeti.NumberTheory.IntegralLattice.Unimodular.Genus

/-!
# Indefinite unimodular lattices

An indefinite unimodular lattice is isotropic over `ℚ`. Two odd unimodular lattices of the same
signature `(t₊, 0, t₋)` with `t₊ > 0` and `t₋ > 0` are isometric, and each of them is isometric to
the standard lattice `I_{t₊,t₋} = ⟨1⟩ ^ t₊ ⊕ ⟨-1⟩ ^ t₋`, here the orthogonal sum of the unit
lattice of rank `t₊` and the negated unit lattice of rank `t₋`.

The proof follows Serre. An odd unimodular lattice lies in the genus of the standard lattice of
its signature (`TauCeti.IntegralLattice.sameGenus_iff_of_isUnimodular`), so the Hasse–Minkowski
theorem makes their rational forms isometric
(`TauCeti.IntegralLattice.SameGenus.form_equivalent`). In the indefinite case the standard
lattice contains the isotropic vector `e₊ + e₋`, so the rational form of the lattice is isotropic.
An odd unimodular lattice with isotropic rational form splits as `⟨ε⟩ ⊕ Y` for either sign
`ε = ±1`, with `Y` unimodular and representing `-ε`
(`TauCeti.IntegralLattice.IsUnimodular.exists_isometry_rankOne_orthogonalSum`), so `Y` is odd
again. Choosing `ε` so that `Y` stays indefinite as long as its rank is at least two, induction
on the rank reduces the comparison to rank one, where a unimodular lattice is `⟨1⟩` or `⟨-1⟩`.
An even indefinite unimodular lattice is isotropic over `ℚ` as well: by Milgram's theorem its
indices satisfy `8 ∣ t₊ - t₋`, so it lies in the genus of an orthogonal sum of hyperbolic planes
and `E₈ ^ k` or its negative.

In the classification, both oddness and indefiniteness are needed. The hyperbolic plane `U` and
`⟨1⟩ ⊕ ⟨-1⟩` are unimodular of signature `(1, 0, 1)`, and only the second is odd. Positive definite
odd unimodular lattices of one rank need not be isometric: from rank `9` on there are others
besides the unit lattice, the first being `E₈ ⊕ ⟨1⟩`.

## Main results

* `TauCeti.IntegralLattice.IsUnimodular.not_anisotropic_norm`: an indefinite unimodular lattice is
  isotropic over `ℚ`.
* `TauCeti.IntegralLattice.nonempty_isometry_of_isUnimodular_of_not_isEven_of_isIndefinite`: odd
  unimodular lattices with equal signatures, one of them indefinite, are isometric.
* `TauCeti.IntegralLattice.IsUnimodular.nonempty_isometry_unitLattice_orthogonalSum_neg`: an odd
  indefinite unimodular lattice of signature `(t₊, 0, t₋)` is isometric to `I_{t₊,t₋}`.

## References

* J.-P. Serre, *A Course in Arithmetic*, Chapter V, §2.2.
* J. Milnor and D. Husemoller, *Symmetric Bilinear Forms*, Chapter II.
-/

public section

open Module

namespace TauCeti.IntegralLattice

universe u v

variable {V : Type u} {W : Type v} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

/-- An odd indefinite unimodular lattice is isotropic over `ℚ`: it lies in the genus of the
standard lattice `I_{t₊,t₋}`, which contains the isotropic vector `e₊ + e₋`. -/
private theorem not_anisotropic_norm_of_not_isEven {L : IntegralLattice V} (hL : L.IsUnimodular)
    (hodd : ¬L.IsEven) (hind : L.IsIndefinite) : ¬L.norm.Anisotropic := by
  obtain ⟨hpos, hneg⟩ := L.isIndefinite_iff_sigPos_pos_and_sigNeg_pos.mp hind
  have : Nonempty (Fin L.sigPos) := ⟨⟨0, hpos⟩⟩
  have : Nonempty (Fin L.sigNeg) := ⟨⟨0, hneg⟩⟩
  set I := (unitLattice (Fin L.sigPos)).orthogonalSum (-unitLattice (Fin L.sigNeg))
  have : I.IsNondegenerate := ⟨(isUnimodular_unitLattice_orthogonalSum_neg _ _).nondegenerate⟩
  have hsig : I.signature = L.signature := by
    rw [signature_unitLattice_orthogonalSum_neg, Fintype.card_fin, Fintype.card_fin, signature,
      hL.sigNull_eq_zero]
  have hgenus : I.SameGenus L :=
    (sameGenus_iff_of_isUnimodular (isUnimodular_unitLattice_orthogonalSum_neg _ _) hL).mpr
      ⟨hsig, iff_of_false (not_isEven_unitLattice_orthogonalSum_neg _ _) hodd⟩
  -- The vector `e₊ + e₋` of `I` is isotropic and nonzero.
  let x : (Fin L.sigPos → ℚ) × (Fin L.sigNeg → ℚ) := (Pi.single ⟨0, hpos⟩ 1, Pi.single ⟨0, hneg⟩ 1)
  have hx : I.form x x = 0 := by
    simp [I, x, orthogonalSum_form, neg_form, unitLattice_form_apply, Pi.single_apply]
  have hx₀ : x ≠ 0 := fun h ↦ by
    simpa [x] using congrArg (fun p ↦ p.1 ⟨0, hpos⟩) h
  rw [norm_def]
  exact fun ha ↦ hx₀ (hgenus.anisotropic_iff.mpr ha x hx)

/-- The orthogonal sum of `m` hyperbolic planes and `E₈ ^ k`: an even unimodular lattice of
signature `(m + 8 * k, 0, m)`. -/
private theorem exists_isEven_isUnimodular_signature (m k : ℕ) :
    ∃ (X : Type) (_ : AddCommGroup X) (_ : Module ℚ X) (H : IntegralLattice X), H.IsEven ∧
      H.IsUnimodular ∧ H.signature = (m + 8 * k, 0, m) := by
  induction m with
  | zero =>
    refine ⟨_, _, _, e8PowLattice k, isEven_e8PowLattice k, isUnimodular_e8PowLattice k, ?_⟩
    rw [(isPosDef_e8PowLattice k).signature_eq, finrank_e8PowLattice, zero_add]
  | succ m ih =>
    obtain ⟨X, _, _, H, hHe, hHu, hHs⟩ := ih
    refine ⟨_, _, _, hyperbolicPlane.orthogonalSum H,
      (isEven_orthogonalSum_iff _ _).2 ⟨isEven_hyperbolicPlane, hHe⟩,
      (isUnimodular_orthogonalSum_iff _ _).2 ⟨isUnimodular_hyperbolicPlane, hHu⟩, ?_⟩
    have h1 := hyperbolicPlane_signature
    simp only [signature, Prod.mk.injEq] at h1 hHs
    rw [signature_orthogonalSum, Prod.mk.injEq, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> omega

/-- An even indefinite unimodular lattice is isotropic over `ℚ`: its signature `(t₊, 0, t₋)` has
`8 ∣ t₊ - t₋`, so it lies in the genus of the sum of a hyperbolic plane and an even unimodular
lattice of signature `(t₊ - 1, 0, t₋ - 1)`. -/
private theorem not_anisotropic_norm_of_isEven {L : IntegralLattice V} (hL : L.IsUnimodular)
    (he : L.IsEven) (hind : L.IsIndefinite) : ¬L.norm.Anisotropic := by
  obtain ⟨hpos, hneg⟩ := L.isIndefinite_iff_sigPos_pos_and_sigNeg_pos.mp hind
  have h8 := L.eight_dvd_sigPos_sub_sigNeg_of_isUnimodular he hL
  obtain ⟨Y, _, _, K, hKe, hKu, hKs⟩ : ∃ (Y : Type) (_ : AddCommGroup Y) (_ : Module ℚ Y)
      (K : IntegralLattice Y), K.IsEven ∧ K.IsUnimodular ∧
        K.signature = (L.sigPos - 1, 0, L.sigNeg - 1) := by
    rcases le_total L.sigNeg L.sigPos with h | h
    · obtain ⟨Y, _, _, K, hKe, hKu, hKs⟩ :=
        exists_isEven_isUnimodular_signature (L.sigNeg - 1) ((L.sigPos - L.sigNeg) / 8)
      refine ⟨Y, _, _, K, hKe, hKu, ?_⟩
      rw [hKs, Prod.mk.injEq, Prod.mk.injEq]
      refine ⟨?_, ?_, ?_⟩ <;> omega
    · obtain ⟨Y, _, _, K, hKe, hKu, hKs⟩ :=
        exists_isEven_isUnimodular_signature (L.sigPos - 1) ((L.sigNeg - L.sigPos) / 8)
      refine ⟨Y, _, _, -K, (isEven_neg_iff K).2 hKe, (isUnimodular_neg_iff K).2 hKu, ?_⟩
      simp only [signature, Prod.mk.injEq] at hKs
      rw [signature_neg, hKs.1, hKs.2.1, hKs.2.2, Prod.mk.injEq, Prod.mk.injEq]
      refine ⟨?_, ?_, ?_⟩ <;> omega
  have hHu := (isUnimodular_orthogonalSum_iff hyperbolicPlane K).2
    ⟨isUnimodular_hyperbolicPlane, hKu⟩
  have hHe := (isEven_orthogonalSum_iff hyperbolicPlane K).2 ⟨isEven_hyperbolicPlane, hKe⟩
  have hsig : L.signature = (hyperbolicPlane.orthogonalSum K).signature := by
    have h1 := hyperbolicPlane_signature
    simp only [signature, Prod.mk.injEq] at h1 hKs
    rw [signature_orthogonalSum, signature, hL.sigNull_eq_zero, Prod.mk.injEq, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> omega
  have hH : ¬(hyperbolicPlane.orthogonalSum K).form.toQuadraticMap.Anisotropic := fun h ↦ by
    have h0 := h (![1, 0], 0) (by simp)
    simpa using congrFun (congrArg Prod.fst h0) 0
  rw [norm_def]
  exact fun ha ↦ hH
    (((sameGenus_iff_of_isUnimodular hL hHu).mpr ⟨hsig, iff_of_true he hHe⟩).anisotropic_iff.mp ha)

/-- **An indefinite unimodular lattice is isotropic over `ℚ`**: some nonzero rational vector has
norm zero. -/
theorem IsUnimodular.not_anisotropic_norm {L : IntegralLattice V} (hL : L.IsUnimodular)
    (hind : L.IsIndefinite) : ¬L.norm.Anisotropic := by
  by_cases he : L.IsEven
  · exact not_anisotropic_norm_of_isEven hL he hind
  · exact not_anisotropic_norm_of_not_isEven hL he hind

/-- The sign `ε` of the line split off in the induction: `ε = 1` when `t₊ ≥ 2`, and `ε = -1`
otherwise. -/
private theorem exists_isUnit_rankOne_sig (r : ℕ) : ∃ ε : ℤ, IsUnit ε ∧
    ((rankOne ε).sigPos = 1 ∧ (rankOne ε).sigNeg = 0 ∧ 2 ≤ r ∨
      (rankOne ε).sigPos = 0 ∧ (rankOne ε).sigNeg = 1 ∧ r ≤ 1) := by
  by_cases h : 2 ≤ r
  · have h1 := rankOne_signature_of_pos (a := 1) one_pos
    simp only [signature, Prod.mk.injEq] at h1
    exact ⟨1, isUnit_one, .inl ⟨h1.1, h1.2.2, h⟩⟩
  · have h1 := rankOne_signature_of_neg (a := -1) (by norm_num)
    simp only [signature, Prod.mk.injEq] at h1
    exact ⟨-1, isUnit_one.neg, .inr ⟨h1.1, h1.2.2, by omega⟩⟩

/-- The comparison, by strong induction on the rank `n + 2`. Both lattices split as `⟨ε⟩ ⊕ Y`
with `Y` odd and unimodular, with `ε = 1` when `t₊ ≥ 2` and `ε = -1` otherwise; then `Y` is
indefinite unless it has rank one. -/
private theorem nonempty_isometry_of_finrank_eq_add_two (n : ℕ) :
    ∀ {V : Type u} {W : Type v} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
      {L : IntegralLattice V} {M : IntegralLattice W}, finrank ℤ L = n + 2 →
      L.IsUnimodular → M.IsUnimodular → ¬L.IsEven → ¬M.IsEven → L.IsIndefinite →
      L.signature = M.signature → Nonempty (Isometry L M) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V W _ _ _ _ L M hrank hL hM hLo hMo hind hsig
  have hsig' := hsig
  simp only [signature, Prod.mk.injEq] at hsig'
  obtain ⟨hp, hz, hn⟩ := hsig'
  have hind' := L.isIndefinite_iff_sigPos_pos_and_sigNeg_pos.mp hind
  have hMind : M.IsIndefinite :=
    M.isIndefinite_iff_sigPos_pos_and_sigNeg_pos.mpr ⟨hp ▸ hind'.1, hn ▸ hind'.2⟩
  have hLrank : L.sigPos + L.sigNeg = n + 2 := by
    have := L.signature_sum_eq_finrank
    rw [← L.finrank_carrier, hL.sigNull_eq_zero] at this
    omega
  obtain ⟨ε, hε, hεsig⟩ := exists_isUnit_rankOne_sig L.sigPos
  obtain ⟨S, hSu, ⟨y, hy⟩, ⟨e⟩⟩ := hL.exists_isometry_rankOne_orthogonalSum hLo
    (hL.not_anisotropic_norm hind) hε
  obtain ⟨T, hTu, ⟨z, hz'⟩, ⟨f⟩⟩ := hM.exists_isometry_rankOne_orthogonalSum hMo
    (hM.not_anisotropic_norm hMind) hε
  -- The complements have equal signatures, and rank one less.
  have hYp := e.sigPos_eq
  have hYz := e.sigNull_eq
  have hYn := e.sigNeg_eq
  have hZp := f.sigPos_eq
  have hZz := f.sigNull_eq
  have hZn := f.sigNeg_eq
  have hYr := e.finrank_carrier_eq
  have hZr := f.finrank_carrier_eq
  rw [sigPos_orthogonalSum] at hYp hZp
  rw [sigNull_orthogonalSum] at hYz hZz
  rw [sigNeg_orthogonalSum] at hYn hZn
  rw [finrank_orthogonalSum, finrank_rankOne] at hYr hZr
  have hMrank : finrank ℤ M = n + 2 := (L.finrank_eq_of_signature_eq hsig) ▸ hrank
  have hεodd : Odd (-ε) := by rcases Int.isUnit_iff.mp hε with rfl | rfl <;> decide
  obtain ⟨g⟩ : Nonempty (Isometry
      (ofIntegralForm (L.integralForm.restrict S) (L.isSymm_integralForm.restrict S))
      (ofIntegralForm (M.integralForm.restrict T) (M.isSymm_integralForm.restrict T))) := by
    rcases n with _ | m
    · rw [isUnimodular_iff_discriminant_eq_one] at hSu hTu
      refine nonempty_isometry_of_finrank_le_one (by omega) (by omega) ?_
      simp only [determinant_eq_neg_one_pow_sigNeg_mul_discriminant, hSu, hTu]
      congr 2
      omega
    · refine ih m (by omega) (by omega) hSu hTu (not_isEven_of_odd_integralNorm _ (hy ▸ hεodd))
        (not_isEven_of_odd_integralNorm _ (hz' ▸ hεodd))
        ((isIndefinite_iff_sigPos_pos_and_sigNeg_pos _).mpr ⟨by omega, by omega⟩) ?_
      simp only [signature, Prod.mk.injEq]
      omega
  exact ⟨e.symm.trans (((Isometry.refl _).orthogonalSum g).trans f)⟩

/-- **Odd indefinite unimodular lattices are classified by their signature.** Two odd unimodular
lattices with equal signatures, one of them indefinite, are isometric. -/
theorem nonempty_isometry_of_isUnimodular_of_not_isEven_of_isIndefinite {L : IntegralLattice V}
    {M : IntegralLattice W} (hL : L.IsUnimodular) (hM : M.IsUnimodular) (hLo : ¬L.IsEven)
    (hMo : ¬M.IsEven) (hind : L.IsIndefinite) (hsig : L.signature = M.signature) :
    Nonempty (Isometry L M) := by
  have hrank : finrank ℤ L = finrank ℤ L - 2 + 2 := by
    have := L.signature_sum_eq_finrank
    rw [← L.finrank_carrier] at this
    have := L.isIndefinite_iff_sigPos_pos_and_sigNeg_pos.mp hind
    omega
  exact nonempty_isometry_of_finrank_eq_add_two _ hrank hL hM hLo hMo hind hsig

/-- **The normal form of an odd indefinite unimodular lattice.** An odd indefinite unimodular
lattice of signature `(t₊, 0, t₋)` is isometric to `I_{t₊,t₋} = ⟨1⟩ ^ t₊ ⊕ ⟨-1⟩ ^ t₋`, the
orthogonal sum of the unit lattice of rank `t₊` and the negated unit lattice of rank `t₋`. -/
theorem IsUnimodular.nonempty_isometry_unitLattice_orthogonalSum_neg {L : IntegralLattice V}
    (hL : L.IsUnimodular) (hodd : ¬L.IsEven) (hind : L.IsIndefinite) :
    Nonempty (Isometry L
      ((unitLattice (Fin L.sigPos)).orthogonalSum (-unitLattice (Fin L.sigNeg)))) := by
  have : Nonempty (Fin L.sigPos) :=
    ⟨⟨0, (L.isIndefinite_iff_sigPos_pos_and_sigNeg_pos.mp hind).1⟩⟩
  refine nonempty_isometry_of_isUnimodular_of_not_isEven_of_isIndefinite hL
    (isUnimodular_unitLattice_orthogonalSum_neg _ _) hodd
    (not_isEven_unitLattice_orthogonalSum_neg _ _) hind ?_
  rw [signature_unitLattice_orthogonalSum_neg, Fintype.card_fin, Fintype.card_fin, signature,
    hL.sigNull_eq_zero]

end TauCeti.IntegralLattice
