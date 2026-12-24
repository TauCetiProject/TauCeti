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
import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Isotropic.Basic
import TauCeti.NumberTheory.IntegralLattice.RationalForm
import TauCeti.NumberTheory.IntegralLattice.Unimodular.Genus

/-!
# Odd indefinite unimodular lattices

Two odd unimodular lattices of the same signature `(t₊, 0, t₋)` with `t₊ > 0` and `t₋ > 0` are
isometric, and each of them is isometric to the standard lattice
`I_{t₊,t₋} = ⟨1⟩ ^ t₊ ⊕ ⟨-1⟩ ^ t₋`, here the orthogonal sum of the unit lattice of rank `t₊` and
the negated unit lattice of rank `t₋`.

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

Both hypotheses are needed. The hyperbolic plane `U` and `⟨1⟩ ⊕ ⟨-1⟩` are unimodular of signature
`(1, 0, 1)`, and only the second is odd. Positive definite odd unimodular lattices of one rank need
not be isometric: from rank `12` on there are others besides the unit lattice.

## Main results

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

/-! ### The standard odd lattices `I_{r,s}` -/

section Standard

variable (ι κ : Type*) [Fintype ι] [Fintype κ]

private theorem isUnimodular_unitLattice_orthogonalSum_neg :
    ((unitLattice ι).orthogonalSum (-unitLattice κ)).IsUnimodular :=
  (isUnimodular_orthogonalSum_iff _ _).mpr
    ⟨isUnimodular_unitLattice ι, (isUnimodular_neg_iff _).mpr (isUnimodular_unitLattice κ)⟩

private theorem not_isEven_unitLattice_orthogonalSum_neg [Nonempty ι] :
    ¬((unitLattice ι).orthogonalSum (-unitLattice κ)).IsEven := by
  rw [isEven_orthogonalSum_iff]
  exact fun h ↦ not_isEven_unitLattice ι h.1

private theorem signature_unitLattice_orthogonalSum_neg :
    ((unitLattice ι).orthogonalSum (-unitLattice κ)).signature =
      (Fintype.card ι, 0, Fintype.card κ) := by
  simp [signature_orthogonalSum, sigPos_neg, sigNeg_neg, sigPos_unitLattice, sigNeg_unitLattice,
    sigNull_unitLattice]

end Standard

variable {V : Type u} {W : Type v} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

/-- **An odd indefinite unimodular lattice is isotropic over `ℚ`.** It lies in the genus of the
standard lattice `I_{t₊,t₋}`, whose rational form is isometric to its own by the Hasse–Minkowski
theorem, and `I_{t₊,t₋}` contains the isotropic vector `e₊ + e₋`. -/
private theorem IsUnimodular.not_anisotropic_norm {L : IntegralLattice V} (hL : L.IsUnimodular)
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
  obtain ⟨f⟩ := hgenus.form_equivalent
  -- The vector `e₊ + e₋` of `I` is isotropic and nonzero; its image in `V` is again isotropic.
  let x : (Fin L.sigPos → ℚ) × (Fin L.sigNeg → ℚ) := (Pi.single ⟨0, hpos⟩ 1, Pi.single ⟨0, hneg⟩ 1)
  have hx : I.form x x = 0 := by
    simp [I, x, orthogonalSum_form, neg_form, unitLattice_form_apply, Pi.single_apply]
  have hx₀ : x ≠ 0 := fun h ↦ by
    simpa [x] using congrArg (fun p ↦ p.1 ⟨0, hpos⟩) h
  intro haniso
  refine hx₀ (f.injective ((haniso (f x) ?_).trans (map_zero f).symm))
  rw [norm_apply, f.map_app, hx]

/-- In a basis of a rank-one lattice representing a unit `δ`, the Gram matrix is `(δ)`: a vector
`x = k • b 0` has norm `k² · B(b 0, b 0) = δ`, which forces `k² = 1`. -/
private theorem gramMatrix_eq_of_integralNorm_eq {L : IntegralLattice V} (b : Basis (Fin 1) ℤ L)
    {δ : ℤ} (hδ : IsUnit δ) {x : L} (hx : L.integralNorm x = δ) :
    L.gramMatrix b = Matrix.of fun _ _ ↦ δ := by
  obtain ⟨k, rfl⟩ : ∃ k : ℤ, x = k • b 0 := ⟨b.repr x 0, by simpa using (b.sum_repr x).symm⟩
  simp only [integralNorm_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] at hx
  have hkk : k * k = 1 := Int.isUnit_mul_self (isUnit_of_mul_isUnit_left (hx ▸ hδ))
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0, gramMatrix_apply, Matrix.of_apply]
  linear_combination hx - L.integralForm (b 0) (b 0) * hkk

/-- Two rank-one lattices that represent the same unit are isometric: both have Gram matrix `(δ)`
in a basis. -/
private theorem nonempty_isometry_of_finrank_eq_one {L : IntegralLattice V} {M : IntegralLattice W}
    (hL : finrank ℤ L = 1) (hM : finrank ℤ M = 1) {δ : ℤ} (hδ : IsUnit δ) {x : L} {y : M}
    (hx : L.integralNorm x = δ) (hy : M.integralNorm y = δ) : Nonempty (Isometry L M) := by
  let bL := Module.finBasisOfFinrankEq ℤ L hL
  let bM := Module.finBasisOfFinrankEq ℤ M hM
  exact ⟨Isometry.ofGramMatrixEq bL bM ((gramMatrix_eq_of_integralNorm_eq bL hδ hx).trans
    (gramMatrix_eq_of_integralNorm_eq bM hδ hy).symm)⟩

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
    (hL.not_anisotropic_norm hLo hind) hε
  obtain ⟨T, hTu, ⟨z, hz'⟩, ⟨f⟩⟩ := hM.exists_isometry_rankOne_orthogonalSum hMo
    (hM.not_anisotropic_norm hMo hMind) hε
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
    · exact nonempty_isometry_of_finrank_eq_one (by omega) (by omega) hε.neg hy hz'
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
