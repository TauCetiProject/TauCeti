/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Finite.Sigma
public import TauCeti.CategoryTheory.Preadditive.KrullSchmidt.Uniqueness
import TauCeti.Logic.Equiv.Sigma

/-!
# The Krull–Schmidt theorem with multiplicities

Let `P i ^ n i` and `Q j ^ m j` be finitely many powers with nonzero exponents, where the objects
`P i` are pairwise nonisomorphic with local endomorphism rings, and the objects `Q j` are pairwise
nonisomorphic and indecomposable. If the biproducts of the two families of powers are isomorphic,
then the `P i` and the `Q j` agree up to isomorphism and order, and so do their exponents
(`TauCeti.exists_equiv_eq_and_iso_of_biproduct_sigma_iso_of_isLocalRing`). This is the
Krull–Schmidt theorem `TauCeti.exists_equiv_iso_of_biproduct_iso_of_isLocalRing`, stated with
multiplicities.

The biproduct of the powers `P i ^ n i` is written as one biproduct over a sigma type,
`⨁ fun p : Σ i, Fin (n i) ↦ P p.1`. Every finite biproduct is isomorphic to
one of this form, by `TauCeti.exists_iso_biproduct_sigma_pairwise_isEmpty_iso`.

## References

* H. Krause, *Krull–Schmidt categories and projective covers*, Expo. Math. 33 (2015), 535–549,
  Theorem 4.2.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe w w' v u

namespace TauCeti

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

/-- **The Krull–Schmidt theorem with multiplicities.** Suppose that a finite biproduct of powers of
pairwise nonisomorphic objects with local endomorphism rings is isomorphic to a finite biproduct of
powers of pairwise nonisomorphic indecomposable objects, and that all exponents are nonzero. Then
the objects match up to a bijection, and corresponding objects have the same exponent. -/
theorem exists_equiv_eq_and_iso_of_biproduct_sigma_iso_of_isLocalRing {C : Type u} [Category.{v} C]
    [Preadditive C] [HasFiniteBiproducts C] {ι : Type w} {κ : Type w'} [Finite ι] [Finite κ]
    {P : ι → C} {Q : κ → C} (hP : ∀ i, IsLocalRing (End (P i))) (hQ : ∀ j, Indecomposable (Q j))
    (hPP : Pairwise fun i j ↦ IsEmpty (P i ≅ P j)) (hQQ : Pairwise fun i j ↦ IsEmpty (Q i ≅ Q j))
    {n : ι → ℕ} {m : κ → ℕ} (hn : ∀ i, n i ≠ 0) (hm : ∀ j, m j ≠ 0)
    (e : (⨁ fun p : Σ i, Fin (n i) ↦ P p.1) ≅ ⨁ fun q : Σ j, Fin (m j) ↦ Q q.1) :
    ∃ σ : ι ≃ κ, ∀ i, n i = m (σ i) ∧ Nonempty (P i ≅ Q (σ i)) := by
  obtain ⟨τ, hτ⟩ := exists_equiv_iso_of_biproduct_iso_of_isLocalRing
    (fun p : Σ i, Fin (n i) ↦ P p.1) (fun q : Σ j, Fin (m j) ↦ Q q.1) (fun p ↦ hP p.1)
    (fun q ↦ hQ q.1) e
  replace hτ (p) : P p.1 ≅ Q (τ p).1 := (hτ p).some
  -- The matching of all summands takes isomorphic summands to isomorphic summands.
  obtain ⟨σ, hσ, hnm⟩ := τ.exists_equiv_nonempty_equiv_of_fst_eq_iff fun x y ↦
    ⟨fun h ↦ hPP.eq (not_isEmpty_iff.mpr ⟨hτ x ≪≫ eqToIso (by rw [h]) ≪≫ (hτ y).symm⟩),
      fun h ↦ hQQ.eq (not_isEmpty_iff.mpr ⟨(hτ x).symm ≪≫ eqToIso (by rw [h]) ≪≫ hτ y⟩)⟩
  have hn' (i) : Nonempty (Fin (n i)) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero (hn i))
  have hm' (j) : Nonempty (Fin (m j)) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero (hm j))
  refine ⟨(Equiv.subtypeUnivEquiv hn').symm.trans (σ.trans (Equiv.subtypeUnivEquiv hm')),
    fun i ↦ ?_⟩
  simp only [Equiv.trans_apply, Equiv.subtypeUnivEquiv_symm_apply, Equiv.subtypeUnivEquiv_apply]
  exact ⟨Fin.equiv_iff_eq.mp (hnm ⟨i, hn' i⟩),
    ⟨hτ ⟨i, (hn' i).some⟩ ≪≫ eqToIso (by rw [hσ ⟨i, (hn' i).some⟩])⟩⟩

end TauCeti
