/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Enumeration.CanonicalPolys
public import TauCeti.NumberTheory.NumberField.IntrinsicLabel

/-!
# Characterizing canonical polynomials by LMFDB intrinsic prefix

The LMFDB intrinsic prefix `d.r.D` of a number field `K` records its degree `d`, its number of
real infinite places `r`, and the absolute value `D` of its field discriminant
(`TauCeti.NumberField.HasLMFDBIntrinsicLabel`). Through the canonical defining polynomial
`TauCeti.NumberField.polredabs`, the fields with prefix `d.r.D` correspond to the polynomials `Q`
in `canonicalPolys d D` that have `r` real roots and whose stem field `ℚ[X] / (Q)` has absolute
field discriminant `D` (`TauCeti.NumberField.prefix_characterization`).

The real-root count of a defining polynomial
(`TauCeti.NumberField.nrRealPlaces_eq_card_roots_of_mem_definingPolys`) and the stem-field prefix
characterization (`TauCeti.NumberField.hasLMFDBIntrinsicLabel_adjoinRoot_iff`) reduce the prefix
condition to real roots and the **field** discriminant of `ℚ[X] / (Q)`, not the polynomial
discriminant `Q.discr`, which may differ by the square of the index.

## Main results

* `TauCeti.NumberField.polredabs_mem_setOf_hasLMFDBIntrinsicLabel`: universe-polymorphic membership
  of `polredabs K p` in the set of canonical polynomials with prefix `d.r.D`.
* `TauCeti.NumberField.prefix_characterization`: the canonical polynomials of fields with intrinsic
  prefix `d.r.D` are the elements of `canonicalPolys d D` with `r` real roots and stem-field
  discriminant of absolute value `D`.
* `TauCeti.NumberField.finite_setOf_hasLMFDBIntrinsicLabel`: finiteness of this set.
* `TauCeti.NumberField.prefix_characterization_of_prime`: in prime degree `d` with an admissible
  Hermite constant `Γ` in rank `d - 1`, `canonicalPolys d D` may be replaced by `hunterImage d D Γ`.

## References

* The LMFDB Collaboration, knowls `nf.label`, `nf.discriminant`, and `nf.polredabs`.
-/

public section

open Polynomial Matrix NumberField

namespace TauCeti.NumberField

/-- The canonical polynomial of any number field with intrinsic prefix `d.r.D` belongs to the
canonical-polynomial set for that prefix, regardless of the universe of the field. -/
theorem polredabs_mem_setOf_hasLMFDBIntrinsicLabel {K : Type*} [Field K] [_root_.NumberField K]
    {d r D : ℕ} (p : CanonicalPolynomial K) (h : HasLMFDBIntrinsicLabel K d r D) :
    polredabs K p ∈ {Q : ℤ[X] | ∃ (L : Type) (_ : Field L) (_ : _root_.NumberField L)
      (q : CanonicalPolynomial L), HasLMFDBIntrinsicLabel L d r D ∧ polredabs L q = Q} := by
  have : Fact (Irreducible ((polredabs K p).map (Int.castRingHom ℚ))) :=
    ⟨irreducible_map_polredabs p⟩
  obtain ⟨e⟩ := nonempty_algEquiv_adjoinRoot_of_mem_definingPolys (polredabs_mem_definingPolys p)
  exact ⟨AdjoinRoot ((polredabs K p).map (Int.castRingHom ℚ)), inferInstance, inferInstance,
    Classical.arbitrary _, h.of_algEquiv e.symm, polredabs_eq_of_algEquiv e _ p⟩

/-- **The intrinsic-prefix characterization.** The canonical polynomials of the number fields with
LMFDB intrinsic prefix `d.r.D` are exactly the polynomials `Q` in `canonicalPolys d D` with `r`
real roots whose stem field `ℚ[X] / (Q)` has absolute field discriminant `D`. The filter uses the
field discriminant, not the polynomial discriminant `Q.discr`. -/
theorem prefix_characterization (d r D : ℕ) :
    {Q : ℤ[X] | ∃ (K : Type) (_ : Field K) (_ : _root_.NumberField K)
      (p : CanonicalPolynomial K), HasLMFDBIntrinsicLabel K d r D ∧ polredabs K p = Q} =
    {Q ∈ canonicalPolys d D | (Q.map (Int.castRingHom ℝ)).roots.card = r ∧
      ∃ (_ : Fact (Irreducible (Q.map (Int.castRingHom ℚ)))),
        (discr (AdjoinRoot (Q.map (Int.castRingHom ℚ)))).natAbs = D} := by
  ext Q
  constructor
  · rintro ⟨K, _, _, p, hK, rfl⟩
    obtain ⟨hd, hr, hD⟩ := hasLMFDBIntrinsicLabel_iff.mp hK
    have hdef := polredabs_mem_definingPolys p
    have : Fact (Irreducible ((polredabs K p).map (Int.castRingHom ℚ))) :=
      ⟨irreducible_map_polredabs p⟩
    obtain ⟨e⟩ := nonempty_algEquiv_adjoinRoot_of_mem_definingPolys hdef
    refine ⟨polredabs_mem_canonicalPolys p hd (by rw [← Int.natCast_natAbs, hD]),
      (nrRealPlaces_eq_card_roots_of_mem_definingPolys hdef).symm.trans hr,
      inferInstance, ?_⟩
    rw [discr_eq_discr_of_algEquiv _ e, hD]
  · rintro ⟨hQ, hr, hfact, hD⟩
    obtain ⟨hfact', -, -, p, hp⟩ := mem_canonicalPolys_iff_adjoinRoot.mp hQ
    obtain rfl : hfact' = hfact := Subsingleton.elim _ _
    refine ⟨AdjoinRoot (Q.map (Int.castRingHom ℚ)), inferInstance, inferInstance, p, ?_, hp⟩
    rw [hasLMFDBIntrinsicLabel_adjoinRoot_iff]
    exact ⟨natDegree_of_mem_canonicalPolys hQ, hr, hD⟩

/-- There are only finitely many canonical polynomials of number fields with a given intrinsic
prefix `d.r.D`. -/
theorem finite_setOf_hasLMFDBIntrinsicLabel (d r D : ℕ) :
    {Q : ℤ[X] | ∃ (K : Type) (_ : Field K) (_ : _root_.NumberField K)
      (p : CanonicalPolynomial K), HasLMFDBIntrinsicLabel K d r D ∧ polredabs K p = Q}.Finite := by
  rw [prefix_characterization]
  exact (canonicalPolys_finite d D).subset fun _ h ↦ h.1

/-- **The intrinsic-prefix characterization in prime degree.** For prime `d` and `Γ` admissible in
rank `d - 1`, the canonical polynomials of fields with intrinsic prefix `d.r.D` are the elements of
`hunterImage d D Γ` with `r` real roots and stem-field discriminant of absolute value `D`. -/
theorem prefix_characterization_of_prime {d : ℕ} (hd : d.Prime) (r D : ℕ) {Γ : ℝ}
    (hΓ : ∀ A : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ, A.PosDef →
      ∃ x : Fin (d - 1) → ℤ, x ≠ 0 ∧
        (fun i ↦ (x i : ℝ)) ⬝ᵥ A *ᵥ (fun i ↦ (x i : ℝ)) ≤ Γ * A.det ^ (1 / ((d : ℝ) - 1))) :
    {Q : ℤ[X] | ∃ (K : Type) (_ : Field K) (_ : _root_.NumberField K)
      (p : CanonicalPolynomial K), HasLMFDBIntrinsicLabel K d r D ∧ polredabs K p = Q} =
    {Q ∈ hunterImage d D Γ | (Q.map (Int.castRingHom ℝ)).roots.card = r ∧
      ∃ (_ : Fact (Irreducible (Q.map (Int.castRingHom ℚ)))),
        (discr (AdjoinRoot (Q.map (Int.castRingHom ℚ)))).natAbs = D} := by
  rw [prefix_characterization, hunterImage_eq_canonicalPolys_of_prime hd D hΓ]

end TauCeti.NumberField
