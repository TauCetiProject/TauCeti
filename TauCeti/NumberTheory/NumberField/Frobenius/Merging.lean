/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Perm.BadTransitive
public import TauCeti.NumberTheory.NumberField.Frobenius.CycleType
import TauCeti.GroupTheory.Perm.PermCongr

/-!
# A merging certificate for Galois images that are neither alternating nor symmetric

Let `f` be an integral polynomial irreducible over `ℚ`. If the image of the Galois group on its
roots is neither alternating nor symmetric, the following dichotomy holds at every prime that
does not divide the leading coefficient. Either some factor of the reduction occurs more than
`y` times, or the partition admits a `y`-merging into the full cycle type of a permutation
belonging to `TauCeti.badTransitive`. This is a necessary condition, not a converse: the same
permutation can lie in several different transitive subgroups.

* `TauCeti.galois_merging_certificate` gives the witness in the actual Galois image, using
  `TauCeti.NumberField.exists_gal_equalPartMerging_factorDegrees_fullCycleType` even at primes
  dividing the discriminant.
* `TauCeti.badGaloisImage_subset_maxFactorMultiplicity_union_preimage_union_compl`
  separates the two exceptional events for a family of polynomials, allowing a failure set.
  The second event is a preimage from partitions of a fixed degree, so it can be estimated
  using just the distribution of those partitions.

The action is the intrinsic `Polynomial.Gal.galActionAux` on the roots in the splitting field.

## Reference

L. Bary-Soroker, D. Koukoulopoulos and G. Kozma, *Irreducibility of random polynomials:
general measures*, arXiv:2007.14567v3, Lemma 11.3 and the reduction following (11.2),
pp. 56–58.
-/

public section

open Polynomial MulAction UniqueFactorizationMonoid

namespace TauCeti

variable {p : ℕ} [Fact p.Prime]

open scoped Classical in
/-- **Galois merging certificate.** Suppose the Galois group of an irreducible polynomial acts
on the roots as neither the alternating nor the symmetric group. At a prime `p` that does not
divide the leading coefficient, if all factor multiplicities are at most `y`, its image contains
a permutation in `badTransitive` whose full cycle type is a `y`-merging of the factor degrees
modulo `p`. -/
theorem galois_merging_certificate {f : ℤ[X]} (hlc : ¬ (p : ℤ) ∣ f.leadingCoeff)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ))) {y : ℝ}
    (hy : (maxFactorMultiplicity (f.map (Int.castRingHom (ZMod p))) : ℝ) ≤ y)
    (hA : (toPermHom (f.map (Int.castRingHom ℚ)).Gal
      ((f.map (Int.castRingHom ℚ)).rootSet (f.map (Int.castRingHom ℚ)).SplittingField)).range ≠
        alternatingGroup _)
    (hS : (toPermHom (f.map (Int.castRingHom ℚ)).Gal
      ((f.map (Int.castRingHom ℚ)).rootSet (f.map (Int.castRingHom ℚ)).SplittingField)).range ≠ ⊤) :
    ∃ σ ∈ (toPermHom (f.map (Int.castRingHom ℚ)).Gal
        ((f.map (Int.castRingHom ℚ)).rootSet (f.map (Int.castRingHom ℚ)).SplittingField)).range,
      EqualPartMerging y (f.factorDegrees p) σ.fullCycleType ∧ σ ∈ badTransitive _ := by
  let g := f.map (Int.castRingHom ℚ)
  let G := (toPermHom g.Gal (g.rootSet g.SplittingField)).range
  have : IsPretransitive G (g.rootSet g.SplittingField) :=
    (isPretransitive_range_toPermHom_iff _ _).mpr (Gal.galActionAux_isPretransitive hirr)
  obtain ⟨τ, hτ⟩ := NumberField.exists_gal_equalPartMerging_factorDegrees_fullCycleType
    f hirr.separable p hlc
  have hmem : toPermHom g.Gal (g.rootSet g.SplittingField) τ ∈ G := ⟨τ, rfl⟩
  exact ⟨_, hmem, hτ.mono hy, coe_subset_badTransitive G hA hS hmem⟩

open scoped Classical in
/-- **Reduction to a partition event.** On a set `s` of samples where `f` is irreducible over
`ℚ` and its leading coefficient is nonzero modulo `p`, let `ρ` record the factor degrees modulo
`p` as a partition of `n`. If the root image is neither alternating nor symmetric, either a
factor occurs more than `y` times or `ρ` admits a `y`-merging to a bad transitive cycle type on
`Fin n`.

Taking `s = Set.univ` leaves just the two exceptional events. For a family of degree `n`
whose leading coefficients survive modulo `p`, construct `ρ ω` from
`(f ω).factorDegrees p` using
`Polynomial.pos_of_mem_factorDegrees` and `Polynomial.sum_factorDegrees_eq_natDegree`. For a
restricted family the failure event `sᶜ` is allowed, and `ρ` need not describe the reduction
outside `s`. -/
theorem badGaloisImage_subset_maxFactorMultiplicity_union_preimage_union_compl
    {Ω : Type*} {n : ℕ} (f : Ω → ℤ[X]) (ρ : Ω → n.Partition) (s : Set Ω) (y : ℝ)
    (hlc : ∀ ω ∈ s, ¬ (p : ℤ) ∣ (f ω).leadingCoeff)
    (hirr : ∀ ω ∈ s, Irreducible ((f ω).map (Int.castRingHom ℚ)))
    (hρ : ∀ ω ∈ s, (ρ ω).parts = (f ω).factorDegrees p) :
    {ω | (toPermHom ((f ω).map (Int.castRingHom ℚ)).Gal
          (((f ω).map (Int.castRingHom ℚ)).rootSet
            ((f ω).map (Int.castRingHom ℚ)).SplittingField)).range ≠ alternatingGroup _ ∧
        (toPermHom ((f ω).map (Int.castRingHom ℚ)).Gal
          (((f ω).map (Int.castRingHom ℚ)).rootSet
            ((f ω).map (Int.castRingHom ℚ)).SplittingField)).range ≠ ⊤} ⊆
      {ω | y < (maxFactorMultiplicity ((f ω).map (Int.castRingHom (ZMod p))) : ℝ)} ∪
        ρ ⁻¹' {π | ∃ σ ∈ badTransitive (Fin n), σ ∈ mergePerms (Fin n) y π} ∪ sᶜ := by
  rw [Set.subset_union_compl_iff_inter_subset]
  rintro ω ⟨⟨hA, hS⟩, hω⟩
  refine or_iff_not_imp_left.mpr fun hle => ?_
  obtain ⟨σ, -, hm, hb⟩ := galois_merging_certificate (hlc ω hω) (hirr ω hω)
    (le_of_not_gt hle) hA hS
  have hσ : σ ∈ mergePerms _ y (ρ ω) := by
    rw [mem_mergePerms, hρ ω hω]
    exact hm
  -- Sum conservation gives exactly the cardinality needed to relabel the roots.
  let e := Fintype.equivFinOfCardEq (card_eq_of_mem_mergePerms hσ)
  exact ⟨e.permCongr σ, (permCongr_mem_badTransitive_iff e).mpr hb,
    (permCongr_mem_mergePerms_iff e).mpr hσ⟩

end TauCeti
