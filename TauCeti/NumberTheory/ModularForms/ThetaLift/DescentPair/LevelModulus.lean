/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ThetaLift.DescentPair.Basic
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.ConjFreeModulus
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CompletedIdeal
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.RingTheory.DedekindDomain.Ideal.Squarefree

/-!
# The level modulus of a descent pair

A descent pair `O` carries disjoint finite sets of chosen places `C` and twist places `Q` of its
CM field `E`, none conjugate to itself or to another. From them this file forms, for each exponent
`c`, the **level modulus** `M ^ c · Q` (`TauCeti.ThetaLift.DescentPair.levelModulus`), the modulus
whose finite part is the product of the `c`-th powers of the chosen places and the first powers of
the twist places and whose infinite part is empty, with `M` the product of the chosen places and
`Q` the product of the twist places.

The modulus packages the level places as a single ideal, the form in which the finite theta datum
of the pair is read: the block datum is a function of the reductions of a matrix at the level
places, that is, modulo `M · Q`, the case `c = 1`. (`TauCeti.WeilData.modDatum` consumes a
conjugation-free modulus together with such a function.) For `c ≥ 1` the same datum can also be read
modulo `M ^ c · Q`, by pulling the function back along reduction to `M · Q`.

The level modulus is **conjugation-free**
(`TauCeti.ThetaLift.DescentPair.isConjFree_levelModulus`): no finite place divides both its finite
part and the conjugate of its finite part, because every prime dividing the finite part is a level
place and no level place is conjugate to a level place. Moreover, for a nonzero exponent its
support is exactly the level places
(`TauCeti.ThetaLift.DescentPair.support_levelModulus`).

## Main definitions and results

In the namespace `TauCeti.ThetaLift.DescentPair`:

* `levelModulus`: the modulus `M ^ c · Q` of the chosen and twist places.
* `finitePart_levelModulus`: its finite part (its infinite part is empty, as for every modulus of a
  CM field, by `TauCeti.GlobalNumberFields.Modulus.infinitePart_eq_empty`).
* `levelModulus_finitePart_le_of_mem_chosen`, `levelModulus_finitePart_le_of_mem_twist`: every
  chosen place (for `c ≠ 0`) and every twist place divides the finite part.
* `mem_levelPlaces_of_finitePart_le`: a prime containing the finite part is a level place.
* `isConjFree_levelModulus`: the level modulus is conjugation-free.
* `support_levelModulus`: for `c ≠ 0` its support is the set of level places.
* `natCard_quotient_completedIdeal_levelModulus`,
  `natCard_quotient_completedIdeal_levelModulus_one`: the cardinality of the residue ring of
  `O.levelModulus c` (and in particular `O.levelModulus 1`).

## Provenance

Adapted from `New.LevelPlaces.levelModulus` and `New.Rows.places_levelModulus` in
`grh/src/Lib/General/Algebra/LevelModulus.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1` (Apache 2.0, Copyright 2026
Anthropic, PBC), mirrored in `leanprover-community/riemann-hypothesis`
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`). There the
modulus is built on a `LevelPlaces` structure of indexed place families; here it is built on the
`chosen` and `twist` finsets of `TauCeti.ThetaLift.DescentPair`, and conjugation-freeness is proved
through `TauCeti.GlobalNumberFields.Modulus.isConjFree_iff`.
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField TauCeti.GlobalNumberFields

namespace TauCeti.ThetaLift

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

/-- The residue field of `E` at a finite place `w`. -/
local notation "𝔽" w => IsLocalRing.ResidueField (HeightOneSpectrum.adicCompletionIntegers E w)

namespace DescentPair

variable {Φ : CMType E} {r : Type*} [Fintype r] [DecidableEq r] {n : ℕ} (O : DescentPair Φ r n)

/-- The **level modulus** `M ^ c · Q` of a descent pair: the modulus whose finite part is the
product of the `c`-th powers of the chosen places and the first powers of the twist places, and
whose infinite part is empty. Here `M` is the product of the chosen places `O.chosen` and `Q` the
product of the twist places `O.twist`. -/
def levelModulus (c : ℕ) : Modulus E :=
  Modulus.ofIdeal ((∏ w ∈ O.chosen, w.asIdeal) ^ c * ∏ w ∈ O.twist, w.asIdeal)
    (mul_ne_zero (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun w _ ↦ w.ne_bot))
      (Finset.prod_ne_zero_iff.mpr fun w _ ↦ w.ne_bot))

/-- The finite part of the level modulus is `M ^ c · Q`. -/
@[simp]
theorem finitePart_levelModulus (c : ℕ) :
    (O.levelModulus c).finitePart =
      (∏ w ∈ O.chosen, w.asIdeal) ^ c * ∏ w ∈ O.twist, w.asIdeal :=
  Modulus.ofIdeal_finitePart _ _

/-- Every chosen place divides `(O.levelModulus c).finitePart` when `c ≠ 0`. -/
theorem levelModulus_finitePart_le_of_mem_chosen {c : ℕ} (hc : c ≠ 0) (w : O.chosen) :
    (O.levelModulus c).finitePart ≤ w.val.asIdeal := by
  rw [finitePart_levelModulus, ← Ideal.dvd_iff_le]
  exact dvd_mul_of_dvd_left (dvd_pow (Finset.dvd_prod_of_mem _ w.property) hc) _

/-- Every twist place divides `(O.levelModulus c).finitePart`. -/
theorem levelModulus_finitePart_le_of_mem_twist (c : ℕ) (w : O.twist) :
    (O.levelModulus c).finitePart ≤ w.val.asIdeal := by
  rw [finitePart_levelModulus, ← Ideal.dvd_iff_le]
  exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ w.property) _

/-- A finite place whose prime contains the finite part of the level modulus is a level place: a
chosen place or a twist place. -/
theorem mem_levelPlaces_of_finitePart_le {c : ℕ} {v : HeightOneSpectrum (𝓞 E)}
    (h : (O.levelModulus c).finitePart ≤ v.asIdeal) : v ∈ O.levelPlaces := by
  have : v.asIdeal.IsPrime := v.isPrime
  rw [finitePart_levelModulus, Ideal.IsPrime.mul_le v.isPrime] at h
  rw [mem_levelPlaces]
  exact h.imp
    (fun h ↦ HeightOneSpectrum.prod_asIdeal_le_asIdeal_iff.mp (Ideal.IsPrime.le_of_pow_le h))
    HeightOneSpectrum.prod_asIdeal_le_asIdeal_iff.mp

/-- The **level modulus is conjugation-free**: no finite place divides both its finite part and the
conjugate of its finite part. Every such divisor is a level place, and no level place is conjugate
to a level place. -/
theorem isConjFree_levelModulus (c : ℕ) : (O.levelModulus c).IsConjFree :=
  Modulus.isConjFree_iff.mpr fun _ hw hw' ↦
    O.conjPlace_notMem_levelPlaces (O.mem_levelPlaces_of_finitePart_le hw)
      (O.mem_levelPlaces_of_finitePart_le hw')

/-- For a nonzero exponent the support of the level modulus is the set of level places: the places
dividing `M ^ c · Q` are exactly the chosen and twist places. -/
@[simp]
theorem support_levelModulus {c : ℕ} (hc : c ≠ 0) :
    (O.levelModulus c).support = O.levelPlaces := by
  ext v
  rw [Modulus.mem_support_iff, finitePart_levelModulus, v.prime.dvd_mul,
    v.prime.dvd_pow_iff_dvd hc, HeightOneSpectrum.asIdeal_dvd_prod_asIdeal_iff,
    HeightOneSpectrum.asIdeal_dvd_prod_asIdeal_iff, mem_levelPlaces]

/-- The cardinality of the residue ring of the level modulus `O.levelModulus c` is
`(∏_{w ∈ C} q_w) ^ c · ∏_{w ∈ Q} q_w`. -/
theorem natCard_quotient_completedIdeal_levelModulus (c : ℕ) :
    Nat.card (integralAdeles (𝓞 E) E ⧸ completedIdeal E (O.levelModulus c).finitePart) =
      (∏ w ∈ O.chosen, Nat.card (𝔽 w)) ^ c * ∏ w ∈ O.twist, Nat.card (𝔽 w) := by
  rw [natCard_quotient_completedIdeal E (O.levelModulus c).finitePart_ne_bot,
    finitePart_levelModulus, map_mul, map_pow, map_prod, map_prod]
  simp only [HeightOneSpectrum.natCard_residueField_adicCompletionIntegers_eq_absNorm]

/-- At `c = 1`, the cardinality of the residue ring of `O.levelModulus 1` is the product of the
residue field sizes over the chosen and twist places. -/
theorem natCard_quotient_completedIdeal_levelModulus_one :
    Nat.card (integralAdeles (𝓞 E) E ⧸ completedIdeal E (O.levelModulus 1).finitePart) =
      ∏ i : O.chosen ⊕ O.twist, Nat.card (𝔽 (columnFixingPlaces O.chosen O.twist i)) := by
  rw [natCard_quotient_completedIdeal_levelModulus, pow_one, Fintype.prod_sum_type,
    ← Finset.prod_coe_sort O.chosen (fun w ↦ Nat.card (𝔽 w)),
    ← Finset.prod_coe_sort O.twist (fun w ↦ Nat.card (𝔽 w))]
  refine congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun w _ ↦
      congrArg (fun v ↦ Nat.card (𝔽 v)) (columnFixingPlaces_inl w).symm)
    (Finset.prod_congr rfl fun w _ ↦
      congrArg (fun v ↦ Nat.card (𝔽 v)) (columnFixingPlaces_inr w).symm)

end DescentPair

end TauCeti.ThetaLift
