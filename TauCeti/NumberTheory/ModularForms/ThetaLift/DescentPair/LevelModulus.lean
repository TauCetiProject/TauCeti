/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ThetaLift.DescentPair.Basic
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.ConjFreeModulus

/-!
# The level modulus of a descent pair

A descent pair `O` carries disjoint finite sets of chosen places `C` and twist places `Q` of its
CM field `E`, none conjugate to itself or to another. From them this file forms, for each exponent
`c`, the **level modulus** `M ^ c · Q` (`TauCeti.ThetaLift.DescentPair.levelModulus`), the modulus
whose finite part is the product of the `c`-th powers of the chosen places and the first powers of
the twist places and whose infinite part is empty, with `M` the product of the chosen places and
`Q` the product of the twist places.

The modulus packages the level places as a single ideal, the form in which the finite theta datum
of the pair is read: the block datum is a function of the reductions of a matrix modulo `M ^ 2 · Q`
(`TauCeti.WeilData.modDatum` consumes a conjugation-free modulus together with such a function).
Its one structural property is that it is **conjugation-free**
(`TauCeti.ThetaLift.DescentPair.isConjFree_levelModulus`): no finite place divides both its finite
part and the conjugate of its finite part, because every prime dividing the finite part is a level
place and no level place is conjugate to a level place. Equivalently, for a nonzero exponent its
support is exactly the level places
(`TauCeti.ThetaLift.DescentPair.support_levelModulus`).

## Main definitions and results

In the namespace `TauCeti.ThetaLift.DescentPair`:

* `levelModulus`: the modulus `M ^ c · Q` of the chosen and twist places.
* `finitePart_levelModulus`: its finite part (its infinite part is empty, as for every modulus of a
  CM field, by `TauCeti.GlobalNumberFields.Modulus.infinitePart_eq_empty`).
* `mem_levelPlaces_of_finitePart_le`: a prime containing the finite part is a level place.
* `isConjFree_levelModulus`: the level modulus is conjugation-free.
* `support_levelModulus`: for `c ≠ 0` its support is the set of level places.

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

open IsDedekindDomain NumberField TauCeti.GlobalNumberFields

namespace TauCeti.ThetaLift

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

namespace DescentPair

variable {Φ : CMType E} {r : Type*} [Fintype r] [DecidableEq r] {n : ℕ} (O : DescentPair Φ r n)

/-- The **level modulus** `M ^ c · Q` of a descent pair: the modulus whose finite part is the
product of the `c`-th powers of the chosen places and the first powers of the twist places, and
whose infinite part is empty. Here `M` is the product of the chosen places `O.chosen` and `Q` the
product of the twist places `O.twist`. -/
def levelModulus (c : ℕ) : Modulus E where
  finitePart := (∏ w ∈ O.chosen, w.asIdeal) ^ c * ∏ w ∈ O.twist, w.asIdeal
  finitePart_ne_bot := by
    have h : ∀ s : Finset (HeightOneSpectrum (𝓞 E)),
        ∏ w ∈ s, Ideal.absNorm w.asIdeal ≠ 0 :=
      fun s ↦ Finset.prod_ne_zero_iff.mpr fun w _ ↦ Ideal.absNorm_eq_zero_iff.not.mpr w.ne_bot
    rw [ne_eq, ← Ideal.absNorm_eq_zero_iff]
    simp only [map_mul, map_pow, map_prod]
    exact mul_ne_zero (pow_ne_zero _ (h _)) (h _)
  infinitePart := ∅

/-- The finite part of the level modulus is `M ^ c · Q`. -/
theorem finitePart_levelModulus (c : ℕ) :
    (O.levelModulus c).finitePart =
      (∏ w ∈ O.chosen, w.asIdeal) ^ c * ∏ w ∈ O.twist, w.asIdeal :=
  (rfl)

/-- A finite place whose prime contains the finite part of the level modulus is a level place: a
chosen place or a twist place. -/
theorem mem_levelPlaces_of_finitePart_le {c : ℕ} {v : HeightOneSpectrum (𝓞 E)}
    (h : (O.levelModulus c).finitePart ≤ v.asIdeal) : v ∈ O.levelPlaces := by
  have : v.asIdeal.IsPrime := v.isPrime
  -- A product of prime ideals is contained in `v.asIdeal` exactly when `v` occurs in it, both the
  -- occurring prime and `v.asIdeal` being maximal.
  have key : ∀ s : Finset (HeightOneSpectrum (𝓞 E)),
      ∏ w ∈ s, w.asIdeal ≤ v.asIdeal → v ∈ s := fun s hs ↦ by
    obtain ⟨w, hw, hwle⟩ := (Ideal.IsPrime.prod_le v.isPrime).mp hs
    exact (HeightOneSpectrum.ext_iff.mpr
      ((w.isPrime.isMaximal w.ne_bot).eq_of_le v.isPrime.ne_top hwle)) ▸ hw
  rw [finitePart_levelModulus, Ideal.IsPrime.mul_le v.isPrime] at h
  rw [mem_levelPlaces]
  exact h.imp (fun h ↦ key _ (Ideal.IsPrime.le_of_pow_le h)) (key _)

/-- The **level modulus is conjugation-free**: no finite place divides both its finite part and the
conjugate of its finite part. Every such divisor is a level place, and no level place is conjugate
to a level place. -/
theorem isConjFree_levelModulus (c : ℕ) : (O.levelModulus c).IsConjFree :=
  Modulus.isConjFree_iff.mpr fun _ hw hw' ↦
    O.conjPlace_notMem_levelPlaces (O.mem_levelPlaces_of_finitePart_le hw)
      (O.mem_levelPlaces_of_finitePart_le hw')

/-- For a nonzero exponent the support of the level modulus is the set of level places: the places
dividing `M ^ c · Q` are exactly the chosen and twist places. -/
theorem support_levelModulus {c : ℕ} (hc : c ≠ 0) :
    (O.levelModulus c).support = O.levelPlaces := by
  ext v
  rw [Modulus.mem_support_iff]
  refine ⟨fun hdvd ↦ O.mem_levelPlaces_of_finitePart_le (Ideal.dvd_iff_le.mp hdvd), fun hv ↦ ?_⟩
  rw [mem_levelPlaces] at hv
  rw [finitePart_levelModulus]
  rcases hv with hv | hv
  · exact ((Finset.dvd_prod_of_mem _ hv).trans (dvd_pow_self _ hc)).mul_right _
  · exact (Finset.dvd_prod_of_mem _ hv).mul_left _

end DescentPair

end TauCeti.ThetaLift
