/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.CompositionSeries.Quasisimple
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Simple
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Center

/-!
# The symplectic group is quasisimple

Let `K` be a field and `m ≥ 1`. Whenever the symplectic group `Sp_{2m}(K)`
(`TauCeti.GLSymplecticFin m K`) is perfect, it is quasisimple (`TauCeti.IsQuasisimple`): its
quotient `PSp_{2m}(K)` by the centre is simple by Iwasawa's criterion
(`TauCeti.GLSymplecticFin.isSimpleGroup_quotient_center`). This covers every `m ≥ 2` except
`Sp₄(𝔽₂)`, and `m = 1` over a field with a nonzero element whose square is not one; in odd
characteristic only `Sp₂(𝔽₃) = SL₂(𝔽₃)` is left out. Consequently every proper normal subgroup of
`Sp_{2m}(K)` is central (`TauCeti.IsQuasisimple.le_center_of_normal`).

The centre of `Sp_{2m}(K)` consists of the scalars `±1`, so its order divides `2`
(`TauCeti.GLSymplecticFin.card_center_dvd_two`). Over a finite field the composition factors of a
perfect `Sp_{2m}(K)` are therefore `PSp_{2m}(K)`, once, and possibly `ZMod 2`, and
`TauCeti.IsQuasisimple.mk_quotient_center_mem_compositionFactors_quotient` shows that
`PSp_{2m}(K)` is a composition factor of every nontrivial quotient of `Sp_{2m}(K)`.

## Main results

* `TauCeti.GLSymplecticFin.isQuasisimple_of_commutator_eq_top`: `Sp_{2m}(K)` is quasisimple when it
  is perfect and `m ≠ 0`, with the special cases `isQuasisimple_of_two_le` and
  `isQuasisimple_of_sq_ne_one`.
* `TauCeti.GLSymplecticFin.eq_or_eq_of_mem_compositionFactors`: a composition factor of a perfect
  `Sp_{2m}(K)` over a finite field is `PSp_{2m}(K)` or `ZMod 2`.

## References

* E. Artin, *Geometric Algebra*, Interscience (1957), Chapter III, §§4–6.
* D. E. Taylor, *The Geometry of the Classical Groups* (1992), Chapter 8.
* T. Barnet-Lamb, D. Geraghty, M. Harris, R. Taylor, *A family of Calabi–Yau varieties and
  potential automorphy II*, Publ. RIMS **47** (2011), proofs of Corollaries 4.7 and 4.8.
-/

public section

open Subgroup

namespace TauCeti.GLSymplecticFin

variable {K : Type*} [Field K] {m : ℕ}

/-! ### Quasisimplicity -/

/-- **`Sp_{2m}(K)` is quasisimple once it is perfect**, in positive rank: `PSp_{2m}(K)` is then
simple by Iwasawa's criterion. -/
theorem isQuasisimple_of_commutator_eq_top [NeZero m] (h : commutator (GLSymplecticFin m K) = ⊤) :
    IsQuasisimple (GLSymplecticFin m K) :=
  ⟨⟨h⟩, isSimpleGroup_quotient_center h⟩

/-- **`Sp_{2m}(K)` is quasisimple for `m ≥ 2` unless `m = 2` and `K = 𝔽₂`.** The second
hypothesis says that the rank is at least three or the field has an element other than `0` and
`1`. -/
theorem isQuasisimple_of_two_le (hm : 2 ≤ m) (hK : 3 ≤ m ∨ ∃ a : K, a ≠ 0 ∧ a ≠ 1) :
    IsQuasisimple (GLSymplecticFin m K) :=
  have : NeZero m := ⟨by omega⟩
  isQuasisimple_of_commutator_eq_top (commutator_eq_top_of_two_le hm hK)

/-- **`Sp_{2m}(K)` is quasisimple in every positive rank** over a field with a nonzero element
whose square is not one, for example a field with at least four elements. -/
theorem isQuasisimple_of_sq_ne_one [NeZero m] {a : K} (ha : a ≠ 0) (hasq : a ^ 2 ≠ 1) :
    IsQuasisimple (GLSymplecticFin m K) :=
  isQuasisimple_of_commutator_eq_top (commutator_eq_top ha hasq)

/-! ### Composition factors over a finite field -/

/-- **The composition factors of `Sp_{2m}(𝔽_q)`.** If `Sp_{2m}(K)` is perfect, for instance for
`m ≥ 2` and odd `q`, each of its composition factors is `PSp_{2m}(K)` or the cyclic group of order
two. -/
theorem eq_or_eq_of_mem_compositionFactors [Finite K]
    (h : commutator (GLSymplecticFin m K) = ⊤) {c : IsoClass}
    (hc : c ∈ compositionFactors (GLSymplecticFin m K)) :
    c = IsoClass.mk (GLSymplecticFin m K ⧸ center (GLSymplecticFin m K)) ∨
      c = IsoClass.mk (Multiplicative (ZMod 2)) := by
  -- In rank zero the group is trivial and has no composition factors.
  rcases eq_or_ne m 0 with rfl | hm
  · have := subsingleton_zero K
    rw [compositionFactors_eq_zero_iff.mpr inferInstance] at hc
    exact absurd hc (Multiset.notMem_zero c)
  have : NeZero m := ⟨hm⟩
  refine ((isQuasisimple_of_commutator_eq_top h).eq_or_exists_prime_of_mem_compositionFactors
    hc).imp_right fun ⟨p, hp, hpZ, hcp⟩ ↦ ?_
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp
    (hpZ.trans card_center_dvd_two)
  exact hcp

end TauCeti.GLSymplecticFin
