/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.CompositionSeries.Quasisimple
public import TauCeti.LinearAlgebra.Projectivization.PSL.Simple
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# The special linear group is quasisimple

Let `F` be a field and `ι` a finite type with at least two elements. Whenever `SL ι F` is perfect,
it is quasisimple (`TauCeti.IsQuasisimple`): its quotient `PSL ι F` by the centre is simple by
Iwasawa's criterion. This covers every `n = #ι ≥ 3`, and `n = 2` over a field with a nonzero
element whose square is not one, which excludes only `𝔽₂` and `𝔽₃`. Consequently every proper
normal subgroup of `SL ι F` is central (`TauCeti.IsQuasisimple.le_center_of_normal`).

The centre of `SL ι F` is the group of `n`-th roots of unity in `F`, so its order divides `n`
(`Matrix.SpecialLinearGroup.card_center_dvd`).
Over a finite field this pins down the composition factors of `SL ι F`: they are `PSL ι F`, once,
and cyclic groups `ZMod p` for primes `p` dividing `n`. Since `PSL ι F` is by definition
`SL ι F ⧸ Z(SL ι F)`, `TauCeti.IsQuasisimple.mk_quotient_center_mem_compositionFactors_quotient`
shows that it is a composition factor of every nontrivial quotient of `SL ι F`.

## Main results

* `Matrix.SpecialLinearGroup.isQuasisimple_of_commutator_eq_top`: `SL ι F` is quasisimple when it
  is perfect, with the special cases `isQuasisimple_of_three_le_card`,
  `isQuasisimple_of_sq_ne_one`, `isQuasisimple_of_four_le_natCard` and
  `isQuasisimple_of_infinite`.
* `Matrix.SpecialLinearGroup.eq_or_exists_prime_of_mem_compositionFactors`: a composition factor of
  a perfect `SL ι F` over a finite field is `PSL ι F` or cyclic of a prime order dividing `#ι`.

## References

* K. Iwasawa, *Über die Einfachheit der speziellen projektiven Gruppen*, Proc. Imp. Acad. Tokyo
  **17** (1941), 57–59.
* E. Artin, *Geometric Algebra*, Interscience (1957), Chapter IV.
* L. Qian, *Potential automorphy for `GL_n`*, arXiv:2104.09761v1, Lemma 3.6 and Proposition 3.7.
-/

public section

open TauCeti

namespace Matrix.SpecialLinearGroup

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F]

/-! ### Quasisimplicity -/

/-- **`SL ι F` is quasisimple once it is perfect**, on at least two coordinates: `PSL ι F` is then
simple by Iwasawa's criterion. -/
theorem isQuasisimple_of_commutator_eq_top [Nontrivial ι]
    (h : commutator (SpecialLinearGroup ι F) = ⊤) : IsQuasisimple (SpecialLinearGroup ι F) :=
  ⟨⟨h⟩, ProjectiveSpecialLinearGroup.isSimpleGroup_of_commutator_eq_top h⟩

/-- **`SL_n(F)` is quasisimple for `n ≥ 3`**, over every field. -/
theorem isQuasisimple_of_three_le_card (h : 3 ≤ Fintype.card ι) :
    IsQuasisimple (SpecialLinearGroup ι F) :=
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  isQuasisimple_of_commutator_eq_top (commutator_eq_top_of_three_le_card h)

/-- **`SL_n(F)` is quasisimple for `n ≥ 2`** over a field with a nonzero element whose square is
not one. -/
theorem isQuasisimple_of_sq_ne_one [Nontrivial ι] {a : F} (ha : a ≠ 0) (hasq : a ^ 2 ≠ 1) :
    IsQuasisimple (SpecialLinearGroup ι F) :=
  isQuasisimple_of_commutator_eq_top (commutator_eq_top ha hasq)

/-- **`SL_n(F)` is quasisimple for `n ≥ 2`** over a field with at least four elements, that is,
over every finite field other than `𝔽₂` and `𝔽₃`. -/
theorem isQuasisimple_of_four_le_natCard [Nontrivial ι] (hF : 4 ≤ Nat.card F) :
    IsQuasisimple (SpecialLinearGroup ι F) :=
  isQuasisimple_of_commutator_eq_top (commutator_eq_top_of_four_le_natCard hF)

/-- **`SL_n(F)` is quasisimple for `n ≥ 2`** over an infinite field. -/
theorem isQuasisimple_of_infinite [Nontrivial ι] [Infinite F] :
    IsQuasisimple (SpecialLinearGroup ι F) :=
  isQuasisimple_of_commutator_eq_top Group.IsPerfect.commutator_eq_top

/-! ### Composition factors over a finite field -/

variable [Finite F]

/-- **The composition factors of `SL_n(𝔽_q)`.** If `SL ι F` is perfect, for instance for `n ≥ 3`
or `q ≥ 4`, each of its composition factors is `PSL ι F` or cyclic of a prime order dividing
`n = #ι`. -/
theorem eq_or_exists_prime_of_mem_compositionFactors
    (h : commutator (SpecialLinearGroup ι F) = ⊤) {c : IsoClass}
    (hc : c ∈ compositionFactors (SpecialLinearGroup ι F)) :
    c = IsoClass.mk (ProjectiveSpecialLinearGroup ι F) ∨ ∃ (p : ℕ) (_ : Fact p.Prime),
      p ∣ Fintype.card ι ∧ c = IsoClass.mk (Multiplicative (ZMod p)) := by
  -- On at most one coordinate the group is trivial and has no composition factors.
  rcases subsingleton_or_nontrivial ι with hι | hι
  · rw [compositionFactors_eq_zero_iff.mpr inferInstance] at hc
    exact absurd hc (Multiset.notMem_zero c)
  exact ((isQuasisimple_of_commutator_eq_top h).eq_or_exists_prime_of_mem_compositionFactors
    hc).imp_right fun ⟨p, hp, hpZ, hcp⟩ ↦ ⟨p, hp, hpZ.trans card_center_dvd, hcp⟩

end Matrix.SpecialLinearGroup
