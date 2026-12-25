/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.CompositionSeries.JordanHolder
public import TauCeti.GroupTheory.Quasisimple
import TauCeti.GroupTheory.Solvable.Composition.Factors

/-!
# Composition factors of finite quasisimple groups

Let `G` be a finite quasisimple group: `G` is perfect and `S = G ⧸ Z(G)` is simple
(`TauCeti.IsQuasisimple`). Its composition factors are `S`, once, together with the composition
factors of the abelian group `Z(G)`, which are the cyclic groups `ZMod p` for the prime factors
`p` of `#Z(G)`. Every proper normal subgroup `N` of `G` is central, so `G ⧸ N` still maps onto
`S`; hence `S` is a composition factor of every nontrivial quotient of `G`.

This is the form in which the finite classical groups `SL_n(𝔽_q)`, `SU_n(𝔽_{q²})` and
`Sp_{2m}(𝔽_q)` enter Goursat-type arguments: a subgroup of `G × H` projecting onto both factors is
everything as soon as `S` occurs in every nontrivial quotient of `G` and not at all in `H`
(`Subgroup.eq_top_of_mem_compositionFactors_quotient_left`), and the first condition is
`TauCeti.IsQuasisimple.mk_quotient_center_mem_compositionFactors_quotient`.

## Main results

* `TauCeti.IsQuasisimple.compositionFactors_eq`: the composition factors of a finite quasisimple
  group are `G ⧸ Z(G)` together with those of `Z(G)`.
* `TauCeti.IsQuasisimple.eq_or_exists_prime_of_mem_compositionFactors`: every composition factor
  other than `G ⧸ Z(G)` is cyclic of a prime order dividing `#Z(G)`.
* `TauCeti.IsQuasisimple.mk_quotient_center_mem_compositionFactors_quotient`: `G ⧸ Z(G)` is a
  composition factor of every nontrivial quotient of `G`.

## References

* M. Aschbacher, *Finite Group Theory*, 2nd ed., Cambridge University Press (2000), §31.
* C. Qian, *Potential automorphy for `GL_n`*, arXiv:2104.09761v1, proof of Proposition 3.7.
-/

public section

open Subgroup

namespace TauCeti.IsQuasisimple

variable {G : Type*} [Group G] [Finite G]

/-- **The composition factors of a finite quasisimple group** are its simple central quotient
`G ⧸ Z(G)`, once, together with the composition factors of its centre. The latter are computed by
`TauCeti.compositionFactors_of_isSolvable`: they are the groups `ZMod p` for the prime factors `p`
of `#Z(G)`, with multiplicity. -/
theorem compositionFactors_eq (h : IsQuasisimple G) :
    compositionFactors G = IsoClass.mk (G ⧸ center G) ::ₘ compositionFactors (center G) := by
  have := h.isSimpleGroup_quotient_center
  rw [← compositionFactors_quotient_add (center G), compositionFactors_of_isSimpleGroup,
    Multiset.singleton_add]

/-- The simple central quotient `G ⧸ Z(G)` of a finite quasisimple group is one of its composition
factors. -/
theorem mk_quotient_center_mem_compositionFactors (h : IsQuasisimple G) :
    IsoClass.mk (G ⧸ center G) ∈ compositionFactors G := by
  rw [h.compositionFactors_eq]
  exact Multiset.mem_cons_self _ _

/-- **The composition factors of a finite quasisimple group other than `G ⧸ Z(G)` are cyclic of
prime order dividing `#Z(G)`.** In particular they are abelian, so the nonabelian simple group
`G ⧸ Z(G)` occurs exactly once. -/
theorem eq_or_exists_prime_of_mem_compositionFactors (h : IsQuasisimple G) {c : IsoClass}
    (hc : c ∈ compositionFactors G) :
    c = IsoClass.mk (G ⧸ center G) ∨ ∃ (p : ℕ) (_ : Fact p.Prime), p ∣ Nat.card (center G) ∧
      c = IsoClass.mk (Multiplicative (ZMod p)) := by
  rw [h.compositionFactors_eq, Multiset.mem_cons, compositionFactors_of_isSolvable] at hc
  refine hc.imp_right fun hc ↦ ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_pmap.mp (Multiset.mem_coe.mp hc)
  have hp' := Nat.prime_of_mem_primeFactorsList hp
  exact ⟨p, ⟨hp'⟩, Nat.dvd_of_mem_primeFactorsList hp, rfl⟩

/-- **The simple central quotient occurs in every nontrivial quotient.** If `G` is a finite
quasisimple group and `N` a normal subgroup with `G ⧸ N` nontrivial, then `G ⧸ Z(G)` is a
composition factor of `G ⧸ N`: the proper normal subgroup `N` is central, so `G ⧸ Z(G)` is a
quotient of `G ⧸ N`. -/
theorem mk_quotient_center_mem_compositionFactors_quotient (h : IsQuasisimple G)
    (N : Subgroup G) [N.Normal] (hN : Nontrivial (G ⧸ N)) :
    IsoClass.mk (G ⧸ center G) ∈ compositionFactors (G ⧸ N) := by
  have := h.isSimpleGroup_quotient_center
  have hNZ : N ≤ center G :=
    h.le_center_of_normal inferInstance (QuotientGroup.nontrivial_iff.mp hN)
  refine Multiset.subset_of_le (compositionFactors_quotient_le_of_le hNZ) ?_
  rw [compositionFactors_of_isSimpleGroup]
  exact Multiset.mem_singleton_self _

end TauCeti.IsQuasisimple
