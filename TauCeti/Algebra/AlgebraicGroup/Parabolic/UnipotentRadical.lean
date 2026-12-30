/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.UnipotentRadical
public import TauCeti.Algebra.AlgebraicGroup.Parabolic.Basic
import TauCeti.Algebra.AlgebraicGroup.Borel.Radical
import TauCeti.Algebra.AlgebraicGroup.Borel.Subgroup

/-!
# Unipotent radicals of nested parabolic subgroups

Let `P` be a parabolic subgroup of an affine algebraic group `G` over a field, and let `Q` be a
closed subgroup of `G` containing `P`. Then the unipotent radical of `Q` is contained in `P`, and
hence in the unipotent radical of `P`:

  `R_u(Q) ⊆ R_u(P) ⊆ P ⊆ Q`.

Over an algebraically closed field, `P` contains a Borel subgroup `B` of `G`, which is also a Borel
subgroup of `Q`, and `B` contains the unipotent radical of `Q`. The general case follows by base
change to an algebraic closure. For example, in `GLₙ` the unipotent radicals of the groups of block
upper triangular matrices grow when the blocks are subdivided.

Since `R_u(Q)` is normal in `Q` (`TauCeti.HopfIdeal.normalizer_unipotentRadical_le`), it is a normal
subgroup of `R_u(P)`. This is used to compute the constant term of an automorphic form along `P`
from the constant term along `Q`.

In terms of defining Hopf ideals all inclusions are reversed.

## Main declarations

* `TauCeti.HopfIdeal.IsParabolicOverAlgClosed.le_unipotentRadical_of_le` and
  `TauCeti.HopfIdeal.IsParabolic.le_unipotentRadical_of_le`: `R_u(Q) ⊆ P`.
* `TauCeti.HopfIdeal.IsParabolic.unipotentRadical_le_unipotentRadical`: `R_u(Q) ⊆ R_u(P)`.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §§11.2 and 11.21.
* J. S. Milne, *Algebraic Groups* (2017), §17.c.
-/

public section

namespace TauCeti.HopfIdeal

universe u

variable {k : Type u} [Field k] {G : FiniteTypeCommHopfAlgCat.{u, u} k} {P Q : HopfIdeal k G}

/-- Over an algebraically closed field, a parabolic subgroup `P` contains the unipotent radical of
every closed subgroup `Q` containing `P`. The inclusions are reversed on defining ideals. -/
theorem IsParabolicOverAlgClosed.le_unipotentRadical_of_le (hP : IsParabolicOverAlgClosed k G P)
    (hQP : Q ≤ P) : P ≤ Q.unipotentRadical := by
  obtain ⟨B, hB, hPB⟩ := hP.exists_le_isBorelOverAlgClosed
  refine hPB.trans ?_
  -- `B` is a Borel subgroup of `Q`, so it contains the unipotent radical of `Q`
  rw [unipotentRadical_def, ← comapOfSurjective_map_mkBialgHom (hQP.trans hPB)]
  exact comapOfSurjective_mono _ _
    (hB.map_of_le (hQP.trans hPB)).le_unipotentRadicalDefiningIdeal

/-- A parabolic subgroup `P` contains the unipotent radical of every closed subgroup `Q` containing
`P`. The inclusions are reversed on defining ideals. -/
theorem IsParabolic.le_unipotentRadical_of_le (hP : IsParabolic k G.obj P) (hQP : Q ≤ P) :
    P ≤ Q.unipotentRadical := by
  rw [← CommHopfAlgCat.baseChangeHopfIdeal_le_iff_of_faithfullyFlat (K := AlgebraicClosure k)]
  exact (((isParabolic_iff_isParabolicOverAlgClosed_baseChange k G.obj P).mp
    hP).le_unipotentRadical_of_le (CommHopfAlgCat.baseChangeHopfIdeal_mono hQP)).trans
      Q.unipotentRadical_baseChangeHopfIdeal_le

/-- **Unipotent radicals of nested parabolic subgroups.** If `P` is a parabolic subgroup and `Q` a
closed subgroup containing `P`, then `R_u(Q) ⊆ R_u(P)`. The inclusions are reversed on defining
ideals. -/
theorem IsParabolic.unipotentRadical_le_unipotentRadical (hP : IsParabolic k G.obj P)
    (hQP : Q ≤ P) : P.unipotentRadical ≤ Q.unipotentRadical :=
  HopfIdeal.unipotentRadical_le_unipotentRadical hQP (hP.le_unipotentRadical_of_le hQP)

end TauCeti.HopfIdeal
