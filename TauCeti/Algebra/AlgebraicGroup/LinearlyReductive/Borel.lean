/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Torus
public import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive
import TauCeti.Algebra.AlgebraicGroup.Borel.BaseChange
import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive.SemisimplePoints

/-!
# Borel subgroups of linearly reductive groups in positive characteristic

Let `G` be a linearly reductive affine group of finite type over a field of characteristic
`p > 0`. Every geometric point of `G` is semisimple
(`TauCeti.linearlyReductiveCommHopfAlgProperty.geometricallySemisimplePoints`). Consequently
every smooth, geometrically connected, geometrically solvable closed subgroup of `G` is a torus.
In particular the Borel subgroups of `G` are tori, hence maximal tori, and over an algebraically
closed field they are exactly the maximal tori of `G`.

This is the reduction to Borel subgroups in Nagata's theorem that a smooth connected linearly
reductive group in characteristic `p` is a torus. The theorem itself,
`TauCeti.linearlyReductiveCommHopfAlgProperty_iff_torus`, further uses that a connected group
with a torus as a Borel subgroup is equal to that torus, which rests on the completeness of the
quotient by a Borel subgroup.

## Main declarations

* `TauCeti.HopfIdeal.IsBorelCandidate.torus_of_isLinearlyReductive`: in characteristic `p`,
  every smooth, geometrically connected, geometrically solvable closed subgroup of a linearly
  reductive group of finite type is a torus.
* `TauCeti.HopfIdeal.isBorelOverAlgClosed_iff_isMaximalTorus_of_isLinearlyReductive`: over an
  algebraically closed field, the Borel subgroups of such a group are its maximal tori.
* `TauCeti.HopfIdeal.IsBorel.torus_of_isLinearlyReductive` and
  `TauCeti.HopfIdeal.IsBorel.isMaximalTorus_of_isLinearlyReductive`: over an arbitrary field of
  characteristic `p`, every Borel subgroup of such a group is a torus, and a maximal one.

## References

* M. Nagata, *Complete reducibility of rational representations of a matric group*,
  J. Math. Kyoto Univ. 1 (1961), 87--99.
* M. Kohls, *A user friendly proof of Nagata's characterization of linearly reductive groups in
  positive characteristics*, Linear Multilinear Algebra 59 (2011), 271--278.
* J. S. Milne, *Algebraic Groups* (2017), Theorem 12.56 and §17.a.
-/

public section

namespace TauCeti

universe u

variable {k : Type u} [Field k]

namespace HopfIdeal

section FiniteType

variable {H : FiniteTypeCommHopfAlgCat.{u, u} k} {I : HopfIdeal k H}

/-- **In characteristic `p`, every smooth, geometrically connected, geometrically solvable closed
subgroup of a linearly reductive affine group of finite type is a torus.** -/
theorem IsBorelCandidate.torus_of_isLinearlyReductive (p : ℕ) [Fact p.Prime] [CharP k p]
    (hI : IsBorelCandidate k H I) (hH : linearlyReductiveCommHopfAlgProperty k H.obj) :
    torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H I) :=
  hI.torus_of_geometricallySemisimplePoints (hH.geometricallySemisimplePoints p)

/-- **Over an algebraically closed field of characteristic `p`, the Borel subgroups of a linearly
reductive affine group of finite type are exactly its maximal tori.** -/
theorem isBorelOverAlgClosed_iff_isMaximalTorus_of_isLinearlyReductive [IsAlgClosed k]
    (p : ℕ) [Fact p.Prime] [CharP k p] (hH : linearlyReductiveCommHopfAlgProperty k H.obj) :
    IsBorelOverAlgClosed k H I ↔ IsMaximalTorus k H.obj I :=
  isBorelOverAlgClosed_iff_isMaximalTorus_of_geometricallySemisimplePoints
    (hH.geometricallySemisimplePoints p)

end FiniteType

/-- **Over a field of characteristic `p`, every Borel subgroup of a linearly reductive affine
group of finite type is a torus.** The torus need not split over the ground field. -/
theorem IsBorel.torus_of_isLinearlyReductive (p : ℕ) [Fact p.Prime] [CharP k p]
    {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {I : HopfIdeal k H}
    (hI : IsBorel k H I) (hH : linearlyReductiveCommHopfAlgProperty k H) :
    torusCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient
        ⟨H, (finiteTypeCommHopfAlgProperty_iff H).2 inferInstance⟩ I) :=
  hI.isBorelCandidate.torus_of_isLinearlyReductive p hH

/-- **Over a field of characteristic `p`, every Borel subgroup of a linearly reductive affine
group of finite type is a maximal torus.** -/
theorem IsBorel.isMaximalTorus_of_isLinearlyReductive (p : ℕ) [Fact p.Prime] [CharP k p]
    {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {I : HopfIdeal k H}
    (hI : IsBorel k H I) (hH : linearlyReductiveCommHopfAlgProperty k H) :
    IsMaximalTorus k H I :=
  hI.isMaximalTorus_of_torus (hI.torus_of_isLinearlyReductive p hH)

end HopfIdeal

end TauCeti
