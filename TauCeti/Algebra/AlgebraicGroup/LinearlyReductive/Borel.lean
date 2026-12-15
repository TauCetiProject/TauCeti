/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Torus
public import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive
import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive.FiniteSubgroup
import TauCeti.Algebra.AlgebraicGroup.Representation.SemisimplePoint.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Torus.AlgebraicallyClosed

/-!
# Borel subgroups of linearly reductive groups in positive characteristic

Let `G` be a linearly reductive affine group of finite type over a field of characteristic
`p > 0`. A unipotent point of `G` has order a power of `p`, while linear reductivity forces the
order of every point of finite order to be prime to `p`; so `G` has no nontrivial unipotent
geometric point, that is, every geometric point of `G` is semisimple. Consequently every smooth,
geometrically connected, geometrically solvable closed subgroup of `G` is a torus. In particular
the Borel subgroups of `G` are tori, and over an algebraically closed field they are exactly the
maximal tori of `G`.

This is the reduction to Borel subgroups in Nagata's theorem that a smooth connected linearly
reductive group in characteristic `p` is a torus. The theorem itself further needs that a smooth
connected group with a torus as a Borel subgroup is equal to that torus, which rests on the
completeness of the quotient by a Borel subgroup and is not proved here.

## Main declarations

* `TauCeti.linearlyReductiveCommHopfAlgProperty.geometricallySemisimplePoints`: in characteristic
  `p`, every geometric point of a linearly reductive group of finite type is semisimple.
* `TauCeti.HopfIdeal.IsBorelCandidate.torus_of_isLinearlyReductive`: every smooth, geometrically
  connected, geometrically solvable closed subgroup of such a group is a torus.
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

open CategoryTheory

namespace TauCeti

universe u

variable {k : Type u} [Field k]

/-- **In characteristic `p`, every geometric point of a linearly reductive affine group of
finite type is semisimple.** Linear reductivity ascends to the algebraic closure, where every
rational point of a linearly reductive group is semisimple. -/
theorem linearlyReductiveCommHopfAlgProperty.geometricallySemisimplePoints
    (p : ℕ) [Fact p.Prime] [CharP k p] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
    (hH : linearlyReductiveCommHopfAlgProperty k H) :
    geometricallySemisimplePointsCommHopfAlgProperty k H := by
  let K := AlgebraicClosure k
  have _ : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  rw [geometricallySemisimplePointsCommHopfAlgProperty_iff]
  intro g
  exact (HopfAlgebra.isSemisimplePoint_baseChangePointsMulEquiv_iff (K := K) g).mp
    (HopfAlgebra.isSemisimplePoint_of_isLinearlyReductive_of_charP p
      ((linearlyReductiveCommHopfAlgProperty_iff K _).mp (hH.baseChange K)) _)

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
        ⟨H, (finiteTypeCommHopfAlgProperty_iff H).2 inferInstance⟩ I) := by
  let K := AlgebraicClosure k
  let Hft : FiniteTypeCommHopfAlgCat k :=
    ⟨H, (finiteTypeCommHopfAlgProperty_iff H).2 inferInstance⟩
  have _ : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  -- The Borel subgroup of the geometric fibre is a torus, and tori descend from the closure.
  have hT := ((isBorelOverAlgClosed_iff _ _ _).mp
    ((isBorel_iff_isBorelOverAlgClosed_baseChange k H I).mp hI)).2.prop.torus_of_isLinearlyReductive
      p (hH.baseChange K)
  have hT' : torusCommHopfAlgProperty K
      (FiniteTypeCommHopfAlgCat.baseChange (K := K) (FiniteTypeCommHopfAlgCat.quotient Hft I)) :=
    (torusCommHopfAlgProperty K).prop_of_iso
      (ObjectProperty.isoMk (finiteTypeCommHopfAlgProperty K)
        (CommHopfAlgCat.quotientBaseChangeIso (K := K) I)) hT
  exact (torusCommHopfAlgProperty_iff k _).mpr
    ((splitTorusCommHopfAlgProperty_iff K _).mp (hT'.split K _))

/-- **Over a field of characteristic `p`, every Borel subgroup of a linearly reductive affine
group of finite type is a maximal torus.** Maximality descends from the geometric fibre, where
Borel subgroups and maximal tori coincide. -/
theorem IsBorel.isMaximalTorus_of_isLinearlyReductive (p : ℕ) [Fact p.Prime] [CharP k p]
    {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {I : HopfIdeal k H}
    (hI : IsBorel k H I) (hH : linearlyReductiveCommHopfAlgProperty k H) :
    IsMaximalTorus k H I := by
  let K := AlgebraicClosure k
  have _ : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  exact isMaximalTorus_of_baseChange (K := K) I _ (Iso.refl _)
    (hI.torus_of_isLinearlyReductive p hH)
    (by rw [Iso.refl_hom, CommHopfAlgCat.hom_id_eq_bialgHom_id, HopfIdeal.map_id])
    ((isBorelOverAlgClosed_iff_isMaximalTorus_of_isLinearlyReductive p (hH.baseChange K)).mp
      ((isBorel_iff_isBorelOverAlgClosed_baseChange k H I).mp hI))

end HopfIdeal

end TauCeti
