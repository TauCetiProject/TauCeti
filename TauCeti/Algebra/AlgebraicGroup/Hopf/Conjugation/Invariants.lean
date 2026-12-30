/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.Conjugation.Coaction
public import TauCeti.Algebra.AlgebraicGroup.Reductive.CompleteReducibility
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.IntegrallyClosed
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.GeometricallyReductive
import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.LinearlyReductive

/-!
# The ring of conjugation invariants of a reductive group

Let `G = Spec H` be an affine group over a field `k`. Its conjugation invariants
`O(G)^G = TauCeti.HopfAlgebra.conjugationInvariants k H` are the coordinate ring of the conjugacy
quotient `Conj_G = G // G`, and the inclusion `O(G)^G → O(G)` is the quotient map
`χ_G : G → Conj_G`. This file proves that, for `G` linearly reductive of finite type, `Conj_G` is
an affine scheme of finite type over `k`, and that `χ_G` is surjective for `G` geometrically
reductive:

* if `G` is linearly reductive of finite type, then `O(G)^G` is a finitely generated `k`-algebra
  (`TauCeti.HopfAlgebra.finiteType_conjugationInvariants`), hence noetherian;
* if `G` is geometrically reductive, then every prime of `O(G)^G` lies under a prime of `O(G)`
  (`TauCeti.HopfAlgebra.comap_surjective_conjugationInvariants`);
* if `G` is geometrically reductive of finite type, then for every algebraically closed field `K`
  over `k`, every `K`-point of `Conj_G` is `χ_G(g)` for a point `g ∈ G(K)`
  (`TauCeti.HopfAlgebra.surjective_comp_val_conjugationInvariants`).

A reductive group over a field of characteristic zero is linearly reductive
(`TauCeti.reductiveCommHopfAlgProperty.linearlyReductive`), so these hold for every reductive group
in characteristic zero (`TauCeti.reductiveCommHopfAlgProperty.finiteType_conjugationInvariants`
and `TauCeti.reductiveCommHopfAlgProperty.surjective_comp_val_conjugationInvariants`). Without any
reductivity hypothesis, `Conj_G` is normal when `G` is an integral normal scheme
(`TauCeti.HopfAlgebra.isIntegrallyClosed_conjugationInvariants`).

These are the general properties of affine quotients, from
`TauCeti.ComoduleAlgebra.finiteType_coinvariants` and
`TauCeti.Algebra.Bialgebra.ComoduleAlgebra.GeometricallyReductive`, applied to the conjugation
comodule algebra `TauCeti.HopfAlgebra.conjugationComoduleAlgebra`, which is not an instance because
`H` already carries its regular comodule algebra structure.

## References

* R. Steinberg, *Regular elements of semisimple algebraic groups*, Publ. Math. IHÉS 25 (1965),
  §6.
* G. Böckle, M. Harris, C. Khare, J. A. Thorne, arXiv:1609.03491v2, §3 (the paragraph before
  Proposition 3.2, and Proposition 3.2).
* D. Mumford, J. Fogarty, F. Kirwan, *Geometric Invariant Theory*, third edition, Springer (1994),
  Chapter 1, §2.
-/

public section

namespace TauCeti

universe u v

namespace HopfAlgebra

section Flat

variable {R : Type*} {H : Type*} [CommRing R] [CommRing H] [_root_.HopfAlgebra R H]
  [Module.Flat R H]

/-- **The conjugacy quotient of a normal group is normal.** If the coordinate ring of a flat
affine group is an integrally closed domain, so is its ring of conjugation invariants. -/
theorem isIntegrallyClosed_conjugationInvariants [IsDomain H] [IsIntegrallyClosed H] :
    IsIntegrallyClosed (conjugationInvariants R H) := by
  let := conjugationComoduleAlgebra (R := R) (H := H)
  rw [conjugationInvariants_def]
  exact ComoduleAlgebra.isIntegrallyClosed_coinvariants

end Flat

section LinearlyReductive

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [_root_.HopfAlgebra k H]
  (hH : Coalgebra.IsLinearlyReductive.{u, v, u} k H)
include hH

/-- **Finite generation of the conjugation invariants.** For a linearly reductive affine group of
finite type over a field, the conjugation invariants form a finitely generated algebra: the
conjugacy quotient is an affine scheme of finite type over `k`. -/
theorem finiteType_conjugationInvariants [Algebra.FiniteType k H] :
    Algebra.FiniteType k (conjugationInvariants k H) := by
  let := conjugationComoduleAlgebra (R := k) (H := H)
  rw [conjugationInvariants_def]
  exact ComoduleAlgebra.finiteType_coinvariants hH

/-- For a linearly reductive affine group of finite type over a field, the ring of conjugation
invariants is noetherian. -/
theorem isNoetherianRing_conjugationInvariants [Algebra.FiniteType k H] :
    IsNoetherianRing (conjugationInvariants k H) :=
  have := finiteType_conjugationInvariants hH
  Algebra.FiniteType.isNoetherianRing k _

end LinearlyReductive

section GeometricallyReductive

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [_root_.HopfAlgebra k H]
  (hH : Bialgebra.IsGeometricallyReductive k H)
include hH

/-- **The conjugacy quotient map is surjective.** For a geometrically reductive affine group, every
prime of the conjugation invariants is the contraction of a prime of the coordinate ring. -/
theorem comap_surjective_conjugationInvariants :
    Function.Surjective (PrimeSpectrum.comap (algebraMap (conjugationInvariants k H) H)) := by
  let := conjugationComoduleAlgebra (R := k) (H := H)
  rw [conjugationInvariants_def]
  exact hH.comap_surjective_coinvariants

/-- **The conjugacy quotient map is surjective on algebraically closed points.** For a geometrically
reductive affine group `G` of finite type over `k` and an algebraically closed field `K` over `k`,
every `K`-point of the conjugacy quotient `Conj_G` is the image `χ_G(g)` of a point `g ∈ G(K)`. -/
theorem surjective_comp_val_conjugationInvariants [Algebra.FiniteType k H] {K : Type*} [Field K]
    [IsAlgClosed K] [Algebra k K] :
    Function.Surjective fun g : H →ₐ[k] K ↦ g.comp (conjugationInvariants k H).val := by
  let := conjugationComoduleAlgebra (R := k) (H := H)
  rw [conjugationInvariants_def]
  exact hH.surjective_comp_val_coinvariants

end GeometricallyReductive

end HopfAlgebra

namespace reductiveCommHopfAlgProperty

variable {k : Type u} [Field k] [CharZero k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}
  (hH : reductiveCommHopfAlgProperty k H)
include hH

/-- **The conjugacy quotient of a reductive group in characteristic zero is an affine variety**:
the conjugation invariants of a reductive group over a field of characteristic zero form a
finitely generated algebra. -/
theorem finiteType_conjugationInvariants :
    Algebra.FiniteType k (HopfAlgebra.conjugationInvariants k H) :=
  HopfAlgebra.finiteType_conjugationInvariants
    ((linearlyReductiveCommHopfAlgProperty_iff k H.obj).mp hH.linearlyReductive)

/-- **Geometric points of the conjugacy quotient of a reductive group.** For a reductive group `G`
over a field `k` of characteristic zero and an algebraically closed field `K` over `k`, every
`K`-point of the conjugacy quotient `Conj_G` is the image `χ_G(g)` of a point `g ∈ G(K)`. -/
theorem surjective_comp_val_conjugationInvariants {K : Type*} [Field K] [IsAlgClosed K]
    [Algebra k K] :
    Function.Surjective fun g : H →ₐ[k] K ↦ g.comp (HopfAlgebra.conjugationInvariants k H).val :=
  HopfAlgebra.surjective_comp_val_conjugationInvariants
    ((linearlyReductiveCommHopfAlgProperty_iff k H.obj).mp
      hH.linearlyReductive).isGeometricallyReductive

end reductiveCommHopfAlgProperty

end TauCeti
