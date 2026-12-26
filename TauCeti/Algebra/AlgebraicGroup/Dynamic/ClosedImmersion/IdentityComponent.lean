/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Connected.Comultiplication
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.WeightFiltration.Comparison
import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.WeightFiltration

/-!
# Filtrations defined by cocharacters and the identity component

Let `G = Spec H` be an affine group of finite type over a field `k`, with identity component `G°`.
Since `𝔾ₘ` is connected, every cocharacter of `G` factors through `G°`, uniquely. This is
`TauCeti.HopfAlgebra.identityComponentHomEquiv H (LaurentPolynomial k)`, a bijection between the
cocharacters of `G°` and those of `G`.

Two cocharacters of `G` define the same filtration on every finite representation of `G` exactly
when, seen as cocharacters of `G°`, they are conjugate by a rational point of the dynamic parabolic
in `G°` (`BialgHom.forall_weightFiltration_eq_iff_exists_mem_parabolic_identityComponent`).

By `BialgHom.forall_weightFiltration_comp_eq_iff` this also holds exactly when they define the same
filtration on every finite representation of `G°`. That theorem is about every closed subgroup,
while the bijection of cocharacters fails for general closed subgroups. So the bijection descends to
one between the filtrations of the representations of `G°` that are defined by cocharacters, and
those of `G`.

Nothing is assumed about the characteristic, and `G` need be neither smooth nor reductive.
Lawrence and Sawin prove this for all tensor filtrations, in characteristic 0 and for `G°`
reductive, where every tensor filtration is defined by a cocharacter. Filtrations that are not
defined by a cocharacter are not considered here.

## Main results

* `BialgHom.forall_weightFiltration_eq_iff_exists_mem_parabolic_identityComponent`: two cocharacters
  of `G` define the same filtrations exactly when, as cocharacters of `G°`, they are conjugate by a
  rational point of the dynamic parabolic in `G°`.

## References

* B. Lawrence and W. Sawin, *The Shafarevich conjecture for hypersurfaces in abelian varieties*,
  arXiv:2004.09046v5, Definition 5.41 and Lemma 5.42.
-/

public section

open TauCeti TauCeti.Cocharacter TauCeti.HopfAlgebra

namespace BialgHom

universe u v

variable {k : Type u} {H : Type v} [Field k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H]

/-- **Conjugacy in the identity component.** Two cocharacters `l` and `l'` of `G` define the same
filtration on every finite representation of `G` exactly when a rational point of `G°`, lying in the
dynamic parabolic of `l` in `G°`, conjugates `l` to `l'` as cocharacters of `G°`. -/
theorem forall_weightFiltration_eq_iff_exists_mem_parabolic_identityComponent
    (l l' : H →ₐc[k] LaurentPolynomial k) :
    (∀ (M : FGComoduleCat.{u, v, v} k H) (a : ℤ),
      l.weightFiltration M a = l'.weightFiltration M a) ↔
      ∃ p ∈ parabolic k ((identityComponentHomEquiv H (LaurentPolynomial k)).symm l),
        ((identityComponentHomEquiv H (LaurentPolynomial k)).symm l).conjCocharacter p =
          (identityComponentHomEquiv H (LaurentPolynomial k)).symm l' := by
  rw [← forall_weightFiltration_comp_eq_iff_exists_mem_parabolic_conjCocharacter_eq
    (Bialgebra.Quotient.mkBialgHom_surjective _)]
  simp only [identityComponentHomEquiv_symm_comp_mkBialgHom]

end BialgHom
