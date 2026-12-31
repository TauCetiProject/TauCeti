/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Complement
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.AffineQuotient
public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Scheme
public import TauCeti.RingTheory.Smooth.GeometricallyReduced

import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.CoordinateBaseChange
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Unipotent
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Exactness
import TauCeti.Algebra.AlgebraicGroup.Reductive.AlgebraicallyClosed
import TauCeti.Algebra.AlgebraicGroup.Smooth.GeometricallyReduced
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Characteristic
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Isomorphism

/-!
# Pseudo-reductive affine groups

A smooth geometrically connected affine group of finite type over a field `k` is
**pseudo-reductive** when its `k`-unipotent radical `R_{u,k}(G)`, the greatest smooth connected
normal unipotent closed subgroup defined over `k`, is trivial. Reductivity asks instead for
triviality of the unipotent radical of the geometric fibre. The geometric radical need not descend
to `k` when `k` is imperfect, so a pseudo-reductive group need not be reductive; this is the class
of groups studied by Conrad, Gabber and Prasad.

This file defines the predicate and establishes its basic theory:

* reductive groups are pseudo-reductive, over every field;
* over a perfect field, pseudo-reductive and reductive groups coincide, since `AlgebraicClosure k`
  is separable over `k` and the `k`-unipotent radical base-changes to the geometric unipotent
  radical;
* the affine quotient `G ⧸ R_{u,k}(G)` of a smooth connected group by its `k`-unipotent radical is
  pseudo-reductive, and over a perfect field it is therefore reductive;
* the additive group is not pseudo-reductive.

## Main declarations

* `TauCeti.pseudoReductiveCommHopfAlgProperty`: pseudo-reductivity of finite-type commutative Hopf
  algebras over a field.
* `TauCeti.pseudoReductiveCommHopfAlgProperty.unipotentRadicalDefiningIdeal_eq_augmentation`:
  the defining property, with the companion accessors `smooth` and `geometricallyConnected`.
* `TauCeti.reductiveCommHopfAlgProperty.pseudoReductive`: reductive groups are pseudo-reductive.
* `TauCeti.pseudoReductiveCommHopfAlgProperty_iff_reductive`: over a perfect field the two notions
  agree.
* `TauCeti.pseudoReductiveCommHopfAlgProperty_of_kernel_eq_unipotentRadical` and
  `TauCeti.FiniteTypeCommHopfAlgCat.pseudoReductive_coinvariants_unipotentRadical`: the quotient
  by the `k`-unipotent radical is pseudo-reductive.
* `TauCeti.FiniteTypeCommHopfAlgCat.reductive_coinvariants_unipotentRadical`: over a perfect field,
  the quotient by the unipotent radical is reductive.
* `TauCeti.FiniteTypeCommHopfAlgCat.pseudoReductive_quotient_of_isComplement_unipotentRadical`,
  `TauCeti.FiniteTypeCommHopfAlgCat.reductive_quotient_of_isComplement_unipotentRadical`: a Levi
  subgroup, that is a complement of the unipotent radical, is pseudo-reductive, and reductive if
  the field is perfect.
* `TauCeti.AdditiveGroup.not_pseudoReductiveCommHopfAlgProperty_coordinateHopfAlgebra`: `𝔾ₐ` is
  not pseudo-reductive.

## References

* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, 2nd ed. (2015), §1.1.
* J. S. Milne, *Algebraic Groups* (2017), §§6.45–6.46, Proposition 19.11, and Chapter 19.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

noncomputable section

/-- The object property selecting pseudo-reductive finite-type commutative Hopf algebras over a
field: the represented group is smooth and geometrically connected, and its unipotent radical over
the ground field is the identity subgroup. A Hopf ideal cuts out that subgroup contravariantly, so
triviality means that the radical's defining ideal is the augmentation ideal. -/
def pseudoReductiveCommHopfAlgProperty (k : Type u) [Field k] :
    ObjectProperty (FiniteTypeCommHopfAlgCat.{u, u} k) :=
  fun H ↦ Algebra.Smooth k H ∧ geometricallyConnectedCommHopfAlgProperty k H.obj ∧
    FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal H = HopfIdeal.augmentation k H

/-- Pseudo-reductivity means smoothness, geometric connectedness and triviality of the unipotent
radical over the ground field. -/
@[simp]
theorem pseudoReductiveCommHopfAlgProperty_iff (k : Type u) [Field k]
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    pseudoReductiveCommHopfAlgProperty k H ↔
      Algebra.Smooth k H ∧ geometricallyConnectedCommHopfAlgProperty k H.obj ∧
        FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal H =
          HopfIdeal.augmentation k H :=
  Iff.rfl

/-- Pseudo-reductivity is invariant under isomorphisms of finite-type commutative Hopf algebras. -/
instance (k : Type u) [Field k] :
    (pseudoReductiveCommHopfAlgProperty k).IsClosedUnderIsomorphisms where
  of_iso {H K} e := by
    rintro ⟨hsmooth, hconnected, hradical⟩
    let e' := (forget₂ (FiniteTypeCommHopfAlgCat.{u, u} k) (CommHopfAlgCat.{u} k)).mapIso e
    refine ⟨(smoothCommHopfAlgProperty_iff _).mp ((smoothCommHopfAlgProperty k).prop_of_iso e'
      ((smoothCommHopfAlgProperty_iff _).mpr hsmooth)),
      (geometricallyConnectedCommHopfAlgProperty k).prop_of_iso e' hconnected, ?_⟩
    rw [← FiniteTypeCommHopfAlgCat.comapOfSurjective_unipotentRadicalDefiningIdeal e.symm,
      hradical, HopfIdeal.comapOfSurjective_augmentation]

variable {k : Type u} [Field k]

namespace pseudoReductiveCommHopfAlgProperty

variable {H : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- A pseudo-reductive group is smooth. -/
theorem smooth (hH : pseudoReductiveCommHopfAlgProperty k H) : Algebra.Smooth k H :=
  hH.1

/-- A pseudo-reductive group is geometrically connected. -/
theorem geometricallyConnected (hH : pseudoReductiveCommHopfAlgProperty k H) :
    geometricallyConnectedCommHopfAlgProperty k H.obj :=
  hH.2.1

/-- The unipotent radical of a pseudo-reductive group over its ground field is the identity
subgroup. -/
theorem unipotentRadicalDefiningIdeal_eq_augmentation
    (hH : pseudoReductiveCommHopfAlgProperty k H) :
    FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal H = HopfIdeal.augmentation k H :=
  hH.2.2

end pseudoReductiveCommHopfAlgProperty

/-- **Reductive groups are pseudo-reductive**, over every field. -/
theorem reductiveCommHopfAlgProperty.pseudoReductive {H : FiniteTypeCommHopfAlgCat.{u, u} k}
    (hH : reductiveCommHopfAlgProperty k H) : pseudoReductiveCommHopfAlgProperty k H :=
  ⟨hH.smooth, hH.geometricallyConnected, hH.unipotentRadicalDefiningIdeal_eq_augmentation⟩

/-- Over a perfect field, a finite-type affine group is pseudo-reductive exactly when it is
reductive. -/
theorem pseudoReductiveCommHopfAlgProperty_iff_reductive [PerfectField k]
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    pseudoReductiveCommHopfAlgProperty k H ↔ reductiveCommHopfAlgProperty k H := by
  rw [pseudoReductiveCommHopfAlgProperty_iff,
    reductiveCommHopfAlgProperty_iff_unipotentRadicalDefiningIdeal_eq_augmentation]

open FiniteTypeCommHopfAlgCat in
/-- A faithfully flat quotient of a smooth geometrically connected affine group whose kernel is the
unipotent radical over the ground field is pseudo-reductive. -/
theorem pseudoReductiveCommHopfAlgProperty_of_kernel_eq_unipotentRadical
    {Q G : FiniteTypeCommHopfAlgCat.{u, u} k}
    (p : Q.obj ⟶ G.obj) (hp : p.hom.toAlgHom.toRingHom.FaithfullyFlat)
    (hsmooth : Algebra.Smooth k G)
    (hconnected : geometricallyConnectedCommHopfAlgProperty k G.obj)
    (hker : CommHopfAlgCat.kernelHopfIdeal p =
      FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal G) :
    pseudoReductiveCommHopfAlgProperty k Q := by
  have hred := geometricallyReducedCommHopfAlgProperty.of_injective p.hom.toAlgHom hp.injective
    (geometricallyReducedCommHopfAlgProperty_of_smooth k G.obj
      ((smoothCommHopfAlgProperty_iff _).mpr hsmooth))
  let _ : Algebra.IsGeometricallyReduced k Q := hred.isGeometricallyReduced
  exact ⟨(smoothCommHopfAlgProperty_iff Q.obj).mp
      (smoothCommHopfAlgProperty_of_geometricallyReduced k Q.obj hred),
    geometricallyConnectedCommHopfAlgProperty.of_injective p.hom.toAlgHom hp.injective hconnected,
    unipotentRadicalDefiningIdeal_eq_augmentation_of_kernel_eq_unipotentRadical p hp hker⟩

/-- Over a perfect field, a faithfully flat quotient of a smooth geometrically connected affine
group whose kernel is the unipotent radical is reductive. -/
theorem reductiveCommHopfAlgProperty_of_kernel_eq_unipotentRadical [PerfectField k]
    {Q G : FiniteTypeCommHopfAlgCat.{u, u} k}
    (p : Q.obj ⟶ G.obj) (hp : p.hom.toAlgHom.toRingHom.FaithfullyFlat)
    (hsmooth : Algebra.Smooth k G)
    (hconnected : geometricallyConnectedCommHopfAlgProperty k G.obj)
    (hker : CommHopfAlgCat.kernelHopfIdeal p =
      FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal G) :
    reductiveCommHopfAlgProperty k Q :=
  (pseudoReductiveCommHopfAlgProperty_iff_reductive Q).mp
    (pseudoReductiveCommHopfAlgProperty_of_kernel_eq_unipotentRadical p hp hsmooth hconnected hker)

namespace FiniteTypeCommHopfAlgCat

/-- The affine quotient of a smooth geometrically connected group by its unipotent radical over the
ground field is pseudo-reductive, in every characteristic. -/
theorem pseudoReductive_coinvariants_unipotentRadical
    (G : FiniteTypeCommHopfAlgCat.{u, u} k) [Algebra.Smooth k G]
    (hconnected : geometricallyConnectedCommHopfAlgProperty k G.obj) :
    let hR := isNormal_unipotentRadicalDefiningIdeal G
    letI := hR.isHopfSubalgebra_coinvariants.hopfAlgebra
    let Q : FiniteTypeCommHopfAlgCat.{u, u} k :=
      ⟨CommHopfAlgCat.coinvariants hR,
        (finiteTypeCommHopfAlgProperty_iff _).mpr hR.finiteType_coinvariants⟩
    pseudoReductiveCommHopfAlgProperty k Q := by
  intro hR Q
  exact pseudoReductiveCommHopfAlgProperty_of_kernel_eq_unipotentRadical (Q := Q)
    (CommHopfAlgCat.coinvariantsι hR) (CommHopfAlgCat.faithfullyFlat_coinvariantsι hR)
    inferInstance hconnected
    (CommHopfAlgCat.kernelHopfIdeal_coinvariantsι_eq_of_isGeometricallyReduced hR)

/-- **The quotient by the unipotent radical is reductive.** Over a perfect field, the affine
quotient of a smooth geometrically connected group by its unipotent radical is reductive, in every
characteristic. -/
theorem reductive_coinvariants_unipotentRadical [PerfectField k]
    (G : FiniteTypeCommHopfAlgCat.{u, u} k) [Algebra.Smooth k G]
    (hconnected : geometricallyConnectedCommHopfAlgProperty k G.obj) :
    let hR := isNormal_unipotentRadicalDefiningIdeal G
    letI := hR.isHopfSubalgebra_coinvariants.hopfAlgebra
    let Q : FiniteTypeCommHopfAlgCat.{u, u} k :=
      ⟨CommHopfAlgCat.coinvariants hR,
        (finiteTypeCommHopfAlgProperty_iff _).mpr hR.finiteType_coinvariants⟩
    reductiveCommHopfAlgProperty k Q := by
  intro hR Q
  exact (pseudoReductiveCommHopfAlgProperty_iff_reductive Q).mp
    (pseudoReductive_coinvariants_unipotentRadical G hconnected)

/-- **Levi subgroups are pseudo-reductive.** Let `G` be a smooth geometrically connected group over
a field. A closed subgroup of `G` that is a complement of the unipotent radical over the ground
field is pseudo-reductive, as it is isomorphic to the quotient of `G` by the unipotent radical. -/
theorem pseudoReductive_quotient_of_isComplement_unipotentRadical
    (G : FiniteTypeCommHopfAlgCat.{u, u} k) [Algebra.Smooth k G]
    (hconnected : geometricallyConnectedCommHopfAlgProperty k G.obj)
    {J : HopfIdeal k G} (hJ : (unipotentRadicalDefiningIdeal G).IsComplement J) :
    pseudoReductiveCommHopfAlgProperty k (quotient G J) := by
  have hR := isNormal_unipotentRadicalDefiningIdeal G
  have : IsIso (CommHopfAlgCat.coinvariantsι hR ≫ CommHopfAlgCat.mkQuotient G.obj J) := by
    refine (ConcreteCategory.isIso_iff_bijective _).mpr ?_
    convert HopfIdeal.isComplement_iff.mp hJ using 1
    ext x
    simp [CommHopfAlgCat.hopfSubalgebraι_apply hR.isHopfSubalgebra_coinvariants]
  exact (pseudoReductiveCommHopfAlgProperty k).prop_of_iso
    (ObjectProperty.isoMk _
      (asIso (CommHopfAlgCat.coinvariantsι hR ≫ CommHopfAlgCat.mkQuotient G.obj J)))
    (pseudoReductive_coinvariants_unipotentRadical G hconnected)

/-- **Levi subgroups are reductive** over a perfect field: a closed subgroup of a smooth
geometrically connected group `G` that is a complement of the unipotent radical is reductive. -/
theorem reductive_quotient_of_isComplement_unipotentRadical [PerfectField k]
    (G : FiniteTypeCommHopfAlgCat.{u, u} k) [Algebra.Smooth k G]
    (hconnected : geometricallyConnectedCommHopfAlgProperty k G.obj)
    {J : HopfIdeal k G} (hJ : (unipotentRadicalDefiningIdeal G).IsComplement J) :
    reductiveCommHopfAlgProperty k (quotient G J) :=
  (pseudoReductiveCommHopfAlgProperty_iff_reductive _).mp
    (pseudoReductive_quotient_of_isComplement_unipotentRadical G hconnected hJ)

end FiniteTypeCommHopfAlgCat

namespace AdditiveGroup

/-- **The additive group is not pseudo-reductive**: it is itself a nontrivial smooth connected
unipotent group, hence equal to its own unipotent radical. -/
theorem not_pseudoReductiveCommHopfAlgProperty_coordinateHopfAlgebra :
    ¬ pseudoReductiveCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.of k (SymmetricAlgebra k k)) := by
  rintro ⟨-, -, hradical⟩
  have hbot := (FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal_eq_bot_iff
    (FiniteTypeCommHopfAlgCat.of k (SymmetricAlgebra k k))).mpr
      ⟨geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra k,
        smoothUnipotentCommHopfAlgProperty_coordinateHopfAlgebra k⟩
  rw [hbot] at hradical
  -- The primitive generator vanishes under the counit but is nonzero.
  have hmem : SymmetricAlgebra.ι k k 1 ∈
      HopfIdeal.augmentation k (FiniteTypeCommHopfAlgCat.of k (SymmetricAlgebra k k)) := by
    rw [HopfIdeal.mem_augmentation]
    exact SymmetricAlgebra.counit_ι (R := k) (M := k) 1
  rw [← hradical, HopfIdeal.mem_bot, ← pow_one (SymmetricAlgebra.ι k k 1),
    ← monomialBasis_apply] at hmem
  exact (monomialBasis k).ne_zero 1 hmem

end AdditiveGroup

end

end TauCeti
