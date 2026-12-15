/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Components
import TauCeti.Algebra.AlgebraicGroup.Connected.Descent
import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.Connected
import TauCeti.Algebra.AlgebraicGroup.FiniteType.BaseChange
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Takeuchi.Kernel
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Tangent.Etale

/-!
# The universal property of the component group and étale quotients

Let `G` be an affine group of finite type over a field `k`, with coordinate Hopf algebra `H`. The
identity component `G°` is normal, and the `G°`-invariant functions form a Hopf subalgebra of
`H`, finite étale over `k`
(`TauCeti.FiniteTypeCommHopfAlgCat.algebraEtale_coinvariants_of_le_identityComponentHopfIdeal`).
This Hopf algebra is the candidate coordinate algebra of the component group `π₀(G) = G / G°`.
Over an algebraically closed field it is the algebra of functions on the finite constant group of
connected components, which represents the fppf quotient
`TauCeti.FiniteTypeCommHopfAlgCat.componentGroupFppfSheaf`
(`TauCeti.FiniteTypeCommHopfAlgCat.componentGroupFppfGroupObjectIso`). Over a general field its
identification with that fppf quotient is not proved here, and the same holds for the invariants
of a normal closed subgroup `N` and the fppf quotient `G / N`. The results below are therefore
stated for invariant algebras. This file proves, with no reducedness or perfectness hypothesis:

* every homomorphism from `G` to an étale affine group kills `G°`, and so factors uniquely
  through the affine group whose coordinate algebra is the algebra of `G°`-invariants;
* for a normal closed subgroup `N`, the algebra of `N`-invariant functions is étale exactly when
  `G° ⊆ N`;
* `G°` is the unique connected normal closed subgroup of `G` whose algebra of invariant functions
  is étale.

A morphism to a constant group kills the connected identity component. An étale affine group
over an algebraically closed field is constant by `Tangent.Etale` and
`ComponentGroup.TrivialIdentity`, and the general case follows because kernels and the identity
component commute with extension to an algebraic closure.

Over an algebraically closed field, the coinvariants of `G°` are the functions on the finite
constant group of connected components of `Spec H`, by `HopfIdeal.Coinvariants.Components`. In
Hopf coordinates, composition with `componentCoordinateHom` is therefore a bijection on morphisms
from any étale finite-type coordinate Hopf algebra.

## Main declarations

* `TauCeti.FiniteTypeCommHopfAlgCat.kernelHopfIdeal_le_identityComponentHopfIdeal_of_etale`: a
  homomorphism to an étale affine group kills the identity component.
* `TauCeti.FiniteTypeCommHopfAlgCat.existsUnique_comp_coinvariantsι_identityComponentHopfIdeal`:
  the universal property of the `G°`-invariants over any field.
* `TauCeti.HopfIdeal.IsNormal.algebraEtale_coinvariants_iff_le_identityComponentHopfIdeal`:
  the invariant algebra of a normal subgroup is étale exactly when the subgroup contains the
  identity component.
* `TauCeti.HopfIdeal.IsNormal.eq_identityComponentHopfIdeal_iff`: the identity component is the
  unique connected normal subgroup with étale invariant algebra.
* `TauCeti.FiniteTypeCommHopfAlgCat.existsUnique_comp_componentCoordinateHom` and
  `TauCeti.FiniteTypeCommHopfAlgCat.componentEtaleHomEquiv`: over an algebraically closed field,
  the universal property in terms of the constant group of connected components.

## References

* J. S. Milne, *Algebraic Groups* (2017), Propositions 2.37 and 5.58.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, Section 6.7.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.FiniteTypeCommHopfAlgCat

universe u

noncomputable section

variable {k : Type u} [Field k]
variable (H : FiniteTypeCommHopfAlgCat.{u, u} k)

/-- A homomorphism to a finite constant group kills the entire identity-component subgroup
scheme, including its possible infinitesimal structure. Coordinate ideals reverse containment.
-/
private theorem kernelHopfIdeal_le_identityComponentHopfIdeal_of_constant
    {G : Type u} [Group G] [Finite G]
    (f : CommHopfAlgCat.of k (ConstantGroup.coordinateRing k G) ⟶ H.obj) :
    CommHopfAlgCat.kernelHopfIdeal f ≤
      HopfAlgebra.identityComponentHopfIdeal (k := k) (H := H) := by
  let I := HopfAlgebra.identityComponentHopfIdeal (k := k) (H := H)
  let q := CommHopfAlgCat.mkQuotient H.obj I
  have hconn := (geometricallyConnected_identityComponent H).connectedSpace
  have htriv := ConstantGroup.bialgHom_eq_unit_comp_counit_of_connected G hconn
    (q.hom.comp f.hom)
  apply HopfIdeal.toIdeal_le_toIdeal.mp
  rw [← CommHopfAlgCat.mkQuotient_ker H.obj I]
  apply (CommHopfAlgCat.kernelHopfIdeal_toIdeal_le_ker_iff f q.hom.toAlgHom).mpr
  exact congrArg BialgHom.toAlgHom htriv

/-- Over an algebraically closed field an étale affine group is constant, so a homomorphism to it
kills the identity component. -/
private theorem kernelHopfIdeal_le_identityComponentHopfIdeal_of_etale_of_isAlgClosed
    [IsAlgClosed k] (Q : FiniteTypeCommHopfAlgCat.{u, u} k) [Algebra.Etale k Q]
    (f : Q.obj ⟶ H.obj) :
    CommHopfAlgCat.kernelHopfIdeal f ≤
      HopfAlgebra.identityComponentHopfIdeal (k := k) (H := H) := by
  have hQ := identityComponentHopfIdeal_eq_augmentation_of_finrank_lie_eq_zero Q
    (HopfAlgebra.algebraEtale_iff_finrank_lie_eq_zero.mp inferInstance)
  let e := componentCoordinateIsoOfIdentityComponentHopfIdealEqAugmentation Q hQ
  have h := kernelHopfIdeal_le_identityComponentHopfIdeal_of_constant H (e.hom ≫ f)
  rwa [CommHopfAlgCat.kernelHopfIdeal_comp_of_surjective e.hom
    (ConcreteCategory.bijective_of_isIso e.hom).2 f] at h

/-- **A homomorphism to an étale affine group kills the identity component.** For an affine
group `G` of finite type over a field and a homomorphism `G → E` to an étale affine group, the
kernel contains the scheme-theoretic identity component `G°`. No reducedness assumption on `G`
is required, and the field need not be perfect. -/
theorem kernelHopfIdeal_le_identityComponentHopfIdeal_of_etale
    (Q : _root_.CommHopfAlgCat.{u} k) [Algebra.Etale k Q] (f : Q ⟶ H.obj) :
    CommHopfAlgCat.kernelHopfIdeal f ≤
      HopfAlgebra.identityComponentHopfIdeal (k := k) (H := H) := by
  -- Kernels and the identity component commute with extension to the algebraic closure, over
  -- which the étale target is a constant group.
  let K := AlgebraicClosure k
  let Q' : FiniteTypeCommHopfAlgCat.{u, u} K :=
    ⟨CommHopfAlgCat.baseChange (K := K) Q, inferInstanceAs (Algebra.FiniteType K (K ⊗[k] Q))⟩
  have : Algebra.Etale K Q' := inferInstanceAs (Algebra.Etale K (K ⊗[k] Q))
  apply (CommHopfAlgCat.baseChangeHopfIdeal_le_iff (K := K) (algebraMap k K).injective).mp
  rw [CommHopfAlgCat.baseChangeHopfIdeal_kernelHopfIdeal,
    CommHopfAlgCat.baseChangeHopfIdeal_identityComponentHopfIdeal]
  exact kernelHopfIdeal_le_identityComponentHopfIdeal_of_etale_of_isAlgClosed
    (FiniteTypeCommHopfAlgCat.baseChange (K := K) H) Q' (CommHopfAlgCat.baseChangeMap (K := K) f)

/-- **The universal property of the identity-component invariants over any field.** Let `G` be
an affine group of finite type over a field, with coordinate Hopf algebra `H`. Every morphism
from an étale Hopf algebra to `H` factors uniquely through the inclusion of the Hopf algebra of
functions invariant under the identity component `G°`. Geometrically, every homomorphism from
`G` to an étale affine group factors uniquely through the affine group whose coordinate algebra
is the algebra of `G°`-invariants. That this affine group represents the fppf component group
`componentGroupFppfSheaf` over a general field is not proved here. -/
theorem existsUnique_comp_coinvariantsι_identityComponentHopfIdeal
    (Q : _root_.CommHopfAlgCat.{u} k) [Algebra.Etale k Q] (f : Q ⟶ H.obj) :
    ∃! g : Q ⟶ CommHopfAlgCat.coinvariants (isNormal_identityComponentHopfIdeal H),
      g ≫ CommHopfAlgCat.coinvariantsι (isNormal_identityComponentHopfIdeal H) = f :=
  have hf := kernelHopfIdeal_le_identityComponentHopfIdeal_of_etale H Q f
  ⟨CommHopfAlgCat.liftCoinvariants _ f hf,
    CommHopfAlgCat.liftCoinvariants_comp_coinvariantsι _ f hf,
    fun g hg ↦ CommHopfAlgCat.liftCoinvariants_unique _ f hf g hg⟩

variable [IsAlgClosed k]

/-- **The universal property of the component group.** Every affine-group homomorphism to a
finite étale group factors uniquely through the canonical component morphism. The coordinate
arrow of the factorization runs from the étale target to the component coordinate algebra. -/
theorem existsUnique_comp_componentCoordinateHom
    (Q : FiniteTypeCommHopfAlgCat.{u, u} k) [Algebra.Etale k Q] (f : Q.obj ⟶ H.obj) :
    ∃! g : Q.obj ⟶
        CommHopfAlgCat.of k
          (ConstantGroup.coordinateRing k (ConnectedComponents (PrimeSpectrum H))),
      g ≫ componentCoordinateHom H = f := by
  obtain ⟨l, hl, -⟩ := existsUnique_comp_coinvariantsι_identityComponentHopfIdeal H Q.obj f
  have hfactor : (l ≫ (componentCoinvariantsIso H).inv) ≫ componentCoordinateHom H = f := by
    rw [Category.assoc, ← componentCoinvariantsIso_hom_comp H, Iso.inv_hom_id_assoc]
    exact hl
  exact ⟨l ≫ (componentCoinvariantsIso H).inv, hfactor,
    fun g hg ↦ (cancel_mono (componentCoordinateHom H)).mp (hg.trans hfactor.symm)⟩

/-- Homomorphisms from an affine group to an étale finite-type affine group are exactly
homomorphisms from its component group to that group, in coordinate Hopf algebras. -/
def componentEtaleHomEquiv (Q : FiniteTypeCommHopfAlgCat.{u, u} k) [Algebra.Etale k Q] :
    (Q.obj ⟶ CommHopfAlgCat.of k
      (ConstantGroup.coordinateRing k (ConnectedComponents (PrimeSpectrum H)))) ≃
    (Q.obj ⟶ H.obj) :=
  Equiv.ofBijective (fun g ↦ g ≫ componentCoordinateHom H)
    ⟨fun g h heq ↦ by
      obtain ⟨l, -, hl⟩ := existsUnique_comp_componentCoordinateHom H Q
        (g ≫ componentCoordinateHom H)
      exact (hl g rfl).trans (hl h heq.symm).symm,
      fun f ↦ (existsUnique_comp_componentCoordinateHom H Q f).exists⟩

/-- The universal-property equivalence is composition with the component coordinate morphism. -/
@[simp]
theorem componentEtaleHomEquiv_apply (Q : FiniteTypeCommHopfAlgCat.{u, u} k)
    [Algebra.Etale k Q]
    (g : Q.obj ⟶ CommHopfAlgCat.of k
      (ConstantGroup.coordinateRing k (ConnectedComponents (PrimeSpectrum H)))) :
    componentEtaleHomEquiv H Q g = g ≫ componentCoordinateHom H :=
  (rfl)

/-- The inverse equivalence supplies the factorization of a homomorphism to an étale group. -/
@[reassoc (attr := simp)]
theorem componentEtaleHomEquiv_symm_comp (Q : FiniteTypeCommHopfAlgCat.{u, u} k)
    [Algebra.Etale k Q] (f : Q.obj ⟶ H.obj) :
    (componentEtaleHomEquiv H Q).symm f ≫ componentCoordinateHom H = f :=
  (componentEtaleHomEquiv H Q).apply_symm_apply f

/-- Factoring a morphism already composed with the component projection recovers that morphism. -/
@[simp]
theorem componentEtaleHomEquiv_symm_apply_comp (Q : FiniteTypeCommHopfAlgCat.{u, u} k)
    [Algebra.Etale k Q]
    (g : Q.obj ⟶ CommHopfAlgCat.of k
      (ConstantGroup.coordinateRing k (ConnectedComponents (PrimeSpectrum H)))) :
    (componentEtaleHomEquiv H Q).symm (g ≫ componentCoordinateHom H) = g := by
  rw [← componentEtaleHomEquiv_apply]
  exact (componentEtaleHomEquiv H Q).symm_apply_apply g

end

end TauCeti.FiniteTypeCommHopfAlgCat

namespace TauCeti.HopfIdeal.IsNormal

open FiniteTypeCommHopfAlgCat

universe u

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k} {I : HopfIdeal k H}

/-- **The invariant algebra of a normal subgroup is étale exactly when the subgroup contains the
identity component.** For a normal closed subgroup `N` of an affine group `G` of finite type over
a field, the algebra of `N`-invariant functions is étale if and only if `G° ⊆ N`. Coordinate
ideals reverse the containment. This is the coordinate form of the statement that `G / N` is
étale exactly when `G° ⊆ N`; the identification of the invariant algebra with the coordinate
algebra of the fppf quotient `G / N` over a general field is not proved here.

Normality is needed for the forward direction: the functions on `SL₂` invariant under a Borel
subgroup are the constants, an étale algebra, although `SL₂` is connected. -/
theorem algebraEtale_coinvariants_iff_le_identityComponentHopfIdeal (hI : I.IsNormal) :
    Algebra.Etale k I.coinvariants ↔
      I ≤ HopfAlgebra.identityComponentHopfIdeal (k := k) (H := H) := by
  refine ⟨fun _ ↦ ?_, algebraEtale_coinvariants_of_le_identityComponentHopfIdeal H I⟩
  have : IsNoetherianRing H := Algebra.FiniteType.isNoetherianRing k H
  -- The kernel of the inclusion of the `N`-invariants is `N`, and it contains `G°` because the
  -- invariant algebra is étale.
  rw [← CommHopfAlgCat.kernelHopfIdeal_coinvariantsι_eq_of_fg hI
    (IsNoetherian.noetherian I.toIdeal)]
  exact kernelHopfIdeal_le_identityComponentHopfIdeal_of_etale H
    (CommHopfAlgCat.coinvariants hI) (CommHopfAlgCat.coinvariantsι hI)

/-- **The identity component is the unique connected normal subgroup with étale invariant
algebra.** A normal closed subgroup `N` of an affine group `G` of finite type over a field is
the identity component `G°` if and only if `N` is connected and the algebra of `N`-invariant
functions is étale. Connectedness of `N` is that of its spectrum, which is
equivalent to geometric connectedness by
`TauCeti.geometricallyConnectedCommHopfAlgProperty.of_connectedSpace`. -/
theorem eq_identityComponentHopfIdeal_iff (hI : I.IsNormal) :
    I = HopfAlgebra.identityComponentHopfIdeal (k := k) (H := H) ↔
      ConnectedSpace (PrimeSpectrum (quotient H I)) ∧ Algebra.Etale k I.coinvariants := by
  rw [hI.algebraEtale_coinvariants_iff_le_identityComponentHopfIdeal]
  refine ⟨fun h ↦ ⟨?_, h.le⟩, fun ⟨_, h⟩ ↦ le_antisymm h (HopfIdeal.toIdeal_le_toIdeal.mp ?_)⟩
  · subst h
    exact connectedSpace_identityComponent H
  · -- A connected subgroup lies in the identity component.
    rw [← CommHopfAlgCat.mkQuotient_ker H.obj I]
    exact CommHopfAlgCat.identityComponentHopfIdeal_toIdeal_le_ker_of_connected
      (CommHopfAlgCat.mkQuotient H.obj I)

end TauCeti.HopfIdeal.IsNormal
