/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Oper.Reduction
public import TauCeti.CategoryTheory.Bicategory.Functor.EquivariantGroupoidLift.Pullback.Descent

/-!
# Descent of categories with group action from `PGLₙ`-opers to local systems

Let `K` be a field of characteristic zero with a nonzero derivation `D`, for instance `k⸨t⸩` with
`d/dt`. Let `L` be a coherent equivariant lift over the isomonodromy groupoid of `PGLₙ`-opers over
`K`: a category with an action of a monoid `H` for every oper, and an equivariant equivalence for
every isomorphism of the underlying connections, compatible with composition up to coherent
isomorphisms (`TauCeti.EquivariantGroupoidLift`). By oper reduction the comparison functor from this
groupoid to the gauge groupoid of all connections on the trivial torsor is an equivalence, so `L`
descends to the gauge groupoid, by pullback along a quasi-inverse (`operDescent`).

* The descent recovers `L`: its pullback to opers is equivalent to `L`, after the change of
  prescribed actions which the choice of a quasi-inverse forces
  (`nonempty_equivalence_pullback_operDescent`).
* The category at a connection `d` is well defined up to equivariant equivalence. A gauge
  transformation `g` from an oper `A` to `d` identifies it with the category at `A`
  (`operDescentFiberEquivalence`), compatibly with transport
  (`operDescentFiberEquivalenceTransportIso`).
* The descent does not depend on the quasi-inverse, up to equivalence of lifts, that is, up to
  pseudonatural equivalences and invertible modifications (`toOperDescentHom`,
  `nonempty_equivalence_operDescent`). A quasi-inverse is given, for example, by a choice of an oper
  structure on every connection (`Derivation.IsomonodromyGroupoid.ofGaugeGroupoid`). The category of
  the corresponding descent at `d` is the category at the oper chosen for `d`.

In the local geometric Langlands correspondence, the categories over opers are those of modules over
the affine Kac–Moody algebra at the critical level with a given central character, with the action
of the loop group. The existence of the lift `L` for these categories is a conjecture of Frenkel and
Gaitsgory. Here `L` is an arbitrary lift, and nothing is asserted about that conjecture.

## Main definitions

* `TauCeti.ProjectiveGeneralLinear.operDescent`: the descent of a lift to the gauge groupoid.
* `TauCeti.ProjectiveGeneralLinear.operDescentFiberEquivalence`: its fiber at a connection, in terms
  of an oper structure on the connection.
* `TauCeti.ProjectiveGeneralLinear.toOperDescentHom`: the comparison with the pullback along another
  quasi-inverse.

## Main results

* `TauCeti.ProjectiveGeneralLinear.nonempty_equivalence_pullback_operDescent`: the descent recovers
  the lift.
* `TauCeti.ProjectiveGeneralLinear.nonempty_equivalence_operDescent`: independence of the
  quasi-inverse.

## References

* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, [arXiv:math/0508382](https://arxiv.org/abs/math/0508382), §4.
* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §10.1.
-/

public section

open CategoryTheory Bicategory Pseudofunctor.StrongTrans Derivation

namespace TauCeti.ProjectiveGeneralLinear

universe w v u₂ u₁ u

variable {R : Type u} [CommRing R] {r : ℕ}
  [Module.Projective R (Bialgebra.CotangentSpace R (coordinateHopfAlgebra (r + 1) R))]
  {e : ∀ i : (diagonalRootBase.{u} r).support,
    R ≃ₗ[R] Derivation.adjointWeightSpace (diagonalTorusCoordinateMap r R).hom
      (Multiplicative.ofAdd (-(diagonalRootDatum.{u} r).root i))}
  {K : Type u₁} [Field K] [CharZero K] [Algebra R K] {D : Derivation R K K}
  {H : Type u₂} [Monoid H]
  {actions : D.OperIsomonodromyGroupoid e → LocallyDiscrete (SingleObj H) ⥤ᵖ Cat.{v, w}}
  (L : EquivariantGroupoidLift (D.OperIsomonodromyGroupoid e) actions) (hD : D ≠ 0)

/-- **The descent to local systems** of a coherent equivariant lift over the isomonodromy groupoid
of `PGLₙ`-opers: its pullback along the quasi-inverse of
`TauCeti.ProjectiveGeneralLinear.operIsomonodromyGaugeEquivalence`. It is a lift over the gauge
groupoid of all connections on the trivial torsor, and it is scalar-linear when `L` is
(`TauCeti.EquivariantGroupoidLift.isLinear_pullback`). -/
noncomputable abbrev operDescent :
    EquivariantGroupoidLift (D.GaugeGroupoid (coordinateHopfAlgebra (r + 1) R))
      fun a ↦ actions ((operIsomonodromyGaugeEquivalence e hD).inverse.obj a) :=
  L.pullback (operIsomonodromyGaugeEquivalence e hD).inverse

/-- **The descent recovers the lift**: the pullback of `operDescent L hD` along the comparison
functor is equivalent to `L`, once its prescribed actions are identified with those of `L` by the
transport of `L`. By `TauCeti.EquivariantGroupoidLift.nonempty_equivalence_pullback_inverse` this
property determines the descent up to equivalence. -/
theorem nonempty_equivalence_pullback_operDescent :
    Nonempty (Bicategory.Equivalence
      (((operDescent L hD).pullback (operIsomonodromyGaugeEquivalence e hD).functor).mapActions
        (fun a ↦ L.normalizedTransport.transportStrongTrans
          ((operIsomonodromyGaugeEquivalence e hD).unitInv.app a))
        fun _ ↦ inferInstance) L) :=
  ⟨(L.pullbackInverseFunctorHom (operIsomonodromyGaugeEquivalence e hD)).equivalence⟩

/-! ### The category at a connection -/

section Fiber

variable {A A' : {A : Derivation R (coordinateHopfAlgebra (r + 1) R)
    (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra (r + 1) R) K) // Derivation.IsOper e A}}
  {d d' : Derivation R (coordinateHopfAlgebra (r + 1) R)
    (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra (r + 1) R) K)}
  {g g' : WithConv (coordinateHopfAlgebra (r + 1) R →ₐ[R] K)}

/-- **The category at a connection, through an oper structure**: a gauge transformation `g` from an
oper `A` to the connection `d` identifies the category of the descent at `d` with the category of
the lift at `A`, by an equivariant equivalence. For every `d` such `A` and `g` exist, by
`TauCeti.ProjectiveGeneralLinear.exists_isOper_pointGauge_pointOfMatrix`. -/
noncomputable def operDescentFiberEquivalence (hg : D.pointGauge g A.val = d) :
    Bicategory.Equivalence
      (actions ((operIsomonodromyGaugeEquivalence e hD).inverse.obj (GaugeGroupoid.objEquiv D d)))
      (actions (IsomonodromyGroupoid.objEquiv D Subtype.val A)) :=
  L.pullbackInverseFiberEquivalence (operIsomonodromyGaugeEquivalence e hD)
    (operGaugeIso e hD hg)

@[simp]
theorem operDescentFiberEquivalence_hom (hg : D.pointGauge g A.val = d) :
    (operDescentFiberEquivalence L hD hg).hom =
      L.normalizedTransport.transportStrongTrans
        ((operIsomonodromyGaugeEquivalence e hD).inverse.map (operGaugeIso e hD hg).inv ≫
          (operIsomonodromyGaugeEquivalence e hD).unitInv.app _) :=
  L.pullbackInverseFiberEquivalence_hom _ _

@[simp]
theorem operDescentFiberEquivalence_inv (hg : D.pointGauge g A.val = d) :
    (operDescentFiberEquivalence L hD hg).inv =
      L.normalizedTransport.transportStrongTrans
        ((operIsomonodromyGaugeEquivalence e hD).unit.app _ ≫
          (operIsomonodromyGaugeEquivalence e hD).inverse.map (operGaugeIso e hD hg).hom) :=
  L.pullbackInverseFiberEquivalence_inv _ _

/-- The identifications of the categories at connections with categories at opers commute with
transport. Let `g` carry the oper `A` to `d` and `g'` carry the oper `A'` to `d'`, let `k` carry `d`
to `d'` and `h` carry `A` to `A'`, and suppose that `k * g = g' * h`. Then the transport of the
descent along `k`, which is that of the lift along the image of `k` under the quasi-inverse,
corresponds to the transport of the lift along `h`, by an invertible modification. -/
noncomputable def operDescentFiberEquivalenceTransportIso (hg : D.pointGauge g A.val = d)
    (hg' : D.pointGauge g' A'.val = d')
    (h : IsomonodromyGroupoid.objEquiv D Subtype.val A ⟶
      IsomonodromyGroupoid.objEquiv D Subtype.val A')
    (k : GaugeGroupoid.objEquiv D d ⟶ GaugeGroupoid.objEquiv D d')
    (w : GaugeGroupoid.gauge k * g = g' * IsomonodromyGroupoid.gauge h) :
    L.normalizedTransport.transportStrongTrans
          ((operIsomonodromyGaugeEquivalence e hD).inverse.map k) ≫
        (operDescentFiberEquivalence L hD hg').hom ≅
      (operDescentFiberEquivalence L hD hg).hom ≫
        L.normalizedTransport.transportStrongTrans h :=
  L.pullbackInverseFiberEquivalenceTransportIso (operIsomonodromyGaugeEquivalence e hD)
    (operGaugeIso e hD hg) (operGaugeIso e hD hg') h k
      (GaugeGroupoid.hom_ext (by
        rw [GaugeGroupoid.gauge_comp, GaugeGroupoid.gauge_comp, gauge_operGaugeIso_hom,
          gauge_operGaugeIso_hom, gauge_operIsomonodromyGaugeEquivalence_functor_map, w]))

end Fiber

/-! ### Independence of the quasi-inverse -/

section Independence

variable {F : D.GaugeGroupoid (coordinateHopfAlgebra (r + 1) R) ⥤ D.OperIsomonodromyGroupoid e}
  (β : F ⋙ IsomonodromyGroupoid.toGaugeGroupoid D Subtype.val ≅ 𝟭 _)

/-- **The comparison of the descent with another quasi-inverse**: if `F` is a functor from the gauge
groupoid to the isomonodromy groupoid of opers with an isomorphism `β` from its composite with the
comparison functor to the identity, the pullback of the lift along `F`, with its prescribed actions
moved along the isomorphism between `F` and the chosen quasi-inverse, has a morphism of lifts to the
descent. -/
noncomputable abbrev toOperDescentHom :
    (L.pullbackMapActions (isoOperIsomonodromyGaugeEquivalenceInverse e hD β)).Hom
      (operDescent L hD) :=
  L.pullbackMapActionsHom _

/-- **The descent does not depend on the quasi-inverse**, up to equivalence of lifts. -/
theorem nonempty_equivalence_operDescent :
    Nonempty (Bicategory.Equivalence
      (L.pullbackMapActions (isoOperIsomonodromyGaugeEquivalenceInverse e hD β))
      (operDescent L hD)) :=
  ⟨(toOperDescentHom L hD β).equivalence⟩

end Independence

end TauCeti.ProjectiveGeneralLinear
