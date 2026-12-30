/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.RegularConnection
public import TauCeti.Algebra.AlgebraicGroup.Oper.Groupoid
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Discrete

/-!
# The isomonodromy groupoid of regular opers

Let `G = Spec H` be an affine group scheme with a homomorphism `T → G` from the split torus of a
root datum with a base, as in `TauCeti.Algebra.AlgebraicGroup.Oper.Basic`, and let `S` be a
commutative algebra over the base ring. This file compares opers on the formal disc `Spec S⟦t⟧` with
opers on the punctured disc `Spec S⸨t⸩`. An oper on the punctured disc is **regular** when it is
isomorphic, as an oper, to the restriction of an oper on the disc.

When `S` has no additive torsion, every isomorphism over the punctured disc between the connections
of two opers on the disc extends to the disc. So restriction is a fully faithful functor between the
isomonodromy groupoids `Derivation.OperIsomonodromyGroupoid`, whose arrows are all isomorphisms of
the underlying connections.

The regular isomonodromy groupoid of Frenkel and Gaitsgory takes opers up to isomorphism of opers.
It is the 2-fibre product `Op(D) ×_{Loc(D^×)} Op(D)`, where `Op(D)` is the groupoid of opers on the
disc and `Loc(D^×)` the gauge groupoid of the punctured disc: an object is a pair of opers on the
disc with an isomorphism of their connections over the punctured disc. Over a `ℚ`-algebra `S` such
an isomorphism is given by its value in `G(S)` at `t = 0`, so by
`TauCeti.HopfAlgebra.puncturedPullbackEquivalence` this is equivalent to the 2-fibre product
`Op(D) ×_{BG} Op(D)` for the fibre functor at `t = 0`. In general an oper on a torsor over the disc
gives a `G`-torsor over `S`, the fibre at `t = 0`; here all torsors are trivial, and in place of the
stack `BG` there is the one-object groupoid of `G(S)`.

Let the base ring be a field of characteristic zero, `G` of finite type and the root datum adjoint,
and suppose that `(2ρ^∨, e₀, ∑ᵢ fᵢ)` is an `sl₂`-triple in `Lie(G)` for some `e₀`, where `2ρ^∨`
stands for its differential. Then opers on the disc have no nontrivial automorphisms and are
classified by their Drinfeld–Sokolov coordinates. So the regular isomonodromy groupoid is equivalent
to the set of triples `(q, q', g)`, with `q` and `q'` tuples of coordinates in `S⟦t⟧`
and `g ∈ G(S)`.

## Main definitions

* `TauCeti.HopfAlgebra.regularToPuncturedOperIsomonodromyGroupoid e S`,
  `TauCeti.HopfAlgebra.regularToPuncturedOperGroupoid e S`: restriction of opers to the punctured
  disc.
* `TauCeti.HopfAlgebra.regularOperConnection e S`: the functor `Op(D) → Loc(D^×)`.
* `IsSl2Triple.regularOperIsomonodromyEquivalence`: the description of `Op(D) ×_{Loc(D^×)} Op(D)`
  by triples, under the hypotheses above.

## Main results

* `TauCeti.HopfAlgebra.full_regularToPuncturedOperIsomonodromyGroupoid`: the isomonodromy groupoid
  of opers on the disc is a full subgroupoid of that on the punctured disc, when `S` has no additive
  torsion.
* `TauCeti.HopfAlgebra.regularToPuncturedOperGroupoid_comp_toGaugeGroupoid`: the functor
  `Op(D) → Loc(D^×)` is also restriction of opers followed by their connection.
* `IsSl2Triple.regularOperIsomonodromyEquivalence_inverse_obj`,
  `IsSl2Triple.regularOperIsomonodromyEquivalence_inverse_obj_as_fst`,
  `IsSl2Triple.regularOperIsomonodromyEquivalence_inverse_obj_as_snd_fst`: the triple of a pair of
  opers with an isomorphism over the punctured disc consists of the coordinates of both opers and of
  the value at `t = 0` of the isomorphism between their normal forms.

## References

* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, [arXiv:math/0508382](https://arxiv.org/abs/math/0508382), §4.4, Lemma 4.4.2 and the
  discussion of the regular isomonodromy groupoid there.
-/

public section

open TauCeti RootPairing WithConv CategoryTheory Limits PowerSeries
open scoped LaurentSeries CategoricalPullback

universe u v w x y

-- The coefficientwise algebra structure on Laurent series, as in `CommAlgCat.laurentSeries`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.HopfAlgebra

variable {R H : Type u} {ι : Type v} {M : Type w} {N : Type x} [CommRing R]
  [CommRing H] [_root_.HopfAlgebra R H] [AddCommGroup M] [AddCommGroup N]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]
  {π : H →ₐc[R] MonoidAlgebra R (Multiplicative M)}
  [Finite ι] {P : RootDatum ι M N} {b : P.Base}
  (e : ∀ i : b.support,
    R ≃ₗ[R] Derivation.adjointWeightSpace π (Multiplicative.ofAdd (-(P.root i))))
  (S : Type y) [CommRing S] [Algebra R S]

/-- **Restriction of opers from the disc to the punctured disc**, as a functor between isomonodromy
groupoids: it restricts opers and isomorphisms of their connections along `S⟦t⟧ → S⸨t⸩`. -/
noncomputable def regularToPuncturedOperIsomonodromyGroupoid :
    (d⁄dX.restrictScalars R : Derivation R S⟦X⟧ S⟦X⟧).OperIsomonodromyGroupoid e ⥤
      (relativeLaurentSeriesDerivation R S).OperIsomonodromyGroupoid e :=
  Derivation.IsomonodromyGroupoid.map (HahnSeries.ofPowerSeriesAlg ℤ R)
    (relativeLaurentSeriesDerivation_ofPowerSeriesAlg R S)
    (fun A ↦ ⟨Derivation.mapValue (HahnSeries.ofPowerSeriesAlg ℤ R) A.val, A.property.mapValue _⟩)
    fun _ ↦ rfl

/-- **Restriction of opers from the disc to the punctured disc**, as a functor between groupoids of
opers. -/
noncomputable def regularToPuncturedOperGroupoid :
    (d⁄dX.restrictScalars R : Derivation R S⟦X⟧ S⟦X⟧).OperGroupoid e ⥤
      (relativeLaurentSeriesDerivation R S).OperGroupoid e :=
  Derivation.OperGroupoid.map (HahnSeries.ofPowerSeriesAlg ℤ R)
    (relativeLaurentSeriesDerivation_ofPowerSeriesAlg R S)

variable {S}

/-- The restriction functor of isomonodromy groupoids is base change along `S⟦t⟧ → S⸨t⸩`. -/
theorem regularToPuncturedOperIsomonodromyGroupoid_eq_map :
    regularToPuncturedOperIsomonodromyGroupoid e S =
      Derivation.IsomonodromyGroupoid.map (HahnSeries.ofPowerSeriesAlg ℤ R)
        (relativeLaurentSeriesDerivation_ofPowerSeriesAlg R S)
        (fun A : {A // Derivation.IsOper e A} ↦
          (⟨Derivation.mapValue (HahnSeries.ofPowerSeriesAlg ℤ R) A.val, A.property.mapValue _⟩ :
            {A // Derivation.IsOper e A}))
        fun A ↦ (rfl : Derivation.mapValue _ A.val = Derivation.mapValue _ A.val) :=
  (rfl)

/-- The restriction functor of groupoids of opers is base change along `S⟦t⟧ → S⸨t⸩`. -/
theorem regularToPuncturedOperGroupoid_eq_map :
    regularToPuncturedOperGroupoid e S =
      Derivation.OperGroupoid.map (HahnSeries.ofPowerSeriesAlg ℤ R)
        (relativeLaurentSeriesDerivation_ofPowerSeriesAlg R S) :=
  (rfl)

/-- The functor restricts the connection of an oper on the disc. -/
@[simp]
theorem regularToPuncturedOperIsomonodromyGroupoid_obj_objEquiv
    (A : {A : Derivation R H (Bialgebra.CounitAlgebra R H S⟦X⟧) // Derivation.IsOper e A}) :
    (regularToPuncturedOperIsomonodromyGroupoid e S).obj
        (Derivation.IsomonodromyGroupoid.objEquiv _ Subtype.val A) =
      Derivation.IsomonodromyGroupoid.objEquiv _ Subtype.val
        ⟨Derivation.mapValue (HahnSeries.ofPowerSeriesAlg ℤ R) A.val, A.property.mapValue _⟩ :=
  Derivation.IsomonodromyGroupoid.map_obj_objEquiv _ _ _ _ A

/-- The oper underlying the restriction of `a` is the restriction of the oper underlying `a`. -/
@[simp]
theorem objEquiv_symm_regularToPuncturedOperIsomonodromyGroupoid_obj
    (a : (d⁄dX.restrictScalars R : Derivation R S⟦X⟧ S⟦X⟧).OperIsomonodromyGroupoid e) :
    (Derivation.IsomonodromyGroupoid.objEquiv _ Subtype.val).symm
        ((regularToPuncturedOperIsomonodromyGroupoid e S).obj a) =
      ⟨Derivation.mapValue (HahnSeries.ofPowerSeriesAlg ℤ R)
          ((Derivation.IsomonodromyGroupoid.objEquiv _ Subtype.val).symm a).val,
        ((Derivation.IsomonodromyGroupoid.objEquiv _ Subtype.val).symm a).property.mapValue _⟩ :=
  Derivation.IsomonodromyGroupoid.objEquiv_symm_map_obj _ _ _ _ a

/-- The functor sends a gauge transformation over the disc to the loop it defines. -/
@[simp]
theorem gauge_regularToPuncturedOperIsomonodromyGroupoid_map
    {a b' : (d⁄dX.restrictScalars R : Derivation R S⟦X⟧ S⟦X⟧).OperIsomonodromyGroupoid e}
    (f : a ⟶ b') :
    Derivation.IsomonodromyGroupoid.gauge
        ((regularToPuncturedOperIsomonodromyGroupoid e S).map f) =
      AlgHom.mapValue (HahnSeries.ofPowerSeriesAlg ℤ R)
        (Derivation.IsomonodromyGroupoid.gauge f) :=
  Derivation.IsomonodromyGroupoid.gauge_map _ _ _ _ f

/-- The functor restricts the connection of an oper on the disc. -/
@[simp]
theorem regularToPuncturedOperGroupoid_obj_objEquiv
    (A : {A : Derivation R H (Bialgebra.CounitAlgebra R H S⟦X⟧) // Derivation.IsOper e A}) :
    (regularToPuncturedOperGroupoid e S).obj (Derivation.OperGroupoid.objEquiv _ e A) =
      Derivation.OperGroupoid.objEquiv _ e
        ⟨Derivation.mapValue (HahnSeries.ofPowerSeriesAlg ℤ R) A.val, A.property.mapValue _⟩ :=
  Derivation.OperGroupoid.map_obj_objEquiv _ _ A

/-- The oper underlying the restriction of `a` is the restriction of the oper underlying `a`. -/
@[simp]
theorem objEquiv_symm_regularToPuncturedOperGroupoid_obj
    (a : (d⁄dX.restrictScalars R : Derivation R S⟦X⟧ S⟦X⟧).OperGroupoid e) :
    (Derivation.OperGroupoid.objEquiv _ e).symm ((regularToPuncturedOperGroupoid e S).obj a) =
      ⟨Derivation.mapValue (HahnSeries.ofPowerSeriesAlg ℤ R)
          ((Derivation.OperGroupoid.objEquiv _ e).symm a).val,
        ((Derivation.OperGroupoid.objEquiv _ e).symm a).property.mapValue _⟩ :=
  Derivation.OperGroupoid.objEquiv_symm_map_obj _ _ a

/-- The functor sends an isomorphism of opers over the disc to the loop it defines. -/
@[simp]
theorem gauge_regularToPuncturedOperGroupoid_map
    {a b' : (d⁄dX.restrictScalars R : Derivation R S⟦X⟧ S⟦X⟧).OperGroupoid e} (f : a ⟶ b') :
    Derivation.OperGroupoid.gauge ((regularToPuncturedOperGroupoid e S).map f) =
      AlgHom.mapValue (HahnSeries.ofPowerSeriesAlg ℤ R) (Derivation.OperGroupoid.gauge f) :=
  Derivation.OperGroupoid.gauge_map _ _ f

/-- Restriction of opers lies over restriction of connections, for the isomonodromy groupoids. -/
theorem regularToPuncturedOperIsomonodromyGroupoid_comp_toGaugeGroupoid :
    regularToPuncturedOperIsomonodromyGroupoid e S ⋙
        Derivation.IsomonodromyGroupoid.toGaugeGroupoid _ _ =
      Derivation.IsomonodromyGroupoid.toGaugeGroupoid _ _ ⋙
        regularToPuncturedGaugeGroupoid R H S := by
  rw [regularToPuncturedGaugeGroupoid_eq_map, regularToPuncturedOperIsomonodromyGroupoid_eq_map]
  exact Derivation.IsomonodromyGroupoid.map_comp_toGaugeGroupoid _ _ _ _

/-- Restriction of opers lies over restriction of connections, for the groupoids of opers. -/
theorem regularToPuncturedOperGroupoid_comp_toGaugeGroupoid :
    regularToPuncturedOperGroupoid e S ⋙ Derivation.OperGroupoid.toGaugeGroupoid _ e =
      Derivation.OperGroupoid.toGaugeGroupoid _ e ⋙ regularToPuncturedGaugeGroupoid R H S := by
  rw [regularToPuncturedGaugeGroupoid_eq_map, regularToPuncturedOperGroupoid_eq_map]
  exact Derivation.OperGroupoid.map_comp_toGaugeGroupoid _ _

/-- Restriction of opers is compatible with the inclusion of the groupoid of opers into the
isomonodromy groupoid. -/
theorem regularToPuncturedOperGroupoid_comp_inclusion :
    regularToPuncturedOperGroupoid e S ⋙ wideSubcategoryInclusion (Derivation.operGauge _ e) =
      wideSubcategoryInclusion (Derivation.operGauge _ e) ⋙
        regularToPuncturedOperIsomonodromyGroupoid e S := by
  rw [regularToPuncturedOperGroupoid_eq_map, regularToPuncturedOperIsomonodromyGroupoid_eq_map]
  exact Derivation.OperGroupoid.map_comp_inclusion _ _

section BaseChange

variable {S' : Type*} [CommRing S'] [Algebra R S'] (φ : S →ₐ[R] S')

/-- Restriction to the punctured disc commutes with base change along an `R`-algebra map
`φ : S → S'`, for the isomonodromy groupoids of opers. -/
theorem regularToPuncturedOperIsomonodromyGroupoid_comp_map :
    regularToPuncturedOperIsomonodromyGroupoid e S ⋙
        Derivation.IsomonodromyGroupoid.map (HahnSeries.mapAlgHom φ)
          (relativeLaurentSeriesDerivation_mapAlgHom φ)
          (fun A : {A // Derivation.IsOper e A} ↦
            (⟨Derivation.mapValue (HahnSeries.mapAlgHom φ) A.val, A.property.mapValue _⟩ :
              {A // Derivation.IsOper e A}))
          (fun _ ↦ rfl) =
      Derivation.IsomonodromyGroupoid.map (PowerSeries.mapAlgHom φ)
          (derivative_restrictScalars_mapAlgHom φ)
          (fun A : {A // Derivation.IsOper e A} ↦
            (⟨Derivation.mapValue (PowerSeries.mapAlgHom φ) A.val, A.property.mapValue _⟩ :
              {A // Derivation.IsOper e A}))
          (fun _ ↦ rfl) ⋙
        regularToPuncturedOperIsomonodromyGroupoid e S' := by
  rw [regularToPuncturedOperIsomonodromyGroupoid_eq_map,
    regularToPuncturedOperIsomonodromyGroupoid_eq_map]
  refine (Derivation.IsomonodromyGroupoid.map_comp _ _ _ _ _ _ _ _).trans <|
    .trans ?_ (Derivation.IsomonodromyGroupoid.map_comp _ _ _ _ _ _ _ _).symm
  refine Derivation.IsomonodromyGroupoid.map_congr _ _ _ _
    (HahnSeries.mapAlgHom_comp_ofPowerSeriesAlg φ) <| funext fun A ↦ Subtype.ext ?_
  simp only [Function.comp_apply, ← LinearMap.comp_apply, ← Derivation.mapValue_comp,
    HahnSeries.mapAlgHom_comp_ofPowerSeriesAlg]

/-- Restriction to the punctured disc commutes with base change along an `R`-algebra map
`φ : S → S'`, for the groupoids of opers. -/
theorem regularToPuncturedOperGroupoid_comp_map :
    regularToPuncturedOperGroupoid e S ⋙
        Derivation.OperGroupoid.map (HahnSeries.mapAlgHom φ)
          (relativeLaurentSeriesDerivation_mapAlgHom φ) =
      Derivation.OperGroupoid.map (PowerSeries.mapAlgHom φ)
          (derivative_restrictScalars_mapAlgHom φ) ⋙
        regularToPuncturedOperGroupoid e S' := by
  rw [regularToPuncturedOperGroupoid_eq_map, regularToPuncturedOperGroupoid_eq_map]
  refine (Derivation.OperGroupoid.map_comp _ _ _ _).trans <|
    .trans ?_ (Derivation.OperGroupoid.map_comp _ _ _ _).symm
  simp only [HahnSeries.mapAlgHom_comp_ofPowerSeriesAlg]

end BaseChange

/-- Isomorphisms of connections of opers on the disc are determined by their restriction to the
punctured disc. -/
instance faithful_regularToPuncturedOperIsomonodromyGroupoid :
    (regularToPuncturedOperIsomonodromyGroupoid e S).Faithful :=
  Derivation.IsomonodromyGroupoid.faithful_map _ _ _ _ HahnSeries.ofPowerSeries_injective

/-- **The isomonodromy groupoid of opers on the disc is a full subgroupoid of that on the punctured
disc**, when `S` has no additive torsion: every isomorphism over the punctured disc between the
connections of two opers on the disc extends to the disc. -/
instance full_regularToPuncturedOperIsomonodromyGroupoid [HasUniqueDiv S] :
    (regularToPuncturedOperIsomonodromyGroupoid e S).Full := by
  have := full_regularToPuncturedGaugeGroupoid (k := R) (H := H) (R := S)
  rw [regularToPuncturedGaugeGroupoid_eq_map] at this
  rw [regularToPuncturedOperIsomonodromyGroupoid_eq_map]
  exact Derivation.IsomonodromyGroupoid.full_map _ _ _ _

/-- Isomorphisms of opers on the disc are determined by their restriction to the punctured disc. -/
instance faithful_regularToPuncturedOperGroupoid :
    (regularToPuncturedOperGroupoid e S).Faithful :=
  Derivation.OperGroupoid.faithful_map _ _ HahnSeries.ofPowerSeries_injective

variable (S) in
/-- **The connection of an oper on the disc, restricted to the punctured disc**, as a functor from
the groupoid of opers on the disc to the gauge groupoid of the punctured disc. It is also the
connection of the restricted oper, see
`TauCeti.HopfAlgebra.regularToPuncturedOperGroupoid_comp_toGaugeGroupoid`. -/
noncomputable abbrev regularOperConnection :
    (d⁄dX.restrictScalars R : Derivation R S⟦X⟧ S⟦X⟧).OperGroupoid e ⥤
      (relativeLaurentSeriesDerivation R S).GaugeGroupoid H :=
  Derivation.OperGroupoid.toGaugeGroupoid _ e ⋙ regularToPuncturedGaugeGroupoid R H S

end TauCeti.HopfAlgebra

namespace IsSl2Triple

open TauCeti.HopfAlgebra Derivation

variable {k H : Type u} {ι : Type v} {M : Type w} {N : Type x} [Field k] [CharZero k]
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [AddCommGroup M] [AddCommGroup N]
  {π : H →ₐc[k] MonoidAlgebra k (Multiplicative M)}
  [Finite ι] {P : RootDatum ι M N} {b : P.Base}
  {e : ∀ i : b.support,
    k ≃ₗ[k] Derivation.adjointWeightSpace π (Multiplicative.ofAdd (-(P.root i)))}
  {e₀ : Module.Dual k (Bialgebra.CotangentSpace k H)}
  (t : IsSl2Triple ((cotangentDualLieEquiv (R := k) (H := H)).symm
      (derivationComp (B := k) (π.cocharacter (P.twoWeylCocharacter b))
        ((MultiplicativeGroup.tangentLinearEquiv (R := k) (B := k)).symm 1)))
    e₀ (∑ i, (e i 1 : Module.Dual k (Bialgebra.CotangentSpace k H))))
  (hspan : P.rootSpan ℤ = ⊤) {κ : Type*} [Fintype κ]
  (p : Module.Basis κ k (LieAlgebra.ad k (Module.Dual k (Bialgebra.CotangentSpace k H)) e₀).ker)
  (S : Type y) [CommRing S] [Algebra k S]

/-- **The regular isomonodromy groupoid of opers.** Let `k` be a field of characteristic zero, `G`
of finite type over `k` and the root datum adjoint, and let `(2ρ^∨, e₀, ∑ᵢ fᵢ)` be an `sl₂`-triple
in `Lie(G)`, where `2ρ^∨` stands for its differential. For a commutative `k`-algebra `S`, the
groupoid of pairs of opers on the disc with an isomorphism of their connections over the punctured
disc is equivalent to the discrete category on the triples `(q, q', g)`, where `q` and `q'` are
tuples of coordinates in `S⟦t⟧` and `g ∈ G(S)`. The triple corresponds to the opers
`∑ᵢ fᵢ + ∑ⱼ qⱼ pⱼ` and `∑ᵢ fᵢ + ∑ⱼ q'ⱼ pⱼ` and to the isomorphism whose extension to the disc has
the value `g` at `t = 0`. -/
noncomputable def regularOperIsomonodromyEquivalence :
    Discrete ((κ → S⟦X⟧) × (κ → S⟦X⟧) × WithConv (H →ₐ[k] S)) ≌
      (regularOperConnection e S) ⊡ (regularOperConnection e S) :=
  let : Algebra ℚ S := ((algebraMap k S).comp (algebraMap ℚ k)).toAlgebra
  let F : Discrete (κ → S⟦X⟧) ⥤ (d⁄dX.restrictScalars k : Derivation k S⟦X⟧ S⟦X⟧).OperGroupoid e :=
    t.operOfCoordsFunctor _ p
  have : F.IsEquivalence := t.isEquivalence_operOfCoordsFunctor hspan _ p
  CategoricalPullback.discreteProdEquivalence F F _ _ fun _ _ ↦ puncturedIsoEquiv _ _

/-- The equivalence sends `(q, q', g)` to the opers with coordinates `q` and `q'` and to the
isomorphism over the punctured disc with value `g` at `t = 0`. The `ℚ`-algebra structure on `S`,
which is unique, is needed to state the latter. -/
@[simp]
theorem regularOperIsomonodromyEquivalence_functor [Algebra ℚ S] :
    (t.regularOperIsomonodromyEquivalence hspan p S).functor =
      CategoricalPullback.ofDiscreteProd
        (t.operOfCoordsFunctor (d⁄dX.restrictScalars k : Derivation k S⟦X⟧ S⟦X⟧) p)
        (t.operOfCoordsFunctor (d⁄dX.restrictScalars k : Derivation k S⟦X⟧ S⟦X⟧) p)
        (regularOperConnection e S) (regularOperConnection e S)
        fun _ _ ↦ puncturedIsoEquiv _ _ := by
  have := t.isEquivalence_operOfCoordsFunctor hspan
    (d⁄dX.restrictScalars k : Derivation k S⟦X⟧ S⟦X⟧) p
  obtain rfl :=
    Subsingleton.elim ((algebraMap k S).comp (algebraMap ℚ k)).toAlgebra ‹Algebra ℚ S›
  exact CategoricalPullback.discreteProdEquivalence_functor ..

/-- The first oper attached to `(q, q', g)` is the one with coordinates `q`. -/
@[simp]
theorem regularOperIsomonodromyEquivalence_functor_obj_fst
    (x : Discrete ((κ → S⟦X⟧) × (κ → S⟦X⟧) × WithConv (H →ₐ[k] S))) :
    ((t.regularOperIsomonodromyEquivalence hspan p S).functor.obj x).fst =
      (t.operOfCoordsFunctor (d⁄dX.restrictScalars k) p).obj ⟨x.as.1⟩ := by
  let : Algebra ℚ S := ((algebraMap k S).comp (algebraMap ℚ k)).toAlgebra
  rw [regularOperIsomonodromyEquivalence_functor, CategoricalPullback.ofDiscreteProd_obj_fst]

/-- The second oper attached to `(q, q', g)` is the one with coordinates `q'`. -/
@[simp]
theorem regularOperIsomonodromyEquivalence_functor_obj_snd
    (x : Discrete ((κ → S⟦X⟧) × (κ → S⟦X⟧) × WithConv (H →ₐ[k] S))) :
    ((t.regularOperIsomonodromyEquivalence hspan p S).functor.obj x).snd =
      (t.operOfCoordsFunctor (d⁄dX.restrictScalars k) p).obj ⟨x.as.2.1⟩ := by
  let : Algebra ℚ S := ((algebraMap k S).comp (algebraMap ℚ k)).toAlgebra
  rw [regularOperIsomonodromyEquivalence_functor, CategoricalPullback.ofDiscreteProd_obj_snd]

/-- The isomorphism over the punctured disc attached to `(q, q', g)` is the one whose extension to
the disc has the value `g` at `t = 0`. -/
-- `simp` uses this lemma here, not `regularOperIsomonodromyEquivalence_functor`: it cannot replace
-- the functor in the left side, because the type of the isomorphism depends on it.
@[simp]
theorem puncturedHomEquiv_regularOperIsomonodromyEquivalence_functor_obj_iso_hom [Algebra ℚ S]
    (x : Discrete ((κ → S⟦X⟧) × (κ → S⟦X⟧) × WithConv (H →ₐ[k] S))) :
    puncturedHomEquiv
        ((OperGroupoid.toGaugeGroupoid _ e).obj
          ((t.regularOperIsomonodromyEquivalence hspan p S).functor.obj x).fst)
        ((OperGroupoid.toGaugeGroupoid _ e).obj
          ((t.regularOperIsomonodromyEquivalence hspan p S).functor.obj x).snd)
        ((t.regularOperIsomonodromyEquivalence hspan p S).functor.obj x).iso.hom =
      x.as.2.2 := by
  rw [regularOperIsomonodromyEquivalence_functor, ← puncturedIsoEquiv_apply]
  exact (Equiv.eq_symm_apply _).mp (CategoricalPullback.ofDiscreteProd_obj_iso ..)

/-- **The triple attached to a pair of opers with an isomorphism over the punctured disc.** Let `i`
and `j` be isomorphisms of opers from those with coordinates `q` and `q'` to the two opers of `x`.
Then the triple of `x` is `(q, q', g)`, where `g` is the value at `t = 0` of the isomorphism
`j⁻¹ ∘ x ∘ i` between the connections with coordinates `q` and `q'`. -/
theorem regularOperIsomonodromyEquivalence_inverse_obj [Algebra ℚ S]
    {x : (regularOperConnection e S) ⊡ (regularOperConnection e S)} {q q' : κ → S⟦X⟧}
    (i : (t.operOfCoordsFunctor (d⁄dX.restrictScalars k) p).obj ⟨q⟩ ≅ x.fst)
    (j : (t.operOfCoordsFunctor (d⁄dX.restrictScalars k) p).obj ⟨q'⟩ ≅ x.snd) :
    (t.regularOperIsomonodromyEquivalence hspan p S).inverse.obj x =
      ⟨q, q', puncturedIsoEquiv _ _ ((regularOperConnection e S).mapIso i ≪≫ x.iso ≪≫
        (regularOperConnection e S).mapIso j.symm)⟩ := by
  have := t.isEquivalence_operOfCoordsFunctor hspan
    (d⁄dX.restrictScalars k : Derivation k S⟦X⟧ S⟦X⟧) p
  obtain rfl :=
    Subsingleton.elim ((algebraMap k S).comp (algebraMap ℚ k)).toAlgebra ‹Algebra ℚ S›
  exact CategoricalPullback.discreteProdEquivalence_inverse_obj _ i j

/-- The first tuple attached to a pair of opers with an isomorphism over the punctured disc consists
of the Drinfeld–Sokolov coordinates of the first oper. -/
@[simp]
theorem regularOperIsomonodromyEquivalence_inverse_obj_as_fst
    (x : (regularOperConnection e S) ⊡ (regularOperConnection e S)) :
    ((t.regularOperIsomonodromyEquivalence hspan p S).inverse.obj x).as.1 =
      t.operCoords hspan (d⁄dX.restrictScalars k) p
        ((OperGroupoid.objEquiv _ e).symm x.fst).property :=
  (t.isIsomorphic_operOfCoordsFunctor_obj_iff hspan _ p).mp
    ⟨eqToIso (t.regularOperIsomonodromyEquivalence_functor_obj_fst hspan p S _).symm ≪≫
      (CategoricalPullback.π₁ _ _).mapIso
        ((t.regularOperIsomonodromyEquivalence hspan p S).counitIso.app x)⟩

/-- The second tuple attached to a pair of opers with an isomorphism over the punctured disc
consists of the Drinfeld–Sokolov coordinates of the second oper. -/
@[simp]
theorem regularOperIsomonodromyEquivalence_inverse_obj_as_snd_fst
    (x : (regularOperConnection e S) ⊡ (regularOperConnection e S)) :
    ((t.regularOperIsomonodromyEquivalence hspan p S).inverse.obj x).as.2.1 =
      t.operCoords hspan (d⁄dX.restrictScalars k) p
        ((OperGroupoid.objEquiv _ e).symm x.snd).property :=
  (t.isIsomorphic_operOfCoordsFunctor_obj_iff hspan _ p).mp
    ⟨eqToIso (t.regularOperIsomonodromyEquivalence_functor_obj_snd hspan p S _).symm ≪≫
      (CategoricalPullback.π₂ _ _).mapIso
        ((t.regularOperIsomonodromyEquivalence hspan p S).counitIso.app x)⟩

end IsSl2Triple
