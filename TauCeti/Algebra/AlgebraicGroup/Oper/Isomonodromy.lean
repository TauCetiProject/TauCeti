/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Isomonodromy
public import TauCeti.Algebra.AlgebraicGroup.Oper.Basic
import TauCeti.Algebra.AlgebraicGroup.Oper.Normalization

/-!
# The isomonodromy groupoid of opers

Let `G = Spec H` be an affine group scheme with a homomorphism `T → G` from the split torus of a
root datum `P` with a base `b`, and let `D + A` be a connection on the trivial `G`-torsor over a
differential algebra `B`. The oper condition on `A` relative to these data is `Derivation.IsOper`.

The **isomonodromy groupoid of opers** (`Derivation.OperIsomonodromyGroupoid`) has the opers on the
trivial torsor as objects, and its arrows `A ⟶ A'` are *all* points `g ∈ G(B)` with
`gauge g A = A'`. They are the isomorphisms of the underlying connections and need not preserve the
reduction to `P_G(2ρ^∨)`, in contrast with the oper isomorphisms, which are given by the points of
`BialgHom.operGaugeGroup`. This is the groupoid of pairs of opers with an isomorphism of their
connections, `Isom_Op` in the notation of Frenkel and Gaitsgory, before opers are identified along
oper isomorphisms.

By the results of `Derivation.IsomonodromyGroupoid`, its comparison functor to the gauge groupoid is
fully faithful, and it is an equivalence exactly when every connection on the trivial torsor is
gauge equivalent to an oper. This last condition is not proved here. An analogue for the
`PGL₂`-specific predicate `TauCeti.ProjectiveGeneralLinear.IsOper`, over a field in which `2` is
invertible, with a nonzero derivation, is
`TauCeti.ProjectiveGeneralLinear.exists_pointGauge_operTangent_eq`; that predicate is not compared
with `Derivation.IsOper` here.

When the roots span the character lattice of `T`, every oper can be normalized by a point of the
torus. So the opers of the form `f + v`, with `f = ∑ᵢ fᵢ` and `v ∈ 𝔟 ⊗ B`, already give an
equivalent groupoid (`Derivation.normalizedOperEquivalence`).

## Main definitions

* `Derivation.OperIsomonodromyGroupoid D e`: the isomonodromy groupoid of opers.
* `Derivation.NormalizedOperIsomonodromyGroupoid D e`: its version for normalized opers.
* `Derivation.normalizedOperEquivalence`: their equivalence for an adjoint root datum.
* `TauCeti.HopfAlgebra.operFunctor e`: the opers on the punctured formal disc over `R`, as a functor
  of the commutative algebra `R`.
* `TauCeti.HopfAlgebra.operIsomonodromyGroupoidFunctor e`: their isomonodromy groupoids, as a
  functor of `R`.
* `TauCeti.HopfAlgebra.operIsomonodromyGroupoidToGauge e`: the comparison of these functors with the
  gauge groupoid functor.

## References

* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, [arXiv:math/0508382](https://arxiv.org/abs/math/0508382), §4.1.
* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Studies in Advanced
  Mathematics 103 (2007), §4.2.2, equation (4.2-2), for the normalization.
-/

public section

open TauCeti RootPairing WithConv CategoryTheory
open scoped LaurentSeries

universe u v w x y

variable {R H : Type u} {ι : Type v} {M : Type w} {N : Type x} [CommRing R]
  [CommRing H] [HopfAlgebra R H] [AddCommGroup M] [AddCommGroup N]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]
  {π : H →ₐc[R] MonoidAlgebra R (Multiplicative M)}
  [Finite ι] {P : RootDatum ι M N} {b : P.Base}

namespace Derivation

variable {B : Type*} [CommRing B] [Algebra R B] (D : Derivation R B B)
  (e : ∀ i : b.support,
    R ≃ₗ[R] Derivation.adjointWeightSpace π (Multiplicative.ofAdd (-(P.root i))))

/-- **The isomonodromy groupoid of opers** on the trivial torsor: its objects are the opers, and an
arrow `A ⟶ A'` is any point `g ∈ G(B)` with `gauge g A = A'`. It need not preserve the reduction to
`P_G(2ρ^∨)`. -/
abbrev OperIsomonodromyGroupoid : Type _ :=
  D.IsomonodromyGroupoid
    (Subtype.val : {A : Derivation R H (Bialgebra.CounitAlgebra R H B) // IsOper e A} → _)

/-- The isomonodromy groupoid of normalized opers: its objects are the connections of the form
`∑ᵢ fᵢ + v` with `v ∈ 𝔟 ⊗ B`, that is, those with symbol `1`, and its arrows are all gauge
transformations between them. -/
abbrev NormalizedOperIsomonodromyGroupoid : Type _ :=
  D.IsomonodromyGroupoid
    (Subtype.val : {A : Derivation R H (Bialgebra.CounitAlgebra R H B) // HasOperSymbol e A 1} → _)

/-- **Normalized opers suffice** for an adjoint root datum: if the roots span the character lattice
of the torus, the inclusion of the normalized opers into all opers is an equivalence of
isomonodromy groupoids. -/
noncomputable def normalizedOperEquivalence (hspan : P.rootSpan ℤ = ⊤) :
    D.NormalizedOperIsomonodromyGroupoid e ≌ D.OperIsomonodromyGroupoid e :=
  let F : D.NormalizedOperIsomonodromyGroupoid e ⥤ D.OperIsomonodromyGroupoid e :=
    IsomonodromyGroupoid.reindex D (fun A ↦ ⟨A.val, A.property.isOper_iff.mpr fun _ ↦ isUnit_one⟩)
      fun _ ↦ rfl
  haveI : F.EssSurj := (IsomonodromyGroupoid.essSurj_reindex_iff _ _).mpr fun A ↦ by
    obtain ⟨t, ht, -⟩ := A.property.existsUnique_hasOperSymbol_one D hspan
    exact ⟨⟨_, ht⟩, (BialgHom.mapDomain π t)⁻¹, D.pointGauge_inv_pointGauge _ _⟩
  haveI : F.IsEquivalence := {}
  F.asEquivalence

/-- The equivalence sends a normalized oper to itself. -/
@[simp]
theorem normalizedOperEquivalence_functor_obj_objEquiv (hspan : P.rootSpan ℤ = ⊤)
    (A : {A : Derivation R H (Bialgebra.CounitAlgebra R H B) // HasOperSymbol e A 1}) :
    (D.normalizedOperEquivalence e hspan).functor.obj
        (IsomonodromyGroupoid.objEquiv D Subtype.val A) =
      IsomonodromyGroupoid.objEquiv D Subtype.val
        ⟨A.val, A.property.isOper_iff.mpr fun _ ↦ isUnit_one⟩ :=
  IsomonodromyGroupoid.reindex_obj_objEquiv _ _ A

/-- The equivalence does not change the gauge transformations. -/
@[simp]
theorem gauge_normalizedOperEquivalence_functor_map (hspan : P.rootSpan ℤ = ⊤)
    {A A' : D.NormalizedOperIsomonodromyGroupoid e} (g : A ⟶ A') :
    IsomonodromyGroupoid.gauge ((D.normalizedOperEquivalence e hspan).functor.map g) =
      IsomonodromyGroupoid.gauge g :=
  IsomonodromyGroupoid.gauge_reindex_map _ _ g

end Derivation

namespace TauCeti.HopfAlgebra

-- The coefficientwise `R`-algebra structure on Laurent series, as in `CommAlgCat.laurentSeries`.
attribute [local instance 1100] HahnSeries.instAlgebra

variable (e : ∀ i : b.support,
  R ≃ₗ[R] Derivation.adjointWeightSpace π (Multiplicative.ofAdd (-(P.root i))))

/-- The opers on the trivial torsor over the punctured formal disc `Spec S⸨t⸩`, as a functor of the
commutative algebra `S`. -/
@[expose] noncomputable def operFunctor : CommAlgCat.{y} R ⥤ Type (max u y) where
  obj S := {A : Derivation R H (Bialgebra.CounitAlgebra R H S⸨X⸩) // Derivation.IsOper e A}
  map f := ↾fun A ↦ ⟨Derivation.mapValue (HahnSeries.mapAlgHom f.hom) A.val, A.property.mapValue _⟩
  map_id S := ConcreteCategory.hom_ext _ _ fun A ↦ Subtype.ext <| by
    simp [HahnSeries.mapAlgHom_id, Derivation.mapValue_id]
  map_comp f g := ConcreteCategory.hom_ext _ _ fun A ↦ Subtype.ext <| by
    simp [HahnSeries.mapAlgHom_comp, Derivation.mapValue_comp]

/-- Over `S` the functor takes the value the set of opers over `S⸨t⸩`. -/
theorem operFunctor_obj (S : CommAlgCat.{y} R) :
    (operFunctor e).obj S =
      {A : Derivation R H (Bialgebra.CounitAlgebra R H S⸨X⸩) // Derivation.IsOper e A} :=
  (rfl)

/-- Base change of an oper along `f : S ⟶ S'` applies `f` to the coefficients of its connection. -/
@[simp]
theorem coe_operFunctor_map_apply {S S' : CommAlgCat.{y} R} (f : S ⟶ S')
    (A : (operFunctor e).obj S) :
    ((operFunctor e).map f A).val = Derivation.mapValue (HahnSeries.mapAlgHom f.hom) A.val :=
  (rfl)

/-- **The isomonodromy groupoids of opers** on the punctured formal disc, as a functor from
commutative algebras to groupoids. An arrow over `S` is a loop in `G(S⸨t⸩)`, and the comparison with
the gauge groupoid is `TauCeti.HopfAlgebra.operIsomonodromyGroupoidToGauge`. -/
@[expose] noncomputable def operIsomonodromyGroupoidFunctor :
    CommAlgCat.{y} R ⥤ Grpd.{max u y, max u y} :=
  isomonodromyGroupoidFunctor (F := operFunctor e) (fun _ ↦ Subtype.val) fun f A ↦
    (coe_operFunctor_map_apply e f A).symm

/-- Over `S` the functor takes the value the isomonodromy groupoid of opers over `S⸨t⸩`. -/
theorem operIsomonodromyGroupoidFunctor_obj (S : CommAlgCat.{y} R) :
    (operIsomonodromyGroupoidFunctor e).obj S =
      Grpd.of ((relativeLaurentSeriesDerivation R S).OperIsomonodromyGroupoid e) :=
  (rfl)

/-- Base change along `f : S ⟶ S'` sends an oper to its image under `f`. -/
@[simp]
theorem operIsomonodromyGroupoidFunctor_map_obj_objEquiv {S S' : CommAlgCat.{y} R} (f : S ⟶ S')
    (A : {A : Derivation R H (Bialgebra.CounitAlgebra R H S⸨X⸩) // Derivation.IsOper e A}) :
    ((operIsomonodromyGroupoidFunctor e).map f).obj
        (Derivation.IsomonodromyGroupoid.objEquiv (relativeLaurentSeriesDerivation R S)
          Subtype.val A) =
      Derivation.IsomonodromyGroupoid.objEquiv (relativeLaurentSeriesDerivation R S') Subtype.val
        ⟨Derivation.mapValue (HahnSeries.mapAlgHom f.hom) A.val, A.property.mapValue _⟩ :=
  isomonodromyGroupoidFunctor_map_obj_objEquiv (F := operFunctor e) _
    (fun f A ↦ (coe_operFunctor_map_apply e f A).symm) f A

/-- Base change along `f : S ⟶ S'` acts on gauge transformations as the loop group functor. -/
@[simp]
theorem gauge_operIsomonodromyGroupoidFunctor_map {S S' : CommAlgCat.{y} R} (f : S ⟶ S')
    {a b : (operIsomonodromyGroupoidFunctor e).obj S} (g : a ⟶ b) :
    Derivation.IsomonodromyGroupoid.gauge (((operIsomonodromyGroupoidFunctor e).map f).map g) =
      (loopGroup R H).map f (Derivation.IsomonodromyGroupoid.gauge g) :=
  gauge_isomonodromyGroupoidFunctor_map (F := operFunctor e) _
    (fun f A ↦ (coe_operFunctor_map_apply e f A).symm) f g

/-- **The comparison of the isomonodromy groupoids of opers with the gauge groupoids** on the
punctured formal disc, natural in the coefficient algebra: it sends an oper to its connection. -/
noncomputable def operIsomonodromyGroupoidToGauge :
    operIsomonodromyGroupoidFunctor.{u, v, w, x, y} e ⟶ gaugeGroupoidFunctor R H :=
  isomonodromyGroupoidToGauge (F := operFunctor e) _ fun f A ↦
    (coe_operFunctor_map_apply e f A).symm

/-- Over `S` the comparison is the fully faithful functor
`Derivation.IsomonodromyGroupoid.toGaugeGroupoid`. -/
theorem operIsomonodromyGroupoidToGauge_app (S : CommAlgCat.{y} R) :
    (operIsomonodromyGroupoidToGauge e).app S =
      Derivation.IsomonodromyGroupoid.toGaugeGroupoid (relativeLaurentSeriesDerivation R S)
        (Subtype.val :
          {A : Derivation R H (Bialgebra.CounitAlgebra R H S⸨X⸩) // Derivation.IsOper e A} → _) :=
  isomonodromyGroupoidToGauge_app (F := operFunctor e) _
    (fun f A ↦ (coe_operFunctor_map_apply e f A).symm) S

/-- The comparison sends an oper to its connection. -/
@[simp]
theorem operIsomonodromyGroupoidToGauge_app_obj_objEquiv (S : CommAlgCat.{y} R)
    (A : {A : Derivation R H (Bialgebra.CounitAlgebra R H S⸨X⸩) // Derivation.IsOper e A}) :
    ((operIsomonodromyGroupoidToGauge e).app S).obj
        (Derivation.IsomonodromyGroupoid.objEquiv (relativeLaurentSeriesDerivation R S)
          Subtype.val A) =
      Derivation.GaugeGroupoid.objEquiv (relativeLaurentSeriesDerivation R S) A.val :=
  isomonodromyGroupoidToGauge_app_obj_objEquiv (F := operFunctor e) _
    (fun f A ↦ (coe_operFunctor_map_apply e f A).symm) S A

/-- The comparison does not change the gauge transformations. -/
@[simp]
theorem gauge_operIsomonodromyGroupoidToGauge_app_map (S : CommAlgCat.{y} R)
    {a b : (operIsomonodromyGroupoidFunctor e).obj S} (g : a ⟶ b) :
    Derivation.GaugeGroupoid.gauge (((operIsomonodromyGroupoidToGauge e).app S).map g) =
      Derivation.IsomonodromyGroupoid.gauge g :=
  gauge_isomonodromyGroupoidToGauge_app_map (F := operFunctor e) _
    (fun f A ↦ (coe_operFunctor_map_apply e f A).symm) S g

end TauCeti.HopfAlgebra
