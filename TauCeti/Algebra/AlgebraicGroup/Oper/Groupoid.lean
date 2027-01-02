/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Widesubcategory
public import TauCeti.Algebra.AlgebraicGroup.Oper.Isomonodromy
public import TauCeti.Algebra.AlgebraicGroup.Oper.NormalForm
import TauCeti.CategoryTheory.EqToHom
import TauCeti.CategoryTheory.Functor.LiftFaithful

/-!
# The groupoid of opers on the trivial torsor

Let `G = Spec H` be an affine group scheme with a homomorphism `T → G` from the split torus of a
root datum `P` with a base `b`, and let `D` be a derivation of a commutative algebra `B`. The
**groupoid of opers** (`Derivation.OperGroupoid`) has the opers `D + A` on the trivial torsor as
objects, and its arrows `A ⟶ A'` are the elements `g` of `T(B) N(B)` (`BialgHom.operGaugeGroup`)
with `gauge g A = A'`. When `T N` is a Borel subgroup of `G` these are the isomorphisms of
connections that preserve the reduction to the Borel subgroup, that is, the isomorphisms of opers.
The groupoid is a wide subcategory of `Derivation.OperIsomonodromyGroupoid`, whose arrows are all
isomorphisms of the underlying connections.

Now let `G` be over a field of characteristic zero, with a finite-dimensional cotangent space at the
identity, suppose that the roots span the character lattice of `T`, and let `(2ρ^∨, e₀, ∑ᵢ fᵢ)` be
an `sl₂` triple in the Lie algebra of `G`. A basis `p` of the centralizer of `e₀`, indexed by a
finite type `κ`, gives the Drinfeld–Sokolov coordinates of
`TauCeti.Algebra.AlgebraicGroup.Oper.NormalForm`. In terms of the groupoid the normal form says that

```text
(κ → B) → OperGroupoid,   q ↦ D + ∑ᵢ fᵢ + ∑ⱼ qⱼ pⱼ,
```

is an equivalence from the discrete category on the set of coordinates
(`IsSl2Triple.operOfCoordsEquivalence`). So opers have only identity automorphisms, and their
isomorphism classes are the tuples of coordinates (`IsSl2Triple.operClassEquiv`).

## Main definitions

* `Derivation.OperGroupoid D e`: the groupoid of opers on the trivial torsor.
* `Derivation.OperGroupoid.homEquiv`: its arrows as elements of `T(B) N(B)`.
* `Derivation.OperGroupoid.toGaugeGroupoid`: the functor sending an oper to its connection.
* `Derivation.OperGroupoid.map`: base change along an algebra map intertwining the derivations.
* `IsSl2Triple.operOfCoordsEquivalence`: the equivalence with the discrete category of coordinates.
* `IsSl2Triple.operClassEquiv`: the bijection from isomorphism classes of opers to coordinates.

## Main results

* `IsSl2Triple.subsingleton_operGroupoid_hom`: there is at most one arrow between two opers.
* `IsSl2Triple.operClassEquiv_map` and `IsSl2Triple.operOfCoordsFunctor_comp_map`: the bijection on
  isomorphism classes and the equivalence are natural in the differential algebra.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Studies in Advanced
  Mathematics 103 (2007), §4.2.2 and §4.2.4.
* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, [arXiv:math/0508382](https://arxiv.org/abs/math/0508382), §1.
-/

public section

open CategoryTheory LieAlgebra RootPairing TauCeti WithConv

universe u v w x

namespace Derivation

section Groupoid

variable {R H : Type u} {ι : Type v} {M : Type w} {N : Type x} [CommRing R]
  [CommRing H] [HopfAlgebra R H] [AddCommGroup M] [AddCommGroup N]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]
  {π : H →ₐc[R] MonoidAlgebra R (Multiplicative M)}
  [Finite ι] {P : RootDatum ι M N} {b : P.Base}
  {B : Type*} [CommRing B] [Algebra R B] (D : Derivation R B B)
  (e : ∀ i : b.support,
    R ≃ₗ[R] Derivation.adjointWeightSpace π (Multiplicative.ofAdd (-(P.root i))))

/-- The property of an isomorphism of the connections underlying two opers that it is an
isomorphism of opers: its gauge transformation belongs to `T(B) N(B)`. -/
abbrev operGauge : MorphismProperty (D.OperIsomonodromyGroupoid e) :=
  IsomonodromyGroupoid.gaugeMem (π.operGaugeGroup b B)

/-- **The groupoid of opers** on the trivial torsor over `B`: its objects are the opers, and an
arrow `A ⟶ A'` is an element `g` of `T(B) N(B)` with `gauge g A = A'`. -/
abbrev OperGroupoid : Type _ :=
  WideSubcategory (operGauge D e)

namespace OperGroupoid

/-- The objects of the groupoid of opers are the opers on the trivial torsor. -/
def objEquiv :
    {A : Derivation R H (Bialgebra.CounitAlgebra R H B) // IsOper e A} ≃ D.OperGroupoid e where
  toFun A := ⟨IsomonodromyGroupoid.objEquiv D Subtype.val A⟩
  invFun a := (IsomonodromyGroupoid.objEquiv D Subtype.val).symm a.obj
  left_inv _ := Equiv.symm_apply_apply _ _
  right_inv _ := WideSubcategory.ext (Equiv.apply_symm_apply _ _)

@[simp]
theorem obj_objEquiv (A : {A : Derivation R H (Bialgebra.CounitAlgebra R H B) // IsOper e A}) :
    (objEquiv D e A).obj = IsomonodromyGroupoid.objEquiv D Subtype.val A :=
  (rfl)

variable {D e}

/-- The gauge transformation labelling an arrow of the groupoid of opers. -/
noncomputable def gauge {a b' : D.OperGroupoid e} (f : a ⟶ b') : WithConv (H →ₐ[R] B) :=
  IsomonodromyGroupoid.gauge f.hom

/-- An arrow of opers has the same gauge transformation as the underlying isomorphism of
connections. -/
@[simp]
theorem gauge_hom {a b' : D.OperGroupoid e} (f : a ⟶ b') :
    IsomonodromyGroupoid.gauge f.hom = gauge f :=
  (rfl)

/-- The gauge transformations labelling the arrows belong to `T(B) N(B)`. -/
@[simp]
theorem gauge_mem {a b' : D.OperGroupoid e} (f : a ⟶ b') : gauge f ∈ π.operGaugeGroup b B :=
  (IsomonodromyGroupoid.gaugeMem_iff f.hom).1 f.property

/-- An arrow `a ⟶ b'` carries the connection of `a` to that of `b'`. -/
@[simp]
theorem pointGauge_gauge {a b' : D.OperGroupoid e} (f : a ⟶ b') :
    D.pointGauge (gauge f) ((objEquiv D e).symm a) = ((objEquiv D e).symm b').val :=
  IsomonodromyGroupoid.pointGauge_gauge f.hom

/-- Arrows of the groupoid of opers are determined by their gauge transformations. -/
@[ext]
theorem hom_ext {a b' : D.OperGroupoid e} {f f' : a ⟶ b'} (h : gauge f = gauge f') : f = f' :=
  WideSubcategory.hom_ext _ (IsomonodromyGroupoid.hom_ext h)

variable {A A' : {A : Derivation R H (Bialgebra.CounitAlgebra R H B) // IsOper e A}}

/-- The arrow `A ⟶ A'` given by an element `g` of `T(B) N(B)` with `gauge g A = A'`. -/
noncomputable def homMk (g : WithConv (H →ₐ[R] B)) (hg : g ∈ π.operGaugeGroup b B)
    (h : D.pointGauge g A = A') : objEquiv D e A ⟶ objEquiv D e A' :=
  ⟨IsomonodromyGroupoid.homMk g h,
    (IsomonodromyGroupoid.gaugeMem_iff (IsomonodromyGroupoid.homMk g h)).mpr <| by
      rwa [IsomonodromyGroupoid.gauge_homMk]⟩

@[simp]
theorem gauge_homMk (g : WithConv (H →ₐ[R] B)) (hg : g ∈ π.operGaugeGroup b B)
    (h : D.pointGauge g A = A') : gauge (homMk g hg h) = g :=
  IsomonodromyGroupoid.gauge_homMk g h

/-- **The arrows of the groupoid of opers** from `A` to `A'` are the elements of `T(B) N(B)`
carrying `A` to `A'`. -/
noncomputable def homEquiv : (objEquiv D e A ⟶ objEquiv D e A') ≃
    {g : WithConv (H →ₐ[R] B) // g ∈ π.operGaugeGroup b B ∧ D.pointGauge g A = A'} where
  toFun f := ⟨gauge f, gauge_mem f, by simpa using pointGauge_gauge f⟩
  invFun g := homMk g.val g.property.1 g.property.2
  left_inv _ := hom_ext (gauge_homMk _ _ _)
  right_inv _ := Subtype.ext (gauge_homMk _ _ _)

@[simp]
theorem coe_homEquiv_apply (f : objEquiv D e A ⟶ objEquiv D e A') :
    (homEquiv f : WithConv (H →ₐ[R] B)) = gauge f :=
  (rfl)

@[simp]
theorem homEquiv_symm_apply
    (g : {g : WithConv (H →ₐ[R] B) // g ∈ π.operGaugeGroup b B ∧ D.pointGauge g A = A'}) :
    homEquiv.symm g = homMk g.val g.property.1 g.property.2 :=
  (rfl)

/-- The identity arrow is the identity gauge transformation. -/
@[simp]
theorem gauge_id (a : D.OperGroupoid e) : gauge (𝟙 a) = 1 :=
  IsomonodromyGroupoid.gauge_id _

/-- The composite of `g : A ⟶ A'` followed by `h : A' ⟶ A''` is the gauge transformation
`h * g`. -/
@[simp]
theorem gauge_comp {a b' c : D.OperGroupoid e} (f : a ⟶ b') (f' : b' ⟶ c) :
    gauge (f ≫ f') = gauge f' * gauge f :=
  IsomonodromyGroupoid.gauge_comp f.hom f'.hom

/-- An identity arrow written as `eqToHom` is labelled by the identity gauge transformation. -/
@[simp]
theorem gauge_eqToHom {a b' : D.OperGroupoid e} (h : a = b') : gauge (eqToHom h) = 1 := by
  rw [← gauge_hom, WideSubcategory.eqToHom_hom, IsomonodromyGroupoid.gauge_eqToHom]

/-- The inverse of an arrow is labelled by the inverse gauge transformation. -/
@[simp]
theorem gauge_inv {a b' : D.OperGroupoid e} (f : a ⟶ b') : gauge (inv f) = (gauge f)⁻¹ :=
  -- The inclusion into the isomonodromy groupoid sends `f` to `f.hom`, by definition.
  (congrArg IsomonodromyGroupoid.gauge
    ((wideSubcategoryInclusion (operGauge D e)).map_inv f)).trans
      (IsomonodromyGroupoid.gauge_inv f.hom)

/-- The arrow `a ⟶ b'` between two arbitrary objects given by an element of `T(B) N(B)` carrying the
connection of `a` to that of `b'`. For objects written as `Derivation.OperGroupoid.objEquiv D e A`
there is `Derivation.OperGroupoid.homMk`. -/
noncomputable def homOfGauge {a b' : D.OperGroupoid e} (g : WithConv (H →ₐ[R] B))
    (hg : g ∈ π.operGaugeGroup b B)
    (h : D.pointGauge g ((objEquiv D e).symm a) = ((objEquiv D e).symm b').val) : a ⟶ b' :=
  eqToHom ((objEquiv D e).apply_symm_apply a).symm ≫ homMk g hg h ≫
    eqToHom ((objEquiv D e).apply_symm_apply b')

@[simp]
theorem gauge_homOfGauge {a b' : D.OperGroupoid e} (g : WithConv (H →ₐ[R] B))
    (hg : g ∈ π.operGaugeGroup b B)
    (h : D.pointGauge g ((objEquiv D e).symm a) = ((objEquiv D e).symm b').val) :
    gauge (homOfGauge g hg h) = g := by
  simp [homOfGauge]

/-- Two functors to the groupoid of opers are equal when they agree on objects and on the gauge
transformations labelling the images of arrows. -/
theorem functor_ext {E : Type*} [Category* E] {F F' : E ⥤ D.OperGroupoid e}
    (hobj : ∀ a, F.obj a = F'.obj a)
    (hmap : ∀ {a b' : E} (f : a ⟶ b'), gauge (F.map f) = gauge (F'.map f)) : F = F' :=
  Functor.eq_of_comp_eq_comp_of_faithful (W := wideSubcategoryInclusion _)
    (fun _ _ h ↦ WideSubcategory.ext h) <|
    IsomonodromyGroupoid.functor_ext (fun a ↦ congrArg WideSubcategory.obj (hobj a)) hmap

/-- Two opers are isomorphic exactly when they are related by an element of `T(B) N(B)`. -/
theorem isIsomorphic_objEquiv_iff :
    IsIsomorphic (objEquiv D e A) (objEquiv D e A') ↔
      ∃ g ∈ π.operGaugeGroup b B, D.pointGauge g A = A' :=
  Groupoid.isIsomorphic_iff_nonempty_hom.trans <| homEquiv.nonempty_congr.trans nonempty_subtype

variable (D e) in
/-- **The connection of an oper**, as a functor from the groupoid of opers to the gauge groupoid. It
is the inclusion into the isomonodromy groupoid of opers followed by its comparison functor, see
`Derivation.OperGroupoid.inclusion_comp_toGaugeGroupoid`. -/
noncomputable def toGaugeGroupoid : D.OperGroupoid e ⥤ D.GaugeGroupoid H :=
  wideSubcategoryInclusion (operGauge D e) ⋙ IsomonodromyGroupoid.toGaugeGroupoid D Subtype.val

variable (D e) in
/-- The connection of an oper is that of the oper as an object of the isomonodromy groupoid. -/
theorem inclusion_comp_toGaugeGroupoid :
    wideSubcategoryInclusion (operGauge D e) ⋙ IsomonodromyGroupoid.toGaugeGroupoid D Subtype.val =
      toGaugeGroupoid D e :=
  (rfl)

/-- The functor sends an oper to its connection. -/
@[simp]
theorem toGaugeGroupoid_obj_objEquiv
    (A : {A : Derivation R H (Bialgebra.CounitAlgebra R H B) // IsOper e A}) :
    (toGaugeGroupoid D e).obj (objEquiv D e A) = GaugeGroupoid.objEquiv D A.val :=
  IsomonodromyGroupoid.toGaugeGroupoid_obj_objEquiv A

/-- The connection of the oper underlying `a`. -/
@[simp]
theorem objEquiv_symm_toGaugeGroupoid_obj (a : D.OperGroupoid e) :
    (GaugeGroupoid.objEquiv D).symm ((toGaugeGroupoid D e).obj a) =
      ((objEquiv D e).symm a).val :=
  IsomonodromyGroupoid.objEquiv_symm_toGaugeGroupoid_obj a.obj

/-- The functor does not change the gauge transformations. -/
@[simp]
theorem gauge_toGaugeGroupoid_map {a b' : D.OperGroupoid e} (f : a ⟶ b') :
    GaugeGroupoid.gauge ((toGaugeGroupoid D e).map f) = gauge f :=
  IsomonodromyGroupoid.gauge_toGaugeGroupoid_map f.hom

instance : (toGaugeGroupoid D e).Faithful := by
  rw [← inclusion_comp_toGaugeGroupoid]; infer_instance

section Map

variable {C : Type*} [CommRing C] [Algebra R C] (φ : B →ₐ[R] C) {D' : Derivation R C C}
  (hφ : ∀ x, D' (φ x) = φ (D x))

/-- **Base change of opers** along an algebra map `φ : B → C` intertwining the derivations: it
applies `φ` to the connections and to the gauge transformations. It is the restriction of
`Derivation.IsomonodromyGroupoid.map`, see `Derivation.OperGroupoid.map_comp_inclusion`. -/
noncomputable def map : D.OperGroupoid e ⥤ D'.OperGroupoid e :=
  let F : D.OperIsomonodromyGroupoid e ⥤ D'.OperIsomonodromyGroupoid e :=
    IsomonodromyGroupoid.map φ hφ
      (fun A ↦ ⟨Derivation.mapValue φ A.val, A.property.mapValue φ⟩) fun _ ↦ rfl
  { obj a := ⟨F.obj a.obj⟩
    map f := ⟨F.map f.hom, by
      refine (IsomonodromyGroupoid.gaugeMem_iff _).2 ?_
      rw [IsomonodromyGroupoid.gauge_map]
      exact BialgHom.operGaugeGroup_le_comap φ (gauge_mem f)⟩
    map_id a := WideSubcategory.hom_ext _ (F.map_id a.obj)
    map_comp f f' := WideSubcategory.hom_ext _ (F.map_comp f.hom f'.hom) }

/-- Base change of opers lies over base change of the isomonodromy groupoid of opers. -/
theorem map_comp_inclusion :
    map φ hφ ⋙ wideSubcategoryInclusion (operGauge D' e) =
      wideSubcategoryInclusion (operGauge D e) ⋙ IsomonodromyGroupoid.map φ hφ
        (fun A ↦ ⟨Derivation.mapValue φ A.val, A.property.mapValue φ⟩) fun _ ↦ rfl :=
  (rfl)

/-- The connection of an oper commutes with base change. -/
theorem map_comp_toGaugeGroupoid :
    map φ hφ ⋙ toGaugeGroupoid D' e = toGaugeGroupoid D e ⋙ GaugeGroupoid.map φ D' hφ := by
  rw [← inclusion_comp_toGaugeGroupoid, ← inclusion_comp_toGaugeGroupoid, ← Functor.assoc,
    map_comp_inclusion, Functor.assoc, IsomonodromyGroupoid.map_comp_toGaugeGroupoid,
    Functor.assoc]

@[simp]
theorem map_obj_objEquiv
    (A : {A : Derivation R H (Bialgebra.CounitAlgebra R H B) // IsOper e A}) :
    (map φ hφ).obj (objEquiv D e A) =
      objEquiv D' e ⟨Derivation.mapValue φ A.val, A.property.mapValue φ⟩ :=
  WideSubcategory.ext (IsomonodromyGroupoid.map_obj_objEquiv _ _ _ _ A)

/-- The oper underlying the base change of `a` is the base change of the oper underlying `a`. -/
@[simp]
theorem objEquiv_symm_map_obj (a : D.OperGroupoid e) :
    (objEquiv D' e).symm ((map φ hφ).obj a) =
      ⟨Derivation.mapValue φ ((objEquiv D e).symm a).val,
        ((objEquiv D e).symm a).property.mapValue φ⟩ :=
  IsomonodromyGroupoid.objEquiv_symm_map_obj _ _ _ _ a.obj

/-- Base change sends the gauge transformation `g` to `φ ∘ g`. -/
@[simp]
theorem gauge_map {a b' : D.OperGroupoid e} (f : a ⟶ b') :
    gauge ((map φ hφ).map f) = AlgHom.mapValue φ (gauge f) :=
  IsomonodromyGroupoid.gauge_map _ _ _ _ f.hom

/-- Base change of opers along an injective algebra map is faithful. -/
theorem faithful_map (hφinj : Function.Injective φ) : (map (e := e) φ hφ).Faithful :=
  have := GaugeGroupoid.faithful_map (H := H) φ D' hφ hφinj
  .of_comp_eq (map_comp_toGaugeGroupoid φ hφ)

variable (D e) in
/-- Base change along the identity is the identity functor. -/
theorem map_id :
    map (AlgHom.id R B) (D := D) (D' := D) (fun x ↦ by rw [AlgHom.id_apply, AlgHom.id_apply]) =
      𝟭 (D.OperGroupoid e) :=
  Functor.eq_of_comp_eq_comp_of_faithful (W := wideSubcategoryInclusion _)
    (fun _ _ h ↦ WideSubcategory.ext h) <| by
    rw [map_comp_inclusion, IsomonodromyGroupoid.map_congr _ _ _ _ rfl
      (funext fun A ↦ Subtype.ext (by simp [mapValue_id]) : _ = id),
      IsomonodromyGroupoid.map_id, Functor.comp_id, Functor.id_comp]

/-- Base change is compatible with composition of algebra maps. -/
theorem map_comp {E : Type*} [CommRing E] [Algebra R E] (ψ : C →ₐ[R] E) {D'' : Derivation R E E}
    (hψ : ∀ x, D'' (ψ x) = ψ (D' x)) :
    map (e := e) φ hφ ⋙ map ψ hψ =
      map (ψ.comp φ) fun x ↦ by rw [AlgHom.comp_apply, hψ, hφ, AlgHom.comp_apply] :=
  Functor.eq_of_comp_eq_comp_of_faithful (W := wideSubcategoryInclusion _)
    (fun _ _ h ↦ WideSubcategory.ext h) <| by
    rw [Functor.assoc, map_comp_inclusion, ← Functor.assoc, map_comp_inclusion, Functor.assoc,
      IsomonodromyGroupoid.map_comp, map_comp_inclusion]
    exact congrArg _ <| IsomonodromyGroupoid.map_congr _ _ _ _ rfl <|
      funext fun A ↦ Subtype.ext (by simp [mapValue_comp])

end Map

end OperGroupoid

end Groupoid

end Derivation

namespace IsSl2Triple

open Derivation

variable {k H : Type u} {ι : Type v} {M : Type w} {N : Type x} [Field k] [CharZero k]
  [CommRing H] [HopfAlgebra k H] [Module.Finite k (Bialgebra.CotangentSpace k H)]
  [AddCommGroup M] [AddCommGroup N]
  {π : H →ₐc[k] MonoidAlgebra k (Multiplicative M)}
  [Finite ι] {P : RootDatum ι M N} {b : P.Base}
  {B : Type*} [CommRing B] [Algebra k B]
  {e : ∀ i : b.support,
    k ≃ₗ[k] Derivation.adjointWeightSpace π (Multiplicative.ofAdd (-(P.root i)))}
  {e₀ : Module.Dual k (Bialgebra.CotangentSpace k H)}
  (t : IsSl2Triple ((cotangentDualLieEquiv (R := k) (H := H)).symm
      (derivationComp (B := k) (π.cocharacter (P.twoWeylCocharacter b))
        ((MultiplicativeGroup.tangentLinearEquiv (R := k) (B := k)).symm 1)))
    e₀ (∑ i, (e i 1 : Module.Dual k (Bialgebra.CotangentSpace k H))))
  (hspan : P.rootSpan ℤ = ⊤) (D : Derivation k B B)
  {κ : Type*} [Fintype κ]
  (p : Module.Basis κ k (ad k (Module.Dual k (Bialgebra.CotangentSpace k H)) e₀).ker)

include t hspan in
/-- **Opers for an adjoint root datum are rigid**: there is at most one arrow between two opers. In
particular an oper has only the identity automorphism. -/
theorem subsingleton_operGroupoid_hom (a b' : D.OperGroupoid e) : Subsingleton (a ⟶ b') where
  allEq f f' := by
    have h : OperGroupoid.gauge (f ≫ inv f') = 1 :=
      t.eq_one_of_mem_operGaugeGroup_of_pointGauge_eq_self hspan D
        ((OperGroupoid.objEquiv D e).symm a).property (OperGroupoid.gauge_mem _)
        (OperGroupoid.pointGauge_gauge _)
    rw [OperGroupoid.gauge_comp, OperGroupoid.gauge_inv, inv_mul_eq_one] at h
    exact OperGroupoid.hom_ext h.symm

/-- Two opers are isomorphic exactly when their Drinfeld–Sokolov coordinates agree. -/
theorem isIsomorphic_operGroupoid_iff
    {A A' : {A : Derivation k H (Bialgebra.CounitAlgebra k H B) // IsOper e A}} :
    IsIsomorphic (OperGroupoid.objEquiv D e A) (OperGroupoid.objEquiv D e A') ↔
      t.operCoords hspan D p A.property = t.operCoords hspan D p A'.property :=
  OperGroupoid.isIsomorphic_objEquiv_iff.trans
    (t.exists_mem_operGaugeGroup_pointGauge_eq_iff_operCoords_eq hspan D p _ _)

/-- **The isomorphism classes of opers are the tuples of coordinates**: the bijection sends the
class of an oper to its Drinfeld–Sokolov coordinates, and its inverse sends `q` to the class of
`∑ᵢ fᵢ + ∑ⱼ qⱼ pⱼ`. -/
noncomputable def operClassEquiv :
    Quotient (isIsomorphicSetoid (D.OperGroupoid e)) ≃ (κ → B) :=
  (Equiv.ofBijective (fun q ↦ Quotient.mk _ (OperGroupoid.objEquiv D e
    ⟨operOfCoords e (fun j ↦ (p j : Module.Dual k (Bialgebra.CotangentSpace k H))) q,
      t.isOper_operOfCoords (fun j ↦ (p j).property) q⟩))
    ⟨fun _ _ h ↦ (t.exists_mem_operGaugeGroup_pointGauge_operOfCoords_eq_iff hspan D p).mp
      (OperGroupoid.isIsomorphic_objEquiv_iff.mp (Quotient.exact h)),
    fun c ↦ by
      obtain ⟨a, rfl⟩ := Quotient.exists_rep c
      obtain ⟨A, rfl⟩ := (OperGroupoid.objEquiv D e).surjective a
      exact ⟨t.operCoords hspan D p A.property, Quotient.sound <|
        (t.isIsomorphic_operGroupoid_iff hspan D p).mpr
          (t.operCoords_operOfCoords hspan D p _ _)⟩⟩).symm

/-- The class of opers with coordinates `q` is that of `∑ᵢ fᵢ + ∑ⱼ qⱼ pⱼ`. -/
@[simp]
theorem operClassEquiv_symm_apply (q : κ → B) :
    (t.operClassEquiv hspan D p).symm q = Quotient.mk _ (OperGroupoid.objEquiv D e
      ⟨operOfCoords e (fun j ↦ (p j : Module.Dual k (Bialgebra.CotangentSpace k H))) q,
        t.isOper_operOfCoords (fun j ↦ (p j).property) q⟩) :=
  (rfl)

/-- The class of an oper corresponds to the coordinates of the oper. -/
@[simp]
theorem operClassEquiv_mk
    (A : {A : Derivation k H (Bialgebra.CounitAlgebra k H B) // IsOper e A}) :
    t.operClassEquiv hspan D p (Quotient.mk _ (OperGroupoid.objEquiv D e A)) =
      t.operCoords hspan D p A.property := by
  rw [← Equiv.eq_symm_apply, operClassEquiv_symm_apply]
  exact Quotient.sound <| (t.isIsomorphic_operGroupoid_iff hspan D p).mpr
    (t.operCoords_operOfCoords hspan D p _ _).symm

/-- **The coordinates of a class of opers are natural in the differential algebra**: the class of
the base change of an oper along an algebra map `φ` intertwining the derivations corresponds to the
image under `φ` of the coordinates of the class of the oper. -/
theorem operClassEquiv_map {C : Type*} [CommRing C] [Algebra k C] (φ : B →ₐ[k] C)
    {D' : Derivation k C C} (hφ : ∀ x, D' (φ x) = φ (D x)) (a : D.OperGroupoid e) :
    t.operClassEquiv hspan D' p (Quotient.mk _ ((OperGroupoid.map φ hφ).obj a)) =
      φ ∘ t.operClassEquiv hspan D p (Quotient.mk _ a) := by
  obtain ⟨A, rfl⟩ := (OperGroupoid.objEquiv D e).surjective a
  rw [OperGroupoid.map_obj_objEquiv, operClassEquiv_mk, operClassEquiv_mk,
    t.operCoords_mapValue hspan D p φ D' hφ A.property]

/-- The functor sending the coordinates `q` to the oper `∑ᵢ fᵢ + ∑ⱼ qⱼ pⱼ`. -/
noncomputable def operOfCoordsFunctor : Discrete (κ → B) ⥤ D.OperGroupoid e :=
  Discrete.functor fun q ↦ OperGroupoid.objEquiv D e
    ⟨operOfCoords e (fun j ↦ (p j : Module.Dual k (Bialgebra.CotangentSpace k H))) q,
      t.isOper_operOfCoords (fun j ↦ (p j).property) q⟩

@[simp]
theorem operOfCoordsFunctor_obj (q : Discrete (κ → B)) :
    (t.operOfCoordsFunctor D p).obj q = OperGroupoid.objEquiv D e
      ⟨operOfCoords e (fun j ↦ (p j : Module.Dual k (Bialgebra.CotangentSpace k H))) q.as,
        t.isOper_operOfCoords (fun j ↦ (p j).property) q.as⟩ :=
  (rfl)

/-- The oper with coordinates `q` is isomorphic to the oper `a` exactly when `q` is the tuple of
Drinfeld–Sokolov coordinates of `a`. -/
theorem isIsomorphic_operOfCoordsFunctor_obj_iff {q : Discrete (κ → B)} {a : D.OperGroupoid e} :
    IsIsomorphic ((t.operOfCoordsFunctor D p).obj q) a ↔
      q.as = t.operCoords hspan D p ((OperGroupoid.objEquiv D e).symm a).property := by
  obtain ⟨A, rfl⟩ := (OperGroupoid.objEquiv D e).surjective a
  rw [operOfCoordsFunctor_obj, t.isIsomorphic_operGroupoid_iff hspan D p, operCoords_operOfCoords,
    Equiv.symm_apply_apply]

include hspan in
/-- For an adjoint root datum the functor from coordinates to opers is an equivalence: every
oper is isomorphic to one of the opers `∑ᵢ fᵢ + ∑ⱼ qⱼ pⱼ`, and between two of these there is only an
identity arrow or none. -/
theorem isEquivalence_operOfCoordsFunctor : (t.operOfCoordsFunctor D p).IsEquivalence where
  faithful := ⟨fun _ ↦ Subsingleton.elim _ _⟩
  full := ⟨fun {q q'} f ↦ by
    have := t.subsingleton_operGroupoid_hom hspan D
    have h := (t.exists_mem_operGaugeGroup_pointGauge_operOfCoords_eq_iff hspan D p).mp
      ⟨_, (OperGroupoid.homEquiv f).property⟩
    exact ⟨Discrete.eqToHom h, Subsingleton.elim _ _⟩⟩
  essSurj := ⟨fun a ↦ by
    obtain ⟨A, rfl⟩ := (OperGroupoid.objEquiv D e).surjective a
    obtain ⟨g, hg, h⟩ :=
      t.exists_mem_operGaugeGroup_pointGauge_eq_operOfCoords_operCoords hspan D p A.property
    exact ⟨⟨t.operCoords hspan D p A.property⟩,
      ⟨(asIso (OperGroupoid.homMk g hg h)).symm⟩⟩⟩

/-- **The groupoid of opers on the trivial torsor is discrete**, for an adjoint root datum: the
functor `q ↦ ∑ᵢ fᵢ + ∑ⱼ qⱼ pⱼ` is an equivalence from the discrete category on the set of
Drinfeld–Sokolov coordinates to the groupoid of opers. -/
noncomputable def operOfCoordsEquivalence : Discrete (κ → B) ≌ D.OperGroupoid e :=
  haveI := t.isEquivalence_operOfCoordsFunctor hspan D p
  (t.operOfCoordsFunctor D p).asEquivalence

@[simp]
theorem operOfCoordsEquivalence_functor :
    (t.operOfCoordsEquivalence hspan D p).functor = t.operOfCoordsFunctor D p :=
  (rfl)

/-- The inverse equivalence sends an oper to its Drinfeld–Sokolov coordinates. -/
@[simp]
theorem operOfCoordsEquivalence_inverse_obj_objEquiv
    (A : {A : Derivation k H (Bialgebra.CounitAlgebra k H B) // IsOper e A}) :
    (t.operOfCoordsEquivalence hspan D p).inverse.obj (OperGroupoid.objEquiv D e A) =
      ⟨t.operCoords hspan D p A.property⟩ := by
  obtain ⟨g, hg, h⟩ :=
    t.exists_mem_operGaugeGroup_pointGauge_eq_operOfCoords_operCoords hspan D p A.property
  -- By definition the functor sends these coordinates to the target of the arrow given by `g`.
  exact Discrete.ext <| Discrete.eq_of_hom <|
    (t.operOfCoordsEquivalence hspan D p).inverse.map (OperGroupoid.homMk g hg h) ≫
      ((t.operOfCoordsEquivalence hspan D p).unitIso.app
        ⟨t.operCoords hspan D p A.property⟩).inv

/-- **Naturality in the differential algebra**: base change of opers along an algebra map `φ`
intertwining the derivations corresponds to applying `φ` to the coordinates. -/
theorem operOfCoordsFunctor_comp_map {C : Type*} [CommRing C] [Algebra k C] (φ : B →ₐ[k] C)
    {D' : Derivation k C C} (hφ : ∀ x, D' (φ x) = φ (D x)) :
    t.operOfCoordsFunctor D p ⋙ OperGroupoid.map φ hφ =
      Discrete.functor (fun q : κ → B ↦ Discrete.mk (φ ∘ q)) ⋙ t.operOfCoordsFunctor D' p :=
  Discrete.functor_ext fun q ↦ by simp

end IsSl2Triple
