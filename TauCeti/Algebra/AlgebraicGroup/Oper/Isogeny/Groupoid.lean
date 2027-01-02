/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Oper.Groupoid
public import TauCeti.Algebra.AlgebraicGroup.Oper.Isogeny.Basic
import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Parabolic
import TauCeti.CategoryTheory.Comma.Groupoid

/-!
# The lifts of an oper along a based tangent isomorphism

Let `G → G'` be a based tangent isomorphism (`BialgHom.IsBasedTangentIso`), for instance the
projection of a split semisimple group with étale centre onto its adjoint group, and let `T → T'`
and `N → N'` be the induced homomorphisms of maximal tori and of unipotent radicals of Borel
subgroups.

All opers in this file are connections on the trivial torsor with its **constant Borel reduction**,
as in `Derivation.IsOper`: arrows are gauge transformations by points of `T N`, and the underlying
`T`-torsor is trivial. Applying `G → G'` to connections and to gauge transformations is a functor
from the groupoid of these opers of `G` to that of `G'`.

The fibre of this functor over an oper `c` of `G'` is the groupoid of **lifts** of `c`. A lift is a
pair `(A, k)` of an oper `A` of `G` and an arrow `k` from its image in `G'` to `c`, and an arrow of
lifts is an arrow of opers of `G` which is compatible with the arrows to `c`. In Mathlib's language
it is an object of `CostructuredArrow`. The arrow `k` is given by an element `t u` of
`T'(B) N'(B)`, and this file shows the following.

* Every oper of `G'` has a lift.
* If `T'` is a closed subgroup and `N(B) → N'(B)` is surjective, the isomorphism class of a lift is
  determined by the coset of `t` modulo the image of `T(B)`, and every coset occurs.
* If `T` and `T'` are closed subgroups, the automorphism group of every lift is the kernel of
  `T(B) → T'(B)`.
* The automorphisms of a lift are horizontal: their gauge transformations are annihilated by the
  derivation of `B`.

For `G` and `G'` of finite type over a field of characteristic zero, `N(B) → N'(B)` is bijective.

The classification does not cover all lifts on the trivial `G`-torsor. A nontrivial `T`-torsor can
become trivial both as a `T'`-torsor and as a `G`-torsor, and then the oper of `G'` has further
lifts on the trivial `G`-torsor, whose Borel reduction is not isomorphic to the constant one. For
`SL₂ → PGL₂` these come from nontrivial line bundles whose square is trivial.

## Main definitions

* `Derivation.OperGroupoid.mapDomain`: change of group for opers along a based tangent isomorphism.
* `Derivation.OperGroupoid.mapDomainFiberMk` and `Derivation.OperGroupoid.mapDomainFiberHomMk`:
  lifts and arrows of lifts from elements of the gauge groups.
* `Derivation.OperGroupoid.torusLift`: the lift of an oper attached to a point of `T'`.
* `Derivation.OperGroupoid.isoClassesMapDomainFiberEquiv`: the isomorphism classes of lifts.
* `Derivation.OperGroupoid.autGauge`: the gauge transformation of an automorphism of a lift.
* `Derivation.OperGroupoid.autMapDomainFiberEquiv`: the automorphism group of a lift.

## Main results

* `Derivation.OperGroupoid.mapDomain_id` and `Derivation.OperGroupoid.mapDomain_comp`: change of
  group is functorial in the based tangent isomorphism.
* `Derivation.OperGroupoid.essSurj_mapDomain`: every oper of `G'` lifts to `G`.
* `Derivation.OperGroupoid.isIsomorphic_mapDomainFiber_iff_of_gauge_eq`: when two lifts are
  isomorphic.
* `Derivation.OperGroupoid.range_autGauge`: the automorphisms of a lift are the elements of
  `T(B) N(B)` which become trivial in `G'(B)`.
* `Derivation.OperGroupoid.comp_gauge_left_eq_zero`: the automorphisms of a lift are horizontal.

## References

* A. Beilinson, V. Drinfeld, *Opers*, [arXiv:math/0501398](https://arxiv.org/abs/math/0501398),
  §1.
* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, [arXiv:math/0508382](https://arxiv.org/abs/math/0508382), §1.
-/

public section

open CategoryTheory TauCeti RootPairing WithConv

universe u v v' w w'

namespace Derivation.OperGroupoid

variable {R H H' M M' : Type u} {ι : Type v} {ι' : Type v'} {N : Type w} {N' : Type w'}
  [CommRing R] [CommRing H] [HopfAlgebra R H] [CommRing H'] [HopfAlgebra R H']
  [AddCommGroup M] [AddCommGroup N] [AddCommGroup M'] [AddCommGroup N'] [Finite ι] [Finite ι']
  {P : RootDatum ι M N} {P' : RootDatum ι' M' N'} {φ : H' →ₐc[R] H}
  {π : H →ₐc[R] MonoidAlgebra R (Multiplicative M)}
  {π' : H' →ₐc[R] MonoidAlgebra R (Multiplicative M')} {b : P.Base} {b' : P'.Base} {f : P'.Hom P}
  {B : Type*} [CommRing B] [Algebra R B]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]
  [Module.Finite R (Bialgebra.CotangentSpace R H')]
  [Module.Projective R (Bialgebra.CotangentSpace R H')]
  {e : ∀ i : b.support,
    R ≃ₗ[R] adjointWeightSpace π (Multiplicative.ofAdd (-(P.root i)))}
  {e' : ∀ i : b'.support,
    R ≃ₗ[R] adjointWeightSpace π' (Multiplicative.ofAdd (-(P'.root i)))}

section MapDomain

variable (D : Derivation R B B) (h : φ.IsBasedTangentIso π π' b b' f)

variable (e e') in
/-- **Change of group for opers along a based tangent isomorphism** `G → G'`: the functor from the
groupoid of opers on the trivial `G`-torsor to that on the trivial `G'`-torsor, both with the
constant Borel reduction, which applies the differential to connections and the homomorphism to
gauge transformations. -/
noncomputable def mapDomain : D.OperGroupoid e ⥤ D.OperGroupoid e' where
  obj a := objEquiv D e' ⟨derivationComp (B := B) φ ((objEquiv D e).symm a).val,
    (h.isOper_derivationComp_iff e').mpr ((objEquiv D e).symm a).property⟩
  map g := homMk (BialgHom.mapDomain φ (gauge g)) (h.mapDomain_mem_operGaugeGroup (gauge_mem g)) <|
    by rw [← derivationComp_pointGauge, pointGauge_gauge]
  map_id a := hom_ext (by rw [gauge_homMk, gauge_id, gauge_id, map_one])
  map_comp g g' := hom_ext (by simp only [gauge_homMk, gauge_comp, map_mul])

/-- Change of group applies the differential to the connection of an oper. -/
@[simp]
theorem mapDomain_obj_objEquiv
    (A : {A : Derivation R H (Bialgebra.CounitAlgebra R H B) // IsOper e A}) :
    (mapDomain e e' D h).obj (objEquiv D e A) = objEquiv D e'
      ⟨derivationComp (B := B) φ A, (h.isOper_derivationComp_iff e').mpr A.property⟩ := by
  simp [mapDomain]

/-- The connection of the image of an oper is the image of its connection. -/
@[simp]
theorem objEquiv_symm_mapDomain_obj (a : D.OperGroupoid e) :
    (objEquiv D e').symm ((mapDomain e e' D h).obj a) =
      ⟨derivationComp (B := B) φ ((objEquiv D e).symm a).val,
        (h.isOper_derivationComp_iff e').mpr ((objEquiv D e).symm a).property⟩ :=
  Equiv.symm_apply_apply _ _

/-- Change of group sends the gauge transformation `g` to its image in `G'(B)`. -/
@[simp]
theorem gauge_mapDomain_map {a a' : D.OperGroupoid e} (g : a ⟶ a') :
    gauge ((mapDomain e e' D h).map g) = BialgHom.mapDomain φ (gauge g) :=
  gauge_homMk _ _ _

/-- The functor lies over the change of group for connections
(`Derivation.GaugeGroupoid.mapDomain`). -/
theorem mapDomain_comp_toGaugeGroupoid :
    mapDomain e e' D h ⋙ toGaugeGroupoid D e' =
      toGaugeGroupoid D e ⋙ GaugeGroupoid.mapDomain D φ :=
  GaugeGroupoid.functor_ext
    (fun a ↦ (GaugeGroupoid.objEquiv D).symm.injective (by simp)) fun g ↦ by simp

/-- Change of group for opers commutes with base change. -/
theorem mapDomain_comp_map {C : Type*} [CommRing C] [Algebra R C] (ψ : B →ₐ[R] C)
    {D' : Derivation R C C} (hψ : ∀ x, D' (ψ x) = ψ (D x)) :
    mapDomain e e' D h ⋙ map ψ hψ = map ψ hψ ⋙ mapDomain e e' D' h :=
  functor_ext
    (fun a ↦ (objEquiv D' e').symm.injective (Subtype.ext (by simp [mapValue_derivationComp])))
    fun g ↦ by simp [BialgHom.mapDomain_apply, AlgHom.mapValue_apply, AlgHom.comp_assoc]

/-- Change of group along the identity is the identity functor. -/
@[simp]
theorem mapDomain_id (π : H →ₐc[R] MonoidAlgebra R (Multiplicative M)) (b : P.Base)
    (e : ∀ i : b.support, R ≃ₗ[R] adjointWeightSpace π (Multiplicative.ofAdd (-(P.root i)))) :
    mapDomain e e D (.id π b) = 𝟭 _ :=
  functor_ext (fun a ↦ (objEquiv D e).symm.injective (Subtype.ext (by simp))) fun g ↦ by simp

/-- Change of group is compatible with composition of based tangent isomorphisms. -/
theorem mapDomain_comp {H'' M'' : Type u} {ι'' N'' : Type*} [CommRing H''] [HopfAlgebra R H'']
    [AddCommGroup M''] [AddCommGroup N''] [Finite ι''] {P'' : RootDatum ι'' M'' N''}
    [Module.Finite R (Bialgebra.CotangentSpace R H'')]
    [Module.Projective R (Bialgebra.CotangentSpace R H'')] {φ' : H'' →ₐc[R] H'}
    {π'' : H'' →ₐc[R] MonoidAlgebra R (Multiplicative M'')} {b'' : P''.Base} {f' : P''.Hom P'}
    {e'' : ∀ i : b''.support,
      R ≃ₗ[R] adjointWeightSpace π'' (Multiplicative.ofAdd (-(P''.root i)))}
    (h' : φ'.IsBasedTangentIso π' π'' b' b'' f') :
    mapDomain e e' D h ⋙ mapDomain e' e'' D h' = mapDomain e e'' D (h.comp h') :=
  functor_ext
    (fun a ↦ (objEquiv D e'').symm.injective (Subtype.ext (by simp [derivationComp_comp])))
    fun g ↦ by simp [BialgHom.mapDomain_comp]

end MapDomain

section Fiber

variable {D : Derivation R B B} {h : φ.IsBasedTangentIso π π' b b' f} {c : D.OperGroupoid e'}

/-- **The lift `(A, k)` of an oper of `G'`** given by an oper `A` of `G` and an element `k` of
`T'(B) N'(B)` carrying the image of `A` to the given oper. -/
noncomputable def mapDomainFiberMk
    (A : {A : Derivation R H (Bialgebra.CounitAlgebra R H B) // IsOper e A})
    (k : WithConv (H' →ₐ[R] B)) (hk : k ∈ π'.operGaugeGroup b' B)
    (hA : D.pointGauge k (derivationComp (B := B) φ A) = ((objEquiv D e').symm c).val) :
    CostructuredArrow (mapDomain e e' D h) c :=
  CostructuredArrow.mk (Y := objEquiv D e A) <| homOfGauge k hk <| by
    rw [objEquiv_symm_mapDomain_obj, Equiv.symm_apply_apply, hA]

@[simp]
theorem mapDomainFiberMk_left
    (A : {A : Derivation R H (Bialgebra.CounitAlgebra R H B) // IsOper e A})
    (k : WithConv (H' →ₐ[R] B)) (hk : k ∈ π'.operGaugeGroup b' B)
    (hA : D.pointGauge k (derivationComp (B := B) φ A) = ((objEquiv D e').symm c).val) :
    (mapDomainFiberMk (h := h) A k hk hA).left = objEquiv D e A :=
  (rfl)

@[simp]
theorem gauge_mapDomainFiberMk_hom
    (A : {A : Derivation R H (Bialgebra.CounitAlgebra R H B) // IsOper e A})
    (k : WithConv (H' →ₐ[R] B)) (hk : k ∈ π'.operGaugeGroup b' B)
    (hA : D.pointGauge k (derivationComp (B := B) φ A) = ((objEquiv D e').symm c).val) :
    gauge (mapDomainFiberMk (h := h) A k hk hA).hom = k :=
  gauge_homOfGauge _ _ _

variable {a a' : CostructuredArrow (mapDomain e e' D h) c}

/-- An arrow of lifts `(A, k) ⟶ (A', k')` with gauge transformation `g` satisfies `k' * φ(g) = k`,
where `φ(g)` is the image of `g` in `G'(B)`. -/
theorem gauge_hom_mul_mapDomain_gauge_left (g : a ⟶ a') :
    gauge a'.hom * BialgHom.mapDomain φ (gauge g.left) = gauge a.hom := by
  rw [← CostructuredArrow.w g, gauge_comp, gauge_mapDomain_map]

/-- An element `g` of `T(B) N(B)` with `k' * φ(g) = k`, where `φ(g)` is its image in `G'(B)`, is an
arrow of lifts `(A, k) ⟶ (A', k')`. -/
noncomputable def mapDomainFiberHomMk (g : WithConv (H →ₐ[R] B)) (hg : g ∈ π.operGaugeGroup b B)
    (hgk : gauge a'.hom * BialgHom.mapDomain φ g = gauge a.hom) : a ⟶ a' :=
  CostructuredArrow.homMk
    (homOfGauge g hg <| by
      have hinj := (φ.derivationComp_bijective_of_dualCotangentMap_bijective B
        h.bijective_dualCotangentMap).injective
      have ha := pointGauge_gauge a.hom
      rw [← hgk, D.pointGauge_mul, ← pointGauge_gauge a'.hom, objEquiv_symm_mapDomain_obj,
        objEquiv_symm_mapDomain_obj] at ha
      rw [← D.pointGauge_mapDomain_eq_iff hinj,
        ← D.pointGauge_inv_pointGauge (gauge a'.hom) (D.pointGauge _ _), ha,
        D.pointGauge_inv_pointGauge])
    (hom_ext (by rw [gauge_comp, gauge_mapDomain_map, gauge_homOfGauge, hgk]))

@[simp]
theorem gauge_mapDomainFiberHomMk_left (g : WithConv (H →ₐ[R] B)) (hg : g ∈ π.operGaugeGroup b B)
    (hgk : gauge a'.hom * BialgHom.mapDomain φ g = gauge a.hom) :
    gauge (mapDomainFiberHomMk g hg hgk).left = g :=
  gauge_homOfGauge _ _ _

/-- Two lifts of an oper are isomorphic exactly when their gauge transformations differ by the image
of an element of `T(B) N(B)`. -/
theorem isIsomorphic_mapDomainFiber_iff :
    IsIsomorphic a a' ↔
      ∃ g ∈ π.operGaugeGroup b B, gauge a'.hom * BialgHom.mapDomain φ g = gauge a.hom :=
  ⟨fun ⟨g⟩ ↦ ⟨_, gauge_mem g.hom.left, gauge_hom_mul_mapDomain_gauge_left g.hom⟩,
    fun ⟨g, hg, hgk⟩ ↦ ⟨asIso (mapDomainFiberHomMk g hg hgk)⟩⟩

/-- **The automorphisms of a lift are horizontal**: the gauge transformation of an automorphism of a
lift is annihilated by the derivation `D`. By `Derivation.OperGroupoid.range_autGauge` these gauge
transformations are points of the kernel of `G(B) → G'(B)`. -/
theorem comp_gauge_left_eq_zero (g : a ⟶ a) :
    (D : B →ₗ[R] B) ∘ₗ (gauge g.left).ofConv.toLinearMap = 0 :=
  D.mem_pointGaugeStabilizer_zero_iff.mp <| D.ker_mapDomain_le_pointGaugeStabilizer
    (φ.derivationComp_bijective_of_dualCotangentMap_bijective B
      h.bijective_dualCotangentMap).injective 0
    (mul_eq_left.mp (gauge_hom_mul_mapDomain_gauge_left g))

variable (a) in
/-- The gauge transformation of an automorphism of a lift, as a homomorphism from the automorphism
group to `G(B)`. -/
noncomputable def autGauge : Aut a →* WithConv (H →ₐ[R] B) :=
  .mk' (fun x ↦ gauge x.asIso.hom.left) fun x y ↦ by
    -- In `Aut a` the product `x * y` is `y` followed by `x`, as in a product of gauge
    -- transformations.
    rw [Aut.mul_asIso, Iso.trans_hom, CostructuredArrow.comp_left, gauge_comp]

/-- The gauge transformation of an automorphism of a lift is that of the underlying arrow of opers
of `G`. -/
theorem autGauge_apply (x : Aut a) : autGauge a x = gauge x.asIso.hom.left :=
  (rfl)

variable (a) in
/-- An automorphism of a lift is determined by its gauge transformation. -/
theorem autGauge_injective : Function.Injective (autGauge a) := fun x y hxy ↦ by
  rw [autGauge_apply, autGauge_apply] at hxy
  exact Aut.ext (Iso.ext (CostructuredArrow.hom_ext _ _ (hom_ext hxy)))

variable (a) in
/-- **The automorphism group of a lift** of an oper along a based tangent isomorphism `G → G'` is
the group of elements of `T(B) N(B)` which become trivial in `G'(B)`. -/
theorem range_autGauge :
    (autGauge a).range = π.operGaugeGroup b B ⊓ (BialgHom.mapDomain φ).ker := by
  ext g
  constructor
  · rintro ⟨x, rfl⟩
    rw [autGauge_apply]
    exact ⟨gauge_mem _, mul_eq_left.mp (gauge_hom_mul_mapDomain_gauge_left x.asIso.hom)⟩
  · rintro ⟨hg, hg' : BialgHom.mapDomain φ g = 1⟩
    have hgk : gauge a.hom * BialgHom.mapDomain φ g = gauge a.hom := by rw [hg', mul_one]
    exact ⟨.of (asIso (mapDomainFiberHomMk g hg hgk)), by
      rw [autGauge_apply, asIso_hom, gauge_mapDomainFiberHomMk_left]⟩

section Torus

variable (e h c)

include h in
/-- For a point `t` of `T'` there is an oper of `G` whose image in `G'` is carried by `t` to a given
oper. -/
private theorem exists_pointGauge_mapDomain_eq
    (t : WithConv (MonoidAlgebra R (Multiplicative M') →ₐ[R] B)) :
    ∃ A : {A : Derivation R H (Bialgebra.CounitAlgebra R H B) // IsOper e A},
      D.pointGauge (BialgHom.mapDomain π' t) (derivationComp (B := B) φ A) =
        ((objEquiv D e').symm c).val := by
  obtain ⟨A, hA⟩ := (φ.derivationComp_bijective_of_dualCotangentMap_bijective B
    h.bijective_dualCotangentMap).surjective
      (D.pointGauge (BialgHom.mapDomain π' t)⁻¹ ((objEquiv D e').symm c).val)
  refine ⟨⟨A, (h.isOper_derivationComp_iff e').mp ?_⟩, ?_⟩
  · rw [hA, ← map_inv]
    exact ((objEquiv D e').symm c).property.pointGauge_mapDomain D _
  · rw [hA, D.pointGauge_pointGauge_inv]

/-- **The lift of an oper of `G'` attached to a point `t` of the torus `T'`**: the gauge
transformation of the lift is `t`. The connection of the lift is described by
`Derivation.OperGroupoid.derivationComp_torusLift_left`. -/
noncomputable def torusLift (t : WithConv (MonoidAlgebra R (Multiplicative M') →ₐ[R] B)) :
    CostructuredArrow (mapDomain e e' D h) c :=
  mapDomainFiberMk (exists_pointGauge_mapDomain_eq e h c t).choose (BialgHom.mapDomain π' t)
    (BialgHom.mapDomain_mem_operGaugeGroup b' t)
    (exists_pointGauge_mapDomain_eq e h c t).choose_spec

/-- The gauge transformation of the lift attached to `t` is `t`. -/
@[simp]
theorem gauge_torusLift_hom (t : WithConv (MonoidAlgebra R (Multiplicative M') →ₐ[R] B)) :
    gauge (torusLift e h c t).hom = BialgHom.mapDomain π' t :=
  gauge_mapDomainFiberMk_hom _ _ _ _

/-- The connection of the lift attached to `t` has the image in `G'` which `t` carries to the given
oper. As the differential of `G → G'` is bijective, this determines the connection. -/
@[simp]
theorem derivationComp_torusLift_left
    (t : WithConv (MonoidAlgebra R (Multiplicative M') →ₐ[R] B)) :
    derivationComp (B := B) φ ((objEquiv D e).symm (torusLift e h c t).left).val =
      D.pointGauge (BialgHom.mapDomain π' t)⁻¹ ((objEquiv D e').symm c).val := by
  have ht := pointGauge_gauge (torusLift e h c t).hom
  rw [gauge_torusLift_hom, objEquiv_symm_mapDomain_obj] at ht
  rw [← ht, D.pointGauge_inv_pointGauge]

/-- **Every oper of `G'` lifts to an oper of `G`**, on the trivial torsors with their constant Borel
reductions: change of group along a based tangent isomorphism is essentially surjective. -/
theorem essSurj_mapDomain : (mapDomain e e' D h).EssSurj where
  mem_essImage c := ⟨(torusLift e h c 1).left, ⟨asIso (torusLift e h c 1).hom⟩⟩

variable {e h c}

/-- **When two lifts of an oper are isomorphic.** Suppose that `T' → G'` is a closed immersion and
that `N(B) → N'(B)` is surjective. Two lifts with gauge transformations `t u` and `t' u'`, for
points `t`, `t'` of `T'` and `u`, `u'` of `N'`, are isomorphic exactly when `t` and `t'` differ by
the image of a point of `T`. -/
theorem isIsomorphic_mapDomainFiber_iff_of_gauge_eq (hπ' : Function.Surjective π')
    (hN : Set.SurjOn (BialgHom.mapDomain (A := B) φ)
      (Cocharacter.unipotent B (π.cocharacter (P.twoWeylCocharacter b)))
      (Cocharacter.unipotent B (π'.cocharacter (P'.twoWeylCocharacter b'))))
    {t t' : WithConv (MonoidAlgebra R (Multiplicative M') →ₐ[R] B)} {u u' : WithConv (H' →ₐ[R] B)}
    (hu : u ∈ Cocharacter.unipotent B (π'.cocharacter (P'.twoWeylCocharacter b')))
    (hu' : u' ∈ Cocharacter.unipotent B (π'.cocharacter (P'.twoWeylCocharacter b')))
    (ha : gauge a.hom = BialgHom.mapDomain π' t * u)
    (ha' : gauge a'.hom = BialgHom.mapDomain π' t' * u') :
    IsIsomorphic a a' ↔
      (t : _ ⧸ (DiagonalizableGroup.pointsMap (R := R) (A := B)
        f.weightMap.toAddMonoidHom.toMultiplicative).range) = t' := by
  let q := DiagonalizableGroup.pointsMap (R := R) (A := B)
    f.weightMap.toAddMonoidHom.toMultiplicative
  -- The image `s'` of a point of `T` moves past `u'` at the cost of conjugating `u'`.
  have hconj (s' : WithConv (MonoidAlgebra R (Multiplicative M') →ₐ[R] B)) :
      (BialgHom.mapDomain π' s')⁻¹ * u' * BialgHom.mapDomain π' s' ∈
        Cocharacter.unipotent B (π'.cocharacter (P'.twoWeylCocharacter b')) := by
    simpa using Cocharacter.conj_mem_unipotent (inv_mem (Cocharacter.levi_le_parabolic
      (π'.mapDomain_mem_levi_cocharacter _ s'))) hu'
  have hq (s : WithConv (MonoidAlgebra R (Multiplicative M) →ₐ[R] B)) :
      BialgHom.mapDomain φ (BialgHom.mapDomain π s) = BialgHom.mapDomain π' (q s) :=
    h.mapDomain_mapDomain s
  rw [isIsomorphic_mapDomainFiber_iff, ha, ha', eq_comm, QuotientGroup.eq]
  constructor
  · rintro ⟨g, hg, hgk⟩
    obtain ⟨s, v, hv, rfl⟩ := BialgHom.mem_operGaugeGroup_iff.mp hg
    have hv' := BialgHom.mapDomain_mem_unipotent φ _ hv
    rw [h.cocharacter_comp] at hv'
    rw [map_mul, hq] at hgk
    have hw := mul_mem (mul_mem (hconj (q s)) hv') (inv_mem hu)
    have hts : BialgHom.mapDomain π' (t' * q s) * ((BialgHom.mapDomain π' (q s))⁻¹ * u' *
        BialgHom.mapDomain π' (q s) * BialgHom.mapDomain φ v * u⁻¹) = BialgHom.mapDomain π' t := by
      refine mul_right_cancel (b := u) ?_
      rw [← hgk, map_mul]
      group
    rw [Subgroup.disjoint_def.mp (π'.disjoint_range_mapDomain_unipotent_cocharacter _)
      ⟨(t' * q s)⁻¹ * t, by rw [map_mul, map_inv, ← hts, inv_mul_cancel_left]⟩ hw, mul_one] at hts
    exact ⟨s, by rw [← BialgHom.mapDomain_injective_of_surjective π' hπ' hts, inv_mul_cancel_left]⟩
  · rintro ⟨s, hs : q s = t'⁻¹ * t⟩
    obtain ⟨v, hv, hvu⟩ := hN (mul_mem (inv_mem (hconj (q s))) hu)
    refine ⟨BialgHom.mapDomain π s * v, BialgHom.mem_operGaugeGroup_iff.mpr ⟨s, v, hv, rfl⟩, ?_⟩
    rw [map_mul, hq, hvu, eq_mul_of_inv_mul_eq hs.symm, map_mul]
    group

/-- **The lifts of an oper along a based tangent isomorphism** `G → G'`, up to isomorphism, are the
cosets of the image of `T(B) → T'(B)`. All opers have the constant Borel reduction of the trivial
torsor; lifts with another reduction are not counted. Here `T' → G'` is a closed immersion and
`N(B) → N'(B)` is surjective, which holds for `G` and `G'` of finite type over a field of
characteristic zero by `BialgHom.IsBasedHom.bijOn_mapDomain_unipotent`. A lift with gauge
transformation `t u`, where `t` is a point of `T'` and `u` one of `N'`, belongs to the coset of
`t`. -/
noncomputable def isoClassesMapDomainFiberEquiv (hπ' : Function.Surjective π')
    (hN : Set.SurjOn (BialgHom.mapDomain (A := B) φ)
      (Cocharacter.unipotent B (π.cocharacter (P.twoWeylCocharacter b)))
      (Cocharacter.unipotent B (π'.cocharacter (P'.twoWeylCocharacter b')))) :
    Quotient (isIsomorphicSetoid (CostructuredArrow (mapDomain e e' D h) c)) ≃
      WithConv (MonoidAlgebra R (Multiplicative M') →ₐ[R] B) ⧸ (DiagonalizableGroup.pointsMap
        (R := R) (A := B) f.weightMap.toAddMonoidHom.toMultiplicative).range :=
  have hiso (t t' : WithConv (MonoidAlgebra R (Multiplicative M') →ₐ[R] B)) :=
    isIsomorphic_mapDomainFiber_iff_of_gauge_eq (a := torusLift e h c t) (a' := torusLift e h c t')
      hπ' hN (one_mem _) (one_mem _) (by rw [gauge_torusLift_hom, mul_one])
      (by rw [gauge_torusLift_hom, mul_one])
  (Equiv.ofBijective
    (fun x ↦ Quotient.liftOn' x (fun t ↦ Quotient.mk _ (torusLift e h c t))
      fun t t' htt' ↦ Quotient.sound ((hiso t t').mpr (Quotient.sound' htt'))) <| by
    refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
    · obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨t', rfl⟩ := QuotientGroup.mk_surjective y
      exact fun hxy ↦ (hiso t t').mp (Quotient.exact hxy)
    · obtain ⟨a, rfl⟩ := Quotient.exists_rep x
      obtain ⟨t, u, hu, ha⟩ := BialgHom.mem_operGaugeGroup_iff.mp (gauge_mem a.hom)
      exact ⟨QuotientGroup.mk t, Quotient.sound <|
        (isIsomorphic_mapDomainFiber_iff_of_gauge_eq hπ' hN (one_mem _) hu
          (by rw [gauge_torusLift_hom, mul_one]) ha.symm).mpr rfl⟩).symm

/-- The coset of `t` corresponds to the class of the lift attached to `t`. -/
@[simp]
theorem isoClassesMapDomainFiberEquiv_symm_mk (hπ' : Function.Surjective π')
    (hN : Set.SurjOn (BialgHom.mapDomain (A := B) φ)
      (Cocharacter.unipotent B (π.cocharacter (P.twoWeylCocharacter b)))
      (Cocharacter.unipotent B (π'.cocharacter (P'.twoWeylCocharacter b'))))
    (t : WithConv (MonoidAlgebra R (Multiplicative M') →ₐ[R] B)) :
    (isoClassesMapDomainFiberEquiv (e := e) (h := h) (c := c) hπ' hN).symm (QuotientGroup.mk t) =
      Quotient.mk _ (torusLift e h c t) :=
  -- The inverse of `isoClassesMapDomainFiberEquiv` is an `Equiv.ofBijective` of a
  -- `Quotient.liftOn'`, which computes on classes by definition.
  (rfl)

/-- The class of a lift with gauge transformation `t u` corresponds to the coset of `t`. -/
theorem isoClassesMapDomainFiberEquiv_mk (hπ' : Function.Surjective π')
    (hN : Set.SurjOn (BialgHom.mapDomain (A := B) φ)
      (Cocharacter.unipotent B (π.cocharacter (P.twoWeylCocharacter b)))
      (Cocharacter.unipotent B (π'.cocharacter (P'.twoWeylCocharacter b'))))
    {t : WithConv (MonoidAlgebra R (Multiplicative M') →ₐ[R] B)} {u : WithConv (H' →ₐ[R] B)}
    (hu : u ∈ Cocharacter.unipotent B (π'.cocharacter (P'.twoWeylCocharacter b')))
    (ha : gauge a.hom = BialgHom.mapDomain π' t * u) :
    isoClassesMapDomainFiberEquiv hπ' hN (Quotient.mk _ a) = QuotientGroup.mk t := by
  rw [← Equiv.eq_symm_apply, isoClassesMapDomainFiberEquiv_symm_mk]
  exact Quotient.sound <| (isIsomorphic_mapDomainFiber_iff_of_gauge_eq hπ' hN hu (one_mem _)
    ha (by rw [gauge_torusLift_hom, mul_one])).mpr rfl

/-- **The automorphisms of a lift of an oper** along a based tangent isomorphism are the points of
the kernel of `T → T'`, if `T → G` and `T' → G'` are closed immersions. The automorphism given by a
point `t` of the kernel has gauge transformation `t`. -/
noncomputable def autMapDomainFiberEquiv (hπ : Function.Surjective π) (hπ' : Function.Surjective π')
    (a : CostructuredArrow (mapDomain e e' D h) c) :
    Aut a ≃* (DiagonalizableGroup.pointsMap (R := R) (A := B)
      f.weightMap.toAddMonoidHom.toMultiplicative).ker :=
  (MonoidHom.ofInjective (autGauge_injective a)).trans <|
    (MulEquiv.subgroupCongr ((range_autGauge a).trans (h.operGaugeGroup_inf_ker_mapDomain
      (φ.derivationComp_bijective_of_dualCotangentMap_bijective B
        h.bijective_dualCotangentMap).injective hπ'))).trans
    (Subgroup.equivMapOfInjective _ _ (BialgHom.mapDomain_injective_of_surjective π hπ)).symm

/-- The automorphism of a lift given by a point `t` of the kernel of `T → T'` has gauge
transformation `t`. -/
@[simp]
theorem autGauge_autMapDomainFiberEquiv_symm (hπ : Function.Surjective π)
    (hπ' : Function.Surjective π')
    (t : (DiagonalizableGroup.pointsMap (R := R) (A := B)
      f.weightMap.toAddMonoidHom.toMultiplicative).ker) :
    autGauge a ((autMapDomainFiberEquiv hπ hπ' a).symm t) = BialgHom.mapDomain π t.val :=
  MonoidHom.apply_ofInjective_symm (autGauge_injective a) _

/-- The gauge transformation of an automorphism of a lift is the corresponding point of the
kernel of `T → T'`. -/
-- Match `mapDomain π _` before `BialgHom.mapDomain_apply` unfolds it to a composition.
@[simp↓]
theorem mapDomain_autMapDomainFiberEquiv (hπ : Function.Surjective π)
    (hπ' : Function.Surjective π') (x : Aut a) :
    BialgHom.mapDomain π (autMapDomainFiberEquiv hπ hπ' a x).val = autGauge a x := by
  rw [← autGauge_autMapDomainFiberEquiv_symm hπ hπ', MulEquiv.symm_apply_apply]

end Torus

end Fiber

end Derivation.OperGroupoid
